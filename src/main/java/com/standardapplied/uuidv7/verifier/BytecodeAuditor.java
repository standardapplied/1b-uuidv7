/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.verifier;

import java.io.IOException;
import java.lang.classfile.ClassFile;
import java.lang.classfile.ClassModel;
import java.lang.classfile.FieldModel;
import java.lang.classfile.MethodModel;
import java.lang.classfile.constantpool.ClassEntry;
import java.lang.classfile.constantpool.ConstantPool;
import java.lang.classfile.constantpool.MemberRefEntry;
import java.lang.classfile.constantpool.MethodHandleEntry;
import java.lang.classfile.constantpool.PoolEntry;
import java.lang.reflect.AccessFlag;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HexFormat;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Java 25 {@link ClassFile} bytecode allowlist auditor.
 *
 * <p>Inspects every compiled {@code .class} file belonging to a submission <em>before</em> any
 * submission class is loaded or initialized in a JVM. Unlike regex source scanning, bytecode
 * auditing cannot be evaded by Unicode escapes, text blocks, wildcard imports, or string literals.
 *
 * <p>Enforces:
 *
 * <ul>
 *   <li>No {@code native} methods (JNI blocked).
 *   <li>Strict class-reference allowlist: blocks {@code java.util.Random}, {@code
 *       ThreadLocalRandom}, {@code SplittableRandom}, {@code java.util.random.*}, {@code
 *       sun.misc.Unsafe}, {@code jdk.internal.*}, {@code java.lang.reflect.*}, {@code
 *       java.lang.foreign.*}, {@code java.lang.Runtime}, {@code ProcessBuilder}, {@code
 *       StackWalker}, {@code java.io.*}, {@code java.nio.file.*}, {@code java.net.*}, and thread
 *       pools / executors.
 *   <li>Strict method-level allowlists on {@code System} (only {@code arraycopy}, {@code
 *       currentTimeMillis}, {@code nanoTime}), {@code Thread} (only {@code onSpinWait}, {@code
 *       yield}, {@code currentThread} — no background threads!), {@code MethodHandles} (no {@code
 *       privateLookupIn}), and {@code Class} (only {@code desiredAssertionStatus}).
 *   <li>Computes a deterministic SHA-256 artifact digest binding verified bytecode to benchmark
 *       execution.
 * </ul>
 */
public final class BytecodeAuditor {

  public record AuditResult(int classCount, String sha256Digest) {}

  private static final Set<String> ALLOWED_EXACT_CLASSES =
      Set.of(
          // Challenge public API (exact allowlist — prevents unaudited helper classes in api/)
          "com/standardapplied/uuidv7/api/UuidV7Factory",
          "com/standardapplied/uuidv7/api/UuidV7Generator",
          "com/standardapplied/uuidv7/api/UuidV7Order",
          // Core java.lang value, math, and exception types
          "java/lang/Object",
          "java/lang/String",
          "java/lang/StringBuilder",
          "java/lang/StringBuffer",
          "java/lang/CharSequence",
          "java/lang/Number",
          "java/lang/Byte",
          "java/lang/Short",
          "java/lang/Integer",
          "java/lang/Long",
          "java/lang/Float",
          "java/lang/Double",
          "java/lang/Boolean",
          "java/lang/Character",
          "java/lang/Void",
          "java/lang/Math",
          "java/lang/StrictMath",
          "java/lang/Record",
          "java/lang/Enum",
          "java/lang/Throwable",
          "java/lang/Error",
          "java/lang/Exception",
          "java/lang/RuntimeException",
          "java/lang/IllegalArgumentException",
          "java/lang/IllegalStateException",
          "java/lang/IndexOutOfBoundsException",
          "java/lang/ArrayIndexOutOfBoundsException",
          "java/lang/NullPointerException",
          "java/lang/ArithmeticException",
          "java/lang/UnsupportedOperationException",
          "java/lang/AssertionError",
          "java/lang/ExceptionInInitializerError",
          "java/lang/ReflectiveOperationException",
          "java/lang/NoSuchFieldException",
          "java/lang/IllegalAccessException",
          "java/lang/ThreadLocal",
          "java/lang/AutoCloseable",
          "java/lang/Cloneable",
          "java/lang/Comparable",
          "java/lang/Iterable",
          // Method-restricted java.lang classes (checked further in RESTRICTED_METHODS)
          "java/lang/System",
          "java/lang/Thread",
          "java/lang/Class",
          // Safe java.lang.invoke & javac bootstrap factories
          "java/lang/invoke/MethodHandles",
          "java/lang/invoke/MethodHandles$Lookup",
          "java/lang/invoke/VarHandle",
          "java/lang/invoke/LambdaMetafactory",
          "java/lang/invoke/StringConcatFactory",
          "java/lang/invoke/CallSite",
          "java/lang/invoke/MethodType",
          "java/lang/invoke/MethodHandle",
          "java/lang/runtime/ObjectMethods",
          "java/lang/runtime/SwitchBootstraps",
          // Safe java.nio buffer & charset types
          "java/nio/ByteOrder",
          "java/nio/ByteBuffer",
          "java/nio/charset/StandardCharsets",
          "java/nio/charset/Charset",
          // Safe java.util types (explicitly EXCLUDES Random, ThreadLocalRandom, SplittableRandom)
          "java/util/UUID",
          "java/util/Arrays",
          "java/util/Objects",
          "java/util/HexFormat",
          "java/util/Optional",
          // Method-restricted: SecureRandom inherits nextInt/nextLong/nextBytes from Random;
          // <init> and subclassing of java.util.Random are explicitly blocked below!
          "java/util/Random",
          // Approved cryptographic & security primitives
          "java/security/SecureRandom",
          "java/security/MessageDigest",
          "java/security/GeneralSecurityException",
          "java/security/NoSuchAlgorithmException",
          "java/security/InvalidKeyException",
          "java/security/InvalidAlgorithmParameterException",
          "java/security/DigestException",
          "java/security/Key",
          "java/security/spec/AlgorithmParameterSpec",
          "javax/crypto/Cipher",
          "javax/crypto/Mac",
          "javax/crypto/SecretKey",
          "javax/crypto/spec/SecretKeySpec",
          "javax/crypto/spec/IvParameterSpec",
          "javax/crypto/spec/ChaCha20ParameterSpec",
          "javax/crypto/ShortBufferException",
          "javax/crypto/IllegalBlockSizeException",
          "javax/crypto/BadPaddingException");

  private static final Set<String> EXPECTED_API_CLASS_FILES =
      Set.of("UuidV7Factory.class", "UuidV7Generator.class", "UuidV7Order.class");

  private static final List<String> ALLOWED_PREFIXES =
      List.of(
          "java/util/function/",
          "java/util/concurrent/atomic/",
          "java/util/concurrent/locks/",
          "jdk/incubator/vector/");

  private static final Map<String, Set<String>> BLOCKED_METHODS =
      Map.of(
          "java/lang/Integer", Set.of("getInteger"),
          "java/lang/Long", Set.of("getLong"),
          "java/lang/Boolean", Set.of("getBoolean"));

  private static final Map<String, Set<String>> RESTRICTED_METHODS =
      Map.of(
          "java/lang/System", Set.of("arraycopy", "currentTimeMillis", "nanoTime"),
          "java/lang/Thread", Set.of("onSpinWait", "yield", "currentThread"),
          "java/lang/Class", Set.of("desiredAssertionStatus"),
          "java/lang/invoke/MethodHandles",
              Set.of("lookup", "byteArrayViewVarHandle", "arrayElementVarHandle"),
          "java/lang/invoke/MethodHandles$Lookup",
              Set.of("findVarHandle", "findStaticVarHandle"),
          "java/lang/invoke/MethodHandle", Set.of(),
          "java/lang/invoke/MethodType", Set.of(),
          "java/util/Random", Set.of("nextInt", "nextLong", "nextBytes"),
          // Block Arrays.parallelPrefix / parallelSetAll / parallelSort (ForkJoinPool.commonPool)
          "java/util/Arrays",
              Set.of(
                  "fill",
                  "copyOf",
                  "copyOfRange",
                  "equals",
                  "mismatch",
                  "hashCode",
                  "toString",
                  "compare",
                  "compareUnsigned",
                  "sort",
                  "binarySearch"));

  private BytecodeAuditor() {}

  /**
   * Audits every compiled class in {@code classesRoot/com/standardapplied/uuidv7/entries/<slug>/}
   * before any class is loaded.
   */
  public static AuditResult auditEntry(Path classesRoot, String slug, String factoryClassName) {
    String entryPrefix = "com/standardapplied/uuidv7/entries/" + slug + "/";
    Path entryClassesDir = classesRoot.resolve(entryPrefix);
    if (!Files.isDirectory(entryClassesDir)) {
      throw new VerificationFailure(
          "Compiled classes directory missing for entry '" + slug + "': " + entryClassesDir);
    }

    verifyApiPackageIntegrity(classesRoot);

    List<Path> classFiles = new ArrayList<>();
    try (var stream = Files.walk(entryClassesDir)) {
      stream
          .filter(Files::isRegularFile)
          .filter(p -> p.toString().endsWith(".class"))
          .sorted(Comparator.comparing(Path::toString))
          .forEach(classFiles::add);
    } catch (IOException e) {
      throw new VerificationFailure("Failed to scan classes for '" + slug + "': " + e);
    }

    if (classFiles.isEmpty()) {
      throw new VerificationFailure("No .class files found for entry '" + slug + "'");
    }

    String expectedFactoryInternal = factoryClassName.replace('.', '/');
    boolean foundFactory = false;
    boolean factoryImplementsSpi = false;

    MessageDigest sha256 = newSha256();
    ClassFile cf = ClassFile.of();

    for (Path classFile : classFiles) {
      byte[] bytes;
      try {
        bytes = Files.readAllBytes(classFile);
      } catch (IOException e) {
        throw new VerificationFailure("Failed to read class file " + classFile + ": " + e);
      }
      String relPath = classesRoot.relativize(classFile).toString().replace('\\', '/');
      sha256.update(relPath.getBytes(java.nio.charset.StandardCharsets.UTF_8));
      sha256.update((byte) 0);
      sha256.update(bytes);

      ClassModel model = cf.parse(bytes);
      String thisInternal = model.thisClass().asInternalName();
      if (!thisInternal.startsWith(entryPrefix)) {
        throw new VerificationFailure(
            "Class " + thisInternal + " is outside entry package " + entryPrefix);
      }

      if (thisInternal.equals(expectedFactoryInternal)) {
        foundFactory = true;
        for (ClassEntry iface : model.interfaces()) {
          if ("com/standardapplied/uuidv7/api/UuidV7Factory".equals(iface.asInternalName())) {
            factoryImplementsSpi = true;
          }
        }
      }

      auditClassModel(model, entryPrefix);
    }

    if (!foundFactory) {
      throw new VerificationFailure(
          "Declared factoryClass "
              + factoryClassName
              + " not found in "
              + entryClassesDir);
    }
    if (!factoryImplementsSpi) {
      throw new VerificationFailure(
          "Declared factoryClass "
              + factoryClassName
              + " does not directly implement UuidV7Factory");
    }

    return new AuditResult(classFiles.size(), HexFormat.of().formatHex(sha256.digest()));
  }

  /** Audits a single compiled class (exposed for unit tests / anti-cheat self-tests). */
  public static void auditSingleClass(byte[] bytecode, String allowedPackagePrefix) {
    ClassModel model = ClassFile.of().parse(bytecode);
    auditClassModel(model, allowedPackagePrefix);
  }

  private static void auditClassModel(ClassModel model, String entryPrefix) {
    String thisClass = model.thisClass().asInternalName();

    // 1. Check superclass & interfaces (explicitly disallow subclassing java.util.Random)
    model
        .superclass()
        .ifPresent(
            sc -> {
              String sup = sc.asInternalName();
              if ("java/util/Random".equals(sup)) {
                throw new VerificationFailure(
                    "Bytecode audit rejected subclassing non-crypto java.util.Random in "
                        + thisClass.replace('/', '.'));
              }
              requireAllowedClass(sup, entryPrefix, thisClass, "extends");
            });
    for (ClassEntry iface : model.interfaces()) {
      requireAllowedClass(iface.asInternalName(), entryPrefix, thisClass, "implements");
    }

    // 2. Reject native methods & inspect field/method signatures
    for (FieldModel f : model.fields()) {
      checkDescriptorTypes(f.fieldType().stringValue(), entryPrefix, thisClass, "field " + f.fieldName().stringValue());
    }
    for (MethodModel m : model.methods()) {
      if (m.flags().has(AccessFlag.NATIVE)) {
        throw new VerificationFailure(
            "Bytecode audit rejected native method "
                + thisClass
                + "."
                + m.methodName().stringValue());
      }
      if ("finalize".equals(m.methodName().stringValue())
          && "()V".equals(m.methodType().stringValue())) {
        throw new VerificationFailure(
            "Bytecode audit rejected finalize() override in " + thisClass.replace('/', '.'));
      }
      checkDescriptorTypes(
          m.methodType().stringValue(), entryPrefix, thisClass, "method " + m.methodName().stringValue());
    }

    // 3. Audit EVERY constant-pool entry (classes, method/field refs, method handles / BSMs)
    ConstantPool cp = model.constantPool();
    for (int i = 1; i <= cp.size(); i++) {
      PoolEntry entry;
      try {
        entry = cp.entryByIndex(i);
      } catch (IllegalArgumentException | IndexOutOfBoundsException e) {
        // Slot occupied by second half of a 2-slot Long/Double entry
        continue;
      }
      if (entry instanceof ClassEntry ce) {
        String internal = unwrapArrayInternalName(ce.asInternalName());
        if (internal != null) {
          requireAllowedClass(internal, entryPrefix, thisClass, "class ref");
        }
      } else if (entry instanceof MemberRefEntry mre) {
        auditMemberRef(mre, entryPrefix, thisClass);
      } else if (entry instanceof MethodHandleEntry mhe) {
        auditMemberRef(mhe.reference(), entryPrefix, thisClass);
      } else if (entry instanceof java.lang.classfile.constantpool.DynamicConstantPoolEntry dce) {
        checkDescriptorTypes(dce.type().stringValue(), entryPrefix, thisClass, "dynamic constant/indy");
      } else if (entry instanceof java.lang.classfile.constantpool.MethodTypeEntry mte) {
        checkDescriptorTypes(mte.descriptor().stringValue(), entryPrefix, thisClass, "method type");
      }
    }
  }

  private static void auditMemberRef(
      MemberRefEntry mre, String entryPrefix, String referrerClass) {
    String owner = unwrapArrayInternalName(mre.owner().asInternalName());
    if (owner == null) {
      return; // primitive array clone(), etc.
    }
    String memberName = mre.name().stringValue();
    requireAllowedClass(owner, entryPrefix, referrerClass, "member ref " + memberName);

    Set<String> allowedMembers = RESTRICTED_METHODS.get(owner);
    if (allowedMembers != null && !allowedMembers.contains(memberName)) {
      throw new VerificationFailure(
          "Bytecode audit rejected disallowed call/access "
              + owner
              + "."
              + memberName
              + " in "
              + referrerClass
              + " (allowed on "
              + owner
              + ": "
              + allowedMembers
              + ")");
    }
    Set<String> blockedMembers = BLOCKED_METHODS.get(owner);
    if (blockedMembers != null && blockedMembers.contains(memberName)) {
      throw new VerificationFailure(
          "Bytecode audit rejected blocked call "
              + owner
              + "."
              + memberName
              + " in "
              + referrerClass);
    }
    checkDescriptorTypes(mre.type().stringValue(), entryPrefix, referrerClass, "ref " + owner + "." + memberName);
  }

  private static void checkDescriptorTypes(
      String descriptor, String entryPrefix, String referrerClass, String context) {
    int i = 0;
    int len = descriptor.length();
    while (i < len) {
      if (descriptor.charAt(i) == 'L') {
        int semi = descriptor.indexOf(';', i + 1);
        if (semi < 0) {
          break;
        }
        String internal = descriptor.substring(i + 1, semi);
        requireAllowedClass(internal, entryPrefix, referrerClass, context);
        i = semi + 1;
      } else {
        i++;
      }
    }
  }

  private static String unwrapArrayInternalName(String name) {
    int idx = 0;
    while (idx < name.length() && name.charAt(idx) == '[') {
      idx++;
    }
    if (idx == 0) {
      return name;
    }
    if (idx < name.length() && name.charAt(idx) == 'L' && name.endsWith(";")) {
      return name.substring(idx + 1, name.length() - 1);
    }
    return null; // primitive array like "[B" or "[J"
  }

  private static void requireAllowedClass(
      String internalName, String entryPrefix, String referrerClass, String context) {
    if (internalName.startsWith(entryPrefix)) {
      return;
    }
    if (ALLOWED_EXACT_CLASSES.contains(internalName)) {
      return;
    }
    for (String prefix : ALLOWED_PREFIXES) {
      if (internalName.startsWith(prefix)) {
        return;
      }
    }
    throw new VerificationFailure(
        "Bytecode audit rejected disallowed API '"
            + internalName.replace('/', '.')
            + "' ("
            + context
            + ") in "
            + referrerClass.replace('/', '.'));
  }

  private static void verifyApiPackageIntegrity(Path classesRoot) {
    Path apiDir = classesRoot.resolve("com/standardapplied/uuidv7/api");
    if (!Files.isDirectory(apiDir)) {
      return;
    }
    ClassFile cf = ClassFile.of();
    try (var stream = Files.walk(apiDir)) {
      List<Path> apiClasses =
          stream
              .filter(Files::isRegularFile)
              .filter(p -> p.toString().endsWith(".class"))
              .sorted()
              .toList();
      List<Path> unexpected =
          apiClasses.stream()
              .filter(
                  p ->
                      !p.getParent().equals(apiDir)
                          || !EXPECTED_API_CLASS_FILES.contains(p.getFileName().toString()))
              .toList();
      if (!unexpected.isEmpty()) {
        throw new VerificationFailure(
            "Bytecode audit rejected unexpected class(es) in com.standardapplied.uuidv7.api: "
                + unexpected);
      }
      // Also audit the three public API classes themselves so tampering with shared API bytecode
      // cannot smuggle disallowed calls past Layer 0.
      for (Path apiClassFile : apiClasses) {
        ClassModel model = cf.parse(Files.readAllBytes(apiClassFile));
        auditClassModel(model, "\0");
      }
    } catch (IOException e) {
      throw new VerificationFailure("Failed to inspect api package classes: " + e);
    }
  }

  private static MessageDigest newSha256() {
    try {
      return MessageDigest.getInstance("SHA-256");
    } catch (NoSuchAlgorithmException e) {
      throw new IllegalStateException("SHA-256 unavailable", e);
    }
  }
}
