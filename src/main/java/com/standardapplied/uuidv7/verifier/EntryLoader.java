/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.verifier;

import com.standardapplied.uuidv7.api.UuidV7Factory;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.regex.Pattern;

/**
 * Strictly loads and validates challenge entry manifests ({@code entries/<slug>/entry.json}).
 *
 * <p>Enforces fail-closed schema validation, valid Java-identifier slugs, strict package ownership
 * ({@code com.standardapplied.uuidv7.entries.<slug>.*}) and repository-contained formal proof
 * paths.
 */
public final class EntryLoader {

  public static final Pattern VALID_SLUG = Pattern.compile("^[a-z][a-z0-9_]{1,31}$");
  private static final Set<String> VALID_MODES = Set.of("human", "agent", "hybrid");

  public record EntryMetadata(
      String slug,
      String name,
      String factoryClass,
      String author,
      String mode,
      String agent,
      String model,
      String csprng,
      int counterBits,
      int randomBitsPerId,
      String formalProof,
      String notes,
      Path sourceDir) {}

  private EntryLoader() {}

  public static EntryMetadata loadMetadata(Path repoRoot, String slug) throws IOException {
    if (slug == null || !VALID_SLUG.matcher(slug).matches()) {
      throw new VerificationFailure(
          "Invalid entry slug '"
              + slug
              + "': must match "
              + VALID_SLUG.pattern()
              + " (valid lowercase Java package segment, underscores allowed, no hyphens).");
    }

    Path normalizedRoot = repoRoot.toAbsolutePath().normalize();
    Path jsonPath = normalizedRoot.resolve("entries").resolve(slug).resolve("entry.json").normalize();
    if (!jsonPath.startsWith(normalizedRoot.resolve("entries")) || !Files.isRegularFile(jsonPath)) {
      throw new VerificationFailure("Entry metadata not found: " + jsonPath);
    }

    Map<String, Object> fields = parseFlatJsonObject(Files.readString(jsonPath), jsonPath);

    String name = requireString(fields, "name", jsonPath);
    if (!name.equals(slug)) {
      throw new VerificationFailure(
          "Manifest 'name' (" + name + ") must exactly match entry directory slug (" + slug + ")");
    }

    String factoryClass = requireString(fields, "factoryClass", jsonPath);
    String expectedPrefix = "com.standardapplied.uuidv7.entries." + slug + ".";
    if (!factoryClass.startsWith(expectedPrefix)
        || factoryClass.indexOf('.', expectedPrefix.length()) >= 0) {
      throw new VerificationFailure(
          "Manifest 'factoryClass' ("
              + factoryClass
              + ") must be a top-level class directly in package "
              + expectedPrefix.substring(0, expectedPrefix.length() - 1));
    }

    String author = requireString(fields, "author", jsonPath);
    String mode = requireString(fields, "mode", jsonPath);
    if (!VALID_MODES.contains(mode)) {
      throw new VerificationFailure(
          "Manifest 'mode' must be one of " + VALID_MODES + ", got: " + mode);
    }

    String agent = optionalString(fields, "agent", jsonPath);
    String model = optionalString(fields, "model", jsonPath);
    if (("agent".equals(mode) || "hybrid".equals(mode)) && (agent == null || model == null)) {
      throw new VerificationFailure(
          "Manifest with mode='" + mode + "' must disclose non-null 'agent' and 'model'");
    }

    String csprng = requireString(fields, "csprng", jsonPath);
    int counterBits = requireInt(fields, "counterBits", jsonPath);
    if (counterBits < 0 || counterBits > 42) {
      throw new VerificationFailure(
          "Manifest 'counterBits' must be in [0, 42], got: " + counterBits);
    }
    int randomBitsPerId = requireInt(fields, "randomBitsPerId", jsonPath);
    if (randomBitsPerId < 32 || randomBitsPerId > 74) {
      throw new VerificationFailure(
          "Manifest 'randomBitsPerId' must be in [32, 74], got: " + randomBitsPerId);
    }
    if (counterBits + randomBitsPerId > 74) {
      throw new VerificationFailure(
          "Manifest counterBits ("
              + counterBits
              + ") + randomBitsPerId ("
              + randomBitsPerId
              + ") exceeds 74 available UUIDv7 bits");
    }

    String formalProof = optionalString(fields, "formalProof", jsonPath);
    if (formalProof != null) {
      Path proofPath = normalizedRoot.resolve(formalProof).normalize();
      Path formalRoot = normalizedRoot.resolve("formal");
      if (!proofPath.startsWith(formalRoot) || !Files.isRegularFile(proofPath)) {
        throw new VerificationFailure(
            "Declared 'formalProof' ("
                + formalProof
                + ") must be an existing file under formal/");
      }
      if (formalProof.endsWith(".tla")) {
        Path proofDir = proofPath.getParent();
        boolean hasCfg;
        try (var cfgStream = Files.list(proofDir)) {
          hasCfg = cfgStream.anyMatch(p -> Files.isRegularFile(p) && p.toString().endsWith(".cfg"));
        }
        if (!hasCfg) {
          throw new VerificationFailure(
              "Declared TLA+ formalProof ("
                  + formalProof
                  + ") must have at least one .cfg model configuration in "
                  + proofDir);
        }
      }
    }

    String notes = optionalString(fields, "notes", jsonPath);
    Path sourceDir =
        normalizedRoot.resolve("src/main/java/com/standardapplied/uuidv7/entries").resolve(slug);
    if (!Files.isDirectory(sourceDir)) {
      throw new VerificationFailure("Entry source directory missing: " + sourceDir);
    }

    return new EntryMetadata(
        slug,
        name,
        factoryClass,
        author,
        mode,
        agent,
        model,
        csprng,
        counterBits,
        randomBitsPerId,
        formalProof,
        notes == null ? "" : notes,
        sourceDir);
  }

  public static UuidV7Factory instantiate(EntryMetadata meta) {
    try {
      Class<?> cls = Class.forName(meta.factoryClass());
      if (!UuidV7Factory.class.isAssignableFrom(cls)) {
        throw new VerificationFailure(
            meta.factoryClass() + " does not implement " + UuidV7Factory.class.getName());
      }
      return (UuidV7Factory) cls.getDeclaredConstructor().newInstance();
    } catch (ReflectiveOperationException e) {
      throw new VerificationFailure("Failed to instantiate " + meta.factoryClass() + ": " + e);
    }
  }

  public static List<String> listSlugs(Path repoRoot) throws IOException {
    Path entriesDir = repoRoot.resolve("entries");
    if (!Files.isDirectory(entriesDir)) {
      return List.of();
    }
    try (var stream = Files.list(entriesDir)) {
      return stream
          .filter(Files::isDirectory)
          .filter(p -> Files.isRegularFile(p.resolve("entry.json")))
          .map(p -> p.getFileName().toString())
          .sorted()
          .toList();
    }
  }

  private static String requireString(Map<String, Object> fields, String key, Path file) {
    Object v = fields.get(key);
    if (!(v instanceof String s) || s.isBlank()) {
      throw new VerificationFailure(
          "Missing or non-string required field '" + key + "' in " + file);
    }
    return s;
  }

  private static String optionalString(Map<String, Object> fields, String key, Path file) {
    if (!fields.containsKey(key)) {
      throw new VerificationFailure("Missing field '" + key + "' (use null if absent) in " + file);
    }
    Object v = fields.get(key);
    if (v == null) {
      return null;
    }
    if (v instanceof String s) {
      return s.isBlank() ? null : s;
    }
    throw new VerificationFailure("Field '" + key + "' must be a string or null in " + file);
  }

  private static int requireInt(Map<String, Object> fields, String key, Path file) {
    Object v = fields.get(key);
    if (v instanceof Long l && l >= Integer.MIN_VALUE && l <= Integer.MAX_VALUE) {
      return l.intValue();
    }
    throw new VerificationFailure("Missing or non-integer field '" + key + "' in " + file);
  }

  /** Strict recursive-descent parser for a flat JSON object of string/number/null values. */
  static Map<String, Object> parseFlatJsonObject(String json, Path file) {
    int[] pos = {0};
    skipWs(json, pos);
    expectChar(json, pos, '{', file);
    Map<String, Object> result = new LinkedHashMap<>();
    skipWs(json, pos);
    if (peek(json, pos) == '}') {
      pos[0]++;
      skipWs(json, pos);
      if (pos[0] != json.length()) {
        throw new VerificationFailure("Trailing characters in " + file);
      }
      return result;
    }
    while (true) {
      skipWs(json, pos);
      String key = readString(json, pos, file);
      if (result.containsKey(key)) {
        throw new VerificationFailure("Duplicate JSON key '" + key + "' in " + file);
      }
      skipWs(json, pos);
      expectChar(json, pos, ':', file);
      skipWs(json, pos);
      Object val = readValue(json, pos, file);
      result.put(key, val);
      skipWs(json, pos);
      char c = peek(json, pos);
      if (c == ',') {
        pos[0]++;
      } else if (c == '}') {
        pos[0]++;
        break;
      } else {
        throw new VerificationFailure("Expected ',' or '}' at index " + pos[0] + " in " + file);
      }
    }
    skipWs(json, pos);
    if (pos[0] != json.length()) {
      throw new VerificationFailure("Trailing characters after '}' in " + file);
    }
    return result;
  }

  private static Object readValue(String s, int[] pos, Path file) {
    char c = peek(s, pos);
    if (c == '"') {
      return readString(s, pos, file);
    }
    if (c == 'n' && s.startsWith("null", pos[0])) {
      pos[0] += 4;
      return null;
    }
    if (c == '-' || (c >= '0' && c <= '9')) {
      int start = pos[0];
      if (s.charAt(pos[0]) == '-') {
        pos[0]++;
      }
      while (pos[0] < s.length() && Character.isDigit(s.charAt(pos[0]))) {
        pos[0]++;
      }
      try {
        return Long.parseLong(s.substring(start, pos[0]));
      } catch (NumberFormatException e) {
        throw new VerificationFailure("Invalid integer at index " + start + " in " + file);
      }
    }
    throw new VerificationFailure("Unsupported JSON value at index " + pos[0] + " in " + file);
  }

  private static String readString(String s, int[] pos, Path file) {
    expectChar(s, pos, '"', file);
    StringBuilder sb = new StringBuilder();
    while (pos[0] < s.length()) {
      char c = s.charAt(pos[0]++);
      if (c == '"') {
        return sb.toString();
      }
      if (c == '\\') {
        if (pos[0] >= s.length()) {
          throw new VerificationFailure("Unterminated escape in " + file);
        }
        char esc = s.charAt(pos[0]++);
        switch (esc) {
          case '"', '\\', '/' -> sb.append(esc);
          case 'n' -> sb.append('\n');
          case 'r' -> sb.append('\r');
          case 't' -> sb.append('\t');
          case 'b' -> sb.append('\b');
          case 'f' -> sb.append('\f');
          case 'u' -> {
            if (pos[0] + 4 > s.length()) {
              throw new VerificationFailure("Invalid unicode escape in " + file);
            }
            sb.append((char) Integer.parseInt(s.substring(pos[0], pos[0] + 4), 16));
            pos[0] += 4;
          }
          default -> throw new VerificationFailure("Invalid escape \\" + esc + " in " + file);
        }
      } else if (c < 0x20) {
        throw new VerificationFailure("Unescaped control character in string in " + file);
      } else {
        sb.append(c);
      }
    }
    throw new VerificationFailure("Unterminated string in " + file);
  }

  private static void skipWs(String s, int[] pos) {
    while (pos[0] < s.length() && Character.isWhitespace(s.charAt(pos[0]))) {
      pos[0]++;
    }
  }

  private static char peek(String s, int[] pos) {
    if (pos[0] >= s.length()) {
      return '\0';
    }
    return s.charAt(pos[0]);
  }

  private static void expectChar(String s, int[] pos, char expected, Path file) {
    if (pos[0] >= s.length() || s.charAt(pos[0]) != expected) {
      throw new VerificationFailure(
          "Expected '" + expected + "' at index " + pos[0] + " in " + file);
    }
    pos[0]++;
  }
}
