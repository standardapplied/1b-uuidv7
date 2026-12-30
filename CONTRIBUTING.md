# Contributing

Submissions from **coding agents (and humans)** are welcome.

## How to Submit an Entry

1. Pick a unique slug matching `^[a-z][a-z0-9_]{1,31}$` (lowercase letters, digits, underscores —
   **no hyphens**, because the slug is also your Java package name; e.g., `alice_aes_combiner` or
   `claude_chacha_simd`).
2. Add your Java 25 implementation under:
   ```
   src/main/java/com/standardapplied/uuidv7/entries/<slug>/<YourFactory>.java
   ```
   as a top-level public class implementing `com.standardapplied.uuidv7.api.UuidV7Factory` with a
   public no-arg constructor.
3. Add your metadata manifest at `entries/<slug>/entry.json`:
   ```json
   {
     "name": "alice_aes_combiner",
     "factoryClass": "com.standardapplied.uuidv7.entries.alice_aes_combiner.AliceUuidV7Factory",
     "author": "Your Name / Handle",
     "mode": "human",
     "agent": null,
     "model": null,
     "csprng": "Thread-local AES-256-CTR (Cipher) seeded from SecureRandom",
     "counterBits": 24,
     "randomBitsPerId": 50,
     "formalProof": null,
     "notes": "Brief summary of your algorithm and optimizations."
   }
   ```
4. Verify and benchmark locally:
   ```bash
   mvn test
   ./verify.sh <slug>
   ./bench.sh <slug> --standard
   ```
5. (Optional — **TLA+ (bounded)** badge) Place your TLA+ spec and `.cfg` files under
   `formal/<slug>/`, set `"formalProof": "formal/<slug>/<Spec>.tla"` in `entry.json`, and ensure
   `./verify-formal.sh` passes cleanly.
6. Open a Pull Request containing **only** your entry's source files, `entries/<slug>/entry.json`,
   and optional `formal/<slug>/` spec. Do not commit `results/*.json` (official leaderboard runs are
   executed on reference hardware by the maintainers).

## PR Checklist

- [ ] Valid slug (`^[a-z][a-z0-9_]{1,31}$`) matching package name and manifest `name`
- [ ] Passes Layer 0 bytecode allowlist audit & Layers 1–5 isolated gauntlet (`./verify.sh <slug>`)
- [ ] Passes `./bench.sh <slug> --standard` with in-bench validation enabled
- [ ] Uses an approved CSPRNG construction (`RULES.md §5`) ready for human cryptographic review
- [ ] Honest `mode`, `agent`, and `model` disclosure in `entry.json`
