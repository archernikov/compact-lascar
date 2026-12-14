# Verification record

Verified locally on December 13, 2026 with Lean 4.35.0 and the Mathlib
revision recorded in the Lake manifest.

- The pinned Lake project built both Challenge and Solution.
- Comparator matched both theorem statements and their transitive
  statement definitions. The independent axiom audit found only
  `propext`, `Classical.choice`, and `Quot.sound` for both theorems.
- Lean's default and paranoid kernels, lean4lean, NanoDa, con-leche,
  and con-ron all accepted the proof export. Comparator exited successfully.
- The Palomar source checker and the formalization.yaml metadata schema
  passed. Challenge has 305 lines and 13,042 bytes. The largest Lean module
  has 2,775 lines. The only proof holes are the two deliberate Challenge
  theorem holes. Every Lean file uses the module system.
- The CI workflow passed actionlint and the shell verifier passed its
  syntax check.

The local Comparator run used `--paranoid --inadvisably-no-sandbox`
because Comparator's bubblewrap sandbox requires Linux and the local
system runs macOS. The included workflow uses the sandboxed verifier
on Linux. Registry verification runs against the public repository
commit selected at submission time.

## SHA-256 of the statement and pinned inputs

```text
20a8b4d72fa5b5e0de9ab7110fd09161ec483eae4e86c022e19a4b2058530d11  Challenge.lean
f9a03ec5cd2ba0fe5daa69c4f12e99f28a0f54cf74abc3d12026f715fc63ae52  Solution.lean
a70e6297b4f19cb54212ae5c1265200952cd3a5f35a9b8dbf4f1af67d87ff8ab  CompactLascarProof/Statement.lean
deb782e67b120a2697884624f4f0fa7701237706803dc36d353f3113c1da0a32  comparator.json
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
24a5ec71ee3fd222e326172bbff57fd7d520d9bb54a6fec158f86009c3c0e14f  lake-manifest.json
ec502643c2eff7bbe949ba6b18b835333b78dc75c05fdd1fe1f6f533ce025bb9  formalization.yaml
```
