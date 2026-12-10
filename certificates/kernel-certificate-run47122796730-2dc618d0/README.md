# Official CI kernel certificate: run 47122796730 on commit 2dc618d0

`kernel-certificate-run47122796730.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 15729499693) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/frohmanian-tether-conditional-regularity/actions/runs/47122796730 (conclusion: success)
- Commit: 2dc618d0b1897adb635a10a6813707e5e0fe5ade (main, "Merge pull request #17 from BenFrohman/ga50-ci-layout")
- Run date: 2026-12-03 08:05 CT (14:05 UTC)
- Artifact expires on GitHub: 2027-03-03
- Zip SHA-256: c7eccfa429e5925faf80a336e922570f8eb55eb524449a6aa1426c8f3d71a867

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at 2dc618d0 are identical to those on `main` when this file was added.

Contents (27 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, PrintAxioms.log, PrintAxiomsBridge.log, SUMMARY.txt, StrictAxiomAudit.txt, StrictAxiomAuditBridge.txt, TruthGateAudit.txt, TruthGateAuditPillars.txt, TruthGateAuditUnifiedHs.txt, TruthGateAuditVacuity.txt, axioms-bridge.log, axioms.log, axioms.raw.txt, axioms.txt, build.log, environment.txt, lake-manifest.json, lake-manifest.json.sha256, lake-manifest.json.sha256sum, lean-toolchain, lean-toolchain.sha256, lean-toolchain.sha256sum, leanchecker.txt, modules.txt, scanned-lean-files.txt, sorry-scan.txt, versions.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (8279 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 280 theorems in 12 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 14 of 14 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (earlier runs) are unchanged and kept as history.
