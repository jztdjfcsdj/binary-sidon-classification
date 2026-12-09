# Verification and reproducibility

## Historical evidence (provided by the project coordinator)

Two GitHub Actions runs on the private research repository succeeded on 6 December 2026 (short commits `0adec6a` and `4cf3378`, the second with committed dependency manifest). The two supplied artifact archives are included as separate directories, without screenshots or private repository URLs. Five of six files are byte-identical across runs: `lean.log`, `classification.log`, `lean-version.txt`, `mathlib-commit.txt` and `lake-manifest.json`. Both `build.log` files end in a successful build (18357 jobs). The archived logs report the three standard axioms `propext`, `Classical.choice`, `Quot.sound` for eight distinct declarations (the original Sidon lemma is reported in both source files). No `sorryAx` or additional axiom appears in these reports. Warnings are present; they are not errors.

Lean 4.37.0-rc2, compiler commit `97c12b4b3a30da846df0acb6ea9bedffa21428ea`, x86_64 Linux; Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All nine dependency revisions are in `lake-manifest.json`. `lakefile.toml` retains the historical tag to match the manifest's inputRev; the manifest fixes the actual commit. The hash check guards both files against drift.

Verified source SHA-256:

- `APNLean.lean`: `ea02c38a28ecbdf7e65739ad481b367291695fe93eddc068d324c3761afb2e49`
- `SidonPeriodClassification.lean`: `e1019b62eec484950775bf17da8485f557466b256823247eedc5c9eb80b55b6e`
- `lake-manifest.json`: `946e4a294dc7ecd92322f670eeb106c401799b3fc4d3b923868fdcc0bddda63b`

These sources are byte-identical to the submitted source files and match the hashes enforced by the old verification scripts. This packaging revision was prepared by static inspection and checking archived evidence, not by a new Lean build. Remote private history could not be re-read at preparation time. The supplied logs are not cryptographic attestations from GitHub; independent readers should rerun the proofs.

## Third archived run (RC1)

The supplied RC1 CI artifact is included as `evidence/run-03`. Its five theorem/environment files are byte-identical to run-02, and its build log reports success (18357 jobs). Its `dependencies.txt` reports successful input-hash and nine dependency-revision checks. The offline audit checks all three sets; the remote run URL and commit association have not been independently retrieved. This version changes documentation and packaging, not the locked Lean inputs.

## Fresh run

1. Install Git, Elan (https://github.com/leanprover/elan) and Python 3; use Linux or Git Bash with `lake` on PATH. Use a fresh directory; do not reuse a potentially dirty `.lake` cache. An internet connection and substantial disk space may be required.
2. Run `python3 scripts/audit.py archive` to check archived reports and exact input hashes. On Windows, `python` may be the executable name. This is a static audit, not verification by Lean.
3. Run `lake exe cache get` to obtain Mathlib dependencies/cache using the committed manifest. If this fails, diagnose the toolchain or download rather than running `lake update` or editing the lock.
4. Run `bash verify.sh`. It compares all nine dependency HEADs to the manifest, checks source bytes and the Lean version, invokes `lake env lean APNLean.lean` and `lake env lean SidonPeriodClassification.lean` separately, and then runs `lake build` for the APN library. The explicit classification command is necessary because it is not the default Lake target. Failures stop the script; live logs are in `logs/`.
5. GitHub Actions runs these commands on push, pull request or manual dispatch, with read-only repository permission, and archives logs. Run it privately on the exact candidate before changing visibility. Check logs and artifact contents, not just the green badge.

## Scope and supply-chain caveats

See FORMALIZATION.md. No independent human peer review, bibliographic priority check, Lean kernel audit, comparator challenge, or fully hermetic rebuild of the toolchain is claimed. The new workflow checks resolved package commits but still uses versioned action tags, an Elan bootstrap from a moving upstream path and a runner image maintained by GitHub; these are not immutable supply-chain pins. Cache and network availability may change. An additional clean-source build and pinned bootstrap/action digests would strengthen the evidence. This package contains no dependencies or compiled binaries; upstream licenses apply to downloaded dependencies.

`verification-lock.json` pins input bytes, while `SHA256SUMS.txt` describes the candidate distribution. The third supplied archive contains RC1-specific dependency checks. None of the supplied logs independently authenticates the remote commit or proves that this final packaging revision has run on GitHub.
