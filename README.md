# Translation stabilizers of binary Sidon pair sums

**Release candidate RC1 — 8 December 2026. Not yet public or peer reviewed.**

This is an AI-assisted mathematical research artifact for independent checking and scholarly discussion, not a claim of human-originated proof discovery, historical priority, or endorsement by any institution. Attribution and licensing require the maintainer's approval before release.

## Mathematical statement

Let S be a finite Sidon set in an abelian group of exponent dividing two, with |S| >= 2. Let B(S) consist of the sums of distinct unordered pairs. Its translation stabilizer is trivial except at |S| = 4, where its unique nonzero period is the sum of the four elements. In particular, for any APN function F : F_2^n -> F_2^n, n >= 3, the differential-spectrum indicator has no nontrivial linear structure. This addresses the mathematical question in Carlet (2021), Open Problem 1, in the stated range; priority is not established. The separate APN graph maximality / one-point modification conjecture is not solved here.

## Contents

- [Manuscript (PDF)](paper/manuscript.pdf) and [LaTeX source](paper/manuscript.tex): self-contained proof and prior-work discussion.
- `APNLean.lean`: original machine-checked divisibility lemma and APN application.
- `SidonPeriodClassification.lean`: standalone finite binary-vector classification, including Fourier divisibility and the four-element exception.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: verified Lean and dependency revisions.
- [Verification](VERIFICATION.md), [theorem map](FORMALIZATION.md), `evidence/`: archived runs, scope and commands.
- [AI disclosure](AI_DISCLOSURE.md), [research process](RESEARCH_PROCESS.md), [limitations](LIMITATIONS.md), [references](REFERENCES.md), [revision history](CHANGELOG.md).

## Reproduce

With Git, Elan and Python 3 available (Linux or Git Bash on Windows), run from the repository root:

```sh
python3 scripts/audit.py archive
lake exe cache get
bash verify.sh
```

The archive audit checks existing evidence only. The last command invokes Lean separately on both files; do not import them into a single file since declarations overlap. Do not run `lake update` on the locked revision. See VERIFICATION.md for distinctions between historical verification and this candidate workflow. The new workflow has not yet been executed in a fresh remote repository.

## Review and citation

After release, use GitHub Issues for exact theorem statements, prior references, proof objections, or reproduction failures. Cite a specific release/tag and a permanent archive identifier when available, not a moving branch. Suggested title: *Translation stabilizers of restricted sumsets of binary Sidon sets and an application to APN functions*, AI-assisted research artifact, RC1. Creator/maintainer attribution and a DOI have not been assigned in this candidate. No AI system is presented as an accountable author. Corrections will be recorded in versioned releases rather than silently replacing a result.

## Rights

See LICENSE_RECOMMENDATION.md. No new license is granted by this candidate. Third-party dependencies retain their own licenses. This project is not affiliated with the OpenAI mathematics release or presented as university-endorsed research.
