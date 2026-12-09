# Research process (reconstructed from retained records)

This is a retrospective process description, not a raw prompt transcript or a controlled benchmark.

- The initial research target was the APN one-point modification conjecture. It remains unresolved in this project. Multiple mathematical and computational approaches were attempted and discarded; no claim is made that this was a single-prompt discovery.
- An AI-generated pair/triple-partition argument gave a general obstruction when the size of a finite binary Sidon set is a positive multiple of eight. The APN corollary was formalized and checked interactively.
- A subsequent AI-generated Fourier divisibility argument reduced the possible size of a set with a nonzero period to a power of four. The earlier obstruction and the four-element case yielded the complete classification.
- The human coordinator organized the verification, ran Lean Web, saved the actual sources and reports, created a private repository and ran two GitHub Actions builds, the second with committed locked dependencies.
- Further AI-assisted literature checks identified the close connection with Carlet (2021), Mihaila–Thornburgh (2026), Thornburgh (2024/2025), de Resmini's design condition and perfect ternary arrays. The manuscript was revised to explain these precedents.
- This candidate intentionally excludes additional research directions, including the Gold inverse strong D-property and leave-graph constraints. Their evidence and review status differ.

Reconstructed task prompts, not verbatim transcripts: (1) look for structural constraints on hypothetical one-point APN modifications; (2) derive a general Sidon period obstruction and formalize it; (3) classify all sizes and check the exceptional case; (4) independently inspect the mathematics and compare prior literature; (5) build and archive a pinned reproducibility project.

The historical records do not give complete per-model settings, elapsed compute time, cost, number of attempts, or exact prompt history. They are retained privately where available; private chat transcripts, authentication screenshots and unpublished unrelated experiments are not distributed. Reproducing the proof check is possible; reproducing the stochastic discovery process is not asserted. This is a selected successful outcome, not an estimate of AI's success rate.
