# Statement-to-formalization map

All declarations below are in namespace `APNLean` and the two files are checked separately.

| Manuscript claim | Lean declaration | Scope |
|---|---|---|
| Lemma 1 | `sidon_pairSums_no_period` | arbitrary additive commutative group, explicit `Binary`, finite Sidon set, positive size divisible by eight |
| Lemma 2 | `sidon_period_card_power_four` | `Fin N -> ZMod 2`, nonzero period; concludes size `(2^j)^2`; the paper excludes size 1 |
| Theorem 3 finite-vector case | `sidon_pairSums_period_classification` | any natural N, `IsSidon S`, `2 <= S.card`, iff for every c |
| Exceptional period | `sidon_four_exception` | finite binary vectors, cardinality four, nonzero sum and closure under translation |
| Graph Sidon | `graph_sidon` | finite binary group, APN as unique unordered derivative pair |
| Indicator definition | `gamma_mem_binary` | equivalence to nonzero attainable differential |
| Corollary 5 | `apn_gamma_no_linear_structure` | finite binary group of size 2^n, n>=3, neither constant derivative |
| Standard vector specialization | `apn_binary_vectors_no_linear_structure` | `Fin n -> ZMod 2`, n>=3 |

The Lean period condition is forward inclusion `forall b in pairSums S, b+c in pairSums S`; translation is an involution, so inclusion is equivalent to equality. `IsSidon` is injectivity on two-element subsets, not injectivity of ordered sums or sums with repetition. `gamma` is defined via graph pair sums and separately linked to the derivative condition. APN uses the two possible solutions x and x+a. These match the mathematical definitions under the explicit binary-group assumptions.

The arbitrary ambient group reduction for Theorem 3, the exact n=2 application and n=1 case, the alternative design/spectral proofs and the signed-array correspondence are paper deductions, not separately formalized here. The historical APN proof uses Lemma 1 directly; it does not import the classification file. No claim that the natural-language manuscript was machine-checked as text.

The source headers mention an unverified status in the producing environment; they are historical comments. The bytes have deliberately been preserved rather than editing them after verification. See VERIFICATION.md and evidence for later runs.
