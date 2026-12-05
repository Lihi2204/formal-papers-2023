# Formalization of *Improved Algorithms for White-Box Adversarial Streams* (`arXiv:2307.03529`)

Lean 4 (`v4.36.0`) formalization of Ying Feng and David P. Woodruff, *"Improved Algorithms for White-Box Adversarial Streams"* (`arXiv:2307.03529`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorem axioms. All declarations live in `namespace Papers.arxiv_2307_03529` and are exported through [Papers/arxiv_2307_03529.lean](Papers/arxiv_2307_03529/).

**Scope summary:** All sound definitions, SIS collision-avoidance lemmas (including RPCA and tensor SIS lemmas), vector recovery and $\ell_0$-estimation algorithms, low-rank matrix recovery algorithms, rank-decision and graph-matching applications, and optimality lower bounds from Sections 1–4 are formalized and proved in full. Two cited compressed-sensing recovery claims in Section 4.3 — Theorem 4.10 (`thm:iso-rs`) and Theorem 4.14 (`thm:iso-tensor`) — are refuted as stated under all standing hypotheses in [Refutations.lean](Papers/arxiv_2307_03529/Refutations.lean); their strictly dependent downstream RPCA and tensor streaming recovery theorems (Theorems 4.11 and 4.15, Algorithms 5 and 6, Remark 4.15, and the two corresponding informal Section 1.3 statements) are omitted and documented below.

## Source & Attribution

- **Title**: *Improved Algorithms for White-Box Adversarial Streams*
- **Author(s)**: Ying Feng, David P. Woodruff
- **Copyright**: Copyright © 2023 Ying Feng, David P. Woodruff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.03529 (`arXiv:2307.03529`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2307_03529.Assumption2_3` (Assumption 2.3, exponential hardness of the $\ell_2$-SIS problem `Cslib.Crypto.SIS.IsEll2Solution`, passed explicitly as a `Prop` hypothesis to every cryptographic result; non-vacuity of the parameter class is witnessed by `Papers.arxiv_2307_03529.isPolySISParams_canonical`).

## Refuted Key Results

Two key compressed-sensing recovery theorems restated in Section 4.3 of `arXiv:2307.03529` are false as stated under all standing and local hypotheses of the paper. Each is disproved under standard Lean axioms in [Refutations.lean](Papers/arxiv_2307_03529/Refutations.lean), together with a joint non-vacuity witness `Papers.arxiv_2307_03529.refutations_standing_nonvacuous`:

- **Theorem 4.10 (`thm:iso-rs`, `main.tex:854-866`, `arXiv:2307.03529`):** disproved by `Papers.arxiv_2307_03529.refute_thm_iso_rs_uniqueness`, `Papers.arxiv_2307_03529.refute_thm_iso_rs_sdp_literal`, and `Papers.arxiv_2307_03529.refute_thm_iso_rs_sdp_entrywise_l1`. Downstream results not formalized (depend on refuted Theorem 4.10): Theorem 4.11 (`thm:rpca-1`, `main.tex:872-875`), Algorithm 5 (`alg:rpca`, `main.tex:877-898`), Informal RPCA Theorem (`main.tex:516-518`). (Definition 4.8 and Lemma 4.9 `lem:rpca` do not depend on Theorem 4.10 and are proved in full.)
- **Theorem 4.14 (`thm:iso-tensor`, `main.tex:940-943`, `arXiv:2307.03529`):** disproved by `Papers.arxiv_2307_03529.refute_thm_iso_tensor` and `Papers.arxiv_2307_03529.refute_thm_iso_tensor_randomized`. Downstream results not formalized (depend on refuted Theorem 4.14): Remark 4.15 (`rem:tensor`, `main.tex:945-950`), Theorem 4.15 (`thm:tensor`, `main.tex:955-958`), Algorithm 6 (`alg:tensor`, `main.tex:960-985`), Informal Tensor Theorem (`main.tex:520-522`). (Definition 4.12 and Lemma 4.13 `lem:tensor` do not depend on Theorem 4.14 and are proved in full.)

## Formalization Notes

1. **Theorem 4.10 (`thm:iso-rs`, `main.tex:854-866`, `arXiv:2307.03529`) — RPCA non-identifiability and SDP objective:**
   - Without an incoherence or support-separation assumption separating the low-rank component $L_0$ from the sparse component $S_0$, the pair $(L_0, S_0)$ is not uniquely determined even from exact knowledge of $L_0 + S_0$ (hence not from any linear measurement $\mathcal{A}(L_0 + S_0)$): for any $n \ge 1$, $k \ge 1$, $r \ge 1$, a single nonzero diagonal matrix entry $E_{0,0}$ admits both $(E_{0,0}, 0)$ and $(0, E_{0,0})$ as valid decompositions (`Papers.arxiv_2307_03529.refute_thm_iso_rs_uniqueness`).
   - Moreover, the stated convex program (`main.tex:863-865`) prints an undefined scalar $s$ in $\sqrt{2r/s}$ and defines $\|\cdot\|_1$ as the induced maximum absolute column-sum norm (`matColSumNorm`). Under that literal norm, for any $n \ge 2$, $k \ge 1$, $r \ge 2$, and any positive weight $\lambda > 0$, even on an exact zero-noise measurement ($\varepsilon = 0$) of the partial diagonal $M = \mathrm{diag}(1, \dots, 1, 0, \dots, 0)$, the convex objective can strictly prefer a non-target decomposition (`Papers.arxiv_2307_03529.refute_thm_iso_rs_sdp_literal`). Even if $\|\cdot\|_1$ is instead interpreted as the entrywise $\ell_1$ norm (`matEntryL1Norm`), for any $\lambda \neq 1$ a rank-$1$ / $1$-sparse matrix forces strictly unique preference for whichever component has the smaller weight (`Papers.arxiv_2307_03529.refute_thm_iso_rs_sdp_entrywise_l1`), so the program cannot recover arbitrary pairs $(L_0, S_0)$ without incoherence constraints.

2. **Theorem 4.14 (`thm:iso-tensor`, `main.tex:940-943`, `arXiv:2307.03529`) — Missing CP-rank assumption:**
   - The stated theorem asserts that a linear Gaussian measurement operator $\mathcal{A} : \mathbb{R}^{n_1 \times \cdots \times n_d} \to \mathbb{R}^{m}$ with $m = k(n_1 + \cdots + n_d)\log n < \prod_{i=1}^d n_i$ allows polynomial-time recovery of any input tensor $X \in \mathbb{R}^{n_1 \times \cdots \times n_d}$ to Frobenius accuracy $1/\mathrm{poly}(n)$, without hypothesizing that $X$ has bounded CP-rank.
   - Because any linear map $\mathcal{A} : \mathbb{R}^N \to \mathbb{R}^m$ with $m < N$ has a nontrivial kernel vector $v \neq 0$, scaling $X_{\pm} = \pm C v$ yields indistinguishable measurements $\mathcal{A}(X_+) = \mathcal{A}(X_-)$ with $\|X_+ - X_-\|_F > 2\varepsilon$, refuting deterministic recovery (`Papers.arxiv_2307_03529.refute_thm_iso_tensor`, with explicit kernel witness `Papers.arxiv_2307_03529.refute_thm_iso_tensor_witness`) and proving that every randomized recovery procedure fails with probability at least $1/2$ on at least one of $0, Z$ (`Papers.arxiv_2307_03529.refute_thm_iso_tensor_randomized`, via `Papers.arxiv_2307_03529.refute_thm_iso_tensor_randomized_sum_le`). Joint satisfiability of all standing hypotheses for the RPCA and tensor refutations is witnessed by `Papers.arxiv_2307_03529.refutations_standing_nonvacuous`.

3. **Lemma 4.9 (`lem:rpca`, `main.tex:841-844`, `arXiv:2307.03529`) — Joint asymptotic condition on $(r, k)$:**
   - The source states the parameter condition as $k \in o\bigl((n - r\log n)/(\sqrt{m}\log n)\bigr)$ (`main.tex:843`), while its proof (`main.tex:847-849`) bounds the candidate count by $\mathrm{poly}(n)^{r + k\sqrt{m}}$ and requires $(r + k\sqrt{m})\log n \in o(n)$.
   - When $r \log n > n$, the quantity $(n - r\log n)/(\sqrt{m}\log n)$ becomes negative, so the literal condition does not preclude $r \log n \gg n$ (for example $r(n) = n$, $k(n) = 0$); `Papers.arxiv_2307_03529.lem_rpca_hyp_clarification` exhibits this concretely. Under the intended joint hypothesis $(r(n) + k(n) d(n)) \log n \in o(n)$, `Papers.arxiv_2307_03529.lem_rpca` proves the full SIS collision-avoidance lemma following the paper's exact argument.

## Scope and Modeling Notes

- **Theorem 2.2 (`thm:SIS`, `main.tex:557-560`):** Cited from Micciancio–Peikert as qualitative background motivation for Assumption 2.3 (`asm:strong`) and not invoked in any downstream proof in `main.tex`; the formalization passes `Assumption2_3` directly as an explicit hypothesis. (Upstream `CslibFrontier.Crypto.Computational.SIS.Ell2` and `CslibFrontier.Crypto.Computational.SIS.MR07Core` provide the underlying $\ell_2$-SIS definition and Micciancio–Regev lattice reduction core.)
- **Remark 2.4 (`main.tex:584-586`):** Unlabelled qualitative motivation between Lemma 2.3 (`lem:vec`) and its proof explaining why non-$k$-sparse $x$ requires the SIS assumption rather than a union bound.
- **Minor notation clarifications in `main.tex`:** Assumption 2.3 (`main.tex:571`) writes $\mathsf{SIS}_{n,m,p,\beta}$ for modulus $q$; Algorithms 1 and 2 (`main.tex:622, 675`) initialize $v$ of length $k\log n$ rather than the row count $f(k)\log n$ of $A$; Algorithm 4 (`main.tex:762`) writes length $f(k) n \log n$ for both $v$ and $w$ whereas $A$ has $\alpha = O(nk\log n)$ rows (`main.tex:740`). The Lean definitions match the mathematically consistent dimensions from the proofs.

## Module Architecture

| Module | Role |
| :--- | :--- |
| [Papers/arxiv_2307_03529.lean](Papers/arxiv_2307_03529/) | Root export umbrella for all 17 submodules |
| [Defs.lean](Papers/arxiv_2307_03529/Defs.lean) | Asymptotics, turnstile streams, sparsity, matrix rank, RPCA, CP-rank, PRF, SIS `Assumption2_3`, white-box game |
| [SISHardness.lean](Papers/arxiv_2307_03529/SISHardness.lean) | Generic encoded-candidate SIS collision-avoidance reduction (`sis_no_encoded_collision`) |
| [SISHardnessVecMat.lean](Papers/arxiv_2307_03529/SISHardnessVecMat.lean) | Bit-level candidate codecs and Lemmas 2.3 (`lem_vec`) and 2.5 (`lem_mat`) |
| [SISHardnessRPCATensor.lean](Papers/arxiv_2307_03529/SISHardnessRPCATensor.lean) | Lemmas 4.9 (`lem_rpca`, `lem_rpca_hyp_clarification`) and 4.13 (`lem_tensor`) |
| [ZModGauss.lean](Papers/arxiv_2307_03529/ZModGauss.lean) | Polynomial-time Gaussian elimination over `ZMod p` for Prony recovery |
| [Refutations.lean](Papers/arxiv_2307_03529/Refutations.lean) | Case-2 disproofs of Theorems 4.10 and 4.14 plus non-vacuity witness |
| [DeterministicSparse.lean](Papers/arxiv_2307_03529/DeterministicSparse.lean) | Deterministic Prony/Vandermonde $k$-sparse streaming recovery (`thm_fast`, Theorem 3.2) |
| [WhiteBoxSIS.lean](Papers/arxiv_2307_03529/WhiteBoxSIS.lean) | White-box vector SIS reduction (`whiteBox_no_kSparse_collision`) |
| [VectorRecovery.lean](Papers/arxiv_2307_03529/VectorRecovery.lean) | Algorithms 1–3, Theorems 3.1, 3.3, 1.2 (`thm_k_rec_1`), 3.4, Remark 3.2 |
| [MatrixRIP.lean](Papers/arxiv_2307_03529/MatrixRIP.lean) | Symmetric Bernoulli sensing operator, probability measure, and RIP concentration (`bernoulliMatrix_isMatRIP`) |
| [MatrixNuclearRecovery.lean](Papers/arxiv_2307_03529/MatrixNuclearRecovery.lean) | Nuclear-norm stability and exact low-rank recovery (`thm_iso`, Theorem 4.1) |
| [MatrixRIPRecovery.lean](Papers/arxiv_2307_03529/MatrixRIPRecovery.lean) | Ellipsoid separation oracle and exact integer low-rank recovery (`ripEllipsoidRecover`) |
| [MatrixParams.lean](Papers/arxiv_2307_03529/MatrixParams.lean) | Strictly monotone matrix SIS parameter schedule, polytime inverses, and `MatOracle` |
| [MatrixWhiteBoxSIS.lean](Papers/arxiv_2307_03529/MatrixWhiteBoxSIS.lean) | White-box low-rank matrix SIS collision-avoidance reduction (`whiteBox_no_lowRank_collision_gen`) |
| [MatrixRecovery.lean](Papers/arxiv_2307_03529/MatrixRecovery.lean) | Algorithm 4 (`recoverMatrixAlg`), Theorem 4.2, Theorem 1.3 (`thm_m_rec_1`), Remark 4.3 |
| [TutteMatching.lean](Papers/arxiv_2307_03529/TutteMatching.lean) | Canonical matchings, unit Tutte matrix, Lovász rank bound (`unitTutteMat_rank_le_two_mul_maxMatchingSize`), graph edge streams |
| [MatrixApplications.lean](Papers/arxiv_2307_03529/MatrixApplications.lean) | Rank Decision (Definition 4.4, Theorem 4.5) and Maximum Matching (Definition 4.6, Theorem 4.7, Theorem 1.6 `thm_apps_1`) |

## Complete Source-to-Lean Mapping

Every compiled definition, assumption, lemma, theorem, algorithm, and remark in `main.tex` (lines 1–1011):

| Source Item (`main.tex` line) | Lean Declaration(s) (`Papers.arxiv_2307_03529.*`) | Status |
| :--- | :--- | :--- |
| Def. 1.1 White-Box Streaming Model (`374–386`) | `WhiteBoxStreamingAlg`, `WhiteBoxAdversary`, `runWhiteBoxRounds`, `WhiteBoxAdvWins`, `whiteBoxGame`, `whiteBoxWinProb` | Formalized |
| Def. 1.2 Pseudorandom Function (`419–428`, `def: prf`) | `PseudorandomFunctionFamily` | Formalized |
| Thm. 1.2 $k$-Sparse Recovery (`498–501`, `thm:k-rec-1`) | `thm_k_rec_1` | Formalized |
| Thm. 1.3 Low-Rank Matrix Recovery (`507–510`, `thm:m-rec-1`) | `thm_m_rec_1` | Formalized |
| Thm. 1.4 (Informal) RPCA (`516–518`) | — | Omitted (depends on refuted Thm. 4.10) |
| Thm. 1.5 (Informal) Tensor Recovery (`520–522`) | — | Omitted (depends on refuted Thm. 4.14) |
| Thm. 1.6 (Informal) $\ell_0$ Estimation (`527–529`) | `estimateL0_whiteBox_robust` | Formalized |
| Thm. 1.7 (Informal) Max Matching (`535–538`, `thm:apps-1`) | `thm_apps_1` | Formalized |
| Thm. 1.8 (Informal) Rank Decision (`543–545`) | `rankDecision_fixed_whiteBox_robust` | Formalized |
| Def. 2.1 SIS Problem (`554–555`) | `IsSISSolution` (alias of `Cslib.Crypto.SIS.IsEll2Solution`) | Formalized |
| Thm. 2.2 Micciancio–Peikert (`557–560`, `thm:SIS`) | — | Background context (unused by proofs) |
| Asm. 2.3 Exponential SIS Hardness (`569–572`, `asm:strong`) | `IsPolySISParams`, `ExponentialSISHardness`, `Assumption2_3`, `isPolySISParams_canonical` | Formalized |
| Lem. 2.3 Vector SIS Collision (`579–582`, `lem:vec`) | `lem_vec` | Formalized |
| Rem. 2.4 Union Bound vs. SIS (`584–586`) | — | Qualitative remark (see Scope Notes) |
| Lem. 2.5 Matrix SIS Collision (`594–597`, `lem:mat`) | `lem_mat` | Formalized |
| Thm. 3.1 $k$-Sparse Recovery (`606–608`) | `recoverVector_whiteBox_robust`, `recoverVectorAlg_spaceLE`, `recoverVectorAlg_space_isTildeO` | Formalized |
| Alg. 1 `Recover-Vector` (`614–634`, `alg:k-rec`) | `SparseRecoveryQ`, `recoverVectorAlg` | Formalized |
| Rem. 3.2 Optimality Lower Bound (`643–646`, `rem:vec`) | `kSparse_pigeonhole_lower_bound` | Formalized |
| Thm. 3.2 Deterministic Recovery (`652–655`, `thm:fast`) | `pronyStreamAlg`, `pronyRecover`, `thm_fast` | Formalized |
| Thm. 3.3 Fast $k$-Sparse Recovery (`660–662`) | `fastRecover_whiteBox_robust`, `fastRecoverAlg_spaceLE`, `fastRecoverAlg_space_isTildeO` | Formalized |
| Alg. 2 `Fast-Recover` (`665–690`, `alg:fast`) | `fastRecoverAlg`, `computableInPolyTime_fastRecoverQueryList` | Formalized |
| Thm. 3.4 $\ell_0$-Norm Estimation (`705–707`) | `L0ApproxQ`, `estimateL0_whiteBox_robust`, `vectorRecovery_hypotheses_nonvacuous` | Formalized |
| Alg. 3 `Estimate-L0` (`709–722`, `alg:est`) | `estimateL0Alg`, `computableInPolyTime_estimateL0QueryList` | Formalized |
| Thm. 4.1 Bernoulli Matrix RIP Recovery (`738–746`, `thm:iso`) | `bernoulliMatrix_isMatRIP`, `nuclearNorm_stability_of_isMatRIP`, `thm_iso`, `ripEllipsoidRecover_eq_of_isMatRIP` | Formalized |
| Thm. 4.2 Low-Rank Matrix Recovery (`750–752`) | `recoverMatrix_whiteBox_robust`, `recoverMatrixAlg_spaceLE`, `recoverMatrixAlg_space_isTildeO`, `matrixRecovery_hypotheses_nonvacuous` | Formalized |
| Alg. 4 `Recover-Matrix` (`754–775`, `alg:m-rec`) | `LowRankRecoveryQ`, `recoverMatrixAlg` | Formalized |
| Rem. 4.3 Matrix Optimality Lower Bound (`785–787`) | `lowRank_matrix_pigeonhole_lower_bound` | Formalized |
| Def. 4.4 Rank Decision Problem (`795–797`) | `RankDecisionQ` | Formalized |
| Thm. 4.5 Rank Decision (`799–801`) | `rankDecisionAlg`, `rankDecision_whiteBox_robust`, `rankDecision_fixed_whiteBox_robust` | Formalized |
| Def. 4.6 Maximum Matching Problem (`812–814`) | `IsGraphMatching`, `maxMatchingSize`, `GraphEdgeUpdate`, `MaxMatchingQ` | Formalized |
| Thm. 4.7 Maximum Matching (`816–818`) | `unitTutteMat_rank_le_two_mul_maxMatchingSize`, `maxMatchingAlg`, `maxMatching_whiteBox_robust`, `matrixApplications_hypotheses_nonvacuous` | Formalized |
| Def. 4.8 Robust PCA (`833–837`) | `IsRPCADecomp`, `IsRPCADecompMod` | Formalized |
| Lem. 4.9 RPCA SIS Collision (`841–844`, `lem:rpca`) | `lem_rpca`, `lem_rpca_hyp_clarification` | Formalized (joint hypothesis clarified) |
| Thm. 4.10 RPCA Compressed Sensing (`854–866`, `thm:iso-rs`) | `refute_thm_iso_rs_uniqueness`, `refute_thm_iso_rs_sdp_literal`, `refute_thm_iso_rs_sdp_entrywise_l1` | **Refuted** (Case 2) |
| Thm. 4.11 RPCA Streaming (`872–875`, `thm:rpca-1`) | — | Omitted (depends on refuted Thm. 4.10) |
| Alg. 5 `RPCA` (`877–898`, `alg:rpca`) | — | Omitted (depends on refuted Thm. 4.10) |
| Def. 4.12 Tensor CP-Rank (`917–923`) | `IsCPRankLe` (alias of `Mathlib`'s `Holor.CPRankMax`) | Formalized |
| Lem. 4.13 Tensor SIS Collision (`927–930`, `lem:tensor`) | `lem_tensor` | Formalized |
| Thm. 4.14 Tensor Compressed Sensing (`940–943`, `thm:iso-tensor`) | `refute_thm_iso_tensor`, `refute_thm_iso_tensor_randomized` | **Refuted** (Case 2) |
| Rem. 4.15 Discretized Gaussians (`945–950`, `rem:tensor`) | — | Omitted (depends on refuted Thm. 4.14) |
| Thm. 4.15 Tensor Streaming (`955–958`, `thm:tensor`) | — | Omitted (depends on refuted Thm. 4.14) |
| Alg. 6 `Recover-tensor` (`960–985`, `alg:tensor`) | — | Omitted (depends on refuted Thm. 4.14) |

## Upstream Library Reuse

- **`CslibFrontier`**:
  - `Cslib.Streaming.Algorithm` and `Cslib.Streaming.Algorithm.SpaceLE` (`CslibFrontier.Computability.Streaming.Basic`)
  - `Cslib.Crypto.SISParams`, `Cslib.Crypto.SIS.IsEll2Solution`, `Cslib.Crypto.SIS.ajtaiHash`, `Cslib.Crypto.SIS.encodeVec`, `Cslib.Crypto.SIS.encodeMatrix` (`CslibFrontier.Crypto.Computational.SIS.{Ajtai,Ell2}`)
  - `Cslib.Crypto.PseudorandomFunctionOver` (`CslibFrontier.Crypto.Computational.PseudorandomFunction`)
  - `Cslib.Crypto.Negligible` and `Cslib.Crypto.Game.succProbability` (`CslibFrontier.Crypto.Negligible.Basic`, `CslibFrontier.Crypto.Game.Order`)
  - `ComputableInPolyTime`, `ComputesInTimeOn`, `IsPPTOn`, `PolynomiallyBounded`, `ProbComp`, `BitString.sampleList`, `ProbComp.sampleDyadicIndex` (`CslibFrontier.Computability.Machines.Turing.MultiTape.*`, `CslibFrontier.Computability.Probabilistic.*`, `CslibFrontier.Foundations.Data.Nat.PolynomialBound.*`)
  - `CslibFrontier.Algorithms.Ellipsoid.Basic` (ellipsoid method and strong separation oracle for Algorithm 4 nuclear-norm recovery)
  - `CslibFrontier.Foundations.LinearAlgebra.Matrix.SkewDeterminant` and `CslibFrontier.Foundations.GroupTheory.Perm.ReverseCycle` (Lovász Tutte-rank bound for Theorem 4.7)
- **`PaperLib`**:
  - `PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic` (ordered SVD, nuclear norm, and spectral operator norm for Theorem 4.1 and Refutations)
  - `PaperLib.Statistics.HighDimensional.SubgaussianProcess` (sub-Gaussian process utilities)
- **`TauCeti`**:
  - `TauCeti.Analysis.Matrix.Frobenius` (Frobenius inner product and norm)
  - `TauCeti.Analysis.Normed.Group.Cover` and `TauCeti.Analysis.Normed.Module.CoveringNumber` ($\varepsilon$-net covering bounds for Bernoulli matrix RIP)
  - `TauCeti.Probability.Moments.SubGaussian.Basic` and `TauCeti.Probability.Moments.SubExponential` (sub-Gaussian and sub-exponential concentration for Bernoulli matrix RIP)
  - `TauCeti.Data.ZMod.ValMinAbs` and `TauCeti.LinearAlgebra.Matrix.Rank`
- **`Mathlib`**:
  - `Mathlib.Data.Holor` (`Holor.CPRankMax` for Definition 4.12 and Lemma 4.13), `Mathlib.Combinatorics.SimpleGraph.Basic`, `Mathlib.LinearAlgebra.Matrix.{Rank,Determinant.Basic,NonsingularInverse}`, `Mathlib.GroupTheory.Perm.Cycle.Type`, polynomials and Vandermonde matrices (`Polynomial`, `Matrix.det_vandermonde` for Prony recovery), probability (`PMF`, `MeasureTheory`), and modular arithmetic (`ZMod`, `Nat.Prime`).

## Verification

```bash
lake build
lake exe module-system 'Papers.arxiv_2307_03529'
lake exe axioms --module 'Papers.arxiv_2307_03529'
lake exe runLinter --no-build
```
