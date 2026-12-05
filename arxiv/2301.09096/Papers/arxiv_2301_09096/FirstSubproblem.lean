module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charbel Bou Chaaya, Mohamad Assaad, Tijani
   Chahed, "Initial Access Optimization for RIS-assisted Millimeter Wave Wireless Networks",
   arXiv:2301.09096 (v1), https://arxiv.org/abs/2301.09096. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2301_09096.SystemModel
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# First Sub-Problem: Beam and Zone Selection via Semidefinite Relaxation

This module formalizes the first alternating-optimization sub-problem for joint beam selection
and zone coverage maximization under fixed RIS phase shifts $\bm{\theta}$, its rank-one matrix
lifting $\bm{V} = \bm{v}\bm{v}^T$ on the $(S + 1)$-dimensional index type with $S = N + Q$, its
semidefinite relaxation (SDR), its sharp nonzero-beam repair restoring exact matrix-level
equivalence with the fixed-$\bm{\theta}$ initial access sub-problem, and the Gaussian-randomization
submatrix extraction and binary thresholding steps under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.09096».P2Index`, `Papers.«arxiv-2301.09096».p2StackedVec`,
  `Papers.«arxiv-2301.09096».p2RankOneMatrix`:
  Block index type $([1, N] \sqcup [1, Q]) \sqcup \{S + 1\}$ of dimension $S + 1 = N + Q + 1$,
  stacked decision vector $\bm{v} = [y_1, \dots, y_N, r_1, \dots, r_Q, 1]^T$, and lifted rank-one
  matrix $\bm{V} = \bm{v}\bm{v}^T$ together with symmetry, positive semidefiniteness, rank-one
  theorems, and exact rank-one Hermitian matrix factorization
  `eq_p2RankOneMatrix_stacked_of_isHermitian_rank_eq_one`.
* `Papers.«arxiv-2301.09096».p2BeamGainVec`, `Papers.«arxiv-2301.09096».p2MatrixA`,
  `Papers.«arxiv-2301.09096».p2MatrixC`, `Papers.«arxiv-2301.09096».p2MatrixH`,
  `Papers.«arxiv-2301.09096».p2WeightVec`, `Papers.«arxiv-2301.09096».p2MatrixF`,
  `Papers.«arxiv-2301.09096».p2MatrixD`:
  Coefficient vector $\bm{b}_q$, symmetric constraint/objective matrices $\bm{A}_q$,
  $\bm{C}_q$, $\bm{H}_p$, $\bm{F}$, and nonzero-beam indicator matrix $\bm{D}$.
* `Papers.«arxiv-2301.09096».trace_p2MatrixF_mul_stacked`,
  `Papers.«arxiv-2301.09096».trace_p2MatrixF_mul_stacked_of_isBinaryVec`,
  `Papers.«arxiv-2301.09096».trace_p2MatrixA_mul_stacked`,
  `Papers.«arxiv-2301.09096».trace_p2MatrixC_mul_stacked`,
  `Papers.«arxiv-2301.09096».trace_p2MatrixA_sub_p2MatrixC_mul_stacked`,
  `Papers.«arxiv-2301.09096».trace_p2MatrixH_inl_mul_stacked`,
  `Papers.«arxiv-2301.09096».trace_p2MatrixH_inr_mul_stacked`,
  `Papers.«arxiv-2301.09096».forall_trace_p2MatrixH_eq_zero_iff_isBinaryVec`:
  Exact algebraic trace identities evaluating $\mathrm{Tr}(\bm{F}\bm{V})$,
  $\mathrm{Tr}((\bm{A}_q - \bm{C}_q)\bm{V})$, and $\mathrm{Tr}(\bm{H}_p\bm{V})$ on
  $\bm{V} = \bm{v}\bm{v}^T$.
* `Papers.«arxiv-2301.09096».p2Objective`, `Papers.«arxiv-2301.09096».IsP2SDRFeasible`,
  `Papers.«arxiv-2301.09096».IsP2Feasible`, `Papers.«arxiv-2301.09096».IsP2SDROptimal`,
  `Papers.«arxiv-2301.09096».IsP2Optimal`,
  `Papers.«arxiv-2301.09096».isP2Feasible_zero_beams_all_zones`,
  `Papers.«arxiv-2301.09096».isP2Optimal_zero_beams_all_zones`:
  Literal lifted matrix formulation and proof that without a nonzero-beam constraint,
  $\bm{y} = \bm{0}, \bm{r} = \bm{1}$ is always feasible and optimal regardless of channels or SNR
  threshold.
* `Papers.«arxiv-2301.09096».IsP2RepairedSDRFeasible`,
  `Papers.«arxiv-2301.09096».IsP2RepairedFeasible`,
  `Papers.«arxiv-2301.09096».IsP2RepairedSDROptimal`,
  `Papers.«arxiv-2301.09096».IsP2RepairedOptimal`,
  `Papers.«arxiv-2301.09096».isP2RepairedFeasible_iff_exists_isP1Feasible`,
  `Papers.«arxiv-2301.09096».isP2RepairedOptimal_iff_exists_isP1FixedThetaOptimal`,
  `Papers.«arxiv-2301.09096».isP2RepairedOptimal_of_isP2RepairedSDROptimal_of_rank_eq_one`:
  Repaired lifted formulation adding $\mathrm{Tr}(\bm{D}\bm{V}) \ge 1$ ($\sum_{n=1}^N y_n \ge 1$),
  exact matrix-level feasibility and optimality equivalence with the fixed-$\bm{\theta}$ initial
  access sub-problem, and rank-one SDR exactness.
* `Papers.«arxiv-2301.09096».extractP2UpperLeft`,
  `Papers.«arxiv-2301.09096».posSemidef_extractP2UpperLeft`,
  `Papers.«arxiv-2301.09096».thresholdScalar`, `Papers.«arxiv-2301.09096».thresholdSampleVec`:
  Extraction of the upper-left $S \times S$ covariance submatrix $\bm{V}'$ from $\bm{V}^\star$
  (preserving positive semidefiniteness for Gaussian sampling $\mathcal{N}(\bm{0}, \bm{V}')$) and
  zero-threshold quantization recovering binary beam and zone indicator vectors.

## Source correspondence

* Section III-A (`\label{sec:3}`, lines 153–213):
  - Stacked vector $\bm{v}$ and rank-one matrix $\bm{V} = \bm{v}\bm{v}^T$ (line 156):
    `P2Index`, `p2StackedVec`, `p2RankOneMatrix`, `posSemidef_p2RankOneMatrix`,
    `rank_p2RankOneMatrix_stacked`, `eq_p2RankOneMatrix_stacked_of_isHermitian_rank_eq_one`.
  - Problem (P2) (`\label{P2}`, lines 157–166): `p2Objective`, `IsP2SDRFeasible`,
    `IsP2Feasible`, `IsP2SDROptimal`, `IsP2Optimal`, `isP2Feasible_zero_beams_all_zones`,
    `isP2Optimal_zero_beams_all_zones`, `IsP2RepairedSDRFeasible`, `IsP2RepairedFeasible`,
    `IsP2RepairedSDROptimal`, `IsP2RepairedOptimal`,
    `isP2RepairedFeasible_iff_exists_isP1Feasible`,
    `isP2RepairedOptimal_iff_exists_isP1FixedThetaOptimal`.
  - Eq. (8) (lines 169–173): `p2MatrixA`, `isSymm_p2MatrixA`, `trace_p2MatrixA_mul_stacked`.
  - Eq. (9) (line 175): `p2BeamGainVec`.
  - Eq. (10) (line 177): `effectiveChannelConj` (imported from `SystemModel`).
  - Eq. (11) (lines 180–183): `p2MatrixC`, `isSymm_p2MatrixC`, `trace_p2MatrixC_mul_stacked`,
    `trace_p2MatrixA_sub_p2MatrixC_mul_stacked`.
  - Eq. (12) (lines 185–187): `p2MatrixH`, `isSymm_p2MatrixH`, `trace_p2MatrixH_inl_mul_stacked`,
    `trace_p2MatrixH_inr_mul_stacked`, `forall_trace_p2MatrixH_eq_zero_iff_isBinaryVec`.
  - Eq. (13) (line 189): `p2WeightVec`, `p2MatrixF`, `isSymm_p2MatrixF`, `trace_p2MatrixF`,
    `trace_p2MatrixF_mul_stacked`, `trace_p2MatrixF_mul_stacked_of_isBinaryVec`.
  - Semidefinite Relaxation and Rank-One Exactness (line 192):
    `IsP2Feasible.isP2SDRFeasible`, `p2Objective_le_of_isP2SDROptimal`,
    `isP2Optimal_of_isP2SDROptimal_of_rank_eq_one`,
    `isP2RepairedOptimal_of_isP2RepairedSDROptimal_of_rank_eq_one`.
  - Algorithm 1 (`\label{alg: P2}`, lines 194–213):
    `extractP2UpperLeft`, `posSemidef_extractP2UpperLeft`, `thresholdScalar`,
    `thresholdSampleVec`, `isBinaryVal_thresholdScalar`, `isBinaryVec_thresholdSampleVec_fst`,
    `isBinaryVec_thresholdSampleVec_snd`.
-/

public section

open Matrix Complex
open scoped BigOperators Matrix

namespace Papers.arxiv_2301_09096

/-! ### Index Type, Stacked Decision Vector, and Rank-One Matrix Lifting -/

/-- Block index type $([1, N] \sqcup [1, Q]) \sqcup \{S + 1\}$ of cardinality $S + 1 = N + Q + 1$:
- `Sum.inl (Sum.inl n)` represents beam index $n \in \{1, \dots, N\}$,
- `Sum.inl (Sum.inr q)` represents zone index $N + q$ with $q \in \{1, \dots, Q\}$,
- `Sum.inr ()` represents the homogeneous trailing coordinate $S + 1 = N + Q + 1$. -/
abbrev P2Index (N Q : ℕ) : Type := (Fin N ⊕ Fin Q) ⊕ Unit

/-- The block index type `P2Index N Q` has cardinality $N + Q + 1$. -/
theorem card_p2Index (N Q : ℕ) : Fintype.card (P2Index N Q) = N + Q + 1 := by
  simp [P2Index, Fintype.card_sum]

/-- Decomposition of a finite sum over `P2Index N Q` into the leading $S = N + Q$ coordinates and
the trailing coordinate `Sum.inr ()`. -/
theorem sum_p2Index_block {N Q : ℕ} (f : P2Index N Q → ℝ) :
    (∑ i : P2Index N Q, f i) = (∑ p : Fin N ⊕ Fin Q, f (Sum.inl p)) + f (Sum.inr ()) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique (fun u : Unit => f (Sum.inr u))]

/-- Decomposition of a finite sum over `P2Index N Q` into the beam sum over `Fin N`, the zone sum
over `Fin Q`, and the trailing coordinate `Sum.inr ()`. -/
theorem sum_p2Index {N Q : ℕ} (f : P2Index N Q → ℝ) :
    (∑ i : P2Index N Q, f i) =
      (∑ n : Fin N, f (Sum.inl (Sum.inl n))) + (∑ q : Fin Q, f (Sum.inl (Sum.inr q))) +
        f (Sum.inr ()) := by
  rw [sum_p2Index_block, Fintype.sum_sum_type]

/-- Stacked decision vector $\bm{v} = [y_1, \dots, y_N, r_1, \dots, r_Q, 1]^T \in \mathbb{R}^{S+1}$
with $S = N + Q$. -/
def p2StackedVec {N Q : ℕ} (y : Fin N → ℝ) (r : Fin Q → ℝ) : P2Index N Q → ℝ
  | Sum.inl (Sum.inl n) => y n
  | Sum.inl (Sum.inr q) => r q
  | Sum.inr () => 1

theorem p2StackedVec_def {N Q : ℕ} (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    p2StackedVec y r = fun i =>
      match i with
      | Sum.inl (Sum.inl n) => y n
      | Sum.inl (Sum.inr q) => r q
      | Sum.inr () => 1 := by rfl

@[simp, grind =]
theorem p2StackedVec_inl_inl {N Q : ℕ} (y : Fin N → ℝ) (r : Fin Q → ℝ) (n : Fin N) :
    p2StackedVec y r (Sum.inl (Sum.inl n)) = y n := by rfl

@[simp, grind =]
theorem p2StackedVec_inl_inr {N Q : ℕ} (y : Fin N → ℝ) (r : Fin Q → ℝ) (q : Fin Q) :
    p2StackedVec y r (Sum.inl (Sum.inr q)) = r q := by rfl

@[simp, grind =]
theorem p2StackedVec_inr {N Q : ℕ} (y : Fin N → ℝ) (r : Fin Q → ℝ) (u : Unit) :
    p2StackedVec y r (Sum.inr u) = 1 := by rfl

/-- Any vector $v \in \mathbb{R}^{S+1}$ with trailing coordinate $v_{S+1} = 1$ equals the stacked
vector built from its beam and zone components. -/
theorem eq_p2StackedVec_of_last_eq_one {N Q : ℕ} {v : P2Index N Q → ℝ} (hv : v (Sum.inr ()) = 1) :
    v = p2StackedVec (fun n => v (Sum.inl (Sum.inl n))) (fun q => v (Sum.inl (Sum.inr q))) := by
  ext (⟨n | q⟩ | ⟨⟩)
  · rfl
  · rfl
  · exact hv

/-- Rank-one matrix outer product $\bm{V} = \bm{v}\bm{v}^T \in \mathbb{R}^{(S+1) \times (S+1)}$. -/
def p2RankOneMatrix {N Q : ℕ} (v : P2Index N Q → ℝ) : Matrix (P2Index N Q) (P2Index N Q) ℝ :=
  Matrix.vecMulVec v v

theorem p2RankOneMatrix_def {N Q : ℕ} (v : P2Index N Q → ℝ) :
    p2RankOneMatrix v = Matrix.vecMulVec v v := by rfl

@[simp, grind =]
theorem p2RankOneMatrix_apply {N Q : ℕ} (v : P2Index N Q → ℝ) (i j : P2Index N Q) :
    p2RankOneMatrix v i j = v i * v j := by rfl

/-- Negating the generating vector leaves the rank-one matrix $\bm{V} = \bm{v}\bm{v}^T$
invariant: $(-\bm{v})(-\bm{v})^T = \bm{v}\bm{v}^T$. -/
@[simp]
theorem p2RankOneMatrix_neg {N Q : ℕ} (v : P2Index N Q → ℝ) :
    p2RankOneMatrix (-v) = p2RankOneMatrix v := by
  ext i j; simp

/-- The $(S+1, S+1)$ entry of $\bm{V} = \bm{v}\bm{v}^T$ for a stacked vector
$\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$ equals $1$. -/
theorem p2RankOneMatrix_stacked_last {N Q : ℕ} (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    p2RankOneMatrix (p2StackedVec y r) (Sum.inr ()) (Sum.inr ()) = 1 := by simp

/-- If the $(S+1, S+1)$ entry of $\bm{V} = \bm{v}\bm{v}^T$ equals $1$, then $v_{S+1} \in \{1, -1\}$.
-/
theorem eq_one_or_neg_one_of_p2RankOneMatrix_last_eq_one {N Q : ℕ} {v : P2Index N Q → ℝ}
    (h : p2RankOneMatrix v (Sum.inr ()) (Sum.inr ()) = 1) :
    v (Sum.inr ()) = 1 ∨ v (Sum.inr ()) = -1 := by
  rw [p2RankOneMatrix_apply, ← sq] at h
  exact sq_eq_one_iff.mp h

/-- The rank-one outer product matrix $\bm{V} = \bm{v}\bm{v}^T$ is symmetric. -/
theorem isSymm_p2RankOneMatrix {N Q : ℕ} (v : P2Index N Q → ℝ) :
    (p2RankOneMatrix v).IsSymm := by
  ext i j; simp [mul_comm]

/-- The rank-one outer product matrix $\bm{V} = \bm{v}\bm{v}^T$ is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_p2RankOneMatrix {N Q : ℕ} (v : P2Index N Q → ℝ) :
    (p2RankOneMatrix v).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using isSymm_p2RankOneMatrix v

/-- The rank-one outer product matrix $\bm{V} = \bm{v}\bm{v}^T$ is positive semidefinite
($\bm{V} \succeq \bm{0}$). -/
theorem posSemidef_p2RankOneMatrix {N Q : ℕ} (v : P2Index N Q → ℝ) :
    (p2RankOneMatrix v).PosSemidef := by
  have hstar : star v = v := by rfl
  rw [p2RankOneMatrix_def, ← hstar]
  exact Matrix.posSemidef_vecMulVec_self_star v

/-- Any matrix $V \in \mathbb{R}^{(S+1) \times (S+1)}$ with $V_{S+1, S+1} = 1$ has rank at least
$1$. -/
theorem one_le_rank_of_last_eq_one {N Q : ℕ} {V : Matrix (P2Index N Q) (P2Index N Q) ℝ}
    (hV : V (Sum.inr ()) (Sum.inr ()) = 1) : 1 ≤ V.rank := by
  let f : Unit → P2Index N Q := fun _ => Sum.inr ()
  have hsub : V.submatrix f f = (1 : Matrix Unit Unit ℝ) := by ext ⟨⟩ ⟨⟩; simpa [f] using hV
  have hrank1 : (V.submatrix f f).rank = 1 := by rw [hsub, Matrix.rank_one, Fintype.card_unique]
  rw [← hrank1]
  exact V.rank_submatrix_le f f

/-- The rank of $\bm{V} = \bm{v}\bm{v}^T$ is at most $1$. -/
theorem rank_p2RankOneMatrix_le_one {N Q : ℕ} (v : P2Index N Q → ℝ) :
    (p2RankOneMatrix v).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le v v

/-- Whenever $\bm{V} = \bm{v}\bm{v}^T$ has $(S+1, S+1)$ entry equal to $1$, its rank is exactly
$1$. -/
theorem rank_p2RankOneMatrix_of_last_eq_one {N Q : ℕ} {v : P2Index N Q → ℝ}
    (h : p2RankOneMatrix v (Sum.inr ()) (Sum.inr ()) = 1) : (p2RankOneMatrix v).rank = 1 :=
  le_antisymm (rank_p2RankOneMatrix_le_one v) (one_le_rank_of_last_eq_one h)

/-- For any beam vector $\bm{y} \in \mathbb{R}^N$ and zone vector $\bm{r} \in \mathbb{R}^Q$, the
rank-one lifted matrix $\bm{V} = \bm{v}\bm{v}^T$ of $\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$ has
$\mathrm{rank}(\bm{V}) = 1$. -/
theorem rank_p2RankOneMatrix_stacked {N Q : ℕ} (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    (p2RankOneMatrix (p2StackedVec y r)).rank = 1 :=
  rank_p2RankOneMatrix_of_last_eq_one (p2RankOneMatrix_stacked_last y r)

/-- Exact rank-one factorization: any symmetric (Hermitian) real matrix
$\bm{V} \in \mathbb{R}^{(S+1) \times (S+1)}$ with $\mathrm{rank}(\bm{V}) = 1$ and
$[\bm{V}]_{S+1, S+1} = 1$ equals $\bm{v}\bm{v}^T$ for the stacked vector
$\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$ extracted from the last column of $\bm{V}$. -/
theorem eq_p2RankOneMatrix_stacked_of_isHermitian_rank_eq_one {N Q : ℕ}
    {V : Matrix (P2Index N Q) (P2Index N Q) ℝ}
    (hHerm : V.IsHermitian) (hrank : V.rank = 1) (hlast : V (Sum.inr ()) (Sum.inr ()) = 1) :
    V = p2RankOneMatrix (p2StackedVec (fun n => V (Sum.inl (Sum.inl n)) (Sum.inr ()))
      (fun q => V (Sum.inl (Sum.inr q)) (Sum.inr ()))) := by
  let v : P2Index N Q → ℝ := fun i => V i (Sum.inr ())
  have hv_last : v (Sum.inr ()) = 1 := hlast
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (Sum.inr ())
    simp [v, hlast] at h1
  have hv_mem : v ∈ LinearMap.range V.mulVecLin := by
    refine ⟨Pi.single (Sum.inr ()) 1, ?_⟩
    ext i
    simp [v, Matrix.mulVec_single]
  have hspan : LinearMap.range V.mulVecLin = ℝ ∙ v :=
    eq_span_singleton_of_mem_of_finrank_eq_one hrank hv_mem hv_ne
  have hsymm : V.IsSymm := Matrix.isHermitian_iff_isSymm.mp hHerm
  have hV_eq : V = p2RankOneMatrix v := by
    ext i j
    have hmem : (fun r => V r j) ∈ LinearMap.range V.mulVecLin := by
      refine ⟨Pi.single j 1, ?_⟩
      ext r
      simp [Matrix.mulVec_single]
    rw [hspan, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc_eq : c = v j := by
      have h1 : c * v (Sum.inr ()) = V (Sum.inr ()) j := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc (Sum.inr ())
      rw [hv_last, mul_one] at h1
      have h2 : V (Sum.inr ()) j = V j (Sum.inr ()) := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm j) (Sum.inr ())
      rw [h1, h2]
    have hij : c * v i = V i j := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc i
    rw [← hij, hc_eq, p2RankOneMatrix_apply, mul_comm]
  calc
    V = p2RankOneMatrix v := hV_eq
    _ = p2RankOneMatrix (p2StackedVec (fun n => V (Sum.inl (Sum.inl n)) (Sum.inr ()))
          (fun q => V (Sum.inl (Sum.inr q)) (Sum.inr ()))) := by
          rw [eq_p2StackedVec_of_last_eq_one hv_last]

/-- Any positive semidefinite matrix $\bm{V} \in \mathbb{R}^{(S+1) \times (S+1)}$ with
$\mathrm{rank}(\bm{V}) = 1$ and $[\bm{V}]_{S+1, S+1} = 1$ factors as
$\bm{V} = \bm{v}\bm{v}^T$ for a stacked vector $\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$. -/
theorem exists_p2StackedVec_of_posSemidef_rank_eq_one {N Q : ℕ}
    {V : Matrix (P2Index N Q) (P2Index N Q) ℝ}
    (hpsd : V.PosSemidef) (hrank : V.rank = 1) (hlast : V (Sum.inr ()) (Sum.inr ()) = 1) :
    ∃ (y : Fin N → ℝ) (r : Fin Q → ℝ), V = p2RankOneMatrix (p2StackedVec y r) :=
  ⟨fun n => V (Sum.inl (Sum.inl n)) (Sum.inr ()),
    fun q => V (Sum.inl (Sum.inr q)) (Sum.inr ()),
    eq_p2RankOneMatrix_stacked_of_isHermitian_rank_eq_one hpsd.isHermitian hrank hlast⟩

/-! ### Coefficient Vector and Symmetric Constraint/Objective Matrices -/

/-- Scaled channel-beam power gain vector
$\bm{b}_q = \frac{1}{2} [|\bm{h}_q^H \bm{b}_1|^2, \dots, |\bm{h}_q^H \bm{b}_N|^2]^T \in
\mathbb{R}^N$ for zone $q$, where $\bm{h}_q^H = \bm{h}_{r,q}^H \bm{\Theta} \bm{G} + \bm{h}_{d,q}^H$.
-/
noncomputable def p2BeamGainVec {M N_a N : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (n : Fin N) : ℝ :=
  (1 / 2 : ℝ) * ‖channelBeamResponse h_rq θ G h_dq (b n)‖ ^ 2

theorem p2BeamGainVec_def {M N_a N : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) :
    p2BeamGainVec h_rq θ G h_dq b =
      fun n => (1 / 2 : ℝ) * ‖channelBeamResponse h_rq θ G h_dq (b n)‖ ^ 2 := by rfl

@[simp, grind =]
theorem p2BeamGainVec_apply {M N_a N : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (n : Fin N) :
    p2BeamGainVec h_rq θ G h_dq b n =
      (1 / 2 : ℝ) * ‖channelBeamResponse h_rq θ G h_dq (b n)‖ ^ 2 := by rfl

/-- Every entry of the channel-beam power gain vector $\bm{b}_q$ is nonnegative. -/
theorem p2BeamGainVec_nonneg {M N_a N : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (n : Fin N) :
    0 ≤ p2BeamGainVec h_rq θ G h_dq b n := by
  rw [p2BeamGainVec_apply]; positivity

/-- Symmetric $(S+1) \times (S+1)$ signal-power matrix $\bm{A}_q$ carrying $\bm{b}_q$ in the first
$N$ entries of column $S+1$ and row $S+1$, and $0$ elsewhere. -/
noncomputable def p2MatrixA {M N_a N Q : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) :
    Matrix (P2Index N Q) (P2Index N Q) ℝ
  | Sum.inl (Sum.inl n), Sum.inr () => p2BeamGainVec h_rq θ G h_dq b n
  | Sum.inr (), Sum.inl (Sum.inl n) => p2BeamGainVec h_rq θ G h_dq b n
  | _, _ => 0

theorem p2MatrixA_def {M N_a N Q : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) :
    (p2MatrixA h_rq θ G h_dq b : Matrix (P2Index N Q) (P2Index N Q) ℝ) = fun i j =>
      match i, j with
      | Sum.inl (Sum.inl n), Sum.inr () => p2BeamGainVec h_rq θ G h_dq b n
      | Sum.inr (), Sum.inl (Sum.inl n) => p2BeamGainVec h_rq θ G h_dq b n
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem p2MatrixA_inl_inl_inr {M N_a N Q : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (n : Fin N) (u : Unit) :
    (p2MatrixA h_rq θ G h_dq b : Matrix (P2Index N Q) (P2Index N Q) ℝ)
      (Sum.inl (Sum.inl n)) (Sum.inr u) = p2BeamGainVec h_rq θ G h_dq b n := by rfl

@[simp, grind =]
theorem p2MatrixA_inr_inl_inl {M N_a N Q : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (u : Unit) (n : Fin N) :
    (p2MatrixA h_rq θ G h_dq b : Matrix (P2Index N Q) (P2Index N Q) ℝ)
      (Sum.inr u) (Sum.inl (Sum.inl n)) = p2BeamGainVec h_rq θ G h_dq b n := by rfl

@[simp, grind =]
theorem p2MatrixA_inl_inl {M N_a N Q : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (s₁ s₂ : Fin N ⊕ Fin Q) :
    (p2MatrixA h_rq θ G h_dq b : Matrix (P2Index N Q) (P2Index N Q) ℝ)
      (Sum.inl s₁) (Sum.inl s₂) = 0 := by
  rcases s₁ with n₁ | q₁ <;> rfl

@[simp, grind =]
theorem p2MatrixA_inl_inr_any {M N_a N Q : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (q : Fin Q) (j : P2Index N Q) :
    (p2MatrixA h_rq θ G h_dq b : Matrix (P2Index N Q) (P2Index N Q) ℝ)
      (Sum.inl (Sum.inr q)) j = 0 := by
  rcases j with (n | q') | ⟨⟩ <;> rfl

@[simp, grind =]
theorem p2MatrixA_inr_inl_inr {M N_a N Q : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (u : Unit) (q : Fin Q) :
    (p2MatrixA h_rq θ G h_dq b : Matrix (P2Index N Q) (P2Index N Q) ℝ)
      (Sum.inr u) (Sum.inl (Sum.inr q)) = 0 := by rfl

@[simp, grind =]
theorem p2MatrixA_inr_inr {M N_a N Q : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (u₁ u₂ : Unit) :
    (p2MatrixA h_rq θ G h_dq b : Matrix (P2Index N Q) (P2Index N Q) ℝ)
      (Sum.inr u₁) (Sum.inr u₂) = 0 := by rfl

/-- The matrix $\bm{A}_q$ is symmetric. -/
theorem isSymm_p2MatrixA {M N_a N Q : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) :
    (p2MatrixA h_rq θ G h_dq b : Matrix (P2Index N Q) (P2Index N Q) ℝ).IsSymm := by
  ext (⟨n₁ | q₁⟩ | ⟨⟩) (⟨n₂ | q₂⟩ | ⟨⟩) <;> rfl

/-- Symmetric $(S+1) \times (S+1)$ noise-threshold matrix $\bm{C}_q$ with entry
$\frac{\tau \sigma^2}{2}$ at $(N+q, n)$ and $(n, N+q)$ for $n \in \{1, \dots, N\}$, and $0$
elsewhere. -/
noncomputable def p2MatrixC {N Q : ℕ} (τ σ : ℝ) (q : Fin Q) :
    Matrix (P2Index N Q) (P2Index N Q) ℝ
  | Sum.inl (Sum.inr q'), Sum.inl (Sum.inl _) => if q' = q then τ * σ ^ 2 / 2 else 0
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inr q') => if q' = q then τ * σ ^ 2 / 2 else 0
  | _, _ => 0

theorem p2MatrixC_def {N Q : ℕ} (τ σ : ℝ) (q : Fin Q) :
    (p2MatrixC τ σ q : Matrix (P2Index N Q) (P2Index N Q) ℝ) = fun i j =>
      match i, j with
      | Sum.inl (Sum.inr q'), Sum.inl (Sum.inl _) => if q' = q then τ * σ ^ 2 / 2 else 0
      | Sum.inl (Sum.inl _), Sum.inl (Sum.inr q') => if q' = q then τ * σ ^ 2 / 2 else 0
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem p2MatrixC_inl_inr_inl_inl {N Q : ℕ} (τ σ : ℝ) (q q' : Fin Q) (n : Fin N) :
    p2MatrixC τ σ q (Sum.inl (Sum.inr q')) (Sum.inl (Sum.inl n)) =
      if q' = q then τ * σ ^ 2 / 2 else 0 := by rfl

@[simp, grind =]
theorem p2MatrixC_inl_inl_inl_inr {N Q : ℕ} (τ σ : ℝ) (q : Fin Q) (n : Fin N) (q' : Fin Q) :
    p2MatrixC τ σ q (Sum.inl (Sum.inl n)) (Sum.inl (Sum.inr q')) =
      if q' = q then τ * σ ^ 2 / 2 else 0 := by rfl

@[simp, grind =]
theorem p2MatrixC_inl_inl_inl_inl {N Q : ℕ} (τ σ : ℝ) (q : Fin Q) (n₁ n₂ : Fin N) :
    p2MatrixC τ σ q (Sum.inl (Sum.inl n₁)) (Sum.inl (Sum.inl n₂)) = 0 := by rfl

@[simp, grind =]
theorem p2MatrixC_inl_inr_inl_inr {N Q : ℕ} (τ σ : ℝ) (q q₁ q₂ : Fin Q) :
    (p2MatrixC τ σ q : Matrix (P2Index N Q) (P2Index N Q) ℝ)
      (Sum.inl (Sum.inr q₁)) (Sum.inl (Sum.inr q₂)) = 0 := by rfl

@[simp, grind =]
theorem p2MatrixC_any_inr {N Q : ℕ} (τ σ : ℝ) (q : Fin Q) (i : P2Index N Q) (u : Unit) :
    p2MatrixC τ σ q i (Sum.inr u) = 0 := by
  rcases i with (n | q') | ⟨⟩ <;> rfl

@[simp, grind =]
theorem p2MatrixC_inr_any {N Q : ℕ} (τ σ : ℝ) (q : Fin Q) (u : Unit) (j : P2Index N Q) :
    p2MatrixC τ σ q (Sum.inr u) j = 0 := by
  rcases j with (n | q') | ⟨⟩ <;> rfl

/-- The matrix $\bm{C}_q$ is symmetric. -/
theorem isSymm_p2MatrixC {N Q : ℕ} (τ σ : ℝ) (q : Fin Q) :
    (p2MatrixC τ σ q : Matrix (P2Index N Q) (P2Index N Q) ℝ).IsSymm := by
  ext (⟨n₁ | q₁⟩ | ⟨⟩) (⟨n₂ | q₂⟩ | ⟨⟩) <;> rfl

/-- Symmetric $(S+1) \times (S+1)$ binary-constraint matrix $\bm{H}_p$ for $p \in \{1, \dots, S\}$
with entry $1$ at $(p, p)$, entry $-1/2$ at $(p, S+1)$ and $(S+1, p)$, and $0$ elsewhere. -/
noncomputable def p2MatrixH {N Q : ℕ} (p : Fin N ⊕ Fin Q) :
    Matrix (P2Index N Q) (P2Index N Q) ℝ
  | Sum.inl p₁, Sum.inl p₂ => if p₁ = p ∧ p₂ = p then 1 else 0
  | Sum.inl p₁, Sum.inr () => if p₁ = p then -(1 / 2 : ℝ) else 0
  | Sum.inr (), Sum.inl p₂ => if p₂ = p then -(1 / 2 : ℝ) else 0
  | Sum.inr (), Sum.inr () => 0

theorem p2MatrixH_def {N Q : ℕ} (p : Fin N ⊕ Fin Q) :
    p2MatrixH p = fun i j =>
      match i, j with
      | Sum.inl p₁, Sum.inl p₂ => if p₁ = p ∧ p₂ = p then 1 else 0
      | Sum.inl p₁, Sum.inr () => if p₁ = p then -(1 / 2 : ℝ) else 0
      | Sum.inr (), Sum.inl p₂ => if p₂ = p then -(1 / 2 : ℝ) else 0
      | Sum.inr (), Sum.inr () => 0 := by rfl

@[simp, grind =]
theorem p2MatrixH_inl_inl {N Q : ℕ} (p p₁ p₂ : Fin N ⊕ Fin Q) :
    p2MatrixH p (Sum.inl p₁) (Sum.inl p₂) = if p₁ = p ∧ p₂ = p then 1 else 0 := by rfl

@[simp, grind =]
theorem p2MatrixH_inl_inr {N Q : ℕ} (p p₁ : Fin N ⊕ Fin Q) (u : Unit) :
    p2MatrixH p (Sum.inl p₁) (Sum.inr u) = if p₁ = p then -(1 / 2 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem p2MatrixH_inr_inl {N Q : ℕ} (p p₂ : Fin N ⊕ Fin Q) (u : Unit) :
    p2MatrixH p (Sum.inr u) (Sum.inl p₂) = if p₂ = p then -(1 / 2 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem p2MatrixH_inr_inr {N Q : ℕ} (p : Fin N ⊕ Fin Q) (u₁ u₂ : Unit) :
    p2MatrixH p (Sum.inr u₁) (Sum.inr u₂) = 0 := by rfl

/-- The matrix $\bm{H}_p$ is symmetric. -/
theorem isSymm_p2MatrixH {N Q : ℕ} (p : Fin N ⊕ Fin Q) : (p2MatrixH p).IsSymm := by
  ext (p₁ | ⟨⟩) (p₂ | ⟨⟩) <;> simp [and_comm]

/-- Diagonal weight vector $[\bm{0}_{1 \times N}, w_1, \dots, w_Q, 0]^T \in \mathbb{R}^{S+1}$. -/
def p2WeightVec {N Q : ℕ} (w : Fin Q → ℝ) : P2Index N Q → ℝ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr q) => w q
  | Sum.inr () => 0

theorem p2WeightVec_def {N Q : ℕ} (w : Fin Q → ℝ) :
    (p2WeightVec w : P2Index N Q → ℝ) = fun i =>
      match i with
      | Sum.inl (Sum.inl _) => 0
      | Sum.inl (Sum.inr q) => w q
      | Sum.inr () => 0 := by rfl

@[simp, grind =]
theorem p2WeightVec_inl_inl {N Q : ℕ} (w : Fin Q → ℝ) (n : Fin N) :
    (p2WeightVec w : P2Index N Q → ℝ) (Sum.inl (Sum.inl n)) = 0 := by rfl

@[simp, grind =]
theorem p2WeightVec_inl_inr {N Q : ℕ} (w : Fin Q → ℝ) (q : Fin Q) :
    (p2WeightVec w : P2Index N Q → ℝ) (Sum.inl (Sum.inr q)) = w q := by rfl

@[simp, grind =]
theorem p2WeightVec_inr {N Q : ℕ} (w : Fin Q → ℝ) (u : Unit) :
    (p2WeightVec w : P2Index N Q → ℝ) (Sum.inr u) = 0 := by rfl

/-- Diagonal objective weight matrix
$\bm{F} = \mathrm{diag}([\bm{0}_{1 \times N}, w_1, \dots, w_Q, 0]^T) \in
\mathbb{R}^{(S+1) \times (S+1)}$. -/
def p2MatrixF {N Q : ℕ} (w : Fin Q → ℝ) : Matrix (P2Index N Q) (P2Index N Q) ℝ :=
  Matrix.diagonal (p2WeightVec w)

theorem p2MatrixF_def {N Q : ℕ} (w : Fin Q → ℝ) :
    (p2MatrixF w : Matrix (P2Index N Q) (P2Index N Q) ℝ) = Matrix.diagonal (p2WeightVec w) := by rfl

/-- The diagonal objective matrix $\bm{F}$ is symmetric. -/
theorem isSymm_p2MatrixF {N Q : ℕ} (w : Fin Q → ℝ) :
    (p2MatrixF w : Matrix (P2Index N Q) (P2Index N Q) ℝ).IsSymm :=
  Matrix.isSymm_diagonal (p2WeightVec w)

/-- The trace of the diagonal objective matrix $\bm{F}$ equals the sum of zone weights
$\sum_{q=1}^Q w_q$. -/
theorem trace_p2MatrixF {N Q : ℕ} (w : Fin Q → ℝ) :
    (p2MatrixF w : Matrix (P2Index N Q) (P2Index N Q) ℝ).trace = ∑ q : Fin Q, w q := by
  rw [p2MatrixF_def, Matrix.trace_diagonal, sum_p2Index]; simp

/-- When all zone weights are nonnegative ($w_q \ge 0$), the diagonal matrix $\bm{F}$ is positive
semidefinite. -/
theorem posSemidef_p2MatrixF {N Q : ℕ} {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q) :
    (p2MatrixF w : Matrix (P2Index N Q) (P2Index N Q) ℝ).PosSemidef := by
  rw [p2MatrixF_def, Matrix.posSemidef_diagonal_iff]
  rintro ((n | q) | ⟨⟩) <;> simp [hw]

/-! ### Exact Trace Evaluation Identities for Rank-One Lifted Matrices -/

/-- For any matrix $\bm{M}$ and vector $\bm{v} \in \mathbb{R}^{S+1}$,
$\mathrm{Tr}(\bm{M} \bm{v}\bm{v}^T) = \sum_{i, j} M_{i, j} v_j v_i$. -/
theorem trace_mul_p2RankOneMatrix {N Q : ℕ}
    (M : Matrix (P2Index N Q) (P2Index N Q) ℝ) (v : P2Index N Q → ℝ) :
    (M * p2RankOneMatrix v).trace =
      ∑ i : P2Index N Q, ∑ j : P2Index N Q, M i j * (v j * v i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, p2RankOneMatrix_apply]

/-- Trace of the objective matrix $\bm{F}$ against any rank-one matrix $\bm{V} = \bm{v}\bm{v}^T$:
$\mathrm{Tr}(\bm{F} \bm{v}\bm{v}^T) = \sum_{q=1}^Q w_q v_{N+q}^2$. -/
theorem trace_p2MatrixF_mul_p2RankOneMatrix {N Q : ℕ} (w : Fin Q → ℝ) (v : P2Index N Q → ℝ) :
    ((p2MatrixF w : Matrix (P2Index N Q) (P2Index N Q) ℝ) * p2RankOneMatrix v).trace =
      ∑ q : Fin Q, w q * (v (Sum.inl (Sum.inr q))) ^ 2 := by
  rw [p2MatrixF_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, p2RankOneMatrix_apply]
  rw [sum_p2Index]; simp [sq]

/-- Trace of the objective matrix $\bm{F}$ against a stacked rank-one matrix
$\bm{V} = \bm{v}\bm{v}^T$ with $\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$:
$\mathrm{Tr}(\bm{F}\bm{V}) = \sum_{q=1}^Q w_q r_q^2$. -/
theorem trace_p2MatrixF_mul_stacked {N Q : ℕ} (w : Fin Q → ℝ) (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    ((p2MatrixF w : Matrix (P2Index N Q) (P2Index N Q) ℝ) *
      p2RankOneMatrix (p2StackedVec y r)).trace = ∑ q : Fin Q, w q * (r q) ^ 2 := by
  rw [trace_p2MatrixF_mul_p2RankOneMatrix]; simp

/-- When the zone coverage vector $\bm{r} \in \{0, 1\}^Q$ is binary, the lifted objective trace
$\mathrm{Tr}(\bm{F}\bm{V})$ coincides with the weighted covered-zone objective
$\sum_{q=1}^Q r_q w_q$. -/
theorem trace_p2MatrixF_mul_stacked_of_isBinaryVec {N Q : ℕ}
    (w : Fin Q → ℝ) (y : Fin N → ℝ) {r : Fin Q → ℝ} (hr : IsBinaryVec r) :
    ((p2MatrixF w : Matrix (P2Index N Q) (P2Index N Q) ℝ) *
      p2RankOneMatrix (p2StackedVec y r)).trace = p1Objective w r := by
  rw [trace_p2MatrixF_mul_stacked, p1Objective_def]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sq_eq_self_of_isBinaryVec hr q, mul_comm]

/-- Trace of the signal-power matrix $\bm{A}_q$ against any rank-one matrix
$\bm{V} = \bm{v}\bm{v}^T$. -/
theorem trace_p2MatrixA_mul_p2RankOneMatrix {M N_a N Q : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (v : P2Index N Q → ℝ) :
    (p2MatrixA h_rq θ G h_dq b * p2RankOneMatrix v).trace =
      v (Sum.inr ()) *
        ∑ n : Fin N, ‖channelBeamResponse h_rq θ G h_dq (b n)‖ ^ 2 * v (Sum.inl (Sum.inl n)) := by
  rw [trace_mul_p2RankOneMatrix, sum_p2Index]
  simp only [sum_p2Index, p2MatrixA_inl_inl, zero_mul, Finset.sum_const_zero, zero_add,
    p2MatrixA_inl_inl_inr, p2MatrixA_inl_inr_any, p2MatrixA_inr_inl_inl, p2MatrixA_inr_inl_inr,
    p2MatrixA_inr_inr, add_zero, p2BeamGainVec_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- Trace of the signal-power matrix $\bm{A}_q$ against the stacked rank-one matrix
$\bm{V} = \bm{v}\bm{v}^T$ with $\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$:
$\mathrm{Tr}(\bm{A}_q \bm{V}) = \sum_{n=1}^N |\bm{h}_q^H \bm{b}_n|^2 y_n$. -/
theorem trace_p2MatrixA_mul_stacked {M N_a N Q : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    (p2MatrixA h_rq θ G h_dq b * p2RankOneMatrix (p2StackedVec y r)).trace =
      ∑ n : Fin N, ‖channelBeamResponse h_rq θ G h_dq (b n)‖ ^ 2 * y n := by
  rw [trace_p2MatrixA_mul_p2RankOneMatrix]; simp

/-- Trace of the noise-threshold matrix $\bm{C}_q$ against any rank-one matrix
$\bm{V} = \bm{v}\bm{v}^T$. -/
theorem trace_p2MatrixC_mul_p2RankOneMatrix {N Q : ℕ}
    (τ σ : ℝ) (q : Fin Q) (v : P2Index N Q → ℝ) :
    (p2MatrixC τ σ q * p2RankOneMatrix v).trace =
      τ * σ ^ 2 * v (Sum.inl (Sum.inr q)) * ∑ n : Fin N, v (Sum.inl (Sum.inl n)) := by
  rw [trace_mul_p2RankOneMatrix, sum_p2Index]
  simp only [sum_p2Index, p2MatrixC_inl_inl_inl_inl, zero_mul, Finset.sum_const_zero, zero_add,
    p2MatrixC_inl_inl_inl_inr, p2MatrixC_any_inr, add_zero, p2MatrixC_inl_inr_inl_inl,
    p2MatrixC_inl_inr_inl_inr, p2MatrixC_inr_any]
  have h1 :
      (∑ n : Fin N, ∑ x : Fin Q,
        (if x = q then τ * σ ^ 2 / 2 else 0) *
          (v (Sum.inl (Sum.inr x)) * v (Sum.inl (Sum.inl n)))) =
      ∑ n : Fin N, (τ * σ ^ 2 / 2) * (v (Sum.inl (Sum.inr q)) * v (Sum.inl (Sum.inl n))) :=
    Finset.sum_congr rfl fun n _ => by simp
  have h2 :
      (∑ x : Fin Q, ∑ n : Fin N,
        (if x = q then τ * σ ^ 2 / 2 else 0) *
          (v (Sum.inl (Sum.inl n)) * v (Sum.inl (Sum.inr x)))) =
      ∑ n : Fin N, (τ * σ ^ 2 / 2) * (v (Sum.inl (Sum.inl n)) * v (Sum.inl (Sum.inr q))) := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro x _ hxq; simp [hxq]
    · intro hq; exact (hq (Finset.mem_univ q)).elim
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- Trace of the noise-threshold matrix $\bm{C}_q$ against the stacked rank-one matrix
$\bm{V} = \bm{v}\bm{v}^T$ with $\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$:
$\mathrm{Tr}(\bm{C}_q \bm{V}) = \tau \sigma^2 r_q \sum_{n=1}^N y_n$. -/
theorem trace_p2MatrixC_mul_stacked {N Q : ℕ}
    (τ σ : ℝ) (q : Fin Q) (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    (p2MatrixC τ σ q * p2RankOneMatrix (p2StackedVec y r)).trace =
      τ * σ ^ 2 * r q * ∑ n : Fin N, y n := by
  rw [trace_p2MatrixC_mul_p2RankOneMatrix]; simp

/-- Trace of $\bm{A}_q - \bm{C}_q$ against the stacked rank-one matrix $\bm{V} = \bm{v}\bm{v}^T$:
$$\mathrm{Tr}((\bm{A}_q - \bm{C}_q)\bm{V}) =
  \sum_{n=1}^N |\bm{h}_q^H \bm{b}_n|^2 y_n - \tau \sigma^2 r_q \sum_{n=1}^N y_n.$$ -/
theorem trace_p2MatrixA_sub_p2MatrixC_mul_stacked {M N_a N Q : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (τ σ : ℝ) (q : Fin Q)
    (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    ((p2MatrixA h_rq θ G h_dq b - p2MatrixC τ σ q) *
      p2RankOneMatrix (p2StackedVec y r)).trace =
      (∑ n : Fin N, ‖channelBeamResponse h_rq θ G h_dq (b n)‖ ^ 2 * y n) -
        τ * σ ^ 2 * r q * ∑ n : Fin N, y n := by
  rw [sub_mul, Matrix.trace_sub, trace_p2MatrixA_mul_stacked, trace_p2MatrixC_mul_stacked]

/-- Trace of the binary-constraint matrix $\bm{H}_p$ against any rank-one matrix
$\bm{V} = \bm{v}\bm{v}^T$:
$\mathrm{Tr}(\bm{H}_p \bm{v}\bm{v}^T) = v_p^2 - v_p v_{S+1}$. -/
theorem trace_p2MatrixH_mul_p2RankOneMatrix {N Q : ℕ}
    (p : Fin N ⊕ Fin Q) (v : P2Index N Q → ℝ) :
    (p2MatrixH p * p2RankOneMatrix v).trace =
      (v (Sum.inl p)) ^ 2 - v (Sum.inl p) * v (Sum.inr ()) := by
  rw [trace_mul_p2RankOneMatrix, sum_p2Index_block]
  simp only [sum_p2Index_block, p2MatrixH_inl_inl, p2MatrixH_inl_inr,
    p2MatrixH_inr_inl, p2MatrixH_inr_inr, zero_mul, add_zero]
  have h1 :
      (∑ x : Fin N ⊕ Fin Q,
        ((∑ y : Fin N ⊕ Fin Q,
          (if x = p ∧ y = p then (1 : ℝ) else 0) * (v (Sum.inl y) * v (Sum.inl x))) +
          (if x = p then -(1 / 2 : ℝ) else 0) * (v (Sum.inr ()) * v (Sum.inl x)))) =
      (v (Sum.inl p) * v (Sum.inl p)) + -(1 / 2 : ℝ) * (v (Sum.inr ()) * v (Sum.inl p)) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro x _ hxp; simp [hxp]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  have h2 :
      (∑ y : Fin N ⊕ Fin Q,
        (if y = p then -(1 / 2 : ℝ) else 0) * (v (Sum.inl y) * v (Sum.inr ()))) =
      -(1 / 2 : ℝ) * (v (Sum.inl p) * v (Sum.inr ())) := by simp
  rw [h1, h2]; ring

/-- Trace of $\bm{H}_p$ for a beam index $p = \mathrm{inl}(n)$ against the stacked rank-one matrix
$\bm{V} = \bm{v}\bm{v}^T$:
$\mathrm{Tr}(\bm{H}_n \bm{V}) = y_n^2 - y_n$. -/
theorem trace_p2MatrixH_inl_mul_stacked {N Q : ℕ}
    (n : Fin N) (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    (p2MatrixH (Sum.inl n) * p2RankOneMatrix (p2StackedVec y r)).trace = (y n) ^ 2 - y n := by
  rw [trace_p2MatrixH_mul_p2RankOneMatrix]; simp

/-- Trace of $\bm{H}_p$ for a zone index $p = \mathrm{inr}(q)$ against the stacked rank-one matrix
$\bm{V} = \bm{v}\bm{v}^T$:
$\mathrm{Tr}(\bm{H}_{N+q} \bm{V}) = r_q^2 - r_q$. -/
theorem trace_p2MatrixH_inr_mul_stacked {N Q : ℕ}
    (q : Fin Q) (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    (p2MatrixH (Sum.inr q) * p2RankOneMatrix (p2StackedVec y r)).trace = (r q) ^ 2 - r q := by
  rw [trace_p2MatrixH_mul_p2RankOneMatrix]; simp

/-- The family of trace constraints $\mathrm{Tr}(\bm{H}_p \bm{V}) = 0$ for all
$p \in \{1, \dots, S\}$ on $\bm{V} = \bm{v}\bm{v}^T$ with $\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$ holds
if and only if both $\bm{y} \in \{0, 1\}^N$ and $\bm{r} \in \{0, 1\}^Q$ are binary vectors. -/
theorem forall_trace_p2MatrixH_eq_zero_iff_isBinaryVec {N Q : ℕ}
    (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    (∀ p : Fin N ⊕ Fin Q,
      (p2MatrixH p * p2RankOneMatrix (p2StackedVec y r)).trace = 0) ↔
      (IsBinaryVec y ∧ IsBinaryVec r) := by
  rw [Sum.forall, isBinaryVec_iff_forall_isBinaryVal, isBinaryVec_iff_forall_isBinaryVal]
  refine and_congr (forall_congr' fun n => ?_) (forall_congr' fun q => ?_)
  · rw [trace_p2MatrixH_inl_mul_stacked, sub_self_eq_zero_iff_isBinaryVal]
  · rw [trace_p2MatrixH_inr_mul_stacked, sub_self_eq_zero_iff_isBinaryVal]

/-! ### Lifted Matrix Sub-Problem, Equivalence, and Semidefinite Relaxation -/

/-- Lifted matrix objective function $\mathrm{Tr}(\bm{F}\bm{V})$ for the first sub-problem. -/
def p2Objective {N Q : ℕ} (w : Fin Q → ℝ) (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) : ℝ :=
  (p2MatrixF w * V).trace

theorem p2Objective_def {N Q : ℕ} (w : Fin Q → ℝ) (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) :
    p2Objective w V = (p2MatrixF w * V).trace := by rfl

/-- On a stacked rank-one matrix $\bm{V} = \bm{v}\bm{v}^T$, the lifted objective equals
$\sum_{q=1}^Q w_q r_q^2$. -/
theorem p2Objective_stacked {N Q : ℕ} (w : Fin Q → ℝ) (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    p2Objective w (p2RankOneMatrix (p2StackedVec y r)) = ∑ q : Fin Q, w q * (r q) ^ 2 :=
  trace_p2MatrixF_mul_stacked w y r

/-- When $\bm{r} \in \{0, 1\}^Q$ is binary, the lifted objective
$\mathrm{Tr}(\bm{F} \bm{v}\bm{v}^T)$ equals the weighted covered-zone objective
$\sum_{q=1}^Q r_q w_q$. -/
theorem p2Objective_stacked_of_isBinaryVec {N Q : ℕ}
    (w : Fin Q → ℝ) (y : Fin N → ℝ) {r : Fin Q → ℝ} (hr : IsBinaryVec r) :
    p2Objective w (p2RankOneMatrix (p2StackedVec y r)) = p1Objective w r :=
  trace_p2MatrixF_mul_stacked_of_isBinaryVec w y hr

/-- Semidefinite relaxation (SDR) feasibility predicate for the first sub-problem (dropping the
non-convex $\mathrm{rank}(\bm{V}) = 1$ constraint):
- $\mathrm{Tr}((\bm{A}_q - \bm{C}_q)\bm{V}) \ge 0$ for all $q \in \{1, \dots, Q\}$,
- $\mathrm{Tr}(\bm{H}_p \bm{V}) = 0$ for all $p \in \{1, \dots, S\}$,
- $[\bm{V}]_{S+1, S+1} = 1$,
- $\bm{V} \succeq \bm{0}$. -/
def IsP2SDRFeasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) : Prop :=
  (∀ q : Fin Q, 0 ≤ ((p2MatrixA (h_r q) θ G (h_d q) b - p2MatrixC τ σ q) * V).trace) ∧
    (∀ p : Fin N ⊕ Fin Q, (p2MatrixH p * V).trace = 0) ∧
    V (Sum.inr ()) (Sum.inr ()) = 1 ∧
    V.PosSemidef

theorem isP2SDRFeasible_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) :
    IsP2SDRFeasible h_r θ G h_d b σ τ V ↔
      (∀ q : Fin Q, 0 ≤ ((p2MatrixA (h_r q) θ G (h_d q) b - p2MatrixC τ σ q) * V).trace) ∧
        (∀ p : Fin N ⊕ Fin Q, (p2MatrixH p * V).trace = 0) ∧
        V (Sum.inr ()) (Sum.inr ()) = 1 ∧
        V.PosSemidef :=
  Iff.rfl

/-- Exact feasibility predicate for the rank-one lifted matrix sub-problem:
$\bm{V}$ satisfies all convex SDR constraints together with $\mathrm{rank}(\bm{V}) = 1$. -/
def IsP2Feasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) : Prop :=
  IsP2SDRFeasible h_r θ G h_d b σ τ V ∧ V.rank = 1

theorem isP2Feasible_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) :
    IsP2Feasible h_r θ G h_d b σ τ V ↔ IsP2SDRFeasible h_r θ G h_d b σ τ V ∧ V.rank = 1 :=
  Iff.rfl

/-- Every feasible solution to the rank-one problem is feasible for its semidefinite relaxation. -/
theorem IsP2Feasible.isP2SDRFeasible {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {θ : Fin M → ℝ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ}
    {V : Matrix (P2Index N Q) (P2Index N Q) ℝ}
    (hV : IsP2Feasible h_r θ G h_d b σ τ V) : IsP2SDRFeasible h_r θ G h_d b σ τ V :=
  hV.1

/-- Characterization of SDR feasibility for a stacked rank-one matrix
$\bm{V} = \bm{v}\bm{v}^T$ with $\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$. -/
theorem isP2SDRFeasible_p2RankOneMatrix_stacked_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    IsP2SDRFeasible h_r θ G h_d b σ τ (p2RankOneMatrix (p2StackedVec y r)) ↔
      (∀ q : Fin Q,
        τ * σ ^ 2 * r q * (∑ n : Fin N, y n) ≤
          ∑ n : Fin N, ‖channelBeamResponse (h_r q) θ G (h_d q) (b n)‖ ^ 2 * y n) ∧
        IsBinaryVec y ∧ IsBinaryVec r := by
  rw [isP2SDRFeasible_iff]
  simp only [trace_p2MatrixA_sub_p2MatrixC_mul_stacked, sub_nonneg,
    forall_trace_p2MatrixH_eq_zero_iff_isBinaryVec, p2RankOneMatrix_stacked_last,
    posSemidef_p2RankOneMatrix, and_true]

/-- Characterization of exact feasibility for a stacked rank-one matrix
$\bm{V} = \bm{v}\bm{v}^T$ with $\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$. -/
theorem isP2Feasible_p2RankOneMatrix_stacked_iff_cleared_denom {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    IsP2Feasible h_r θ G h_d b σ τ (p2RankOneMatrix (p2StackedVec y r)) ↔
      (∀ q : Fin Q,
        τ * σ ^ 2 * r q * (∑ n : Fin N, y n) ≤
          ∑ n : Fin N, ‖channelBeamResponse (h_r q) θ G (h_d q) (b n)‖ ^ 2 * y n) ∧
        IsBinaryVec y ∧ IsBinaryVec r := by
  rw [isP2Feasible_iff, isP2SDRFeasible_p2RankOneMatrix_stacked_iff,
    rank_p2RankOneMatrix_stacked]
  exact and_iff_left rfl

/-- Exact reformulation equivalence between the lifted rank-one matrix problem and the
single-timeslot initial access problem under fixed valid RIS phase shifts
$\bm{\theta} \in [0, 2\pi]^M$, nonzero noise standard deviation $\sigma \ne 0$, and at least one
active beam ($\sum_{n=1}^N y_n > 0$). -/
theorem isP2Feasible_p2RankOneMatrix_stacked_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) {θ : Fin M → ℝ} (hθ : IsValidPhaseShift θ)
    (G : Matrix (Fin M) (Fin N_a) ℂ) (h_d : Fin Q → Fin N_a → ℂ)
    (b : Fin N → Fin N_a → ℂ) {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ)
    {y : Fin N → ℝ} (hy_pos : 0 < ∑ n : Fin N, y n) (r : Fin Q → ℝ) :
    IsP2Feasible h_r θ G h_d b σ τ (p2RankOneMatrix (p2StackedVec y r)) ↔
      IsP1Feasible h_r G h_d b σ τ y r θ := by
  rw [isP2Feasible_p2RankOneMatrix_stacked_iff_cleared_denom, isP1Feasible_iff]
  have hzone :
      (∀ q : Fin Q,
        τ * σ ^ 2 * r q * (∑ n : Fin N, y n) ≤
          ∑ n : Fin N, ‖channelBeamResponse (h_r q) θ G (h_d q) (b n)‖ ^ 2 * y n) ↔
      (∀ q : Fin Q, IsZoneActivated (h_r q) θ G (h_d q) b σ τ y (r q)) := by
    refine forall_congr' fun q => ?_
    exact (isZoneActivated_iff_cleared_denom (h_r q) θ G (h_d q) b hσ τ hy_pos (r q)).symm
  rw [hzone]; tauto

/-- When $\bm{V} = \bm{v}\bm{v}^T$ with $\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$ is feasible for the
lifted matrix sub-problem, its lifted objective $\mathrm{Tr}(\bm{F}\bm{V})$ coincides with the
original objective $\sum_{q=1}^Q r_q w_q$. -/
theorem p2Objective_eq_p1Objective_of_isP2Feasible_stacked {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {θ : Fin M → ℝ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ}
    (w : Fin Q → ℝ) {y : Fin N → ℝ} {r : Fin Q → ℝ}
    (hfeas : IsP2Feasible h_r θ G h_d b σ τ (p2RankOneMatrix (p2StackedVec y r))) :
    p2Objective w (p2RankOneMatrix (p2StackedVec y r)) = p1Objective w r := by
  have hr : IsBinaryVec r :=
    ((isP2Feasible_p2RankOneMatrix_stacked_iff_cleared_denom h_r θ G h_d b σ τ y r).mp hfeas).2.2
  exact p2Objective_stacked_of_isBinaryVec w y hr

/-- Converse rank-one vector recovery: if a rank-one matrix $\bm{V} = \bm{v}\bm{v}^T$ with
$v_{S+1} = 1$ is SDR-feasible, then its extracted beam vector $y_n = v_n$ and zone vector
$r_q = v_{N+q}$ satisfy $\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$, $\bm{y} \in \{0, 1\}^N$,
$\bm{r} \in \{0, 1\}^Q$, and the cleared-denominator SNR activation inequalities for every zone
$q \in \{1, \dots, Q\}$. -/
theorem recover_p2StackedVec_of_isP2SDRFeasible {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {θ : Fin M → ℝ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {v : P2Index N Q → ℝ}
    (hV : IsP2SDRFeasible h_r θ G h_d b σ τ (p2RankOneMatrix v)) (hv : v (Sum.inr ()) = 1) :
    let y : Fin N → ℝ := fun n => v (Sum.inl (Sum.inl n))
    let r : Fin Q → ℝ := fun q => v (Sum.inl (Sum.inr q))
    v = p2StackedVec y r ∧ IsBinaryVec y ∧ IsBinaryVec r ∧
      (∀ q : Fin Q,
        τ * σ ^ 2 * r q * (∑ n : Fin N, y n) ≤
          ∑ n : Fin N, ‖channelBeamResponse (h_r q) θ G (h_d q) (b n)‖ ^ 2 * y n) := by
  intro y r
  have hv_eq : v = p2StackedVec y r := eq_p2StackedVec_of_last_eq_one hv
  rw [hv_eq] at hV
  rcases (isP2SDRFeasible_p2RankOneMatrix_stacked_iff h_r θ G h_d b σ τ y r).mp hV with
    ⟨hsnr, hy, hr⟩
  exact ⟨hv_eq, hy, hr, hsnr⟩

/-- For any binary beam vector $\bm{y} \in \{0, 1\}^N$, the zero zone-coverage stacked matrix
$\bm{V} = \bm{v}\bm{v}^T$ with $\bm{v} = [\bm{y}^T, \bm{0}^T, 1]^T$ is feasible for the
semidefinite relaxation. -/
theorem isP2SDRFeasible_zero_zones {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    {y : Fin N → ℝ} (hy : IsBinaryVec y) :
    IsP2SDRFeasible h_r θ G h_d b σ τ (p2RankOneMatrix (p2StackedVec y 0)) := by
  rw [isP2SDRFeasible_p2RankOneMatrix_stacked_iff]
  refine ⟨fun q => ?_, hy, isBinaryVec_zero⟩
  simp only [Pi.zero_apply, mul_zero, zero_mul]
  exact Finset.sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (nonneg_of_isBinaryVec hy n)

/-- For any binary beam vector $\bm{y} \in \{0, 1\}^N$, the zero zone-coverage stacked matrix
$\bm{V} = \bm{v}\bm{v}^T$ with $\bm{v} = [\bm{y}^T, \bm{0}^T, 1]^T$ is feasible for the rank-one
lifted sub-problem. -/
theorem isP2Feasible_zero_zones {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    {y : Fin N → ℝ} (hy : IsBinaryVec y) :
    IsP2Feasible h_r θ G h_d b σ τ (p2RankOneMatrix (p2StackedVec y 0)) :=
  ⟨isP2SDRFeasible_zero_zones h_r θ G h_d b σ τ hy, rank_p2RankOneMatrix_stacked y 0⟩

/-- Optimality predicate for the exact rank-one lifted matrix sub-problem. -/
def IsP2Optimal {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (w : Fin Q → ℝ) (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) : Prop :=
  IsP2Feasible h_r θ G h_d b σ τ V ∧
    ∀ V' : Matrix (P2Index N Q) (P2Index N Q) ℝ,
      IsP2Feasible h_r θ G h_d b σ τ V' → p2Objective w V' ≤ p2Objective w V

theorem isP2Optimal_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (w : Fin Q → ℝ) (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) :
    IsP2Optimal h_r θ G h_d b σ τ w V ↔
      IsP2Feasible h_r θ G h_d b σ τ V ∧
        ∀ V' : Matrix (P2Index N Q) (P2Index N Q) ℝ,
          IsP2Feasible h_r θ G h_d b σ τ V' → p2Objective w V' ≤ p2Objective w V :=
  Iff.rfl

/-- Optimality predicate for the semidefinite relaxation (SDR) of the first sub-problem
(without the rank-one constraint). -/
def IsP2SDROptimal {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (w : Fin Q → ℝ) (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) : Prop :=
  IsP2SDRFeasible h_r θ G h_d b σ τ V ∧
    ∀ V' : Matrix (P2Index N Q) (P2Index N Q) ℝ,
      IsP2SDRFeasible h_r θ G h_d b σ τ V' → p2Objective w V' ≤ p2Objective w V

theorem isP2SDROptimal_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (w : Fin Q → ℝ) (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) :
    IsP2SDROptimal h_r θ G h_d b σ τ w V ↔
      IsP2SDRFeasible h_r θ G h_d b σ τ V ∧
        ∀ V' : Matrix (P2Index N Q) (P2Index N Q) ℝ,
          IsP2SDRFeasible h_r θ G h_d b σ τ V' → p2Objective w V' ≤ p2Objective w V :=
  Iff.rfl

/-- The objective value of any optimal SDR solution $\bm{V}^\star$ upper-bounds the objective value
of every feasible rank-one solution $\bm{V}$. -/
theorem p2Objective_le_of_isP2SDROptimal {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {θ : Fin M → ℝ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ}
    {w : Fin Q → ℝ} {V_star V : Matrix (P2Index N Q) (P2Index N Q) ℝ}
    (h_opt : IsP2SDROptimal h_r θ G h_d b σ τ w V_star)
    (h_feas : IsP2Feasible h_r θ G h_d b σ τ V) :
    p2Objective w V ≤ p2Objective w V_star :=
  h_opt.2 V h_feas.isP2SDRFeasible

/-- Rank-one exactness of the semidefinite relaxation: if an optimal solution $\bm{V}^\star$ to the
problem without the rank constraint satisfies $\mathrm{rank}(\bm{V}^\star) = 1$, then
$\bm{V}^\star$ is also an optimal solution to the rank-constrained problem. -/
theorem isP2Optimal_of_isP2SDROptimal_of_rank_eq_one {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {θ : Fin M → ℝ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ}
    {w : Fin Q → ℝ} {V_star : Matrix (P2Index N Q) (P2Index N Q) ℝ}
    (h_opt : IsP2SDROptimal h_r θ G h_d b σ τ w V_star) (h_rank : V_star.rank = 1) :
    IsP2Optimal h_r θ G h_d b σ τ w V_star :=
  ⟨⟨h_opt.1, h_rank⟩, fun _ hV' => p2Objective_le_of_isP2SDROptimal h_opt hV'⟩

/-! ### Zero-Beam Spurious Solution of Literal (P2) and Nonzero-Beam Repair -/

/-- Without an active-beam constraint, the zero-beam, all-zones-covered matrix
$\bm{V} = \bm{v}\bm{v}^T$ with $\bm{v} = [\bm{0}_N^T, \bm{1}_Q^T, 1]^T$ satisfies every constraint
of the literal lifted problem (P2) for arbitrary channels, noise variance $\sigma^2$, and SNR
threshold $\tau$. -/
theorem isP2Feasible_zero_beams_all_zones {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ) :
    IsP2Feasible h_r θ G h_d b σ τ (p2RankOneMatrix (p2StackedVec 0 1)) := by
  rw [isP2Feasible_p2RankOneMatrix_stacked_iff_cleared_denom]
  refine ⟨fun q => ?_, isBinaryVec_zero, isBinaryVec_one⟩
  simp

/-- Without an active-beam constraint, whenever zone weights are nonnegative ($w_q \ge 0$), the
zero-beam, all-zones-covered matrix $\bm{V} = \bm{v}\bm{v}^T$ ($\bm{y} = \bm{0}, \bm{r} = \bm{1}$)
is globally optimal for literal (P2) with objective $\sum_{q=1}^Q w_q$, regardless of channels,
noise variance $\sigma^2$, or SNR threshold $\tau$. -/
theorem isP2Optimal_zero_beams_all_zones {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q) :
    IsP2Optimal h_r θ G h_d b σ τ w (p2RankOneMatrix (p2StackedVec 0 1)) := by
  refine ⟨isP2Feasible_zero_beams_all_zones h_r θ G h_d b σ τ, fun V' hV' => ?_⟩
  rcases hV' with ⟨hSDR, hrank⟩
  have ⟨_, _, hlast, hpsd⟩ := (isP2SDRFeasible_iff ..).mp hSDR
  rcases exists_p2StackedVec_of_posSemidef_rank_eq_one hpsd hrank hlast with ⟨y', r', rfl⟩
  have hr' : IsBinaryVec r' :=
    ((isP2Feasible_p2RankOneMatrix_stacked_iff_cleared_denom h_r θ G h_d b σ τ y' r').mp
      ⟨hSDR, hrank⟩).2.2
  rw [p2Objective_stacked_of_isBinaryVec w y' hr',
    p2Objective_stacked_of_isBinaryVec w 0 isBinaryVec_one]
  calc
    p1Objective w r' ≤ ∑ q : Fin Q, w q := p1Objective_le_sum_of_isBinaryVec hw hr'
    _ = p1Objective w 1 := by simp [p1Objective_def]

/-- Diagonal indicator vector $[\bm{1}_{1 \times N}, \bm{0}_{1 \times Q}, 0]^T \in
\mathbb{R}^{S+1}$ selecting the $N$ beam-activation coordinates. -/
def p2BeamIndicatorVec {N Q : ℕ} : P2Index N Q → ℝ
  | Sum.inl (Sum.inl _) => 1
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr () => 0

@[simp, grind =]
theorem p2BeamIndicatorVec_inl_inl {N Q : ℕ} (n : Fin N) :
    (p2BeamIndicatorVec : P2Index N Q → ℝ) (Sum.inl (Sum.inl n)) = 1 := by rfl

@[simp, grind =]
theorem p2BeamIndicatorVec_inl_inr {N Q : ℕ} (q : Fin Q) :
    (p2BeamIndicatorVec : P2Index N Q → ℝ) (Sum.inl (Sum.inr q)) = 0 := by rfl

@[simp, grind =]
theorem p2BeamIndicatorVec_inr {N Q : ℕ} (u : Unit) :
    (p2BeamIndicatorVec : P2Index N Q → ℝ) (Sum.inr u) = 0 := by rfl

/-- Diagonal active-beam counting matrix
$\bm{D} = \mathrm{diag}([\bm{1}_{1 \times N}, \bm{0}_{1 \times Q}, 0]^T) \in
\mathbb{R}^{(S+1) \times (S+1)}$, whose trace against $\bm{V} = \bm{v}\bm{v}^T$ equals
$\sum_{n=1}^N y_n^2$. -/
def p2MatrixD {N Q : ℕ} : Matrix (P2Index N Q) (P2Index N Q) ℝ :=
  Matrix.diagonal p2BeamIndicatorVec

theorem p2MatrixD_def {N Q : ℕ} :
    (p2MatrixD : Matrix (P2Index N Q) (P2Index N Q) ℝ) = Matrix.diagonal p2BeamIndicatorVec := by
  rfl

/-- Trace of the active-beam matrix $\bm{D}$ against a stacked rank-one matrix
$\bm{V} = \bm{v}\bm{v}^T$: $\mathrm{Tr}(\bm{D}\bm{V}) = \sum_{n=1}^N y_n^2$. -/
theorem trace_p2MatrixD_mul_stacked {N Q : ℕ} (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    ((p2MatrixD : Matrix (P2Index N Q) (P2Index N Q) ℝ) *
      p2RankOneMatrix (p2StackedVec y r)).trace = ∑ n : Fin N, (y n) ^ 2 := by
  rw [p2MatrixD_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, p2RankOneMatrix_apply]
  rw [sum_p2Index]
  simp [sq]

/-- For a binary beam vector $\bm{y} \in \{0, 1\}^N$, $\mathrm{Tr}(\bm{D}\bm{V}) =
\sum_{n=1}^N y_n$. -/
theorem trace_p2MatrixD_mul_stacked_of_isBinaryVec {N Q : ℕ}
    {y : Fin N → ℝ} (hy : IsBinaryVec y) (r : Fin Q → ℝ) :
    ((p2MatrixD : Matrix (P2Index N Q) (P2Index N Q) ℝ) *
      p2RankOneMatrix (p2StackedVec y r)).trace = ∑ n : Fin N, y n := by
  rw [trace_p2MatrixD_mul_stacked]
  exact Finset.sum_congr rfl fun n _ => sq_eq_self_of_isBinaryVec hy n

/-- Repaired SDR feasibility predicate for the first sub-problem adding the linear active-beam
constraint $\mathrm{Tr}(\bm{D}\bm{V}) \ge 1$ ($\sum_{n=1}^N y_n \ge 1$) omitted when clearing the
denominator of Eq. (1). -/
def IsP2RepairedSDRFeasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) : Prop :=
  IsP2SDRFeasible h_r θ G h_d b σ τ V ∧ 1 ≤ (p2MatrixD * V).trace

theorem isP2RepairedSDRFeasible_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) :
    IsP2RepairedSDRFeasible h_r θ G h_d b σ τ V ↔
      IsP2SDRFeasible h_r θ G h_d b σ τ V ∧ 1 ≤ (p2MatrixD * V).trace :=
  Iff.rfl

/-- Repaired exact rank-one feasibility predicate for the first sub-problem adding
$\mathrm{Tr}(\bm{D}\bm{V}) \ge 1$. -/
def IsP2RepairedFeasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) : Prop :=
  IsP2RepairedSDRFeasible h_r θ G h_d b σ τ V ∧ V.rank = 1

theorem isP2RepairedFeasible_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) :
    IsP2RepairedFeasible h_r θ G h_d b σ τ V ↔
      IsP2RepairedSDRFeasible h_r θ G h_d b σ τ V ∧ V.rank = 1 :=
  Iff.rfl

/-- Exact stacked equivalence between repaired (P2) and the single-timeslot initial access problem
at fixed valid RIS phase shifts $\bm{\theta} \in [0, 2\pi]^M$ and nonzero noise $\sigma \ne 0$,
without any external side condition on $\bm{y}$. -/
theorem isP2RepairedFeasible_p2RankOneMatrix_stacked_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) {θ : Fin M → ℝ} (hθ : IsValidPhaseShift θ)
    (G : Matrix (Fin M) (Fin N_a) ℂ) (h_d : Fin Q → Fin N_a → ℂ)
    (b : Fin N → Fin N_a → ℂ) {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ)
    (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    IsP2RepairedFeasible h_r θ G h_d b σ τ (p2RankOneMatrix (p2StackedVec y r)) ↔
      IsP1Feasible h_r G h_d b σ τ y r θ := by
  rw [isP2RepairedFeasible_iff, isP2RepairedSDRFeasible_iff,
    isP2SDRFeasible_p2RankOneMatrix_stacked_iff, rank_p2RankOneMatrix_stacked, isP1Feasible_iff]
  constructor
  · rintro ⟨⟨⟨hsnr, hy, hr⟩, hbeam⟩, _⟩
    rw [trace_p2MatrixD_mul_stacked_of_isBinaryVec hy r,
      one_le_sum_iff_sum_pos_of_isBinaryVec hy] at hbeam
    refine ⟨fun q => ?_, hθ, hr, hy, hbeam⟩
    exact (isZoneActivated_iff_cleared_denom (h_r q) θ G (h_d q) b hσ τ hbeam (r q)).mpr (hsnr q)
  · rintro ⟨hact, _, hr, hy, hy_pos⟩
    refine ⟨⟨⟨fun q => ?_, hy, hr⟩, ?_⟩, rfl⟩
    · exact (isZoneActivated_iff_cleared_denom (h_r q) θ G (h_d q) b hσ τ hy_pos (r q)).mp (hact q)
    · rw [trace_p2MatrixD_mul_stacked_of_isBinaryVec hy r,
        one_le_sum_iff_sum_pos_of_isBinaryVec hy]
      exact hy_pos

/-- Full matrix-level feasibility equivalence between repaired (P2) and the fixed-$\bm{\theta}$
initial access problem: an arbitrary matrix $\bm{V} \in \mathbb{R}^{(S+1) \times (S+1)}$ is
repaired-feasible if and only if $\bm{V} = \bm{v}\bm{v}^T$ for a stacked vector
$\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$ such that $(\bm{y}, \bm{r}, \bm{\theta})$ is feasible for
(P1). -/
theorem isP2RepairedFeasible_iff_exists_isP1Feasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) {θ : Fin M → ℝ} (hθ : IsValidPhaseShift θ)
    (G : Matrix (Fin M) (Fin N_a) ℂ) (h_d : Fin Q → Fin N_a → ℂ)
    (b : Fin N → Fin N_a → ℂ) {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ)
    (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) :
    IsP2RepairedFeasible h_r θ G h_d b σ τ V ↔
      ∃ (y : Fin N → ℝ) (r : Fin Q → ℝ),
        V = p2RankOneMatrix (p2StackedVec y r) ∧ IsP1Feasible h_r G h_d b σ τ y r θ := by
  constructor
  · intro hV
    rcases hV with ⟨⟨hSDR, hbeam⟩, hrank⟩
    have ⟨_, _, hlast, hpsd⟩ := (isP2SDRFeasible_iff ..).mp hSDR
    rcases exists_p2StackedVec_of_posSemidef_rank_eq_one hpsd hrank hlast with ⟨y, r, rfl⟩
    exact ⟨y, r, rfl,
      (isP2RepairedFeasible_p2RankOneMatrix_stacked_iff h_r hθ G h_d b hσ τ y r).mp
        ⟨⟨hSDR, hbeam⟩, hrank⟩⟩
  · rintro ⟨y, r, rfl, hfeas⟩
    exact (isP2RepairedFeasible_p2RankOneMatrix_stacked_iff h_r hθ G h_d b hσ τ y r).mpr hfeas

/-- Optimality predicate for the repaired exact rank-one lifted sub-problem. -/
def IsP2RepairedOptimal {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (w : Fin Q → ℝ) (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) : Prop :=
  IsP2RepairedFeasible h_r θ G h_d b σ τ V ∧
    ∀ V' : Matrix (P2Index N Q) (P2Index N Q) ℝ,
      IsP2RepairedFeasible h_r θ G h_d b σ τ V' → p2Objective w V' ≤ p2Objective w V

theorem isP2RepairedOptimal_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (w : Fin Q → ℝ) (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) :
    IsP2RepairedOptimal h_r θ G h_d b σ τ w V ↔
      IsP2RepairedFeasible h_r θ G h_d b σ τ V ∧
        ∀ V' : Matrix (P2Index N Q) (P2Index N Q) ℝ,
          IsP2RepairedFeasible h_r θ G h_d b σ τ V' → p2Objective w V' ≤ p2Objective w V :=
  Iff.rfl

/-- Optimality predicate for the repaired SDR sub-problem (without the rank-one constraint). -/
def IsP2RepairedSDROptimal {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (w : Fin Q → ℝ) (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) : Prop :=
  IsP2RepairedSDRFeasible h_r θ G h_d b σ τ V ∧
    ∀ V' : Matrix (P2Index N Q) (P2Index N Q) ℝ,
      IsP2RepairedSDRFeasible h_r θ G h_d b σ τ V' → p2Objective w V' ≤ p2Objective w V

/-- Rank-one exactness of the repaired semidefinite relaxation: if an optimal solution
$\bm{V}^\star$ to the repaired SDR problem has $\mathrm{rank}(\bm{V}^\star) = 1$, then it is
optimal for the repaired rank-constrained problem. -/
theorem isP2RepairedOptimal_of_isP2RepairedSDROptimal_of_rank_eq_one {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {θ : Fin M → ℝ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ}
    {w : Fin Q → ℝ} {V_star : Matrix (P2Index N Q) (P2Index N Q) ℝ}
    (h_opt : IsP2RepairedSDROptimal h_r θ G h_d b σ τ w V_star) (h_rank : V_star.rank = 1) :
    IsP2RepairedOptimal h_r θ G h_d b σ τ w V_star :=
  ⟨⟨h_opt.1, h_rank⟩, fun _ hV' => h_opt.2 _ hV'.1⟩

/-- Exact stacked optimality equivalence between repaired (P2) and the fixed-$\bm{\theta}$
initial access sub-problem. -/
theorem isP2RepairedOptimal_p2RankOneMatrix_stacked_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) {θ : Fin M → ℝ} (hθ : IsValidPhaseShift θ)
    (G : Matrix (Fin M) (Fin N_a) ℂ) (h_d : Fin Q → Fin N_a → ℂ)
    (b : Fin N → Fin N_a → ℂ) {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ)
    (w : Fin Q → ℝ) (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    IsP2RepairedOptimal h_r θ G h_d b σ τ w (p2RankOneMatrix (p2StackedVec y r)) ↔
      IsP1FixedThetaOptimal h_r G h_d b σ τ w y r θ := by
  rw [isP2RepairedOptimal_iff, isP1FixedThetaOptimal_iff,
    isP2RepairedFeasible_p2RankOneMatrix_stacked_iff h_r hθ G h_d b hσ τ y r]
  constructor
  · rintro ⟨hfeas, hmax⟩
    have hr : IsBinaryVec r := ((isP1Feasible_iff ..).mp hfeas).2.2.1
    refine ⟨hfeas, fun y' r' hfeas' => ?_⟩
    have hr' : IsBinaryVec r' := ((isP1Feasible_iff ..).mp hfeas').2.2.1
    have hP2' : IsP2RepairedFeasible h_r θ G h_d b σ τ (p2RankOneMatrix (p2StackedVec y' r')) :=
      (isP2RepairedFeasible_p2RankOneMatrix_stacked_iff h_r hθ G h_d b hσ τ y' r').mpr hfeas'
    have hle := hmax _ hP2'
    rw [p2Objective_stacked_of_isBinaryVec w y' hr',
      p2Objective_stacked_of_isBinaryVec w y hr] at hle
    exact hle
  · rintro ⟨hfeas, hmax⟩
    have hr : IsBinaryVec r := ((isP1Feasible_iff ..).mp hfeas).2.2.1
    refine ⟨hfeas, fun V' hV' => ?_⟩
    rcases (isP2RepairedFeasible_iff_exists_isP1Feasible h_r hθ G h_d b hσ τ V').mp hV' with
      ⟨y', r', rfl, hfeas'⟩
    have hr' : IsBinaryVec r' := ((isP1Feasible_iff ..).mp hfeas').2.2.1
    rw [p2Objective_stacked_of_isBinaryVec w y' hr',
      p2Objective_stacked_of_isBinaryVec w y hr]
    exact hmax y' r' hfeas'

/-- Full matrix-level optimality equivalence between repaired (P2) and the fixed-$\bm{\theta}$
initial access sub-problem. -/
theorem isP2RepairedOptimal_iff_exists_isP1FixedThetaOptimal {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) {θ : Fin M → ℝ} (hθ : IsValidPhaseShift θ)
    (G : Matrix (Fin M) (Fin N_a) ℂ) (h_d : Fin Q → Fin N_a → ℂ)
    (b : Fin N → Fin N_a → ℂ) {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ)
    (w : Fin Q → ℝ) (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) :
    IsP2RepairedOptimal h_r θ G h_d b σ τ w V ↔
      ∃ (y : Fin N → ℝ) (r : Fin Q → ℝ),
        V = p2RankOneMatrix (p2StackedVec y r) ∧
          IsP1FixedThetaOptimal h_r G h_d b σ τ w y r θ := by
  constructor
  · intro hOpt
    rcases (isP2RepairedFeasible_iff_exists_isP1Feasible h_r hθ G h_d b hσ τ V).mp hOpt.1 with
      ⟨y, r, rfl, _⟩
    exact ⟨y, r, rfl,
      (isP2RepairedOptimal_p2RankOneMatrix_stacked_iff h_r hθ G h_d b hσ τ w y r).mp hOpt⟩
  · rintro ⟨y, r, rfl, hOpt⟩
    exact (isP2RepairedOptimal_p2RankOneMatrix_stacked_iff h_r hθ G h_d b hσ τ w y r).mpr hOpt

/-! ### Gaussian Randomization Submatrix Extraction and Binary Thresholding -/

/-- Extraction of the upper-left $S \times S$ submatrix $\bm{V}' \in \mathbb{R}^{S \times S}$
(with $S = N + Q$) from an $(S+1) \times (S+1)$ matrix $\bm{V}$, used as the covariance matrix
for Gaussian randomization $\hat{\bm{v}}^{(i)} \sim \mathcal{N}(\bm{0}_{S \times 1}, \bm{V}')$. -/
def extractP2UpperLeft {N Q : ℕ} (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) :
    Matrix (Fin N ⊕ Fin Q) (Fin N ⊕ Fin Q) ℝ :=
  V.submatrix Sum.inl Sum.inl

theorem extractP2UpperLeft_def {N Q : ℕ} (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) :
    extractP2UpperLeft V = V.submatrix Sum.inl Sum.inl := by rfl

@[simp, grind =]
theorem extractP2UpperLeft_apply {N Q : ℕ}
    (V : Matrix (P2Index N Q) (P2Index N Q) ℝ) (p₁ p₂ : Fin N ⊕ Fin Q) :
    extractP2UpperLeft V p₁ p₂ = V (Sum.inl p₁) (Sum.inl p₂) := by rfl

/-- If $\bm{V} \succeq \bm{0}$ is positive semidefinite, then its extracted upper-left $S \times S$
submatrix $\bm{V}'$ is also positive semidefinite (and hence a valid Gaussian covariance matrix). -/
theorem posSemidef_extractP2UpperLeft {N Q : ℕ}
    {V : Matrix (P2Index N Q) (P2Index N Q) ℝ} (hV : V.PosSemidef) :
    (extractP2UpperLeft V).PosSemidef :=
  hV.submatrix Sum.inl

/-- On a stacked rank-one matrix $\bm{V} = \bm{v}\bm{v}^T$ with
$\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$, the upper-left $S \times S$ submatrix $\bm{V}'$ is the outer
product of $[\bm{y}^T, \bm{r}^T]^T$ with itself. -/
theorem extractP2UpperLeft_p2RankOneMatrix_stacked {N Q : ℕ} (y : Fin N → ℝ) (r : Fin Q → ℝ) :
    extractP2UpperLeft (p2RankOneMatrix (p2StackedVec y r)) =
      Matrix.vecMulVec (Sum.elim y r) (Sum.elim y r) := by
  ext (n₁ | q₁) (n₂ | q₂) <;> rfl

/-- Zero-threshold scalar quantization mapping negative values to $0$ and nonnegative values to
$1$. -/
noncomputable def thresholdScalar (x : ℝ) : ℝ := if x < 0 then 0 else 1

theorem thresholdScalar_def (x : ℝ) : thresholdScalar x = if x < 0 then 0 else 1 := by rfl

@[simp]
theorem thresholdScalar_of_lt_zero {x : ℝ} (hx : x < 0) : thresholdScalar x = 0 :=
  ite_eq_left hx

@[simp]
theorem thresholdScalar_of_nonneg {x : ℝ} (hx : 0 ≤ x) : thresholdScalar x = 1 :=
  ite_eq_right (not_lt.mpr hx)

/-- The thresholded value of any real scalar $x$ lies in $\{0, 1\}$. -/
theorem isBinaryVal_thresholdScalar (x : ℝ) : IsBinaryVal (thresholdScalar x) := by
  rw [thresholdScalar_def]; split_ifs
  · exact isBinaryVal_zero
  · exact isBinaryVal_one

/-- Componentwise zero-threshold quantization of a sampled vector
$\hat{\bm{v}} \in \mathbb{R}^{N+Q}$ into a pair of binary beam and zone candidate vectors
$(\hat{\bm{y}}, \hat{\bm{r}}) \in \{0, 1\}^N \times \{0, 1\}^Q$. -/
noncomputable def thresholdSampleVec {N Q : ℕ}
    (vHat : Fin N ⊕ Fin Q → ℝ) : (Fin N → ℝ) × (Fin Q → ℝ) :=
  (fun n => thresholdScalar (vHat (Sum.inl n)), fun q => thresholdScalar (vHat (Sum.inr q)))

theorem thresholdSampleVec_def {N Q : ℕ} (vHat : Fin N ⊕ Fin Q → ℝ) :
    thresholdSampleVec vHat =
      (fun n => thresholdScalar (vHat (Sum.inl n)),
       fun q => thresholdScalar (vHat (Sum.inr q))) := by rfl

@[simp, grind =]
theorem thresholdSampleVec_fst_apply {N Q : ℕ} (vHat : Fin N ⊕ Fin Q → ℝ) (n : Fin N) :
    (thresholdSampleVec vHat).1 n = thresholdScalar (vHat (Sum.inl n)) := by rfl

@[simp, grind =]
theorem thresholdSampleVec_snd_apply {N Q : ℕ} (vHat : Fin N ⊕ Fin Q → ℝ) (q : Fin Q) :
    (thresholdSampleVec vHat).2 q = thresholdScalar (vHat (Sum.inr q)) := by rfl

/-- The thresholded beam candidate vector $\hat{\bm{y}}$ is binary ($\hat{\bm{y}} \in \{0, 1\}^N$).
-/
theorem isBinaryVec_thresholdSampleVec_fst {N Q : ℕ} (vHat : Fin N ⊕ Fin Q → ℝ) :
    IsBinaryVec (thresholdSampleVec vHat).1 := by
  rw [isBinaryVec_iff_forall_isBinaryVal]
  exact fun n => isBinaryVal_thresholdScalar (vHat (Sum.inl n))

/-- The thresholded zone candidate vector $\hat{\bm{r}}$ is binary ($\hat{\bm{r}} \in \{0, 1\}^Q$).
-/
theorem isBinaryVec_thresholdSampleVec_snd {N Q : ℕ} (vHat : Fin N ⊕ Fin Q → ℝ) :
    IsBinaryVec (thresholdSampleVec vHat).2 := by
  rw [isBinaryVec_iff_forall_isBinaryVal]
  exact fun q => isBinaryVal_thresholdScalar (vHat (Sum.inr q))

/-- Every thresholded randomization sample automatically satisfies all $S = N + Q$ quadratic binary
trace constraints $\mathrm{Tr}(\bm{H}_p \bm{V}) = 0$ and achieves lifted objective value
$\mathrm{Tr}(\bm{F}\bm{V}) = \sum_{q=1}^Q \hat{r}_q w_q$. -/
theorem thresholdSampleVec_satisfies_binary_trace_and_objective {N Q : ℕ}
    (w : Fin Q → ℝ) (vHat : Fin N ⊕ Fin Q → ℝ) :
    let yHat := (thresholdSampleVec vHat).1
    let rHat := (thresholdSampleVec vHat).2
    let VHat := p2RankOneMatrix (p2StackedVec yHat rHat)
    (∀ p : Fin N ⊕ Fin Q, (p2MatrixH p * VHat).trace = 0) ∧
      p2Objective w VHat = p1Objective w rHat := by
  intro yHat rHat VHat
  refine ⟨?_, ?_⟩
  · rw [forall_trace_p2MatrixH_eq_zero_iff_isBinaryVec]
    exact ⟨isBinaryVec_thresholdSampleVec_fst vHat, isBinaryVec_thresholdSampleVec_snd vHat⟩
  · exact p2Objective_stacked_of_isBinaryVec w yHat (isBinaryVec_thresholdSampleVec_snd vHat)

end Papers.arxiv_2301_09096
