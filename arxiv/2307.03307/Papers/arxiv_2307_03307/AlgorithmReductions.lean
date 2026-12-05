module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ju, Serif Yesil, Mengyuan Sun,
   Chandra Chekuri, Edgar Solomonik, "Efficient parallel implementation of the multiplicative
   weight update method for graph-based linear programs", arXiv:2307.03307 (v1),
   https://arxiv.org/abs/2307.03307. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03307.ConvergenceBound
public import Papers.arxiv_2307_03307.DensestSubgraph
public import Papers.arxiv_2307_03307.GraphLPs

import Mathlib.Data.Nat.Log

/-!
# Optimization-to-Feasibility MWU Reductions and Graph-LP Solver Guarantees

This module formalizes the optimization-to-feasibility MWU reductions and graph-LP solver
guarantees of `arXiv:2307.03307v1` (Ju, Yesil, Sun, Chekuri, and Solomonik) under standard Lean
axioms:

1. **Pure packing LP (`max ⟨1, x⟩ : P x ≤ 1, x ≥ 0`)**:
   - Exact single-row `sminOn` and constant covering gradient `coveringGradOn = (1 / M) • 1`
     identities (`sminOn_unit_purePackingCoverMatrix`, `coveringGradOn_purePackingCoverMatrix_eq`).
   - Soundness, polynomial convergence, and binary-search `(1 - ε)`-approximation via
     `mwuOutput` (`purePacking_mwuOutput_sound`, `purePacking_mwuOutput_converge`,
     `purePacking_binarySearch_approx`).
2. **Pure covering LP (`min ⟨1, x⟩ : C x ≥ 1, x ≥ 0`)**:
   - Single-row packing embedding `pureCoveringPackMatrix`, explicit upper bound
     `pureCoveringUpperBound`, exact feasibility equivalence
     `isMixedPCFeasible_pureCoveringPackMatrix_iff`, constant packing gradient
     `packingGrad_pureCoveringPackMatrix_eq`, soundness, convergence, and binary-search
     `(1 + ε)`-approximation (`pureCovering_mwuOutput_sound`, `pureCovering_mwuOutput_converge`,
     `pureCovering_binarySearch_approx`).
3. **Densest subgraph and graph-LP instantiations**:
   - Convergence and dual-feasibility soundness of `mwuOutput` on `(D⁻¹ • O, W)`
     (`densestSubgraph_mwuOutput_sound`, `densestSubgraph_mwuOutput_converge`), binary-search
     `(1 + ε)`-approximation of `SimpleGraph.maximalDensity`
     (`densestSubgraph_binarySearch_approx`), column-positivity and solver corollaries for matching
     (`matching_mwuOutput_converge`, `matching_binarySearch_approx`), dominating set
     (`domSet_mwuOutput_converge`, `domSet_binarySearch_approx`), and vertex cover
     (`vertexCover_mwuOutput_converge`, `vertexCover_binarySearch_approx`), and graph isomorphism
     `fig1DiamondGraphEquiv : fig1DiamondGraph ≃g diamondGraphFin4`.

## Main declarations

- `Papers.arxiv_2307_03307.sminOn_unit_purePackingCoverMatrix`,
  `Papers.arxiv_2307_03307.coveringGradOn_purePackingCoverMatrix_eq`,
  `Papers.arxiv_2307_03307.purePacking_mwuOutput_sound`,
  `Papers.arxiv_2307_03307.purePacking_mwuOutput_converge`,
  `Papers.arxiv_2307_03307.purePacking_binarySearch_approx`
- `Papers.arxiv_2307_03307.pureCoveringPackMatrix`,
  `Papers.arxiv_2307_03307.pureCoveringUpperBound`,
  `Papers.arxiv_2307_03307.isMixedPCFeasible_pureCoveringPackMatrix_iff`,
  `Papers.arxiv_2307_03307.packingGrad_pureCoveringPackMatrix_eq`,
  `Papers.arxiv_2307_03307.pureCovering_mwuOutput_sound`,
  `Papers.arxiv_2307_03307.pureCovering_mwuOutput_converge`,
  `Papers.arxiv_2307_03307.pureCovering_binarySearch_approx`
- `Papers.arxiv_2307_03307.densestSubgraph_mwuOutput_sound`,
  `Papers.arxiv_2307_03307.densestSubgraph_mwuOutput_converge`,
  `Papers.arxiv_2307_03307.densestSubgraph_binarySearch_approx`,
  `Papers.arxiv_2307_03307.matching_mwuOutput_converge`,
  `Papers.arxiv_2307_03307.matching_binarySearch_approx`,
  `Papers.arxiv_2307_03307.domSet_mwuOutput_converge`,
  `Papers.arxiv_2307_03307.domSet_binarySearch_approx`,
  `Papers.arxiv_2307_03307.vertexCover_mwuOutput_converge`,
  `Papers.arxiv_2307_03307.vertexCover_binarySearch_approx`,
  `Papers.arxiv_2307_03307.fig1DiamondGraphEquiv`,
  `Papers.arxiv_2307_03307.maximalDensity_fig1DiamondGraph`

## Source correspondence

- Section 2.2 (`sample-authordraft.tex:504`, `766-771`): pure packing and pure covering
  reductions (`purePacking_*`, `pureCovering_*`).
- Section 3, Eqs. (12) and (15) (`sample-authordraft.tex:961-1033`):
  `densestSubgraph_mwuOutput_sound`, `densestSubgraph_mwuOutput_converge`,
  `densestSubgraph_binarySearch_approx`.
- Section 3 and Figure 1 (`sample-authordraft.tex:828-938`, `847-874`):
  `matching_*`, `domSet_*`, `vertexCover_*`, `fig1DiamondGraphEquiv`,
  `maximalDensity_fig1DiamondGraph`.
-/

public section

namespace Papers.arxiv_2307_03307

open SimpleGraph
open scoped BigOperators Finset Matrix

/-! ### 1. Pure Packing LP Reduction via MWU Binary Search -/

private lemma bisection_bracket_invariant
    (Pdec : ℝ → Bool) :
    ∀ (K : ℕ) (lb ub : ℝ), lb < ub → Pdec lb = true → Pdec ub = false →
      ∃ lb' ub', lb ≤ lb' ∧ lb' < ub' ∧ ub' ≤ ub ∧
        Pdec lb' = true ∧ Pdec ub' = false ∧ ub' - lb' ≤ (ub - lb) / (2 : ℝ) ^ K
  | 0, lb, ub, hlt, hlb, hub => ⟨lb, ub, le_rfl, hlt, le_rfl, hlb, hub, by norm_num⟩
  | K + 1, lb, ub, hlt, hlb, hub => by
    let mid : ℝ := (lb + ub) / 2
    by_cases hmid : Pdec mid = true
    · obtain ⟨lb', ub', h1, h2, h3, h4, h5, h6⟩ :=
        bisection_bracket_invariant Pdec K mid ub (by dsimp [mid]; linarith) hmid hub
      refine ⟨lb', ub', (by dsimp [mid]; linarith : lb ≤ mid).trans h1, h2, h3, h4, h5,
        h6.trans_eq ?_⟩
      rw [pow_succ']; dsimp [mid]; ring
    · have hmid_f : Pdec mid = false := Bool.eq_false_iff.mpr hmid
      obtain ⟨lb', ub', h1, h2, h3, h4, h5, h6⟩ :=
        bisection_bracket_invariant Pdec K lb mid (by dsimp [mid]; linarith) hlb hmid_f
      refine ⟨lb', ub', h1, h2, h3.trans (by dsimp [mid]; linarith), h4, h5, h6.trans_eq ?_⟩
      rw [pow_succ']; dsimp [mid]; ring

/-- When the covering matrix has a single row (`purePackingCoverMatrix n M`), `sminOn Finset.univ`
reduces identically to `(∑ i, x i) / M` (`η ≠ 0`). -/
theorem sminOn_unit_purePackingCoverMatrix {n : Type*} [Fintype n] {η : ℝ} (hη : η ≠ 0)
    (M : ℝ) (x : n → ℝ) :
    sminOn Finset.univ η (purePackingCoverMatrix n M *ᵥ x) = (∑ i, x i) / M := by
  have huniv : (Finset.univ : Finset Unit) = {()} := by ext u; cases u; simp
  rw [sminOn_def, huniv, ← sminOn_def, sminOn_singleton () hη]
  simp [Matrix.mulVec, dotProduct, div_eq_inv_mul, Finset.mul_sum]

/-- For the single-row pure-packing covering matrix `C = (1 / M) • 1ᵀ`, the covering gradient
`coveringGradOn Finset.univ η C (C *ᵥ x)` is the constant vector `fun _ ↦ 1 / M`. -/
theorem coveringGradOn_purePackingCoverMatrix_eq {n : Type*}
    (η M : ℝ) (z : Unit → ℝ) :
    coveringGradOn Finset.univ η (purePackingCoverMatrix n M) z = fun _ ↦ 1 / M := by
  ext i
  rw [coveringGradOn_apply]
  simp [Finset.softmax_apply]

/-- Soundness of MWU on the pure-packing feasibility embedding: scaling any returned solution `x`
by `(1 + ε)⁻¹` yields a feasible pure packing with objective at least `M / (1 + ε)`. -/
theorem purePacking_mwuOutput_sound {mP n : Type*} [Fintype mP] [Nonempty mP]
    [Fintype n] [Nonempty n] {P : Matrix mP n ℝ} (hP : ∀ j i, 0 ≤ P j i)
    (hP_col : ∀ i, ∃ j, 0 < P j i) {M ε : ℝ} (hM : 0 < M) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (useLineSearch : Bool) (T : ℕ) {x : n → ℝ}
    (hout : mwuOutput P (purePackingCoverMatrix n M) ε useLineSearch T = some x) :
    let xFeas := (1 + ε)⁻¹ • x
    IsPurePackingFeasible P xFeas ∧ M / (1 + ε) ≤ ∑ i, xFeas i := by
  dsimp only
  have hC : ∀ (k : Unit) (i : n), 0 ≤ purePackingCoverMatrix n M k i := fun _ _ ↦ by
    rw [purePackingCoverMatrix_apply]; positivity
  have hrel := mwuOutput_sound hP hP_col hC hε0 hε1 useLineSearch T hout
  rw [isMixedPCRelApprox_iff] at hrel
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hsum_ge : M ≤ ∑ i, x i := by
    have hcov := hrel.2.2 ()
    simp only [Matrix.mulVec, dotProduct, purePackingCoverMatrix_apply, one_div_mul_eq_div,
      ← Finset.sum_div, one_le_div hM] at hcov
    exact hcov
  rw [isPurePackingFeasible_iff]
  refine ⟨⟨fun i ↦ mul_nonneg (inv_nonneg.mpr h1ε_pos.le) (hrel.1 i), fun j ↦ ?_⟩, ?_⟩
  · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ h1ε_pos, mul_one]
    exact hrel.2.1 j
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr h1ε_pos.le)

/-- Polynomial-iteration convergence of MWU on the pure-packing feasibility embedding whenever
`0 < M` is achievable by some pure-packing feasible vector. -/
theorem purePacking_mwuOutput_converge {mP n : Type*} [Fintype mP] [Nonempty mP]
    [Fintype n] [Nonempty n] {P : Matrix mP n ℝ} (hP : ∀ j i, 0 ≤ P j i)
    (hP_col : ∀ i, ∃ j, 0 < P j i) {M ε : ℝ} (hM : 0 < M) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (useLineSearch : Bool) {xStar : n → ℝ} (hxStar : IsPurePackingFeasible P xStar)
    (hsum : M ≤ ∑ i, xStar i) :
    ∃ x : n → ℝ,
      mwuOutput P (purePackingCoverMatrix n M) ε useLineSearch
        (mwuConvergeBound (Fintype.card mP) 1 (Fintype.card n) ε) = some x ∧
      IsPurePackingFeasible P ((1 + ε)⁻¹ • x) ∧
      M / (1 + ε) ≤ ∑ i, ((1 + ε)⁻¹ • x) i := by
  have hC : ∀ (k : Unit) (i : n), 0 ≤ purePackingCoverMatrix n M k i := fun _ _ ↦ by
    rw [purePackingCoverMatrix_apply]; positivity
  have hfeas : IsMixedPCFeasible P (purePackingCoverMatrix n M) xStar :=
    (isMixedPCFeasible_purePackingCoverMatrix_iff hM).mpr ⟨hxStar, hsum⟩
  obtain ⟨x, hout, _⟩ := mwuTrace_iter_bound hP hP_col hC hε0 hε1 useLineSearch hfeas
  have hcard : Fintype.card Unit = 1 := Fintype.card_unit
  rw [hcard] at hout
  exact ⟨x, hout, purePacking_mwuOutput_sound hP hP_col hM hε0 hε1 useLineSearch _ hout⟩

/-- Optimization-to-feasibility binary-search reduction for pure packing: searching `M` in
`(0, purePackingUpperBound P]` via `mwuOutput` with internal tolerance `ε' = ε / 3` yields a
feasible pure packing `x` achieving `(1 - ε) * opt ≤ ∑ i, x i` whenever `0 < opt`. -/
theorem purePacking_binarySearch_approx {mP n : Type*} [Fintype mP] [Nonempty mP]
    [Fintype n] [Nonempty n] {P : Matrix mP n ℝ} (hP : ∀ j i, 0 ≤ P j i)
    (hP_col : ∀ i, ∃ j, 0 < P j i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (useLineSearch : Bool) {xOpt : n → ℝ} (hxOpt : IsPurePackingOptimal P xOpt)
    (hopt_pos : 0 < ∑ i, xOpt i) :
    let opt := ∑ i, xOpt i
    let ε' := ε / 3
    let T := mwuConvergeBound (Fintype.card mP) 1 (Fintype.card n) ε'
    ∃ M : ℝ, 0 < M ∧ M ≤ purePackingUpperBound P ∧
      ∃ xRaw : n → ℝ,
        mwuOutput P (purePackingCoverMatrix n M) ε' useLineSearch T = some xRaw ∧
        IsPurePackingFeasible P ((1 + ε')⁻¹ • xRaw) ∧
        (1 - ε) * opt ≤ ∑ i, ((1 + ε')⁻¹ • xRaw) i := by
  classical
  dsimp only
  set opt := ∑ i, xOpt i
  set ε' := ε / 3
  set T := mwuConvergeBound (Fintype.card mP) 1 (Fintype.card n) ε'
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le : ε' ≤ 1 := by dsimp only [ε']; linarith
  have hxOpt' := (isPurePackingOptimal_iff.mp hxOpt)
  have hopt_le_U : opt ≤ purePackingUpperBound P :=
    sum_le_purePackingUpperBound hP hP_col hxOpt'.1
  have hratio_ge : (1 - ε) * opt ≤ opt / (1 + ε') := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + ε')]
    have hmul : (1 - ε) * (1 + ε') ≤ 1 := by
      have : 1 - (1 - ε) * (1 + ε / 3) = (2 * ε + ε * ε) / 3 := by ring
      have hnn : 0 ≤ (2 * ε + ε * ε) / 3 := by positivity
      dsimp only [ε']; linarith
    nlinarith
  let Pdec : ℝ → Bool := fun M ↦
    if (mwuOutput P (purePackingCoverMatrix n M) ε' useLineSearch T).isSome then true else false
  by_cases hU : Pdec (purePackingUpperBound P) = true
  · have hsome :
        (mwuOutput P (purePackingCoverMatrix n (purePackingUpperBound P)) ε' useLineSearch
          T).isSome = true := by
      simpa [Pdec] using hU
    obtain ⟨xRaw, hxRaw⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hx_feas, hsum_ge⟩ := purePacking_mwuOutput_sound hP hP_col
      (hopt_pos.trans_le hopt_le_U) hε'_pos hε'_le useLineSearch T hxRaw
    exact ⟨purePackingUpperBound P, hopt_pos.trans_le hopt_le_U, le_rfl, xRaw, hxRaw, hx_feas,
      hratio_ge.trans ((div_le_div_of_nonneg_right hopt_le_U (by positivity)).trans hsum_ge)⟩
  · have hPdec_ub : Pdec (purePackingUpperBound P) = false := Bool.eq_false_iff.mpr hU
    have hPdec_lb : Pdec (opt / 2) = true := by
      obtain ⟨xRaw, hxRaw, _⟩ := purePacking_mwuOutput_converge hP hP_col
        (by positivity : 0 < opt / 2) hε'_pos hε'_le useLineSearch hxOpt'.1
        (by dsimp only [opt]; linarith)
      change (if (mwuOutput P (purePackingCoverMatrix n (opt / 2)) ε' useLineSearch
        T).isSome = true then true else false) = true
      rw [show T = mwuConvergeBound (Fintype.card mP) 1 (Fintype.card n) ε' from rfl, hxRaw]
      simp
    have hlt_lu : opt / 2 < purePackingUpperBound P := by linarith
    let K : ℕ := Nat.clog 2 ⌈(purePackingUpperBound P - opt / 2) / (ε' * opt)⌉₊
    obtain ⟨lb', ub', h1, h2, h3, h4, h5, h6⟩ :=
      bisection_bracket_invariant Pdec K (opt / 2) (purePackingUpperBound P) hlt_lu
        hPdec_lb hPdec_ub
    have hopt_lt_ub : opt < ub' := by
      by_contra hle
      have hub_le : ub' ≤ opt := not_lt.mp hle
      have hub_pos : 0 < ub' := (by positivity : 0 < opt / 2).trans (h1.trans_lt h2)
      obtain ⟨xRaw, hxRaw, _⟩ := purePacking_mwuOutput_converge hP hP_col hub_pos
        hε'_pos hε'_le useLineSearch hxOpt'.1 hub_le
      have htrue : Pdec ub' = true := by
        change (if (mwuOutput P (purePackingCoverMatrix n ub') ε' useLineSearch
          T).isSome = true then true else false) = true
        rw [show T = mwuConvergeBound (Fintype.card mP) 1 (Fintype.card n) ε' from rfl, hxRaw]
        simp
      rw [htrue] at h5
      cases h5
    have hK_nat : ⌈(purePackingUpperBound P - opt / 2) / (ε' * opt)⌉₊ ≤ 2 ^ K :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
    have hK_real : (purePackingUpperBound P - opt / 2) / (ε' * opt) ≤ (2 : ℝ) ^ K :=
      (Nat.le_ceil _).trans (by exact_mod_cast hK_nat)
    have hwidth : (purePackingUpperBound P - opt / 2) / (2 : ℝ) ^ K ≤ ε' * opt := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K), mul_comm]
      exact (div_le_iff₀ (mul_pos hε'_pos hopt_pos)).mp hK_real
    have hlb_ge : (1 - ε') * opt ≤ lb' := by nlinarith
    have hsome :
        (mwuOutput P (purePackingCoverMatrix n lb') ε' useLineSearch T).isSome = true := by
      simpa [Pdec] using h4
    obtain ⟨xRaw, hxRaw⟩ := Option.isSome_iff_exists.mp hsome
    have hlb_pos : 0 < lb' := (by positivity : 0 < opt / 2).trans_le h1
    obtain ⟨hx_feas, hsum_ge⟩ := purePacking_mwuOutput_sound hP hP_col hlb_pos
      hε'_pos hε'_le useLineSearch T hxRaw
    have happrox : (1 - ε) * opt ≤ lb' / (1 + ε') := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + ε')]
      have h13 : (1 - ε) * (1 + ε') ≤ 1 - ε' := by
        have : (1 - ε') - (1 - ε) * (1 + ε / 3) = (ε + ε * ε) / 3 := by ring
        have hnn : 0 ≤ (ε + ε * ε) / 3 := by positivity
        dsimp only [ε']; linarith
      nlinarith
    exact ⟨lb', hlb_pos, h2.le.trans h3, xRaw, hxRaw, hx_feas, happrox.trans hsum_ge⟩

/-! ### 2. Pure Covering LP Reduction via MWU Binary Search -/

/-- Single-row packing matrix `(1 / M) • 1ᵀ` embedding a pure covering target value `M` as a single
packing constraint `(1 / M) * ∑ i, x i ≤ 1`. -/
noncomputable def pureCoveringPackMatrix (n : Type*) (M : ℝ) : Matrix Unit n ℝ :=
  Matrix.of fun _ _ ↦ 1 / M

@[simp]
lemma pureCoveringPackMatrix_apply (n : Type*) (M : ℝ) (u : Unit) (i : n) :
    pureCoveringPackMatrix n M u i = 1 / M := by rfl

/-- For `0 < M`, `IsMixedPCFeasible (pureCoveringPackMatrix n M) C x` holds iff `x` is
pure-covering feasible and satisfies `∑ i, x i ≤ M`. -/
theorem isMixedPCFeasible_pureCoveringPackMatrix_iff {mC n : Type*} [Fintype n]
    {C : Matrix mC n ℝ} {M : ℝ} (hM : 0 < M) {x : n → ℝ} :
    IsMixedPCFeasible (pureCoveringPackMatrix n M) C x ↔
      IsPureCoveringFeasible C x ∧ ∑ i, x i ≤ M := by
  simp only [isMixedPCFeasible_iff, isPureCoveringFeasible_iff, Matrix.mulVec, dotProduct,
    pureCoveringPackMatrix_apply, one_div_mul_eq_div, ← Finset.sum_div]
  constructor
  · rintro ⟨hx, hP, hC⟩
    exact ⟨⟨hx, hC⟩, (div_le_one hM).mp (hP ())⟩
  · rintro ⟨⟨hx, hC⟩, hsum⟩
    exact ⟨hx, fun _ ↦ (div_le_one hM).mpr hsum, hC⟩

/-- For the single-row pure-covering packing matrix `P = (1 / M) • 1ᵀ`, `smax η (P *ᵥ x)` reduces
identically to `(∑ i, x i) / M` (`η ≠ 0`), and `packingGrad` is the constant vector
`fun _ ↦ 1 / M`. -/
theorem packingGrad_pureCoveringPackMatrix_eq {n : Type*} [Fintype n] {η : ℝ} (hη : η ≠ 0)
    (M : ℝ) (x : n → ℝ) (y : Unit → ℝ) :
    smax η (pureCoveringPackMatrix n M *ᵥ x) = (∑ i, x i) / M ∧
      packingGrad η (pureCoveringPackMatrix n M) y = fun _ ↦ 1 / M := by
  constructor
  · have huniv : (Finset.univ : Finset Unit) = {()} := by ext u; cases u; simp
    rw [smax_def, huniv, smaxOn_singleton () hη]
    simp [Matrix.mulVec, dotProduct, div_eq_inv_mul, Finset.mul_sum]
  · ext i
    rw [packingGrad_apply]
    simp [Finset.softmax_apply]

/-- Explicit upper bound `∑ i, max_{k : C_{k,i} > 0} (1 / C_{k,i})` on the minimum covering
objective whenever every row of `C` has a positive entry. -/
noncomputable def pureCoveringUpperBound {mC n : Type*} [Fintype mC] [Fintype n]
    (C : Matrix mC n ℝ) : ℝ :=
  ∑ i : n,
    if h : (Finset.univ.filter fun k : mC ↦ 0 < C k i).Nonempty then
      (Finset.univ.filter fun k : mC ↦ 0 < C k i).sup' h fun k ↦ 1 / C k i
    else 0

lemma pureCoveringUpperBound_def {mC n : Type*} [Fintype mC] [Fintype n] (C : Matrix mC n ℝ) :
    pureCoveringUpperBound C =
      ∑ i : n,
        if h : (Finset.univ.filter fun k : mC ↦ 0 < C k i).Nonempty then
          (Finset.univ.filter fun k : mC ↦ 0 < C k i).sup' h fun k ↦ 1 / C k i
        else 0 := by rfl

private lemma exists_isPureCoveringFeasible_le_pureCoveringUpperBound {mC n : Type*}
    [Fintype mC] [Fintype n] {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i)
    (hC_row : ∀ k, ∃ i, 0 < C k i) :
    ∃ x : n → ℝ, IsPureCoveringFeasible C x ∧ (∑ i, x i) = pureCoveringUpperBound C := by
  let x : n → ℝ := fun i ↦
    if h : (Finset.univ.filter fun k : mC ↦ 0 < C k i).Nonempty then
      (Finset.univ.filter fun k : mC ↦ 0 < C k i).sup' h fun k ↦ 1 / C k i
    else 0
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by
    dsimp only [x]
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      exact (div_pos one_pos (Finset.mem_filter.mp hk).2).le.trans
        (Finset.le_sup' (fun r ↦ 1 / C r i) hk)
    · exact le_rfl
  rw [pureCoveringUpperBound_def]
  refine ⟨x, isPureCoveringFeasible_iff.mpr ⟨hx_nn, fun k ↦ ?_⟩, rfl⟩
  obtain ⟨i₀, hi₀⟩ := hC_row k
  have hmem : k ∈ Finset.univ.filter fun r : mC ↦ 0 < C r i₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hi₀⟩
  have hne : (Finset.univ.filter fun r : mC ↦ 0 < C r i₀).Nonempty := ⟨k, hmem⟩
  have hxi : 1 / C k i₀ ≤ x i₀ := by
    dsimp only [x]
    simp only [hne, ↓reduceDIte]
    exact Finset.le_sup' (fun r ↦ 1 / C r i₀) hmem
  have hprod : 1 ≤ C k i₀ * x i₀ := by
    have h1 : 1 = C k i₀ * (1 / C k i₀) := by field_simp [hi₀.ne']
    exact h1.trans_le (mul_le_mul_of_nonneg_left hxi (hC k i₀))
  exact hprod.trans (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hC k i) (hx_nn i))
    (Finset.mem_univ i₀))

/-- Soundness of MWU on the pure-covering feasibility embedding: any returned solution `x` is
pure-covering feasible with objective at most `(1 + ε) * M`. -/
theorem pureCovering_mwuOutput_sound {mC n : Type*} [Fintype mC] [DecidableEq mC] [Fintype n]
    [Nonempty n] {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i) {M ε : ℝ} (hM : 0 < M)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool) (T : ℕ) {x : n → ℝ}
    (hout : mwuOutput (pureCoveringPackMatrix n M) C ε useLineSearch T = some x) :
    IsPureCoveringFeasible C x ∧ (∑ i, x i) ≤ (1 + ε) * M := by
  have hP : ∀ (j : Unit) (i : n), 0 ≤ pureCoveringPackMatrix n M j i := fun _ _ ↦ by
    rw [pureCoveringPackMatrix_apply]; positivity
  have hP_col : ∀ i : n, ∃ j : Unit, 0 < pureCoveringPackMatrix n M j i := fun _ ↦
    ⟨(), by rw [pureCoveringPackMatrix_apply]; positivity⟩
  have hrel := mwuOutput_sound hP hP_col hC hε0 hε1 useLineSearch T hout
  rw [isMixedPCRelApprox_iff] at hrel
  rw [isPureCoveringFeasible_iff]
  refine ⟨⟨hrel.1, hrel.2.2⟩, ?_⟩
  have hp := hrel.2.1 ()
  simp only [Matrix.mulVec, dotProduct, pureCoveringPackMatrix_apply, one_div_mul_eq_div,
    ← Finset.sum_div, div_le_iff₀ hM] at hp
  exact hp

/-- Polynomial-iteration convergence of MWU on the pure-covering feasibility embedding whenever
`0 < M` upper-bounds a pure-covering feasible vector. -/
theorem pureCovering_mwuOutput_converge {mC n : Type*} [Fintype mC] [DecidableEq mC] [Fintype n]
    [Nonempty n] {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i) {M ε : ℝ} (hM : 0 < M)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool)
    {xStar : n → ℝ} (hxStar : IsPureCoveringFeasible C xStar) (hsum : (∑ i, xStar i) ≤ M) :
    ∃ x : n → ℝ,
      mwuOutput (pureCoveringPackMatrix n M) C ε useLineSearch
        (mwuConvergeBound 1 (Fintype.card mC) (Fintype.card n) ε) = some x ∧
      IsPureCoveringFeasible C x ∧ (∑ i, x i) ≤ (1 + ε) * M := by
  have hP : ∀ (j : Unit) (i : n), 0 ≤ pureCoveringPackMatrix n M j i := fun _ _ ↦ by
    rw [pureCoveringPackMatrix_apply]; positivity
  have hP_col : ∀ i : n, ∃ j : Unit, 0 < pureCoveringPackMatrix n M j i := fun _ ↦
    ⟨(), by rw [pureCoveringPackMatrix_apply]; positivity⟩
  have hfeas : IsMixedPCFeasible (pureCoveringPackMatrix n M) C xStar :=
    (isMixedPCFeasible_pureCoveringPackMatrix_iff hM).mpr ⟨hxStar, hsum⟩
  obtain ⟨x, hout, _⟩ := mwuTrace_iter_bound hP hP_col hC hε0 hε1 useLineSearch hfeas
  have hcard : Fintype.card Unit = 1 := Fintype.card_unit
  rw [hcard] at hout
  exact ⟨x, hout, pureCovering_mwuOutput_sound hC hM hε0 hε1 useLineSearch _ hout⟩

/-- Optimization-to-feasibility binary-search reduction for pure covering: searching `M` in
`(0, pureCoveringUpperBound C]` via `mwuOutput` with internal tolerance `ε' = ε / 3` yields a
feasible pure covering `x` achieving `∑ i, x i ≤ (1 + ε) * opt` whenever `0 < opt`. -/
theorem pureCovering_binarySearch_approx {mC n : Type*} [Fintype mC] [DecidableEq mC] [Fintype n]
    [Nonempty n] {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i) (hC_row : ∀ k, ∃ i, 0 < C k i)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool)
    {xOpt : n → ℝ} (hxOpt : IsPureCoveringOptimal C xOpt) (hopt_pos : 0 < ∑ i, xOpt i) :
    let opt := ∑ i, xOpt i
    let ε' := ε / 3
    let T := mwuConvergeBound 1 (Fintype.card mC) (Fintype.card n) ε'
    ∃ M : ℝ, 0 < M ∧ M ≤ pureCoveringUpperBound C ∧
      ∃ x : n → ℝ,
        mwuOutput (pureCoveringPackMatrix n M) C ε' useLineSearch T = some x ∧
        IsPureCoveringFeasible C x ∧
        (∑ i, x i) ≤ (1 + ε) * opt := by
  classical
  dsimp only
  set opt := ∑ i, xOpt i
  set ε' := ε / 3
  set T := mwuConvergeBound 1 (Fintype.card mC) (Fintype.card n) ε'
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le : ε' ≤ 1 := by dsimp only [ε']; linarith
  have hxOpt' := isPureCoveringOptimal_iff.mp hxOpt
  obtain ⟨xUb, hxUb_feas, hxUb_sum⟩ :=
    exists_isPureCoveringFeasible_le_pureCoveringUpperBound hC hC_row
  have hopt_le_U : opt ≤ pureCoveringUpperBound C := hxUb_sum ▸ hxOpt'.2 xUb hxUb_feas
  let L : ℝ := opt / (2 * (1 + ε'))
  have hL_pos : 0 < L := by positivity
  have hL_lt_opt : L < opt := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (1 + ε'))]
    nlinarith
  let Pdec_infeas : ℝ → Bool := fun M ↦
    !(mwuOutput (pureCoveringPackMatrix n M) C ε' useLineSearch T).isSome
  have hL_infeas : Pdec_infeas L = true := by
    by_contra hfalse
    have hsome :
        (mwuOutput (pureCoveringPackMatrix n L) C ε' useLineSearch T).isSome = true := by
      dsimp only [Pdec_infeas] at hfalse
      cases hopt : mwuOutput (pureCoveringPackMatrix n L) C ε' useLineSearch T
      · simp [hopt] at hfalse
      · simp
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hx_feas, hsum_le⟩ :=
      pureCovering_mwuOutput_sound hC hL_pos hε'_pos hε'_le useLineSearch T hx
    have hopt_le : opt ≤ ∑ i, x i := hxOpt'.2 x hx_feas
    have hle : opt ≤ (1 + ε') * L := hopt_le.trans hsum_le
    have hhalf : (1 + ε') * L = opt / 2 := by dsimp only [L]; field_simp
    linarith
  have hU_feas : Pdec_infeas (pureCoveringUpperBound C) = false := by
    obtain ⟨x, hx, _⟩ := pureCovering_mwuOutput_converge hC (hopt_pos.trans_le hopt_le_U)
      hε'_pos hε'_le useLineSearch hxOpt'.1 hopt_le_U
    dsimp only [Pdec_infeas]
    rw [show T = mwuConvergeBound 1 (Fintype.card mC) (Fintype.card n) ε' from rfl, hx]
    rfl
  let K : ℕ := Nat.clog 2 ⌈(pureCoveringUpperBound C - L) / (ε' * opt)⌉₊
  obtain ⟨lb', ub', h1, h2, h3, h4, h5, h6⟩ :=
    bisection_bracket_invariant Pdec_infeas K L (pureCoveringUpperBound C)
      (hL_lt_opt.trans_le hopt_le_U) hL_infeas hU_feas
  have hlb_pos : 0 < lb' := hL_pos.trans_le h1
  have hub_pos : 0 < ub' := hlb_pos.trans h2
  have hlb_lt_opt : lb' < opt := by
    by_contra hge
    have hopt_le_lb : opt ≤ lb' := not_lt.mp hge
    obtain ⟨x, hx, _⟩ := pureCovering_mwuOutput_converge hC hlb_pos
      hε'_pos hε'_le useLineSearch hxOpt'.1 hopt_le_lb
    have hfalse : Pdec_infeas lb' = false := by
      dsimp only [Pdec_infeas]
      rw [show T = mwuConvergeBound 1 (Fintype.card mC) (Fintype.card n) ε' from rfl, hx]
      rfl
    rw [hfalse] at h4
    cases h4
  have hK_nat : ⌈(pureCoveringUpperBound C - L) / (ε' * opt)⌉₊ ≤ 2 ^ K :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have hK_real : (pureCoveringUpperBound C - L) / (ε' * opt) ≤ (2 : ℝ) ^ K :=
    (Nat.le_ceil _).trans (by exact_mod_cast hK_nat)
  have hwidth : (pureCoveringUpperBound C - L) / (2 : ℝ) ^ K ≤ ε' * opt := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K), mul_comm]
    exact (div_le_iff₀ (mul_pos hε'_pos hopt_pos)).mp hK_real
  have hub_le : ub' ≤ (1 + ε') * opt := by nlinarith
  have hsome :
      (mwuOutput (pureCoveringPackMatrix n ub') C ε' useLineSearch T).isSome = true := by
    simpa [Pdec_infeas] using h5
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hx_feas, hsum_le⟩ :=
    pureCovering_mwuOutput_sound hC hub_pos hε'_pos hε'_le useLineSearch T hx
  have hsq_le : (1 + ε') * ((1 + ε') * opt) ≤ (1 + ε) * opt := by
    have hmul : (1 + ε') * (1 + ε') ≤ 1 + ε := by
      have : (1 + ε) - (1 + ε / 3) * (1 + ε / 3) = (3 * ε - ε * ε) / 9 := by ring
      have hnn : 0 ≤ (3 * ε - ε * ε) / 9 := by nlinarith
      dsimp only [ε']; linarith
    nlinarith
  exact ⟨ub', hub_pos, h3, x, hx, hx_feas, hsum_le.trans ((mul_le_mul_of_nonneg_left hub_le
    (by positivity)).trans hsq_le)⟩

/-! ### 3. Densest Subgraph and Graph-LP Solver Guarantees -/

private lemma exists_pos_scaled_vertexEdgePairMatrix {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r c : G.edgeSet → V) {D : ℝ} (hD : 0 < D) :
    ∀ p : G.edgeSet × Fin 2,
      ∃ u : V, 0 < (D⁻¹ • vertexEdgePairMatrix G r c) u p := by
  rintro ⟨e, b⟩
  fin_cases b
  · exact ⟨r e, by simp [vertexEdgePairMatrix_apply_zero, inv_pos.mpr hD]⟩
  · exact ⟨c e, by simp [vertexEdgePairMatrix_apply_one, inv_pos.mpr hD]⟩

private lemma nonneg_scaled_vertexEdgePairMatrix {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r c : G.edgeSet → V) {D : ℝ} (hD : 0 < D) :
    ∀ (u : V) (p : G.edgeSet × Fin 2), 0 ≤ (D⁻¹ • vertexEdgePairMatrix G r c) u p := by
  intro u ⟨e, b⟩
  fin_cases b
  · dsimp only [Matrix.smul_apply, smul_eq_mul]
    rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, vertexEdgePairMatrix_apply_zero]
    split_ifs <;> positivity
  · dsimp only [Matrix.smul_apply, smul_eq_mul]
    rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, vertexEdgePairMatrix_apply_one]
    split_ifs <;> positivity

private lemma nonneg_interweavedIdentity {E : Type*} [DecidableEq E] :
    ∀ (e : E) (p : E × Fin 2), 0 ≤ interweavedIdentity E e p := by
  intro e ⟨e', b⟩
  rw [interweavedIdentity_apply]
  split_ifs <;> norm_num

private lemma maximalDensity_pos_of_nonempty_edgeSet {V : Type*} [Finite V]
    (G : SimpleGraph V) [Nonempty G.edgeSet] :
    (1 / 2 : ℝ) ≤ G.maximalDensity := by
  classical
  obtain ⟨⟨e, he⟩⟩ := ‹Nonempty G.edgeSet›
  induction e using Sym2.ind with | _ u w =>
  have hadj : G.Adj u w := he
  have hne : u ≠ w := G.ne_of_adj hadj
  let S : Finset V := {u, w}
  have hS : S.Nonempty := ⟨u, by simp [S]⟩
  have hcard : (S.card : ℝ) = 2 := by simp [S, hne]
  have hedge : s(⟨u, by simp [S]⟩, ⟨w, by simp [S]⟩) ∈ (G.induce (S : Set V)).edgeSet := hadj
  have hncard : 1 ≤ (G.induce (S : Set V)).edgeSet.ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hedge⟩)
  have hle := G.ncard_edgeSet_induce_div_le_maximalDensity hS
  rw [hcard] at hle
  have h1 : (1 / 2 : ℝ) ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / 2 := by
    have : (1 : ℝ) ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℝ) := by exact_mod_cast hncard
    linarith
  exact h1.trans hle

private lemma maximalDensity_le_card_edgeSet {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.maximalDensity ≤ (Fintype.card G.edgeSet : ℝ) := by
  classical
  rw [SimpleGraph.maximalDensity_le_iff (Nat.cast_nonneg _)]
  intro S hS
  have hSpos : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have himg : Sym2.map Subtype.val '' (G.induce (S : Set V)).edgeSet ⊆ G.edgeSet := by
    rintro e ⟨e', he', rfl⟩
    induction e' using Sym2.ind with | _ a b => exact he'
  have hle_card :
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ (Fintype.card G.edgeSet : ℝ) := by
    have hnc : (G.induce (S : Set V)).edgeSet.ncard ≤ G.edgeSet.ncard := by
      have h1 := Set.ncard_image_of_injective (G.induce (S : Set V)).edgeSet
        (Sym2.map.injective Subtype.val_injective)
      rw [← h1]
      exact Set.ncard_le_ncard himg (Set.toFinite _)
    have hcard_eq : G.edgeSet.ncard = Fintype.card G.edgeSet := by
      conv_lhs => rw [← Set.coe_toFinset G.edgeSet, Set.ncard_coe_finset]
      exact Set.toFinset_card G.edgeSet
    exact_mod_cast hnc.trans_eq hcard_eq
  rw [div_le_iff₀ (zero_lt_one.trans_le hSpos)]
  exact hle_card.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hSpos)

/-- Soundness of MWU on the densest-subgraph `(D⁻¹ • O, W)` formulation: any returned vector `w`
is feasible for `(O w ≤ (1 + ε) D, W w ≥ 1, w ≥ 0)` and witnesses `G.maximalDensity ≤ (1 + ε) * D`.
-/
theorem densestSubgraph_mwuOutput_sound {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty G.edgeSet] {r c : G.edgeSet → V}
    (hrc : ∀ e : G.edgeSet, (e : Sym2 V) = s(r e, c e)) {D ε : ℝ} (hD : 0 < D)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool) (T : ℕ) {w : G.edgeSet × Fin 2 → ℝ}
    (hout : mwuOutput (D⁻¹ • vertexEdgePairMatrix G r c) (interweavedIdentity G.edgeSet)
      ε useLineSearch T = some w) :
    (∀ p, 0 ≤ w p) ∧ (∀ e : G.edgeSet, 1 ≤ (interweavedIdentity G.edgeSet *ᵥ w) e) ∧
      (∀ u : V, (vertexEdgePairMatrix G r c *ᵥ w) u ≤ (1 + ε) * D) ∧
      G.maximalDensity ≤ (1 + ε) * D := by
  have hrel := mwuOutput_sound (nonneg_scaled_vertexEdgePairMatrix G r c hD)
    (exists_pos_scaled_vertexEdgePairMatrix G r c hD) nonneg_interweavedIdentity
    hε0 hε1 useLineSearch T hout
  rw [isMixedPCRelApprox_iff] at hrel
  have hO : ∀ u : V, (vertexEdgePairMatrix G r c *ᵥ w) u ≤ (1 + ε) * D := fun u ↦ by
    have hu := hrel.2.1 u
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hD] at hu
    linarith
  have hdual : ∃ z : V → G.edgeSet → ℝ, IsDualDSFeasible G ((1 + ε) * D) z :=
    (densestLinalg_feasible_iff_dualDS hrc).mp ⟨w, hrel.1, hrel.2.2, hO⟩
  obtain ⟨z, hz⟩ := hdual
  exact ⟨hrel.1, hrel.2.2, hO, maximalDensity_le_of_isDualDSFeasible hz⟩

/-- Polynomial-iteration convergence of MWU on the densest-subgraph `(D⁻¹ • O, W)` formulation
whenever `G.maximalDensity ≤ D` and `0 < D`. -/
theorem densestSubgraph_mwuOutput_converge {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty G.edgeSet] {r c : G.edgeSet → V}
    (hrc : ∀ e : G.edgeSet, (e : Sym2 V) = s(r e, c e)) {D ε : ℝ} (hD : 0 < D)
    (hD_ge : G.maximalDensity ≤ D) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool) :
    ∃ w : G.edgeSet × Fin 2 → ℝ,
      mwuOutput (D⁻¹ • vertexEdgePairMatrix G r c) (interweavedIdentity G.edgeSet)
        ε useLineSearch (mwuConvergeBound (Fintype.card V) (Fintype.card G.edgeSet)
          (2 * Fintype.card G.edgeSet) ε) = some w ∧
      (∀ p, 0 ≤ w p) ∧ (∀ e : G.edgeSet, 1 ≤ (interweavedIdentity G.edgeSet *ᵥ w) e) ∧
      ∀ u : V, (vertexEdgePairMatrix G r c *ᵥ w) u ≤ (1 + ε) * D := by
  obtain ⟨wStar, hwStar⟩ :=
    (exists_isMixedPCFeasible_densest_iff_maximalDensity_le hrc hD).mpr hD_ge
  obtain ⟨w, hout, _⟩ := mwuTrace_iter_bound (nonneg_scaled_vertexEdgePairMatrix G r c hD)
    (exists_pos_scaled_vertexEdgePairMatrix G r c hD) nonneg_interweavedIdentity
    hε0 hε1 useLineSearch hwStar
  have hcard : Fintype.card (G.edgeSet × Fin 2) = 2 * Fintype.card G.edgeSet := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  rw [hcard] at hout
  obtain ⟨h1, h2, h3, -⟩ :=
    densestSubgraph_mwuOutput_sound hrc hD hε0 hε1 useLineSearch _ hout
  exact ⟨w, hout, h1, h2, h3⟩

/-- Binary-search `(1 + ε)`-approximation for `SimpleGraph.maximalDensity`: searching
`D ∈ (0, #G.edgeSet]` via `mwuOutput` with internal tolerance `ε' = ε / 3` returns `0 < D` and
dual witness `w` certifying `G.maximalDensity ≤ (1 + ε') * D ≤ (1 + ε) * G.maximalDensity`. -/
theorem densestSubgraph_binarySearch_approx {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty G.edgeSet] {r c : G.edgeSet → V}
    (hrc : ∀ e : G.edgeSet, (e : Sym2 V) = s(r e, c e)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (useLineSearch : Bool) :
    let ε' := ε / 3
    let T := mwuConvergeBound (Fintype.card V) (Fintype.card G.edgeSet)
      (2 * Fintype.card G.edgeSet) ε'
    ∃ D : ℝ, 0 < D ∧ D ≤ (Fintype.card G.edgeSet : ℝ) ∧
      ∃ w : G.edgeSet × Fin 2 → ℝ,
        mwuOutput (D⁻¹ • vertexEdgePairMatrix G r c) (interweavedIdentity G.edgeSet)
          ε' useLineSearch T = some w ∧
        (∀ p, 0 ≤ w p) ∧ (∀ e : G.edgeSet, 1 ≤ (interweavedIdentity G.edgeSet *ᵥ w) e) ∧
        (∀ u : V, (vertexEdgePairMatrix G r c *ᵥ w) u ≤ (1 + ε') * D) ∧
        G.maximalDensity ≤ (1 + ε') * D ∧
        (1 + ε') * D ≤ (1 + ε) * G.maximalDensity := by
  classical
  dsimp only
  set ε' := ε / 3
  set T := mwuConvergeBound (Fintype.card V) (Fintype.card G.edgeSet)
    (2 * Fintype.card G.edgeSet) ε'
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le : ε' ≤ 1 := by dsimp only [ε']; linarith
  have hopt_pos : 0 < G.maximalDensity := by linarith [maximalDensity_pos_of_nonempty_edgeSet G]
  have hopt_le_U : G.maximalDensity ≤ (Fintype.card G.edgeSet : ℝ) :=
    maximalDensity_le_card_edgeSet G
  let L : ℝ := G.maximalDensity / (2 * (1 + ε'))
  have hL_pos : 0 < L := by positivity
  have hL_lt_opt : L < G.maximalDensity := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (1 + ε'))]
    nlinarith
  let Pdec_infeas : ℝ → Bool := fun D ↦
    !(mwuOutput (D⁻¹ • vertexEdgePairMatrix G r c) (interweavedIdentity G.edgeSet)
      ε' useLineSearch T).isSome
  have hL_infeas : Pdec_infeas L = true := by
    by_contra hfalse
    have hsome :
        (mwuOutput (L⁻¹ • vertexEdgePairMatrix G r c) (interweavedIdentity G.edgeSet)
          ε' useLineSearch T).isSome = true := by
      dsimp only [Pdec_infeas] at hfalse
      cases hopt : mwuOutput (L⁻¹ • vertexEdgePairMatrix G r c) (interweavedIdentity G.edgeSet)
        ε' useLineSearch T
      · simp [hopt] at hfalse
      · simp
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨-, -, -, hmax_le⟩ :=
      densestSubgraph_mwuOutput_sound hrc hL_pos hε'_pos hε'_le useLineSearch T hw
    have hhalf : (1 + ε') * L = G.maximalDensity / 2 := by dsimp only [L]; field_simp
    linarith
  have hU_feas : Pdec_infeas (Fintype.card G.edgeSet : ℝ) = false := by
    obtain ⟨w, hw, _⟩ := densestSubgraph_mwuOutput_converge hrc (hopt_pos.trans_le hopt_le_U)
      hopt_le_U hε'_pos hε'_le useLineSearch
    dsimp only [Pdec_infeas]
    rw [show T = mwuConvergeBound (Fintype.card V) (Fintype.card G.edgeSet)
      (2 * Fintype.card G.edgeSet) ε' from rfl, hw]
    rfl
  let K : ℕ := Nat.clog 2 ⌈((Fintype.card G.edgeSet : ℝ) - L) / (ε' * G.maximalDensity)⌉₊
  obtain ⟨lb', ub', h1, h2, h3, h4, h5, h6⟩ :=
    bisection_bracket_invariant Pdec_infeas K L (Fintype.card G.edgeSet : ℝ)
      (hL_lt_opt.trans_le hopt_le_U) hL_infeas hU_feas
  have hlb_pos : 0 < lb' := hL_pos.trans_le h1
  have hub_pos : 0 < ub' := hlb_pos.trans h2
  have hlb_lt_opt : lb' < G.maximalDensity := by
    by_contra hge
    have hopt_le_lb : G.maximalDensity ≤ lb' := not_lt.mp hge
    obtain ⟨w, hw, _⟩ := densestSubgraph_mwuOutput_converge hrc hlb_pos hopt_le_lb
      hε'_pos hε'_le useLineSearch
    have hfalse : Pdec_infeas lb' = false := by
      dsimp only [Pdec_infeas]
      rw [show T = mwuConvergeBound (Fintype.card V) (Fintype.card G.edgeSet)
        (2 * Fintype.card G.edgeSet) ε' from rfl, hw]
      rfl
    rw [hfalse] at h4
    cases h4
  have hK_nat : ⌈((Fintype.card G.edgeSet : ℝ) - L) / (ε' * G.maximalDensity)⌉₊ ≤ 2 ^ K :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have hK_real : ((Fintype.card G.edgeSet : ℝ) - L) / (ε' * G.maximalDensity) ≤ (2 : ℝ) ^ K :=
    (Nat.le_ceil _).trans (by exact_mod_cast hK_nat)
  have hwidth : ((Fintype.card G.edgeSet : ℝ) - L) / (2 : ℝ) ^ K ≤ ε' * G.maximalDensity := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K), mul_comm]
    exact (div_le_iff₀ (mul_pos hε'_pos hopt_pos)).mp hK_real
  have hub_le : ub' ≤ (1 + ε') * G.maximalDensity := by nlinarith
  have hsome :
      (mwuOutput (ub'⁻¹ • vertexEdgePairMatrix G r c) (interweavedIdentity G.edgeSet)
        ε' useLineSearch T).isSome = true := by
    simpa [Pdec_infeas] using h5
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hw0, hW, hO, hmax⟩ :=
    densestSubgraph_mwuOutput_sound hrc hub_pos hε'_pos hε'_le useLineSearch T hw
  have hsq_le : (1 + ε') * ub' ≤ (1 + ε) * G.maximalDensity := by
    have hmul : (1 + ε') * (1 + ε') ≤ 1 + ε := by
      have : (1 + ε) - (1 + ε / 3) * (1 + ε / 3) = (3 * ε - ε * ε) / 9 := by ring
      have hnn : 0 ≤ (3 * ε - ε * ε) / 9 := by nlinarith
      dsimp only [ε']; linarith
    nlinarith
  exact ⟨ub', hub_pos, h3, w, hw, hw0, hW, hO, hmax, hsq_le⟩

private lemma edgeIncMatrix_col_pos {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ e : G.edgeSet, ∃ v : V, 0 < edgeIncMatrix G v e := fun e ↦
  ⟨(e : Sym2 V).out.1, by simp [edgeIncMatrix_apply, Sym2.out_fst_mem]⟩

private lemma domSetMatrix_row_pos {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∀ v : V, ∃ u : V, 0 < domSetMatrix G v u := fun v ↦
  ⟨v, by simp [domSetMatrix_apply]⟩

private lemma transpose_edgeIncMatrix_row_pos {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ e : G.edgeSet, ∃ v : V, 0 < (edgeIncMatrix G)ᵀ e v := fun e ↦
  ⟨(e : Sym2 V).out.1, by simp [Matrix.transpose_apply, edgeIncMatrix_apply, Sym2.out_fst_mem]⟩

/-- MWU convergence corollary for fractional maximum matching (`edgeIncMatrix G`). -/
theorem matching_mwuOutput_converge {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [Nonempty G.edgeSet]
    {M ε : ℝ} (hM : 0 < M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool)
    {xStar : G.edgeSet → ℝ} (hxStar : IsMatchingLPFeasible G xStar) (hsum : M ≤ ∑ e, xStar e) :
    ∃ x : G.edgeSet → ℝ,
      mwuOutput (edgeIncMatrix G) (purePackingCoverMatrix G.edgeSet M) ε useLineSearch
        (mwuConvergeBound (Fintype.card V) 1 (Fintype.card G.edgeSet) ε) = some x ∧
      IsMatchingLPFeasible G ((1 + ε)⁻¹ • x) ∧
      M / (1 + ε) ≤ ∑ e, ((1 + ε)⁻¹ • x) e := by
  have hxStar' : IsPurePackingFeasible (edgeIncMatrix G) xStar :=
    isPurePackingFeasible_iff.mpr (isMatchingLPFeasible_iff.mp hxStar)
  obtain ⟨x, hout, hfeas, hobj⟩ := purePacking_mwuOutput_converge (edgeIncMatrix_nonneg G)
    (edgeIncMatrix_col_pos G) hM hε0 hε1 useLineSearch hxStar' hsum
  exact ⟨x, hout, isMatchingLPFeasible_iff.mpr (isPurePackingFeasible_iff.mp hfeas), hobj⟩

/-- Binary-search `(1 - ε)`-approximation corollary for fractional maximum matching whenever
`G.edgeSet` is nonempty (`0 < matchingLPOpt G`). -/
theorem matching_binarySearch_approx {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [Nonempty G.edgeSet]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool)
    {xOpt : G.edgeSet → ℝ} (hxOpt : IsPurePackingOptimal (edgeIncMatrix G) xOpt) :
    let opt := ∑ e, xOpt e
    let ε' := ε / 3
    let T := mwuConvergeBound (Fintype.card V) 1 (Fintype.card G.edgeSet) ε'
    ∃ M : ℝ, 0 < M ∧ M ≤ purePackingUpperBound (edgeIncMatrix G) ∧
      ∃ xRaw : G.edgeSet → ℝ,
        mwuOutput (edgeIncMatrix G) (purePackingCoverMatrix G.edgeSet M) ε' useLineSearch T =
          some xRaw ∧
        IsMatchingLPFeasible G ((1 + ε')⁻¹ • xRaw) ∧
        (1 - ε) * opt ≤ ∑ e, ((1 + ε')⁻¹ • xRaw) e := by
  have hxOpt' := isPurePackingOptimal_iff.mp hxOpt
  have hopt_pos : 0 < ∑ e, xOpt e := by
    obtain ⟨e₀⟩ := ‹Nonempty G.edgeSet›
    let x1 : G.edgeSet → ℝ := fun e ↦ if e = e₀ then 1 / 2 else 0
    have hx1 : IsPurePackingFeasible (edgeIncMatrix G) x1 := by
      rw [isPurePackingFeasible_iff]
      refine ⟨fun e ↦ by dsimp [x1]; split_ifs <;> norm_num, fun v ↦ ?_⟩
      simp only [Matrix.mulVec, dotProduct, x1, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have h1 : edgeIncMatrix G v e₀ ≤ 1 := by rw [edgeIncMatrix_apply]; split_ifs <;> norm_num
      linarith
    have hsum1 : ∑ e, x1 e = 1 / 2 := by simp [x1]
    exact (by linarith : (0 : ℝ) < 1 / 2).trans_le (hsum1 ▸ hxOpt'.2 x1 hx1)
  obtain ⟨M, hM, hU, xRaw, hout, hfeas, hobj⟩ := purePacking_binarySearch_approx
    (edgeIncMatrix_nonneg G) (edgeIncMatrix_col_pos G) hε0 hε1 useLineSearch hxOpt hopt_pos
  exact ⟨M, hM, hU, xRaw, hout,
    isMatchingLPFeasible_iff.mpr (isPurePackingFeasible_iff.mp hfeas), hobj⟩

/-- MWU convergence corollary for fractional dominating set (`domSetMatrix G`). -/
theorem domSet_mwuOutput_converge {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {M ε : ℝ} (hM : 0 < M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool)
    {xStar : V → ℝ} (hxStar : IsDomSetLPFeasible G xStar) (hsum : (∑ v, xStar v) ≤ M) :
    ∃ x : V → ℝ,
      mwuOutput (pureCoveringPackMatrix V M) (domSetMatrix G) ε useLineSearch
        (mwuConvergeBound 1 (Fintype.card V) (Fintype.card V) ε) = some x ∧
      IsDomSetLPFeasible G x ∧ (∑ v, x v) ≤ (1 + ε) * M := by
  have hxStar' : IsPureCoveringFeasible (domSetMatrix G) xStar :=
    isPureCoveringFeasible_iff.mpr (isDomSetLPFeasible_iff.mp hxStar)
  obtain ⟨x, hout, hfeas, hobj⟩ := pureCovering_mwuOutput_converge
    (fun u v ↦ by rw [domSetMatrix_apply]; split_ifs <;> norm_num)
    hM hε0 hε1 useLineSearch hxStar' hsum
  exact ⟨x, hout, isDomSetLPFeasible_iff.mpr (isPureCoveringFeasible_iff.mp hfeas), hobj⟩

/-- Binary-search `(1 + ε)`-approximation corollary for fractional dominating set on any
nonempty finite graph. -/
theorem domSet_binarySearch_approx {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool)
    {xOpt : V → ℝ} (hxOpt : IsPureCoveringOptimal (domSetMatrix G) xOpt) :
    let opt := ∑ v, xOpt v
    let ε' := ε / 3
    let T := mwuConvergeBound 1 (Fintype.card V) (Fintype.card V) ε'
    ∃ M : ℝ, 0 < M ∧ M ≤ pureCoveringUpperBound (domSetMatrix G) ∧
      ∃ x : V → ℝ,
        mwuOutput (pureCoveringPackMatrix V M) (domSetMatrix G) ε' useLineSearch T = some x ∧
        IsDomSetLPFeasible G x ∧ (∑ v, x v) ≤ (1 + ε) * opt := by
  have hxOpt' := isPureCoveringOptimal_iff.mp hxOpt
  have hfeas0 := isPureCoveringFeasible_iff.mp hxOpt'.1
  have hopt_pos : 0 < ∑ v, xOpt v := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hv := hfeas0.2 v₀
    rw [domSetMatrix_mulVec_apply] at hv
    have hle : xOpt v₀ + ∑ u ∈ G.neighborFinset v₀, xOpt u ≤ ∑ v : V, xOpt v := by
      have hne : v₀ ∉ G.neighborFinset v₀ := G.notMem_neighborFinset_self v₀
      rw [← Finset.sum_insert hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hfeas0.1 v
    linarith
  obtain ⟨M, hM, hU, x, hout, hfeas, hobj⟩ := pureCovering_binarySearch_approx
    (fun u v ↦ by rw [domSetMatrix_apply]; split_ifs <;> norm_num) (domSetMatrix_row_pos G)
    hε0 hε1 useLineSearch hxOpt hopt_pos
  exact ⟨M, hM, hU, x, hout,
    isDomSetLPFeasible_iff.mpr (isPureCoveringFeasible_iff.mp hfeas), hobj⟩

/-- MWU convergence corollary for fractional vertex cover (`(edgeIncMatrix G)ᵀ`). -/
theorem vertexCover_mwuOutput_converge {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    {M ε : ℝ} (hM : 0 < M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool)
    {xStar : V → ℝ} (hxStar : IsVertexCoverLPFeasible G xStar) (hsum : (∑ v, xStar v) ≤ M) :
    ∃ x : V → ℝ,
      mwuOutput (pureCoveringPackMatrix V M) (edgeIncMatrix G)ᵀ ε useLineSearch
        (mwuConvergeBound 1 (Fintype.card G.edgeSet) (Fintype.card V) ε) = some x ∧
      IsVertexCoverLPFeasible G x ∧ (∑ v, x v) ≤ (1 + ε) * M := by
  have hxStar' : IsPureCoveringFeasible (edgeIncMatrix G)ᵀ xStar :=
    isPureCoveringFeasible_iff.mpr (isVertexCoverLPFeasible_iff.mp hxStar)
  obtain ⟨x, hout, hfeas, hobj⟩ := pureCovering_mwuOutput_converge
    (fun e v ↦ edgeIncMatrix_nonneg G v e) hM hε0 hε1 useLineSearch hxStar' hsum
  exact ⟨x, hout, isVertexCoverLPFeasible_iff.mpr (isPureCoveringFeasible_iff.mp hfeas), hobj⟩

/-- Binary-search `(1 + ε)`-approximation corollary for fractional vertex cover on any graph with
at least one edge. -/
theorem vertexCover_binarySearch_approx {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [Nonempty G.edgeSet]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool)
    {xOpt : V → ℝ} (hxOpt : IsPureCoveringOptimal (edgeIncMatrix G)ᵀ xOpt) :
    let opt := ∑ v, xOpt v
    let ε' := ε / 3
    let T := mwuConvergeBound 1 (Fintype.card G.edgeSet) (Fintype.card V) ε'
    ∃ M : ℝ, 0 < M ∧ M ≤ pureCoveringUpperBound (edgeIncMatrix G)ᵀ ∧
      ∃ x : V → ℝ,
        mwuOutput (pureCoveringPackMatrix V M) (edgeIncMatrix G)ᵀ ε' useLineSearch T =
          some x ∧
        IsVertexCoverLPFeasible G x ∧ (∑ v, x v) ≤ (1 + ε) * opt := by
  have hxOpt' := isPureCoveringOptimal_iff.mp hxOpt
  have hfeas0 := isPureCoveringFeasible_iff.mp hxOpt'.1
  have hopt_pos : 0 < ∑ v, xOpt v := by
    obtain ⟨⟨e, he⟩⟩ := ‹Nonempty G.edgeSet›
    induction e using Sym2.ind with | _ u w =>
    have hadj : G.Adj u w := he
    have hcov : 1 ≤ ((edgeIncMatrix G)ᵀ *ᵥ xOpt) ⟨s(u, w), hadj⟩ := hfeas0.2 ⟨s(u, w), hadj⟩
    rw [transpose_edgeIncMatrix_mulVec_mk] at hcov
    have hne : u ≠ w := G.ne_of_adj hadj
    have hpair : xOpt u + xOpt w ≤ ∑ v : V, xOpt v := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({u, w} : Finset V)) fun v _ _ ↦ hfeas0.1 v
      simpa [Finset.sum_pair hne] using hsub
    linarith
  obtain ⟨M, hM, hU, x, hout, hfeas, hobj⟩ := pureCovering_binarySearch_approx
    (fun e v ↦ edgeIncMatrix_nonneg G v e)
    (transpose_edgeIncMatrix_row_pos G) hε0 hε1 useLineSearch hxOpt hopt_pos
  exact ⟨M, hM, hU, x, hout,
    isVertexCoverLPFeasible_iff.mpr (isPureCoveringFeasible_iff.mp hfeas), hobj⟩

/-- Explicit graph isomorphism `fig1DiamondGraph ≃g diamondGraphFin4` identifying vertices `0` and
`1` in the Figure 1 diamond-graph example across `GraphLPs.lean` and `DensestSubgraph.lean`. -/
def fig1DiamondGraphEquiv : fig1DiamondGraph ≃g diamondGraphFin4 where
  toEquiv := Equiv.swap (0 : Fin 4) (1 : Fin 4)
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide

/-- The Figure 1 diamond graph `fig1DiamondGraph` has maximal subgraph density `5 / 4`. -/
theorem maximalDensity_fig1DiamondGraph : fig1DiamondGraph.maximalDensity = 5 / 4 := by
  rw [fig1DiamondGraphEquiv.maximalDensity_eq, maximalDensity_diamondGraphFin4]

end Papers.arxiv_2307_03307
