module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ju, Serif Yesil, Mengyuan Sun,
   Chandra Chekuri, Edgar Solomonik, "Efficient parallel implementation of the multiplicative
   weight update method for graph-based linear programs", arXiv:2307.03307 (v3),
   https://arxiv.org/abs/2307.03307. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03307.LineSearch

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Convergence, Soundness, and Bang-for-Buck Analysis of Parallel MWU

This module formalizes the core MWU convergence theory of `arXiv:2307.03307v3` (Ju, Yesil, Sun,
Chekuri, and Solomonik) under standard Lean axioms, establishing:

1. **Standard-step bang-for-buck invariant (`α = 1`)**:
   - Quadratic upper/lower exponential envelopes (`exp_le_one_add_self_add_three_fourths_sq`,
     `exp_neg_le_one_sub_add_half_sq`), Cauchy–Schwarz step bounds on `η * (P *ᵥ d) j` and
     `η * (C *ᵥ d) k`, and `one_le_bangForBuckOn_stdStep` proving `1 ≤ f(1)` whenever
     `(P *ᵥ x) j ≤ 2`, `(C *ᵥ x) k < 1` on `S`, and `∃ j, 0 < (P *ᵥ d) j`.
2. **Repaired Algorithm 1 (`α = 1`) and Algorithm 2 (`α = repairedStepSize`)**:
   - Unified MWU state transition (`mwuStep`, `mwuTrace`, `mwuOutput`) operating on the scaled
     packing matrix `P' = (1 + δ)⁻¹ • P` (`δ = ε / 3`) and internal smoothing tolerance `ε' = ε / 4`
     (`η = mwuEta (mP + mC) ε'`).
   - Exact soundness (`mwuOutput_sound`) and infeasibility soundness (`mwuOutput_infeasible_sound`).
   - Monotonicity and `(6 / 5)`-phase convergence analysis (`mwuTrace_iter_bound`) proving an
     explicit `O(log²(mP + mC) * log(n / ε) / ε³)` (`Õ(ε⁻³)`) upper bound on the iteration count
     for both standard-step MWU and line-search MWU (`repairedStepSize`), plus pure-LP binary
     search and densest-subgraph convergence bridges.
3. **Literal source-statement counterexamples**:
   - `literalMwu_false_infeasible_counterexample`,
     `literalMwu_init_potential_gt_eps_counterexample`,
     and `literalBinSearch_earlyReturn_overshoots_counterexample`.

## Main declarations

- `Papers.arxiv_2307_03307.one_le_bangForBuckOn_stdStep`
- `Papers.arxiv_2307_03307.mwuDelta`, `Papers.arxiv_2307_03307.mwuInternalEps`,
  `Papers.arxiv_2307_03307.mwuStep`, `Papers.arxiv_2307_03307.mwuTrace`,
  `Papers.arxiv_2307_03307.mwuOutput`, `Papers.arxiv_2307_03307.mwuConvergeBound`
- `Papers.arxiv_2307_03307.mwuOutput_sound`,
  `Papers.arxiv_2307_03307.mwuOutput_infeasible_sound`,
  `Papers.arxiv_2307_03307.mwuTrace_iter_bound`
- `Papers.arxiv_2307_03307.literalMwu_false_infeasible_counterexample`,
  `Papers.arxiv_2307_03307.literalMwu_init_potential_gt_eps_counterexample`,
  `Papers.arxiv_2307_03307.literalBinSearch_earlyReturn_overshoots_counterexample`

## Source correspondence

- `sample-authordraft.tex:1304-1340` (`\label{eq:b4b_conv}` and convergence theorem):
  `one_le_bangForBuckOn_stdStep`, `mwuOutput_sound`, `mwuOutput_infeasible_sound`,
  `mwuTrace_iter_bound`.
- `sample-authordraft.tex:688-728` and `1234-1272`: `mwuStep`, `mwuTrace`, `mwuOutput`,
  `literalMwu_false_infeasible_counterexample`, `literalMwu_init_potential_gt_eps_counterexample`.
- `sample-authordraft.tex:1485-1487`:
  `literalBinSearch_earlyReturn_overshoots_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for detailed counterexamples formalized in this module
covering `L705-709`/`L1250-1254`, `L697-698`/`L1240`, and `L1485-1487`.
-/

public section

namespace Papers.arxiv_2307_03307

open scoped BigOperators Matrix

/-! ### 1. Elementary Exponential Bounds and Standard-Step Bang-for-Buck (`α = 1`) -/

/-- Upper exponential envelope `exp u ≤ 1 + u + (3 / 4) * u ^ 2` for `0 ≤ u ≤ 1`. -/
theorem exp_le_one_add_self_add_three_fourths_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + (3 / 4) * u ^ 2 := by
  have hbnd := Real.exp_bound (abs_le.mpr ⟨by linarith, hu1⟩) (n := 2) (by decide : 0 < 2)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hbnd
  simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
    Nat.succ_eq_add_one, Nat.factorial_two, Nat.cast_ofNat] at hbnd
  have hrem : |Real.exp u - (1 + u)| ≤ u ^ 2 * (3 / 4) := by
    convert hbnd using 2
    · rw [abs_of_nonneg hu0]
    · norm_num
  linarith [(abs_le.mp hrem).2]

/-- Upper exponential envelope `exp (-v) ≤ 1 - v + (1 / 2) * v ^ 2` for `0 ≤ v`. -/
theorem exp_neg_le_one_sub_add_half_sq {v : ℝ} (hv : 0 ≤ v) :
    Real.exp (-v) ≤ 1 - v + (1 / 2) * v ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + (1 / 2) * t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt φ (-Real.exp (-t) + 1 - t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h2 : HasDerivAt (fun s ↦ 1 - s + (1 / 2) * s ^ 2) (-1 + (1 / 2) * (2 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hpow : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2)
          ((1 / 2 : ℝ) * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
      exact (hlin.add hpow).congr_deriv (by ring)
    convert h1.sub h2 using 1
    ring
  have hanti : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) ?_
    intro t _
    rw [(hderiv t).deriv]
    linarith [Real.add_one_le_exp (-t)]
  have h0 : φ 0 = 0 := by simp [φ]
  have hle : φ v ≤ φ 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv) hv
  have hle' : Real.exp (-v) - (1 - v + (1 / 2) * v ^ 2) ≤ 0 := by
    simpa [φ, h0] using hle
  linarith

private lemma mwuDirection_packing_sq_bound {mP n : Type*} [Fintype n]
    {η : ℝ} (hη : 0 < η) {P : Matrix mP n ℝ} (hP : ∀ j i, 0 ≤ P j i)
    {g h x : n → ℝ} (hg : ∀ i, 0 ≤ g i) (hx : ∀ i, 0 ≤ x i)
    (hx_ub : ∀ j, (P *ᵥ x) j ≤ 2) (j : mP) :
    η * (P *ᵥ mwuDirection η g h x) j ≤ 1 ∧
      (η * (P *ᵥ mwuDirection η g h x) j) ^ 2 ≤
        (1 / 2) * ∑ i : n, P j i * x i * (mwuGamma g h i) ^ 2 := by
  have hg_nonneg : ∀ i, 0 ≤ mwuGamma g h i := fun i ↦ mwuGamma_nonneg g h i
  have hg_le1 : ∀ i, mwuGamma g h i ≤ 1 := fun i ↦ mwuGamma_le_one (hg i)
  have hprod_eq : η * (P *ᵥ mwuDirection η g h x) j =
      (1 / 2) * ∑ i : n, (P j i * x i) * mwuGamma g h i := by
    simp only [Matrix.mulVec, dotProduct, mwuDirection_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hη.ne']
  have hsum_le_mul :
      (∑ i : n, (P j i * x i) * mwuGamma g h i) ^ 2 ≤
        (∑ i : n, P j i * x i) * ∑ i : n, P j i * x i * (mwuGamma g h i) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
      (fun i ↦ Real.sqrt (P j i * x i))
      (fun i ↦ Real.sqrt (P j i * x i) * mwuGamma g h i)
    have h1 : (∑ i : n, Real.sqrt (P j i * x i) * (Real.sqrt (P j i * x i) * mwuGamma g h i)) =
        ∑ i : n, (P j i * x i) * mwuGamma g h i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : Real.sqrt (P j i * x i) * Real.sqrt (P j i * x i) = P j i * x i :=
        Real.mul_self_sqrt (mul_nonneg (hP j i) (hx i))
      calc
        Real.sqrt (P j i * x i) * (Real.sqrt (P j i * x i) * mwuGamma g h i)
            = (Real.sqrt (P j i * x i) * Real.sqrt (P j i * x i)) * mwuGamma g h i := by ring
        _ = (P j i * x i) * mwuGamma g h i := by rw [hsq]
    have h2 : (∑ i : n, (Real.sqrt (P j i * x i)) ^ 2) = ∑ i : n, P j i * x i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (mul_nonneg (hP j i) (hx i))
    have h3 : (∑ i : n, (Real.sqrt (P j i * x i) * mwuGamma g h i) ^ 2) =
        ∑ i : n, P j i * x i * (mwuGamma g h i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hP j i) (hx i))]
    rwa [h1, h2, h3] at hcs
  have hsum_le2 : (∑ i : n, P j i * x i) ≤ 2 := hx_ub j
  have hsq_nonneg : 0 ≤ ∑ i : n, P j i * x i * (mwuGamma g h i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hP j i) (hx i)) (sq_nonneg _)
  have hlin : η * (P *ᵥ mwuDirection η g h x) j ≤ 1 := by
    rw [hprod_eq]
    have hle : ∑ i : n, (P j i * x i) * mwuGamma g h i ≤ ∑ i : n, P j i * x i :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_of_le_one_right (mul_nonneg (hP j i) (hx i)) (hg_le1 i)
    linarith [hle.trans hsum_le2]
  refine ⟨hlin, ?_⟩
  rw [hprod_eq, mul_pow]
  calc
    (1 / 2 : ℝ) ^ 2 * (∑ i : n, (P j i * x i) * mwuGamma g h i) ^ 2
        ≤ (1 / 4) * ((∑ i : n, P j i * x i) *
            ∑ i : n, P j i * x i * (mwuGamma g h i) ^ 2) := by nlinarith
    _ ≤ (1 / 4) * (2 * ∑ i : n, P j i * x i * (mwuGamma g h i) ^ 2) := by gcongr
    _ = (1 / 2) * ∑ i : n, P j i * x i * (mwuGamma g h i) ^ 2 := by ring

private lemma mwuDirection_covering_sq_bound {mC n : Type*} [Fintype n]
    {η : ℝ} (hη : 0 < η) {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i)
    {g h x : n → ℝ} (hx : ∀ i, 0 ≤ x i) {S : Finset mC}
    (hx_lt : ∀ k ∈ S, (C *ᵥ x) k < 1) {k : mC} (hk : k ∈ S) :
    (η * (C *ᵥ mwuDirection η g h x) k) ^ 2 ≤
      (1 / 4) * ∑ i : n, C k i * x i * (mwuGamma g h i) ^ 2 := by
  have hprod_eq : η * (C *ᵥ mwuDirection η g h x) k =
      (1 / 2) * ∑ i : n, (C k i * x i) * mwuGamma g h i := by
    simp only [Matrix.mulVec, dotProduct, mwuDirection_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hη.ne']
  have hsum_le_mul :
      (∑ i : n, (C k i * x i) * mwuGamma g h i) ^ 2 ≤
        (∑ i : n, C k i * x i) * ∑ i : n, C k i * x i * (mwuGamma g h i) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
      (fun i ↦ Real.sqrt (C k i * x i))
      (fun i ↦ Real.sqrt (C k i * x i) * mwuGamma g h i)
    have h1 : (∑ i : n, Real.sqrt (C k i * x i) * (Real.sqrt (C k i * x i) * mwuGamma g h i)) =
        ∑ i : n, (C k i * x i) * mwuGamma g h i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : Real.sqrt (C k i * x i) * Real.sqrt (C k i * x i) = C k i * x i :=
        Real.mul_self_sqrt (mul_nonneg (hC k i) (hx i))
      calc
        Real.sqrt (C k i * x i) * (Real.sqrt (C k i * x i) * mwuGamma g h i)
            = (Real.sqrt (C k i * x i) * Real.sqrt (C k i * x i)) * mwuGamma g h i := by ring
        _ = (C k i * x i) * mwuGamma g h i := by rw [hsq]
    have h2 : (∑ i : n, (Real.sqrt (C k i * x i)) ^ 2) = ∑ i : n, C k i * x i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (mul_nonneg (hC k i) (hx i))
    have h3 : (∑ i : n, (Real.sqrt (C k i * x i) * mwuGamma g h i) ^ 2) =
        ∑ i : n, C k i * x i * (mwuGamma g h i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hC k i) (hx i))]
    rwa [h1, h2, h3] at hcs
  have hsum_le1 : (∑ i : n, C k i * x i) ≤ 1 := (hx_lt k hk).le
  have hsq_nonneg : 0 ≤ ∑ i : n, C k i * x i * (mwuGamma g h i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hC k i) (hx i)) (sq_nonneg _)
  rw [hprod_eq, mul_pow]
  calc
    (1 / 2 : ℝ) ^ 2 * (∑ i : n, (C k i * x i) * mwuGamma g h i) ^ 2
        ≤ (1 / 4) * ((∑ i : n, C k i * x i) *
            ∑ i : n, C k i * x i * (mwuGamma g h i) ^ 2) := by nlinarith
    _ ≤ (1 / 4) * (1 * ∑ i : n, C k i * x i * (mwuGamma g h i) ^ 2) := by gcongr
    _ = (1 / 4) * ∑ i : n, C k i * x i * (mwuGamma g h i) ^ 2 := by ring

/-- Standard step `α = 1` satisfies the bang-for-buck condition `1 ≤ bangForBuckOn ... 1`
whenever `0 < η`, `P, C ≥ 0`, `(P *ᵥ x) j ≤ 2` for all `j`, `(C *ᵥ x) k < 1` for all `k ∈ S`,
and `∃ j, 0 < (P *ᵥ d) j`. -/
theorem one_le_bangForBuckOn_stdStep {mP mC n : Type*} [Fintype mP] [Fintype mC] [DecidableEq mC]
    [Fintype n] {S : Finset mC} (hS : S.Nonempty) {η : ℝ} (hη : 0 < η)
    {P : Matrix mP n ℝ} (hP : ∀ j i, 0 ≤ P j i)
    {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i)
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx_ub : ∀ j, (P *ᵥ x) j ≤ 2)
    (hx_lt : ∀ k ∈ S, (C *ᵥ x) k < 1)
    (hdy_pos : ∃ j, 0 < (P *ᵥ mwuDirection η (packingGrad η P (P *ᵥ x))
      (coveringGradOn S η C (C *ᵥ x)) x) j) :
    let d := mwuDirection η (packingGrad η P (P *ᵥ x)) (coveringGradOn S η C (C *ᵥ x)) x
    1 ≤ bangForBuckOn S η (P *ᵥ x) (P *ᵥ d) (C *ᵥ x) (C *ᵥ d) 1 := by
  dsimp only
  rcases hdy_pos with ⟨j₀, hj₀⟩
  have hneP : (Finset.univ : Finset mP).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  have _ : Nonempty mP := ⟨j₀⟩
  set g := packingGrad η P (P *ᵥ x)
  set h := coveringGradOn S η C (C *ᵥ x)
  set d := mwuDirection η g h x
  set y := P *ᵥ x
  set dy := P *ᵥ d
  set z := C *ᵥ x
  set dz := C *ᵥ d
  have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ by
    change 0 ≤ packingGrad η P y i
    rw [packingGrad_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP j i) (gradSmax_nonneg η y j)
  have hh_nn : ∀ i, 0 ≤ h i := fun i ↦ by
    change 0 ≤ coveringGradOn S η C z i
    rw [coveringGradOn_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hC k i) (Finset.softmax_nonneg _ _ k)
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ mwuDirection_nonneg hη g h hx i
  have hdy_nn : ∀ j, 0 ≤ dy j := fun j ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP j i) (hd_nn i)
  have hdz_nn : ∀ k, 0 ≤ dz k := fun k ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC k i) (hd_nn i)
  have hPsi_pos : 0 < lineSearchPsi η y dy 1 := lineSearchPsi_pos hη y hdy_nn ⟨j₀, hj₀⟩ zero_lt_one
  rw [bangForBuckOn_def, one_le_div hPsi_pos]
  set wp := gradSmax η y
  set wc := gradSminOn S η z
  have hwp_nn : ∀ j, 0 ≤ wp j := fun j ↦ gradSmax_nonneg η y j
  have hwp_sum : ∑ j : mP, wp j = 1 := sum_gradSmax η y
  have hwc_nn : ∀ k, 0 ≤ wc k := fun k ↦ gradSminOn_nonneg S η z k
  have hwc_sum : ∑ k ∈ S, wc k = 1 := sum_gradSminOn hS η z
  have hP_exp : ∑ j : mP, wp j * Real.exp (η * dy j) =
      Real.exp (η * lineSearchPsi η y dy 1) := by
    rw [lineSearchPsi_def, smax_def, smax_def, smaxOn_def, smaxOn_def,
      Finset.logSumExp_def, Finset.logSumExp_def]
    have hpos1 : 0 < ∑ j : mP, Real.exp (η * (y + (1 : ℝ) • dy) j) :=
      Finset.sum_exp_pos hneP _
    have hpos2 : 0 < ∑ j : mP, Real.exp (η * y j) := Finset.sum_exp_pos hneP _
    have hcongr : ∑ j : mP, Real.exp (η * y j + η * dy j) =
        ∑ j : mP, Real.exp (η * (y + (1 : ℝ) • dy) j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]; ring
    have hmul : η * (Real.log (∑ j : mP, Real.exp (η * (y + (1 : ℝ) • dy) j)) / η -
        Real.log (∑ j : mP, Real.exp (η * y j)) / η) =
        Real.log ((∑ j : mP, Real.exp (η * y j + η * dy j)) /
          (∑ j : mP, Real.exp (η * y j))) := by
      rw [hcongr, Real.log_div hpos1.ne' hpos2.ne']
      field_simp [hη.ne']
    have hpos3 : 0 < ∑ j : mP, Real.exp (η * y j + η * dy j) := by rw [hcongr]; exact hpos1
    rw [hmul, Real.exp_log (div_pos hpos3 hpos2), Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.exp_add]
    have hwpj : wp j = Real.exp (η * y j) / ∑ r : mP, Real.exp (η * y r) := by
      simp [wp, gradSmax_apply, Finset.softmax_apply]
    rw [hwpj]; ring
  have hC_exp : ∑ k ∈ S, wc k * Real.exp (-(η * dz k)) =
      Real.exp (-(η * lineSearchPhiOn S η z dz 1)) := by
    rw [lineSearchPhiOn_def, sminOn_eq_neg_logSumExp_div, sminOn_eq_neg_logSumExp_div,
      Finset.logSumExp_def, Finset.logSumExp_def]
    have hpos1 : 0 < ∑ k ∈ S, Real.exp (-(η * (z + (1 : ℝ) • dz) k)) :=
      Finset.sum_exp_pos hS _
    have hpos2 : 0 < ∑ k ∈ S, Real.exp (-(η * z k)) := Finset.sum_exp_pos hS _
    have hcongr : ∑ k ∈ S, Real.exp (-(η * z k) + -(η * dz k)) =
        ∑ k ∈ S, Real.exp (-(η * (z + (1 : ℝ) • dz) k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]; ring
    have hmul : -(η * (-Real.log (∑ k ∈ S, Real.exp (-(η * (z + (1 : ℝ) • dz) k))) / η -
        -Real.log (∑ k ∈ S, Real.exp (-(η * z k))) / η)) =
        Real.log ((∑ k ∈ S, Real.exp (-(η * z k) + -(η * dz k))) /
          (∑ k ∈ S, Real.exp (-(η * z k)))) := by
      rw [hcongr, Real.log_div hpos1.ne' hpos2.ne']
      field_simp [hη.ne']; ring
    have hpos3 : 0 < ∑ k ∈ S, Real.exp (-(η * z k) + -(η * dz k)) := by rw [hcongr]; exact hpos1
    rw [hmul, Real.exp_log (div_pos hpos3 hpos2), Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Real.exp_add]
    have hwck : wc k = Real.exp (-(η * z k)) / ∑ r ∈ S, Real.exp (-(η * z r)) := by
      simp [wc, gradSminOn_of_mem _ _ hk, Finset.softmax_apply]
    rw [hwck]; ring
  have hP_sum_le : ∑ j : mP, wp j * Real.exp (η * dy j) ≤
      1 + η * (g ⬝ᵥ d) + (3 / 8) * ∑ i : n, g i * x i * (mwuGamma g h i) ^ 2 := by
    have hstep1 : ∀ j : mP, Real.exp (η * dy j) ≤ 1 + η * dy j + (3 / 4) * (η * dy j) ^ 2 :=
      fun j ↦ exp_le_one_add_self_add_three_fourths_sq (mul_nonneg hη.le (hdy_nn j))
        (mwuDirection_packing_sq_bound hη hP hg_nn hx hx_ub j).1
    have hstep2 : ∀ j : mP, 1 + η * dy j + (3 / 4) * (η * dy j) ^ 2 ≤
        1 + η * dy j + (3 / 8) * ∑ i : n, P j i * x i * (mwuGamma g h i) ^ 2 := fun j ↦ by
      have hbnd := (mwuDirection_packing_sq_bound hη hP hg_nn (h := h) hx hx_ub j).2
      change (η * dy j) ^ 2 ≤ _ at hbnd
      linarith
    calc
      ∑ j : mP, wp j * Real.exp (η * dy j)
          ≤ ∑ j : mP, wp j * (1 + η * dy j + (3 / 4) * (η * dy j) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hstep1 j) (hwp_nn j)
      _ ≤ ∑ j : mP, wp j * (1 + η * dy j +
            (3 / 8) * ∑ i : n, P j i * x i * (mwuGamma g h i) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hstep2 j) (hwp_nn j)
      _ = 1 + η * (g ⬝ᵥ d) + (3 / 8) * ∑ i : n, g i * x i * (mwuGamma g h i) ^ 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
            rw [← Finset.sum_mul, hwp_sum, one_mul]
            have hterm1 : (∑ j : mP, wp j * η * dy j) = η * (g ⬝ᵥ d) := by
              have hswap : g ⬝ᵥ d = wp ⬝ᵥ dy := by
                rw [show g = packingGrad η P y from rfl, packingGrad_def, dotProduct_comm,
                  Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
              rw [hswap, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            have hterm2 : (∑ j : mP, wp j * (3 / 8) *
                ∑ i : n, P j i * x i * (mwuGamma g h i) ^ 2) =
                (3 / 8) * ∑ i : n, g i * x i * (mwuGamma g h i) ^ 2 := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hg_eq : g i = ∑ j : mP, wp j * P j i := by
                rw [show g i = packingGrad η P y i from rfl, packingGrad_apply]
                exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
              rw [hg_eq, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hterm1, hterm2]
  have hC_sum_le : ∑ k ∈ S, wc k * Real.exp (-(η * dz k)) ≤
      1 - η * (h ⬝ᵥ d) + (1 / 8) * ∑ i : n, h i * x i * (mwuGamma g h i) ^ 2 := by
    have hstep1 : ∀ k ∈ S, Real.exp (-(η * dz k)) ≤ 1 - η * dz k + (1 / 2) * (η * dz k) ^ 2 :=
      fun k _ ↦ exp_neg_le_one_sub_add_half_sq (mul_nonneg hη.le (hdz_nn k))
    have hstep2 : ∀ k ∈ S, 1 - η * dz k + (1 / 2) * (η * dz k) ^ 2 ≤
        1 - η * dz k + (1 / 8) * ∑ i : n, C k i * x i * (mwuGamma g h i) ^ 2 := fun k hk ↦ by
      have hbnd := mwuDirection_covering_sq_bound hη hC (g := g) (h := h) hx hx_lt hk
      change (η * dz k) ^ 2 ≤ _ at hbnd
      linarith
    calc
      ∑ k ∈ S, wc k * Real.exp (-(η * dz k))
          ≤ ∑ k ∈ S, wc k * (1 - η * dz k + (1 / 2) * (η * dz k) ^ 2) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hstep1 k hk) (hwc_nn k)
      _ ≤ ∑ k ∈ S, wc k * (1 - η * dz k +
            (1 / 8) * ∑ i : n, C k i * x i * (mwuGamma g h i) ^ 2) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hstep2 k hk) (hwc_nn k)
      _ = 1 - η * (h ⬝ᵥ d) + (1 / 8) * ∑ i : n, h i * x i * (mwuGamma g h i) ^ 2 := by
            simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← mul_assoc]
            rw [← Finset.sum_mul, hwc_sum, one_mul]
            have hterm1 : (∑ k ∈ S, wc k * η * dz k) = η * (h ⬝ᵥ d) := by
              have hswap : h ⬝ᵥ d = ∑ k ∈ S, wc k * dz k := by
                rw [show h = coveringGradOn S η C z from rfl, coveringGradOn_def,
                  dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
                  dotProduct_comm, dotProduct]
                have hzero : ∀ k : mC, k ∉ S → wc k * dz k = 0 := fun k hk ↦ by
                  simp [wc, gradSminOn_of_notMem η z hk]
                exact (Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ hzero k hk).symm
              rw [hswap, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
            have hterm2 : (∑ k ∈ S, wc k * (1 / 8) *
                ∑ i : n, C k i * x i * (mwuGamma g h i) ^ 2) =
                (1 / 8) * ∑ i : n, h i * x i * (mwuGamma g h i) ^ 2 := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hh_eq : h i = ∑ k ∈ S, wc k * C k i := by
                rw [show h i = coveringGradOn S η C z i from rfl, coveringGradOn_apply]
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [show wc k = S.softmax (fun r ↦ -(η * z r)) k from
                  gradSminOn_of_mem η z hk, mul_comm]
              rw [hh_eq, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hterm1, hterm2]
  have hcomb :
      Real.exp (η * lineSearchPsi η y dy 1) + Real.exp (-(η * lineSearchPhiOn S η z dz 1)) ≤ 2 := by
    rw [← hP_exp, ← hC_exp]
    have hdiff_nonneg : 0 ≤ (η * (h ⬝ᵥ d) - η * (g ⬝ᵥ d)) -
        ((3 / 8) * ∑ i : n, g i * x i * (mwuGamma g h i) ^ 2 +
          (1 / 8) * ∑ i : n, h i * x i * (mwuGamma g h i) ^ 2) := by
      have hlhs : η * (h ⬝ᵥ d) - η * (g ⬝ᵥ d) =
          ∑ i : n, (1 / 2) * (h i - g i) * mwuGamma g h i * x i := by
        rw [dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show d i = mwuDirection η g h x i from rfl, mwuDirection_apply]
        field_simp [hη.ne']
      rw [hlhs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hterm : (1 / 2) * (h i - g i) * mwuGamma g h i * x i -
          ((3 / 8) * (g i * x i * (mwuGamma g h i) ^ 2) +
            (1 / 8) * (h i * x i * (mwuGamma g h i) ^ 2)) =
          (3 / 8) * h i * x i * (mwuGamma g h i) ^ 3 := by
        by_cases hhi : 0 < h i
        · by_cases hgam : 0 < mwuGamma g h i
          · have hgh : g i = (1 - mwuGamma g h i) * h i := by
              have hrat : 1 - g i / h i = mwuGamma g h i := by
                rw [mwuGamma_of_pos hhi] at hgam ⊢
                exact (max_eq_right (le_of_lt (by simpa [mwuGamma_of_pos hhi] using hgam))).symm
              have hne : h i ≠ 0 := hhi.ne'
              field_simp [hne] at hrat ⊢
              linarith
            rw [hgh]; ring
          · have hg0 : mwuGamma g h i = 0 := le_antisymm (not_lt.mp hgam) (mwuGamma_nonneg g h i)
            simp [hg0]
        · have hg0 : mwuGamma g h i = 0 := mwuGamma_of_nonpos (not_lt.mp hhi)
          simp [hg0]
      rw [hterm]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hh_nn i)) (hx i))
        (pow_nonneg (mwuGamma_nonneg g h i) 3)
    linarith [hP_sum_le, hC_sum_le, hdiff_nonneg]
  have ham : Real.exp (η * lineSearchPsi η y dy 1) *
      Real.exp (-(η * lineSearchPhiOn S η z dz 1)) ≤ 1 := by
    have hsq : 0 ≤ (Real.exp (η * lineSearchPsi η y dy 1) -
        Real.exp (-(η * lineSearchPhiOn S η z dz 1))) ^ 2 := sq_nonneg _
    have hadd : (Real.exp (η * lineSearchPsi η y dy 1) +
        Real.exp (-(η * lineSearchPhiOn S η z dz 1))) ^ 2 ≤ 4 := by
      have hpos_sum : 0 ≤ Real.exp (η * lineSearchPsi η y dy 1) +
          Real.exp (-(η * lineSearchPhiOn S η z dz 1)) := by positivity
      nlinarith
    linarith
  rw [← Real.exp_add, Real.exp_le_one_iff] at ham
  have hle : η * lineSearchPsi η y dy 1 ≤ η * lineSearchPhiOn S η z dz 1 := by linarith
  exact le_of_mul_le_mul_left hle hη

/-! ### 2. Repaired MWU Algorithms 1 & 2, Soundness, and Infeasibility Soundness -/

/-- Packing-constraint rescaling slack `δ = ε / 3`, ensuring `(P *ᵥ x*) ≤ 1` scales to
`(P' *ᵥ x*) ≤ (1 + δ)⁻¹ < 1`. -/
noncomputable def mwuDelta (ε : ℝ) : ℝ := ε / 3

lemma mwuDelta_def (ε : ℝ) : mwuDelta ε = ε / 3 := by rfl

/-- Internal smoothing accuracy `ε' = ε / 4` ensuring initial potential `(6 / 5) * ε'` satisfies
`(1 + δ) * (1 + 1 / (2 η)) * (1 + (6 / 5) * ε') ≤ 1 + ε` for `0 < ε ≤ 1`. -/
noncomputable def mwuInternalEps (ε : ℝ) : ℝ := ε / 4

lemma mwuInternalEps_def (ε : ℝ) : mwuInternalEps ε = ε / 4 := by rfl

/-- Scaled packing matrix `P' = (1 + mwuDelta ε)⁻¹ • P`. -/
noncomputable def mwuScaledPacking {mP n : Type*} (ε : ℝ) (P : Matrix mP n ℝ) : Matrix mP n ℝ :=
  (1 + mwuDelta ε)⁻¹ • P

lemma mwuScaledPacking_def {mP n : Type*} (ε : ℝ) (P : Matrix mP n ℝ) :
    mwuScaledPacking ε P = (1 + mwuDelta ε)⁻¹ • P := by rfl

/-- Single MWU transition step on `(x, S)` for scaled packing matrix `P'`, covering matrix `C`,
smoothing parameter `η`, internal tolerance `ε'`, and Boolean mode `useLineSearch`: returns
`none` if the update direction vanishes (`∀ i, d i = 0`) or a non-truncating step has `α < 1`,
and `some (x', S')` otherwise with `S' = S.filter (fun k ↦ (C *ᵥ x') k < 1)`. -/
noncomputable def mwuStep {mP mC n : Type*} [Fintype mP] [Fintype mC] [DecidableEq mC] [Fintype n]
    (P' : Matrix mP n ℝ) (C : Matrix mC n ℝ) (η ε' : ℝ) (useLineSearch : Bool)
    (st : (n → ℝ) × Finset mC) : Option ((n → ℝ) × Finset mC) := by
  classical
  exact if hS : st.2.Nonempty then
    let x := st.1
    let S := st.2
    let y := P' *ᵥ x
    let z := C *ᵥ x
    let g := packingGrad η P' y
    let h := coveringGradOn S η C z
    let d := mwuDirection η g h x
    if hd : ∃ i, d i ≠ 0 then
      let α : ℝ := if useLineSearch then repairedStepSize S η y (P' *ᵥ d) z (C *ᵥ d) ε' else 1
      let x' := x + α • d
      let S' := S.filter fun k ↦ (C *ᵥ x') k < 1
      if 1 ≤ α ∨ S' = ∅ then some (x', S') else none
    else none
  else some st

lemma mwuStep_def {mP mC n : Type*} [Fintype mP] [Fintype mC] [DecidableEq mC] [Fintype n]
    (P' : Matrix mP n ℝ) (C : Matrix mC n ℝ) (η ε' : ℝ) (useLineSearch : Bool)
    (st : (n → ℝ) × Finset mC) :
    mwuStep P' C η ε' useLineSearch st = by
      classical
      exact if st.2.Nonempty then
        let x := st.1
        let S := st.2
        let y := P' *ᵥ x
        let z := C *ᵥ x
        let g := packingGrad η P' y
        let h := coveringGradOn S η C z
        let d := mwuDirection η g h x
        if ∃ i, d i ≠ 0 then
          let α : ℝ := if useLineSearch then repairedStepSize S η y (P' *ᵥ d) z (C *ᵥ d) ε' else 1
          let x' := x + α • d
          let S' := S.filter fun k ↦ (C *ᵥ x') k < 1
          if 1 ≤ α ∨ S' = ∅ then some (x', S') else none
        else none
      else some st := by rfl

/-- `t`-step execution trace of MWU starting from `(mwuInit ε' P', Finset.univ)`. -/
noncomputable def mwuTrace {mP mC n : Type*} [Fintype mP] [Fintype mC] [DecidableEq mC] [Fintype n]
    (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (ε : ℝ) (useLineSearch : Bool) :
    ℕ → Option ((n → ℝ) × Finset mC)
  | 0 =>
    let P' := mwuScaledPacking ε P
    let ε' := mwuInternalEps ε
    let x₀ := mwuInit ε' P'
    some (x₀, Finset.univ.filter fun k ↦ (C *ᵥ x₀) k < 1)
  | t + 1 =>
    let P' := mwuScaledPacking ε P
    let ε' := mwuInternalEps ε
    let η := mwuEta (Fintype.card mP + Fintype.card mC) ε'
    match mwuTrace P C ε useLineSearch t with
    | none => none
    | some st => mwuStep P' C η ε' useLineSearch st

@[simp]
lemma mwuTrace_zero {mP mC n : Type*} [Fintype mP] [Fintype mC] [DecidableEq mC] [Fintype n]
    (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (ε : ℝ) (useLineSearch : Bool) :
    mwuTrace P C ε useLineSearch 0 =
      some (mwuInit (mwuInternalEps ε) (mwuScaledPacking ε P),
        Finset.univ.filter fun k ↦
          (C *ᵥ mwuInit (mwuInternalEps ε) (mwuScaledPacking ε P)) k < 1) := by
  rfl

@[simp]
lemma mwuTrace_succ {mP mC n : Type*} [Fintype mP] [Fintype mC] [DecidableEq mC] [Fintype n]
    (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (ε : ℝ) (useLineSearch : Bool) (t : ℕ) :
    mwuTrace P C ε useLineSearch (t + 1) =
      match mwuTrace P C ε useLineSearch t with
      | none => none
      | some st =>
        mwuStep (mwuScaledPacking ε P) C
          (mwuEta (Fintype.card mP + Fintype.card mC) (mwuInternalEps ε))
          (mwuInternalEps ε) useLineSearch st := by
  rfl

/-- Final output vector after `T` steps: `some x` when `S_T = ∅`, and `none` otherwise. -/
noncomputable def mwuOutput {mP mC n : Type*} [Fintype mP] [Fintype mC] [DecidableEq mC] [Fintype n]
    (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (ε : ℝ) (useLineSearch : Bool) (T : ℕ) :
    Option (n → ℝ) :=
  match mwuTrace P C ε useLineSearch T with
  | some (x, S) => if S = ∅ then some x else none
  | none => none

lemma mwuOutput_def {mP mC n : Type*} [Fintype mP] [Fintype mC] [DecidableEq mC] [Fintype n]
    (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (ε : ℝ) (useLineSearch : Bool) (T : ℕ) :
    mwuOutput P C ε useLineSearch T =
      match mwuTrace P C ε useLineSearch T with
      | some (x, S) => if S = ∅ then some x else none
      | none => none := by rfl

/-- Explicit `O(log²(m) * log(n / ε) / ε³)` iteration-count bound for both Algorithm 1 and
Algorithm 2 (`Õ(ε⁻³)`). -/
noncomputable def mwuConvergeBound (mP mC n : ℕ) (ε : ℝ) : ℕ :=
  let η := mwuEta (mP + mC) (mwuInternalEps ε)
  let δ := mwuDelta ε
  let phaseCount := ⌈(2 * Real.log (mP + mC) + 3 * η) / Real.log (6 / 5)⌉₊ + 2
  let largeStepsPerPhase := ⌈Real.log (8 * (n : ℝ) / ε) / Real.log (1 + 7 / (50 * η))⌉₊ + 1
  let smallStepsPerPhase :=
    ⌈Real.log (8 * (n : ℝ) / ε) / Real.log (1 + (5 / 27) * (δ / ((1 + δ) * η)))⌉₊ + 1
  phaseCount * (largeStepsPerPhase + smallStepsPerPhase)

lemma mwuConvergeBound_def (mP mC n : ℕ) (ε : ℝ) :
    mwuConvergeBound mP mC n ε =
      (let η := mwuEta (mP + mC) (mwuInternalEps ε)
       let δ := mwuDelta ε
       let phaseCount := ⌈(2 * Real.log (mP + mC) + 3 * η) / Real.log (6 / 5)⌉₊ + 2
       let largeStepsPerPhase := ⌈Real.log (8 * (n : ℝ) / ε) / Real.log (1 + 7 / (50 * η))⌉₊ + 1
       let smallStepsPerPhase :=
         ⌈Real.log (8 * (n : ℝ) / ε) / Real.log (1 + (5 / 27) * (δ / ((1 + δ) * η)))⌉₊ + 1
       phaseCount * (largeStepsPerPhase + smallStepsPerPhase)) := by rfl

lemma mwuEta_gt_two {mP mC : ℕ} (hmP : 0 < mP) (hmC : 0 < mC)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    2 < mwuEta (mP + mC) (mwuInternalEps ε) := by
  have hm : (2 : ℕ) ≤ mP + mC := by omega
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hlt := Real.log_two_gt_d9
    linarith
  have hlogm : (1 / 2 : ℝ) < Real.log ((mP + mC : ℕ) : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hm))
  rw [mwuEta_def, mwuInternalEps_def]
  have h1 : (2 : ℝ) < 20 / ε := by
    rw [lt_div_iff₀ hε0]
    nlinarith
  have h2 : (20 : ℝ) / ε < 10 * Real.log ((mP + mC : ℕ) : ℝ) / (ε / 4) := by
    rw [div_div_eq_mul_div, div_lt_div_iff₀ hε0 hε0]
    nlinarith
  exact h1.trans h2

private lemma mwu_init_potential_le {mP mC n : Type*} [Fintype mP] [Nonempty mP]
    [Fintype mC] [Fintype n] [Nonempty n]
    {P' : Matrix mP n ℝ} (hP'_col : ∀ i, ∃ j, 0 < P' j i)
    {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i)
    {ε' : ℝ} (hε' : 0 < ε') {S₀ : Finset mC} (hS₀ : S₀.Nonempty) :
    let η := mwuEta (Fintype.card mP + Fintype.card mC) ε'
    mwuPotentialOn S₀ η P' C (mwuInit ε' P') ≤ (6 / 5) * ε' := by
  dsimp only
  have hmP_pos : 0 < Fintype.card mP := Fintype.card_pos
  have hm_ge2 : (2 : ℝ) ≤ (Fintype.card mP + Fintype.card mC : ℕ) := by
    have hmC_pos : 0 < Fintype.card mC := Fintype.card_pos_iff.mpr ⟨hS₀.choose⟩
    exact_mod_cast (by omega : 2 ≤ Fintype.card mP + Fintype.card mC)
  have hlogm_pos : 0 < Real.log ((Fintype.card mP + Fintype.card mC : ℕ) : ℝ) :=
    Real.log_pos (by linarith)
  set η := mwuEta (Fintype.card mP + Fintype.card mC) ε'
  have hη_pos : 0 < η := by change 0 < mwuEta _ _; rw [mwuEta_def]; positivity
  have hP_max : (Finset.univ : Finset mP).sup' Finset.univ_nonempty
      (fun j ↦ (P' *ᵥ mwuInit ε' P') j) ≤ ε' :=
    Finset.sup'_le _ _ fun j _ ↦ mulVec_mwuInit_le hε'.le hP'_col j
  have hsmax : smax η (P' *ᵥ mwuInit ε' P') ≤
      ε' + Real.log (Fintype.card mP : ℝ) / η := by
    rw [smax_def]
    refine (smaxOn_le_max_add Finset.univ_nonempty hη_pos _).trans ?_
    simpa only [Finset.card_univ] using add_le_add_left hP_max _
  have hC_min : 0 ≤ S₀.inf' hS₀ (fun k ↦ (C *ᵥ mwuInit ε' P') k) :=
    Finset.le_inf' hS₀ _ fun k _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hC k i) (mwuInit_pos hε' hP'_col i).le
  have hsmin : -(Real.log (S₀.card : ℝ) / η) ≤ sminOn S₀ η (C *ᵥ mwuInit ε' P') := by
    have hsub := min_sub_le_sminOn hS₀ hη_pos (C *ᵥ mwuInit ε' P')
    linarith
  have hlogP_le : Real.log (Fintype.card mP : ℝ) / η ≤ ε' / 10 := by
    have hlogle : Real.log (Fintype.card mP : ℝ) ≤
        Real.log ((Fintype.card mP + Fintype.card mC : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hmP_pos) (by exact_mod_cast Nat.le_add_right _ _)
    change Real.log (Fintype.card mP : ℝ) / mwuEta _ _ ≤ _
    rw [mwuEta_def]
    calc
      Real.log (Fintype.card mP : ℝ) /
          (10 * Real.log ((Fintype.card mP + Fintype.card mC : ℕ) : ℝ) / ε')
          = ε' * Real.log (Fintype.card mP : ℝ) /
              (10 * Real.log ((Fintype.card mP + Fintype.card mC : ℕ) : ℝ)) := by
            field_simp [hlogm_pos.ne', hε'.ne']
      _ ≤ ε' * Real.log ((Fintype.card mP + Fintype.card mC : ℕ) : ℝ) /
              (10 * Real.log ((Fintype.card mP + Fintype.card mC : ℕ) : ℝ)) := by
            gcongr
      _ = ε' / 10 := by field_simp [hlogm_pos.ne']
  have hlogC_le : Real.log (S₀.card : ℝ) / η ≤ ε' / 10 := by
    have hS0_le : S₀.card ≤ Fintype.card mC := Finset.card_le_univ S₀
    have hlogle : Real.log (S₀.card : ℝ) ≤
        Real.log ((Fintype.card mP + Fintype.card mC : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hS₀.card_pos)
        (by exact_mod_cast hS0_le.trans (Nat.le_add_left _ _))
    change Real.log (S₀.card : ℝ) / mwuEta _ _ ≤ _
    rw [mwuEta_def]
    calc
      Real.log (S₀.card : ℝ) /
          (10 * Real.log ((Fintype.card mP + Fintype.card mC : ℕ) : ℝ) / ε')
          = ε' * Real.log (S₀.card : ℝ) /
              (10 * Real.log ((Fintype.card mP + Fintype.card mC : ℕ) : ℝ)) := by
            field_simp [hlogm_pos.ne', hε'.ne']
      _ ≤ ε' * Real.log ((Fintype.card mP + Fintype.card mC : ℕ) : ℝ) /
              (10 * Real.log ((Fintype.card mP + Fintype.card mC : ℕ) : ℝ)) := by
            gcongr
      _ = ε' / 10 := by field_simp [hlogm_pos.ne']
  rw [mwuPotentialOn_def]
  linarith

theorem mwuTrace_invariant {mP mC n : Type*} [Fintype mP] [Nonempty mP]
    [Fintype mC] [DecidableEq mC] [Fintype n] [Nonempty n]
    {P : Matrix mP n ℝ} (hP : ∀ j i, 0 ≤ P j i) (hP_col : ∀ i, ∃ j, 0 < P j i)
    {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool) :
    ∀ t : ℕ, match mwuTrace P C ε useLineSearch t with
      | none => True
      | some (x, S) =>
        let P' := mwuScaledPacking ε P
        let ε' := mwuInternalEps ε
        let η := mwuEta (Fintype.card mP + Fintype.card mC) ε'
        (∀ i, mwuInit ε' P' i ≤ x i) ∧
        (∀ k, k ∈ S ↔ (C *ᵥ x) k < 1) ∧
        (S.Nonempty → mwuPotentialOn S η P' C x ≤ (6 / 5) * ε') ∧
        (∀ j, (P' *ᵥ x) j ≤ 1 + (3 / 10) * ε + ε / 20) ∧
        (∀ j, (P *ᵥ x) j ≤ 1 + ε) := by
  classical
  let P' := mwuScaledPacking ε P
  let ε' := mwuInternalEps ε
  let η := mwuEta (Fintype.card mP + Fintype.card mC) ε'
  have hδ_pos : 0 < mwuDelta ε := by rw [mwuDelta_def]; positivity
  have h1δ_pos : 0 < 1 + mwuDelta ε := by linarith
  have hε'_pos : 0 < ε' := by change 0 < mwuInternalEps ε; rw [mwuInternalEps_def]; positivity
  have hε'_eq : ε' = ε / 4 := mwuInternalEps_def ε
  have hP' : ∀ j i, 0 ≤ P' j i := fun j i ↦
    mul_nonneg (inv_nonneg.mpr h1δ_pos.le) (hP j i)
  have hP'_col : ∀ i, ∃ j, 0 < P' j i := fun i ↦ by
    obtain ⟨j, hj⟩ := hP_col i
    exact ⟨j, mul_pos (inv_pos.mpr h1δ_pos) hj⟩
  have hmP_pos : 0 < Fintype.card mP := Fintype.card_pos
  have hstep_bound : ∀ {u : ℝ}, u ≤ 1 + (3 / 10) * ε + ε / 20 →
      (1 + mwuDelta ε) * u ≤ 1 + ε := fun {u} hu ↦ by
    rw [mwuDelta_def]
    nlinarith
  intro t
  induction t with
  | zero =>
    dsimp only [mwuTrace]
    set x₀ := mwuInit ε' P'
    set S₀ := Finset.univ.filter fun k : mC ↦ (C *ᵥ x₀) k < 1
    refine ⟨fun i ↦ le_rfl, fun k ↦ by simp [S₀], fun hS₀ ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · exact mwu_init_potential_le hP'_col hC hε'_pos hS₀
    · have hle := mulVec_mwuInit_le hε'_pos.le hP'_col j
      have hε'le : ε' ≤ 1 + (3 / 10) * ε + ε / 20 := by linarith
      exact hle.trans hε'le
    · have hPmul : (P *ᵥ x₀) j = (1 + mwuDelta ε) * (P' *ᵥ x₀) j := by
        change (P *ᵥ x₀) j = (1 + mwuDelta ε) * (mwuScaledPacking ε P *ᵥ x₀) j
        rw [mwuScaledPacking_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
          mul_inv_cancel_left₀ h1δ_pos.ne']
      rw [hPmul]
      have hle := mulVec_mwuInit_le hε'_pos.le hP'_col j
      have hε'le : ε' ≤ 1 + (3 / 10) * ε + ε / 20 := by linarith
      exact hstep_bound (hle.trans hε'le)
  | succ t ih =>
    dsimp only [mwuTrace]
    rcases htr : mwuTrace P C ε useLineSearch t with _ | ⟨x, S⟩
    · trivial
    · rw [htr] at ih
      rcases ih with ⟨hx_ge, hS_iff, hpot, hP'ub, hPub⟩
      have hx_pos : ∀ i, 0 < x i := fun i ↦ (mwuInit_pos hε'_pos hP'_col i).trans_le (hx_ge i)
      have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ (hx_pos i).le
      dsimp only [mwuStep]
      by_cases hS : S.Nonempty
      · have hmC_pos : 0 < Fintype.card mC := Fintype.card_pos_iff.mpr ⟨hS.choose⟩
        have hη_gt2 : 2 < η := mwuEta_gt_two hmP_pos hmC_pos hε0 hε1
        have hη_pos : 0 < η := by linarith
        have hpot_x : mwuPotentialOn S η P' C x ≤ (6 / 5) * ε' := hpot hS
        simp only [hS, ↓reduceDIte]
        set y := P' *ᵥ x
        set z := C *ᵥ x
        set g := packingGrad η P' y
        set h := coveringGradOn S η C z
        set d := mwuDirection η g h x
        by_cases hd : ∃ i, d i ≠ 0
        · simp only [hd, ↓reduceDIte]
          have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ mwuDirection_nonneg hη_pos g h hx_nn i
          have hdy_nn : ∀ j, 0 ≤ (P' *ᵥ d) j := fun j ↦
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP' j i) (hd_nn i)
          have hdy_pos : ∃ j, 0 < (P' *ᵥ d) j := by
            rcases hd with ⟨i₀, hi₀⟩
            have hi₀_pos : 0 < d i₀ := lt_of_le_of_ne (hd_nn i₀) (Ne.symm hi₀)
            obtain ⟨j₀, hj₀⟩ := hP'_col i₀
            refine ⟨j₀, lt_of_lt_of_le (mul_pos hj₀ hi₀_pos) ?_⟩
            exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hP' j₀ i) (hd_nn i))
              (Finset.mem_univ i₀)
          have hP'ub2 : ∀ j, (P' *ᵥ x) j ≤ 2 := fun j ↦ (hP'ub j).trans (by linarith)
          have hz_lt : ∀ k ∈ S, z k < 1 := fun k hk ↦ (hS_iff k).mp hk
          have hf1 : 1 ≤ bangForBuckOn S η y (P' *ᵥ d) z (C *ᵥ d) 1 :=
            one_le_bangForBuckOn_stdStep hS hη_pos hP' hC hx_nn hP'ub2 hz_lt hdy_pos
          set α := if useLineSearch = true then
            repairedStepSize S η y (P' *ᵥ d) z (C *ᵥ d) ε' else 1
          set x' := x + α • d
          set S' := S.filter fun k ↦ (C *ᵥ x') k < 1
          have hdz_nn : ∀ k ∈ S, 0 ≤ (C *ᵥ d) k := fun k _ ↦
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC k i) (hd_nn i)
          have hα_pos : 0 < α := by
            cases hls : useLineSearch
            · simp only [α, hls]; exact zero_lt_one
            · simp only [α, hls]
              exact (repairedStepSize_spec hS hη_pos y hdy_nn hdy_pos hz_lt hdz_nn hε'_pos hf1).1
          have hbfb : 1 ≤ bangForBuckOn S η y (P' *ᵥ d) z (C *ᵥ d) α := by
            cases hls : useLineSearch
            · simp only [α, hls]; exact hf1
            · simp only [α, hls]
              exact (repairedStepSize_spec hS hη_pos y hdy_nn hdy_pos hz_lt hdz_nn hε'_pos hf1).2.1
          have hbranch : 1 ≤ α ∨ S' = ∅ := by
            cases hls : useLineSearch
            · simp only [α, hls, Bool.false_eq_true, ↓reduceIte]; exact Or.inl le_rfl
            · obtain ⟨_, _, _, hdisj⟩ :=
                repairedStepSize_spec hS hη_pos y hdy_nn hdy_pos hz_lt hdz_nn hε'_pos hf1
              have hαeq : α = repairedStepSize S η y (P' *ᵥ d) z (C *ᵥ d) ε' := by
                simp only [α, hls, ↓reduceIte]
              rcases hdisj with heq1 | ⟨hge1, _⟩
              · refine Or.inr ?_
                rw [Finset.filter_eq_empty_iff]
                intro k hk
                rw [not_lt, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, hαeq]
                exact heq1.symm.le.trans (S.inf'_le (fun r ↦ z r +
                  repairedStepSize S η y (P' *ᵥ d) z (C *ᵥ d) ε' * (C *ᵥ d) r) hk)
              · exact Or.inl (hαeq ▸ hge1)
          simp only [hbranch, ↓reduceIte]
          have hPsi_pos : 0 < lineSearchPsi η y (P' *ᵥ d) α :=
            lineSearchPsi_pos hη_pos y hdy_nn hdy_pos hα_pos
          have hpot_stay : mwuPotentialOn S η P' C x' ≤ (6 / 5) * ε' :=
            ((mwuPotentialOn_le_iff_one_le_bangForBuckOn S η P' C hPsi_pos).mpr hbfb).trans hpot_x
          have hP'ub' : ∀ j, (P' *ᵥ x') j ≤ 1 + (3 / 10) * ε + ε / 20 := fun j ↦ by
            cases hls : useLineSearch
            · have hα1 : α = 1 := by simp [α, hls]
              have hprev_lt : (P' *ᵥ x) j < 1 + (3 / 10) * ε := by
                have hP'max : (P' *ᵥ x) j ≤ smax η (P' *ᵥ x) := by
                  rw [smax_def]
                  exact (Finset.le_sup' (P' *ᵥ x) (Finset.mem_univ j)).trans
                    (max_le_smaxOn Finset.univ_nonempty hη_pos _)
                have hsmin_lt : sminOn S η (C *ᵥ x) < 1 := by
                  obtain ⟨k₀, hk₀⟩ := id hS
                  exact (sminOn_le_min hS hη_pos _).trans_lt
                    ((S.inf'_le (C *ᵥ x) hk₀).trans_lt (hz_lt k₀ hk₀))
                have hpot' : smax η (P' *ᵥ x) - sminOn S η (C *ᵥ x) ≤ (6 / 5) * ε' := by
                  simpa [mwuPotentialOn_def] using hpot_x
                linarith
              have hprev_nn : 0 ≤ (P' *ᵥ x) j :=
                Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP' j i) (hx_nn i)
              have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ by
                change 0 ≤ packingGrad η P' y i
                rw [packingGrad_apply]
                exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hP' r i) (gradSmax_nonneg η y r)
              have hd_le : ∀ i, d i ≤ (1 / (2 * η)) * x i := fun i ↦ by
                rw [show d i = mwuDirection η g h x i from rfl, mwuDirection_apply]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_of_le_one_right (by positivity) (mwuGamma_le_one (hg_nn i))) (hx_nn i)
              have hdy_le : (P' *ᵥ d) j ≤ (1 / (2 * η)) * (P' *ᵥ x) j := by
                calc
                  (P' *ᵥ d) j = ∑ i : n, P' j i * d i := rfl
                  _ ≤ ∑ i : n, P' j i * ((1 / (2 * η)) * x i) :=
                    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hd_le i) (hP' j i)
                  _ = (1 / (2 * η)) * (P' *ᵥ x) j := by
                    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun i _ ↦ by ring
              have h12η : 1 / (2 * η) ≤ ε / 40 := by
                have hm_ge2 : (2 : ℝ) ≤ (Fintype.card mP + Fintype.card mC : ℕ) := by
                  exact_mod_cast (by omega : 2 ≤ Fintype.card mP + Fintype.card mC)
                have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
                  have hlt := Real.log_two_gt_d9
                  linarith
                have hlogm :
                    (1 / 2 : ℝ) < Real.log ((Fintype.card mP + Fintype.card mC : ℕ) : ℝ) :=
                  hlog2.trans_le (Real.log_le_log (by norm_num) (by linarith))
                have hη_ge : 20 / ε ≤ η := by
                  change 20 / ε ≤ mwuEta _ _
                  rw [mwuEta_def, hε'_eq, div_div_eq_mul_div, div_le_div_iff₀ hε0 hε0]
                  nlinarith
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hmul : 40 ≤ 2 * η * ε := by
                  have hmul' := mul_le_mul_of_nonneg_right hη_ge hε0.le
                  rw [div_mul_cancel₀ _ hε0.ne'] at hmul'
                  linarith
                linarith
              have hPx' : (P' *ᵥ x') j = (P' *ᵥ x) j + (P' *ᵥ d) j := by
                simp [x', hα1, Matrix.mulVec_add]
              have hstep_val : (P' *ᵥ x) j + (1 / (2 * η)) * (P' *ᵥ x) j ≤
                  (1 + ε / 40) * (1 + (3 / 10) * ε) := by
                nlinarith
              have hnum : (1 + ε / 40) * (1 + (3 / 10) * ε) ≤ 1 + (3 / 10) * ε + ε / 20 := by
                nlinarith
              linarith
            · obtain ⟨_, _, hinf_le1, _⟩ :=
                repairedStepSize_spec hS hη_pos y hdy_nn hdy_pos hz_lt hdz_nn hε'_pos hf1
              have hαeq : α = repairedStepSize S η y (P' *ᵥ d) z (C *ᵥ d) ε' := by
                simp only [α, hls, ↓reduceIte]
              have hP'max : (P' *ᵥ x') j ≤ smax η (P' *ᵥ x') := by
                rw [smax_def]
                exact (Finset.le_sup' (P' *ᵥ x') (Finset.mem_univ j)).trans
                  (max_le_smaxOn Finset.univ_nonempty hη_pos _)
              have hCmin : sminOn S η (C *ᵥ x') ≤ 1 := by
                refine (sminOn_le_min hS hη_pos _).trans ?_
                have hceq : S.inf' hS (C *ᵥ x') =
                    S.inf' hS (fun k ↦ z k +
                      repairedStepSize S η y (P' *ᵥ d) z (C *ᵥ d) ε' * (C *ᵥ d) k) := by
                  congr 1; ext k
                  simp [x', hαeq, z, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
                rw [hceq]
                exact hinf_le1
              have hpot' : smax η (P' *ᵥ x') - sminOn S η (C *ᵥ x') ≤ (6 / 5) * ε' := by
                simpa [mwuPotentialOn_def] using hpot_stay
              linarith
          refine ⟨fun i ↦ ?_, fun k ↦ ?_, fun hS' ↦ ?_, hP'ub', fun j ↦ ?_⟩
          · exact (hx_ge i).trans (le_add_of_nonneg_right (mul_nonneg hα_pos.le (hd_nn i)))
          · simp only [S', Finset.mem_filter, hS_iff]
            refine ⟨fun hk ↦ hk.2, fun hk_lt ↦ ⟨?_, hk_lt⟩⟩
            have hle_z : (C *ᵥ x) k ≤ (C *ᵥ x') k := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              exact le_add_of_nonneg_right (mul_nonneg hα_pos.le
                (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC k i) (hd_nn i)))
            exact hle_z.trans_lt hk_lt
          · exact (mwuPotentialOn_drop_le hS' (Finset.filter_subset _ S) hη_pos P' C
              hPsi_pos hbfb).trans hpot_x
          · have hPmul : (P *ᵥ x') j = (1 + mwuDelta ε) * (P' *ᵥ x') j := by
              change (P *ᵥ x') j = (1 + mwuDelta ε) * (mwuScaledPacking ε P *ᵥ x') j
              rw [mwuScaledPacking_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
                mul_inv_cancel_left₀ h1δ_pos.ne']
            rw [hPmul]
            exact hstep_bound (hP'ub' j)
        · simp only [hd, ↓reduceDIte]
      · split_ifs
        exact ⟨hx_ge, hS_iff, fun hne ↦ absurd hne hS, hP'ub, hPub⟩

/-- Soundness of both Algorithm 1 (`useLineSearch = false`) and Algorithm 2
(`useLineSearch = true`): whenever `mwuOutput P C ε useLineSearch T = some x`, `x` is a
`(1 + ε)`-relative approximate solution `IsMixedPCRelApprox P C ε x` (`0 < ε ≤ 1`). -/
theorem mwuOutput_sound {mP mC n : Type*} [Fintype mP] [Nonempty mP]
    [Fintype mC] [DecidableEq mC] [Fintype n] [Nonempty n]
    {P : Matrix mP n ℝ} (hP : ∀ j i, 0 ≤ P j i) (hP_col : ∀ i, ∃ j, 0 < P j i)
    {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool) (T : ℕ) {x : n → ℝ}
    (hout : mwuOutput P C ε useLineSearch T = some x) :
    IsMixedPCRelApprox P C ε x := by
  have hinv := mwuTrace_invariant hP hP_col hC hε0 hε1 useLineSearch T
  rw [mwuOutput] at hout
  rcases htr : mwuTrace P C ε useLineSearch T with _ | ⟨x', S'⟩
  · simp [htr] at hout
  · rw [htr] at hinv hout
    rcases hinv with ⟨hx_ge, hS_iff, -, -, hPub⟩
    by_cases hS : S' = ∅
    · simp only [hS, ↓reduceIte, Option.some.injEq] at hout
      subst hout
      have hδ_pos : 0 < mwuDelta ε := by rw [mwuDelta_def]; positivity
      have h1δ_pos : 0 < 1 + mwuDelta ε := by linarith
      have hε'_pos : 0 < mwuInternalEps ε := by rw [mwuInternalEps_def]; positivity
      have hP'_col : ∀ i, ∃ j, 0 < mwuScaledPacking ε P j i := fun i ↦ by
        obtain ⟨j, hj⟩ := hP_col i
        exact ⟨j, mul_pos (inv_pos.mpr h1δ_pos) hj⟩
      rw [isMixedPCRelApprox_iff]
      refine ⟨fun i ↦ (mwuInit_pos hε'_pos hP'_col i).le.trans (hx_ge i), hPub, fun k ↦ ?_⟩
      by_contra hlt
      have hk : k ∈ S' := (hS_iff k).mpr (not_le.mp hlt)
      simp [hS] at hk
    · simp [hS] at hout

/-- Infeasibility soundness of both Algorithm 1 (`useLineSearch = false`) and Algorithm 2
(`useLineSearch = true`): if `mwuTrace P C ε useLineSearch T = none`, then the mixed packing and
covering LP `(P, C)` has no feasible solution. -/
theorem mwuOutput_infeasible_sound {mP mC n : Type*} [Fintype mP] [Nonempty mP]
    [Fintype mC] [DecidableEq mC] [Fintype n] [Nonempty n]
    {P : Matrix mP n ℝ} (hP : ∀ j i, 0 ≤ P j i) (hP_col : ∀ i, ∃ j, 0 < P j i)
    {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool) :
    ∀ T : ℕ, mwuTrace P C ε useLineSearch T = none →
      ¬ ∃ xStar : n → ℝ, IsMixedPCFeasible P C xStar := by
  intro T hnone ⟨xStar, hfeas⟩
  rw [isMixedPCFeasible_iff] at hfeas
  have hδ_pos : 0 < mwuDelta ε := by rw [mwuDelta_def]; positivity
  have h1δ_pos : 0 < 1 + mwuDelta ε := by linarith
  have hε'_pos : 0 < mwuInternalEps ε := by rw [mwuInternalEps_def]; positivity
  set P' := mwuScaledPacking ε P
  set ε' := mwuInternalEps ε
  set η := mwuEta (Fintype.card mP + Fintype.card mC) ε'
  have hP' : ∀ j i, 0 ≤ P' j i := fun j i ↦ mul_nonneg (inv_nonneg.mpr h1δ_pos.le) (hP j i)
  have hP'_col : ∀ i, ∃ j, 0 < P' j i := fun i ↦ by
    obtain ⟨j, hj⟩ := hP_col i
    exact ⟨j, mul_pos (inv_pos.mpr h1δ_pos) hj⟩
  induction T with
  | zero => simp [mwuTrace] at hnone
  | succ t ih =>
    rcases htr : mwuTrace P C ε useLineSearch t with _ | ⟨x, S⟩
    · exact ih htr
    · have hinv := mwuTrace_invariant hP hP_col hC hε0 hε1 useLineSearch t
      rw [htr] at hinv
      rcases hinv with ⟨hx_ge, hS_iff, -, hP'ub, -⟩
      have hx_pos : ∀ i, 0 < x i := fun i ↦ (mwuInit_pos hε'_pos hP'_col i).trans_le (hx_ge i)
      have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ (hx_pos i).le
      have hstep_none : mwuStep P' C η ε' useLineSearch (x, S) = none := by
        simpa [mwuTrace, htr] using hnone
      dsimp only [mwuStep] at hstep_none
      by_cases hS : S.Nonempty
      · simp only [hS, ↓reduceDIte] at hstep_none
        have hmC_pos : 0 < Fintype.card mC := Fintype.card_pos_iff.mpr ⟨hS.choose⟩
        have hη_pos : 0 < η := zero_lt_two.trans (mwuEta_gt_two Fintype.card_pos hmC_pos hε0 hε1)
        set y := P' *ᵥ x
        set z := C *ᵥ x
        set g := packingGrad η P' y
        set h := coveringGradOn S η C z
        set d := mwuDirection η g h x
        have hg_le : g ⬝ᵥ xStar ≤ (1 + mwuDelta ε)⁻¹ := by
          have hP'feas : ∀ j, (P' *ᵥ xStar) j ≤ (1 + mwuDelta ε)⁻¹ := fun j ↦ by
            rw [show P' = mwuScaledPacking ε P from rfl, mwuScaledPacking_def, Matrix.smul_mulVec,
              Pi.smul_apply, smul_eq_mul]
            exact mul_le_of_le_one_right (inv_nonneg.mpr h1δ_pos.le) (hfeas.2.1 j)
          have hswap : g ⬝ᵥ xStar = gradSmax η y ⬝ᵥ (P' *ᵥ xStar) := by
            rw [show g = packingGrad η P' y from rfl, packingGrad_def, dotProduct_comm,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
          rw [hswap]
          calc
            gradSmax η y ⬝ᵥ (P' *ᵥ xStar)
                ≤ ∑ j : mP, gradSmax η y j * (1 + mwuDelta ε)⁻¹ :=
                  Finset.sum_le_sum fun j _ ↦
                    mul_le_mul_of_nonneg_left (hP'feas j) (gradSmax_nonneg η y j)
            _ = (1 + mwuDelta ε)⁻¹ := by
                  rw [← Finset.sum_mul, sum_gradSmax, one_mul]
        have hh_ge : 1 ≤ h ⬝ᵥ xStar := by
          have hswap : h ⬝ᵥ xStar = gradSminOn S η z ⬝ᵥ (C *ᵥ xStar) := by
            rw [show h = coveringGradOn S η C z from rfl, coveringGradOn_def, dotProduct_comm,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
          rw [hswap]
          calc
            1 = ∑ k ∈ S, gradSminOn S η z k * 1 := by simp [sum_gradSminOn hS]
            _ ≤ ∑ k ∈ S, gradSminOn S η z k * (C *ᵥ xStar) k :=
                  Finset.sum_le_sum fun k _ ↦
                    mul_le_mul_of_nonneg_left (hfeas.2.2 k) (gradSminOn_nonneg S η z k)
            _ ≤ gradSminOn S η z ⬝ᵥ (C *ᵥ xStar) :=
                  Finset.sum_le_univ_sum_of_nonneg fun k ↦ by
                    by_cases hk : k ∈ S
                    · exact mul_nonneg (gradSminOn_nonneg S η z k) (zero_le_one.trans (hfeas.2.2 k))
                    · simp [hk]
        have hgap : (1 + mwuDelta ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        have hsum_pos : 0 < ∑ i : n, (h i - g i) * xStar i := by
          have heq : ∑ i : n, (h i - g i) * xStar i = h ⬝ᵥ xStar - g ⬝ᵥ xStar := by
            simp only [dotProduct]
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          linarith
        obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ Finset.univ, 0 < (h i - g i) * xStar i := by
          by_contra hall
          push Not at hall
          have hle0 : ∑ i : n, (h i - g i) * xStar i ≤ 0 :=
            Finset.sum_nonpos fun i _ ↦ hall i (Finset.mem_univ i)
          linarith
        have hg_lt_h : g i₀ < h i₀ := by
          by_contra hge
          exact not_le.mpr hi₀ (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hge))
            (hfeas.1 i₀))
        have hh_pos : 0 < h i₀ := by
          have hg_nn : 0 ≤ g i₀ := by
            change 0 ≤ packingGrad η P' y i₀
            rw [packingGrad_apply]
            exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP' j i₀) (gradSmax_nonneg η y j)
          linarith
        have hgam_pos : 0 < mwuGamma g h i₀ := by
          rw [mwuGamma_of_pos hh_pos, lt_max_iff]
          exact Or.inr (sub_pos.mpr ((div_lt_one hh_pos).mpr hg_lt_h))
        have hd_pos : 0 < d i₀ := by
          rw [show d i₀ = mwuDirection η g h x i₀ from rfl, mwuDirection_apply]
          exact mul_pos (mul_pos (by positivity) hgam_pos) (hx_pos i₀)
        have hd : ∃ i, d i ≠ 0 := ⟨i₀, hd_pos.ne'⟩
        simp only [hd, ↓reduceDIte] at hstep_none
        have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ mwuDirection_nonneg hη_pos g h hx_nn i
        have hdy_nn : ∀ j, 0 ≤ (P' *ᵥ d) j := fun j ↦
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP' j i) (hd_nn i)
        have hdy_pos : ∃ j, 0 < (P' *ᵥ d) j := by
          obtain ⟨j₀, hj₀⟩ := hP'_col i₀
          refine ⟨j₀, lt_of_lt_of_le (mul_pos hj₀ hd_pos) ?_⟩
          exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hP' j₀ i) (hd_nn i))
            (Finset.mem_univ i₀)
        have hP'ub2 : ∀ j, (P' *ᵥ x) j ≤ 2 := fun j ↦ (hP'ub j).trans (by linarith)
        have hz_lt : ∀ k ∈ S, z k < 1 := fun k hk ↦ (hS_iff k).mp hk
        have hf1 : 1 ≤ bangForBuckOn S η y (P' *ᵥ d) z (C *ᵥ d) 1 :=
          one_le_bangForBuckOn_stdStep hS hη_pos hP' hC hx_nn hP'ub2 hz_lt hdy_pos
        have hdz_nn : ∀ k ∈ S, 0 ≤ (C *ᵥ d) k := fun k _ ↦
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC k i) (hd_nn i)
        cases useLineSearch
        · simp at hstep_none
        · obtain ⟨_, _, _, hdisj⟩ :=
            repairedStepSize_spec hS hη_pos y hdy_nn hdy_pos hz_lt hdz_nn hε'_pos hf1
          rcases hdisj with heq1 | ⟨hge1, _⟩
          · have hsempty :
                (S.filter fun k ↦
                  (C *ᵥ (x + repairedStepSize S η y (P' *ᵥ d) z (C *ᵥ d) ε' • d)) k < 1) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro k hk
              rw [not_lt, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul]
              exact heq1.symm.le.trans (S.inf'_le (fun r ↦ z r +
                repairedStepSize S η y (P' *ᵥ d) z (C *ᵥ d) ε' * (C *ᵥ d) r) hk)
            simp [hsempty] at hstep_none
          · simp [hge1] at hstep_none
      · simp [hS] at hstep_none

end Papers.arxiv_2307_03307
