module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alicia Cordero, Eva G. Villalba, Juan R.
   Torregrosa, Paula Triguero-Navarro, "Introducing memory to a family of multi-step
   multidimensional iterative methods with weight function", arXiv:2301.07991,
   https://arxiv.org/abs/2301.07991, DOI: https://doi.org/10.1016/j.exmath.2023.04.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07991.ConvergenceOrder
public import Papers.arxiv_2301_07991.MultiStepScheme

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Genuine-Carrier Counterexamples for Statement Discrepancies

Compiling counterexamples on `EuclideanSpace ℝ (Fin 1)` and `Matrix (Fin 1) (Fin 1) ℝ`
demonstrating two statement discrepancies in A. Cordero, E. G. Villalba, J. R. Torregrosa, and
P. Triguero-Navarro, *Introducing memory to a family of multi-step multidimensional iterative
methods with weight function* (`arXiv:2301.07991`, `arXiv:2301.07991v1`, *Expositiones
Mathematicae*, 2023), formalized under standard Lean axioms. Every counterexample satisfies all
standing and local hypotheses in every neighborhood of the simple root `α = 0`.

## Main declarations

- **Expansion point `0` vs. identity `1` for the matrix weight `H`**:
  `Papers.arxiv_2301_07991.quadCounterexampleMap`,
  `Papers.arxiv_2301_07991.zeroCenteredWeightMat`,
  `Papers.arxiv_2301_07991.contDiff_quadCounterexampleMap`,
  `Papers.arxiv_2301_07991.quadCounterexampleMap_zero`,
  `Papers.arxiv_2301_07991.isInvertible_fderiv_quadCounterexampleMap_zero`,
  `Papers.arxiv_2301_07991.contDiff_zeroCenteredWeightMat`,
  `Papers.arxiv_2301_07991.zeroCenteredWeightMat_zero`,
  `Papers.arxiv_2301_07991.fderiv_zeroCenteredWeightMat_zero`,
  `Papers.arxiv_2301_07991.fderiv_two_zeroCenteredWeightMat_zero`,
  `Papers.arxiv_2301_07991.exists_mem_nhds_not_hasOrder_swIterates_zeroCentered`,
  `Papers.arxiv_2301_07991.exists_mem_nhds_not_hasROrderAtLeast_swdIterates_zeroCentered`.
- **Auxiliary-point sign `v = z₁ + δ F(z₁)` vs. `v = z₁ - δ F(z₁)` for `SWD_3` and `SWK_3`**:
  `Papers.arxiv_2301_07991.invMatrixWeightFun1`,
  `Papers.arxiv_2301_07991.ofMatrixWeightFun_invMatrixWeightFun1`,
  `Papers.arxiv_2301_07991.isSecondOrderWeight_invMatrixWeightFun1`,
  `Papers.arxiv_2301_07991.exists_mem_nhds_not_hasROrderAtLeast_swdIterates_three`,
  `Papers.arxiv_2301_07991.cubicCounterexampleMap`,
  `Papers.arxiv_2301_07991.contDiff_cubicCounterexampleMap`,
  `Papers.arxiv_2301_07991.cubicCounterexampleMap_zero`,
  `Papers.arxiv_2301_07991.isInvertible_fderiv_cubicCounterexampleMap_zero`,
  `Papers.arxiv_2301_07991.exists_mem_nhds_not_hasROrderAtLeast_swkIterates_three`.

## Source correspondence

- Sections 2–3 (`Articulo_sinformato.tex`, lines 115–331):
  standing hypotheses on `F`, `α`, and `H(t)` for `\label{Method}`, `SWD_m`, and `SWK_m`.

## Formalization Notes

1. **Weight expansion point (`\label{Teorema1}` line 116 and `\label{TeoremaM1}` line 251)**:
   The statements write `H(0) = 1`, `H₁ = -1`, `‖H''(0)‖ < ∞` (and `H₂ = 2` at `0`), whereas the
   proofs expand `H(t^{(k)})` around `I` (`t^{(k)} → I`, lines 178–181). For `H(t) = I - t + t^2`,
   `H'(I) = +I` reduces `SW_2` to order `3 < 4` and `SWD_2` to R-order at most `(3 + √13) / 2`.
2. **Sign in `v^{(k)} = z₁^{(k)} + δ F(z₁^{(k)})` for `m ≥ 3` (`\label{TeoremaM1}` line 251)**:
   With `v^{(k)} = z₁^{(k)} + δ F(z₁^{(k)})` (line 72) and `δ_k = 2 [·, ·; F]⁻¹` (lines 241, 245),
   `SWD_3` has R-order at most `3 + √12 < 3 + √13` and `SWK_3` at most `3 + √15 < 3 + √17`.
-/

public section

namespace Papers.arxiv_2301_07991

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff Matrix.Norms.L2Operator Topology

private noncomputable def euc1Equiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 fun _ ↦ r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
  right_inv _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
    rfl

private noncomputable def unconjCLM (M : ℝ →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (euc1Equiv.symm.toContinuousLinearEquiv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
    (M.comp (euc1Equiv.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))

private lemma clm_real_eq_smul_id (M : ℝ →L[ℝ] ℝ) : M = (M 1) • ContinuousLinearMap.id ℝ ℝ := by
  ext; simp

private lemma clm_real_inverse_apply_one (M : ℝ →L[ℝ] ℝ) : M.inverse 1 = (M 1)⁻¹ := by
  have hM : M = (M 1) • (1 : ℝ →L[ℝ] ℝ) := clm_real_eq_smul_id M
  rw [hM, ContinuousLinearMap.inverse_smul, show (1 : ℝ →L[ℝ] ℝ).inverse = 1 from
    ContinuousLinearMap.inverse_id]
  simp

private lemma unconjCLM_eq_smul_id (M : ℝ →L[ℝ] ℝ) :
    unconjCLM M = (M 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  ext x i; obtain rfl : i = 0 := Subsingleton.elim i 0
  have hx : M (x 0) = M 1 * x 0 := by conv_lhs => rw [clm_real_eq_smul_id M]; simp [smul_eq_mul]
  change M (x 0) = _
  rw [hx]; simp [smul_eq_mul]

private lemma unconjCLM_inverse (M : ℝ →L[ℝ] ℝ) : (unconjCLM M).inverse = unconjCLM M.inverse := by
  rw [unconjCLM_eq_smul_id M, unconjCLM_eq_smul_id M.inverse, clm_real_inverse_apply_one]
  change ((M 1) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))).inverse = _
  rw [ContinuousLinearMap.inverse_smul,
    show (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)).inverse = 1 from
      ContinuousLinearMap.inverse_id]
  rfl

private lemma mat1_eq_smul_one (A : Matrix (Fin 1) (Fin 1) ℝ) : A = (A 0 0) • 1 := by
  ext i j; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0; simp

private lemma contDiff_lift1 {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ euc1Equiv.symm (f (euc1Equiv x))) :=
  (euc1Equiv.symm.toContinuousLinearEquiv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).contDiff.comp
    (hf.comp (euc1Equiv.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff)

private lemma hasFDerivAt_lift1 {f : ℝ → ℝ} {a f' : ℝ} (hf : HasDerivAt f f' a) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ euc1Equiv.symm (f (euc1Equiv x)))
      (f' • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (euc1Equiv.symm a) := by
  let L := (euc1Equiv.symm.toContinuousLinearEquiv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
  let Ls := (euc1Equiv.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
  have hcomp := (L.hasFDerivAt.comp a hf.hasFDerivAt).comp (euc1Equiv.symm a) Ls.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext x i; obtain rfl := Subsingleton.elim i 0
  change (L (Ls x * f')) 0 = (f' • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) x) 0
  have hL : ∀ r : ℝ, L r 0 = r := fun _ ↦ rfl
  have hLs : Ls x = x 0 := rfl
  rw [hL, hLs]
  change x 0 * f' = f' * x 0
  ring

private lemma genocchiDivDiff_lift1 {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (a b : ℝ) :
    genocchiDivDiff (fun x : EuclideanSpace ℝ (Fin 1) ↦ euc1Equiv.symm (f (euc1Equiv x)))
      (euc1Equiv.symm a) (euc1Equiv.symm b) = unconjCLM (genocchiDivDiff f a b) := by
  set F := fun x : EuclideanSpace ℝ (Fin 1) ↦ euc1Equiv.symm (f (euc1Equiv x))
  by_cases hab : a = b
  · subst hab
    have hd : HasDerivAt f (deriv f a) a :=
      (hf.differentiable (by simp)).differentiableAt.hasDerivAt
    rw [genocchiDivDiff_self, genocchiDivDiff_self, (hasFDerivAt_lift1 hd).fderiv,
      hd.hasFDerivAt.fderiv, unconjCLM_eq_smul_id]; simp
  · have hF1 : ContDiffOn ℝ 1 F univ :=
      ((contDiff_lift1 hf).of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).contDiffOn
    have hf1 : ContDiffOn ℝ 1 f (uIcc a b) :=
      (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).contDiffOn
    have hsec := genocchiDivDiff_apply_sub isOpen_univ (subset_univ _) hF1
      (x := euc1Equiv.symm a) (y := euc1Equiv.symm b)
    rw [show euc1Equiv.symm a - euc1Equiv.symm b = (a - b) • euc1Equiv.symm 1 by
      rw [← map_sub, ← map_smul, smul_eq_mul, mul_one], map_smul] at hsec
    have he1 := congrArg ((a - b)⁻¹ • ·) hsec
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul] at he1
    have hreal := genocchiDivDiff_real hab hf1
    rw [unconjCLM_eq_smul_id, hreal]
    ext x i; obtain rfl := Subsingleton.elim i 0
    have h10 : (euc1Equiv.symm 1) 0 = 1 := rfl
    have hx : x = (x 0) • euc1Equiv.symm 1 := by
      ext j; obtain rfl := Subsingleton.elim j 0; simp [h10]
    have he1_0 : (genocchiDivDiff F (euc1Equiv.symm a) (euc1Equiv.symm b) (euc1Equiv.symm 1)) 0 =
        (a - b)⁻¹ * (f a - f b) := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) he1
      change (genocchiDivDiff F (euc1Equiv.symm a) (euc1Equiv.symm b) (euc1Equiv.symm 1)) 0 =
        ((a - b)⁻¹ • (euc1Equiv.symm (f (euc1Equiv (euc1Equiv.symm a))) -
          euc1Equiv.symm (f (euc1Equiv (euc1Equiv.symm b))))) 0 at h0
      rw [h0]
      change (a - b)⁻¹ * ((euc1Equiv.symm (f a) - euc1Equiv.symm (f b)) 0) = _
      rfl
    conv_lhs => rw [hx, map_smul]
    change x 0 * (genocchiDivDiff F (euc1Equiv.symm a) (euc1Equiv.symm b) (euc1Equiv.symm 1)) 0 = _
    rw [he1_0]
    simp [div_eq_inv_mul]; ring

private lemma swOpStep_lift1 {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {H : (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))}
    {Hr : (ℝ →L[ℝ] ℝ) → (ℝ →L[ℝ] ℝ)} (hH : ∀ M, H (unconjCLM M) = unconjCLM (Hr M))
    (n : ℕ) (β δ : ℝ →L[ℝ] ℝ) (x : ℝ) :
    swOpStep (fun u ↦ euc1Equiv.symm (f (euc1Equiv u))) H (n + 2)
      (unconjCLM β) (unconjCLM δ) (euc1Equiv.symm x) =
      euc1Equiv.symm (swOpStep f Hr (n + 2) β δ x) := by
  set F := fun u : EuclideanSpace ℝ (Fin 1) ↦ euc1Equiv.symm (f (euc1Equiv u))
  have happ : ∀ (M : ℝ →L[ℝ] ℝ) (r : ℝ), unconjCLM M (euc1Equiv.symm r) = euc1Equiv.symm (M r) :=
    fun _ _ ↦ rfl
  have hcomp : ∀ M₁ M₂ : ℝ →L[ℝ] ℝ, unconjCLM (M₁.comp M₂) = (unconjCLM M₁).comp (unconjCLM M₂) :=
    fun _ _ ↦ by ext u; simp [unconjCLM]
  rw [swOpStep_succ_succ, swOpStep_succ_succ]
  have hw : euc1Equiv.symm x + unconjCLM β (F (euc1Equiv.symm x)) =
      euc1Equiv.symm (x + β (f x)) := by simp [F, happ, ← map_add]
  rw [hw, genocchiDivDiff_lift1 hf, unconjCLM_inverse]
  set Dwx := genocchiDivDiff f (x + β (f x)) x
  have hz₁ : euc1Equiv.symm x - unconjCLM Dwx.inverse (F (euc1Equiv.symm x)) =
      euc1Equiv.symm (x - Dwx.inverse (f x)) := by simp [F, happ, ← map_sub]
  rw [hz₁]; set z₁ := x - Dwx.inverse (f x)
  have hv : euc1Equiv.symm z₁ + unconjCLM δ (F (euc1Equiv.symm z₁)) =
      euc1Equiv.symm (z₁ + δ (f z₁)) := by simp [F, happ, ← map_add]
  rw [hv, genocchiDivDiff_lift1 hf, ← hcomp, hH, ← hcomp]
  set M := (Hr (Dwx.inverse.comp (genocchiDivDiff f z₁ (z₁ + δ (f z₁))))).comp Dwx.inverse
  suffices ∀ j : ℕ, ∀ z : ℝ, (swSubstep F (unconjCLM M))^[j] (euc1Equiv.symm z) =
      euc1Equiv.symm ((swSubstep f M)^[j] z) from this (n + 1) z₁
  intro j; induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [swSubstep_def, F, happ, ← map_sub]

private lemma tendsto_symm_zero_iff (seq : ℕ → ℝ) :
    Tendsto (fun k ↦ euc1Equiv.symm (seq k)) atTop (𝓝 0) ↔ Tendsto seq atTop (𝓝 0) :=
  ⟨fun h ↦ by simpa [Function.comp_def] using (euc1Equiv.continuous.tendsto 0).comp h,
   fun h ↦ by simpa [Function.comp_def] using (euc1Equiv.symm.continuous.tendsto 0).comp h⟩

private lemma hasROrderAtLeast_symm_zero_iff (seq : ℕ → ℝ) (p : ℝ) :
    HasROrderAtLeast (fun k ↦ euc1Equiv.symm (seq k)) 0 p ↔ HasROrderAtLeast seq 0 p := by
  simp_rw [hasROrderAtLeast_iff, tendsto_symm_zero_iff, sub_zero, euc1Equiv.symm.norm_map]

private lemma exists_pos_lt_and_symm_mem_nhds {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU : U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 1))) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ t ∈ Ioo 0 r₀, euc1Equiv.symm t ∈ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let t : ℝ := min (r₀ / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr₀) (half_pos hδ)
  refine ⟨t, ⟨ht_pos, (min_le_left _ _).trans_lt (half_lt_self hr₀)⟩, hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, euc1Equiv.symm.norm_map, Real.norm_of_nonneg ht_pos.le]
  exact (min_le_right _ _).trans_lt (half_lt_self hδ)

private lemma tendsto_zero_of_pos_le_half {seq : ℕ → ℝ}
    (hpos : ∀ k, 0 < seq k) (hhalf : ∀ k, seq (k + 1) ≤ seq k / 2) :
    Tendsto seq atTop (𝓝 0) := by
  have hgeom : ∀ k, seq k ≤ seq 0 * (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (hhalf k).trans ((div_le_div_of_nonneg_right ih zero_le_two).trans_eq (by ring))
  have hrhs : Tendsto (fun k : ℕ ↦ seq 0 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun k ↦ (hpos k).le) hgeom

private lemma exists_nhds_twoStep_counterexample
    {stepE : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {stepR : ℝ → ℝ → ℝ}
    (hstep : ∀ a b, stepE (euc1Equiv.symm a) (euc1Equiv.symm b) = euc1Equiv.symm (stepR a b))
    {r₀ c : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c) {a b : ℕ} (ha : 1 ≤ a) (hab : 2 ≤ a + b)
    (hbnd : ∀ x ∈ Ioo 0 r₀, ∀ y ∈ Ioo 0 r₀,
      c * x ^ a * y ^ b ≤ stepR x y ∧ stepR x y ≤ x / 2)
    {q : ℝ} (hq : ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2 < q)
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 1))) :
    ∃ xNegOne ∈ U, ∃ x₀ ∈ U,
      Tendsto (twoStepIterates stepE xNegOne x₀) atTop (𝓝 0) ∧
      ¬ HasROrderAtLeast (twoStepIterates stepE xNegOne x₀) 0 q := by
  obtain ⟨t, ht, htU⟩ := exists_pos_lt_and_symm_mem_nhds hU hr₀
  let seq : ℕ → ℝ := twoStepIterates stepR t t
  have hmem : ∀ k, seq k ∈ Ioo 0 r₀ := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · exact ht
      · obtain ⟨hl, hu⟩ := hbnd t ht t ht
        have hpos : 0 < c * t ^ a * t ^ b := by have := ht.1; positivity
        exact ⟨lt_of_lt_of_le hpos hl, hu.trans_lt (by linarith [ht.1, ht.2])⟩
      · have hk1 := ih (k + 1) (Nat.lt_succ_self _)
        have hk0 := ih k (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
        obtain ⟨hl, hu⟩ := hbnd (seq (k + 1)) hk1 (seq k) hk0
        rw [show seq (k + 2) = stepR (seq (k + 1)) (seq k) from
          twoStepIterates_succ_succ stepR t t k]
        exact ⟨lt_of_lt_of_le (by have := hk1.1; have := hk0.1; positivity) hl,
          hu.trans_lt (by linarith [hk1.1, hk1.2])⟩
  have hhalf : ∀ k, seq (k + 1) ≤ seq k / 2 := by
    rintro (_ | k)
    · exact (hbnd t ht t ht).2
    · simpa [seq, twoStepIterates_succ_succ] using (hbnd (seq (k + 1)) (hmem _) (seq k) (hmem _)).2
  have hn : ∀ m, ‖seq m - 0‖ = seq m := fun m ↦ by
    rw [sub_zero, Real.norm_of_nonneg (hmem m).1.le]
  have hrec : ∀ k ≥ 1, c * ‖seq k - 0‖ ^ a * ‖seq (k - 1) - 0‖ ^ b ≤ ‖seq (k + 1) - 0‖ := by
    intro k hk; simp_rw [hn]; change _ ≤ twoStepIterates stepR t t (k + 1)
    rw [twoStepIterates_succ_of_one_le stepR t t hk]
    exact (hbnd (seq k) (hmem k) (seq (k - 1)) (hmem (k - 1))).1
  have hlift : twoStepIterates stepE (euc1Equiv.symm t) (euc1Equiv.symm t) =
      fun k ↦ euc1Equiv.symm (seq k) := funext fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · simp [seq]
      · simp [seq, hstep]
      · rw [twoStepIterates_succ_succ, ih (k + 1) (Nat.lt_succ_self _),
          ih k (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)), hstep]
        exact congrArg euc1Equiv.symm (twoStepIterates_succ_succ stepR t t k).symm
  refine ⟨euc1Equiv.symm t, htU, euc1Equiv.symm t, htU, ?_, ?_⟩
  · rw [hlift, tendsto_symm_zero_iff]
    exact tendsto_zero_of_pos_le_half (fun k ↦ (hmem k).1) hhalf
  · rw [hlift, hasROrderAtLeast_symm_zero_iff]
    exact not_hasROrderAtLeast_of_lower_monomial_seq (fun k ↦ (hmem k).1.ne') hc ha hab hrec hq

/-! ### 1. Discrepancy 1: Expansion point `0` vs. identity `1` for weight `H` -/

/-- One-dimensional quadratic test map `x ↦ x + x^2` on `EuclideanSpace ℝ (Fin 1)` with simple
root at `0`. -/
def quadCounterexampleMap (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ x 0 + (x 0) ^ 2

/-- Definitional equation for `quadCounterexampleMap`. -/
theorem quadCounterexampleMap_def (x : EuclideanSpace ℝ (Fin 1)) :
    quadCounterexampleMap x = WithLp.toLp 2 fun _ ↦ x 0 + (x 0) ^ 2 := by
  rw [quadCounterexampleMap]

/-- Zero-centered quadratic matrix weight `H(t) = 1 - t + t * t` on `1 × 1` real matrices,
satisfying `H(0) = 1`, `H'(0) = -id`, and `H''(0)(U, U) = 2 U^2` at `t = 0` while having positive
first derivative `H'(1) = +id` at the identity matrix `1`. -/
def zeroCenteredWeightMat (t : Matrix (Fin 1) (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  1 - t + t * t

/-- Definitional equation for `zeroCenteredWeightMat`. -/
theorem zeroCenteredWeightMat_def (t : Matrix (Fin 1) (Fin 1) ℝ) :
    zeroCenteredWeightMat t = 1 - t + t * t := by
  rw [zeroCenteredWeightMat]

private def quadReal (u : ℝ) : ℝ := u + u ^ 2

private lemma contDiff_quadReal : ContDiff ℝ ⊤ quadReal :=
  contDiff_id.add (contDiff_id.pow 2)

private lemma genocchiDivDiff_quadReal (a b : ℝ) :
    genocchiDivDiff quadReal a b 1 = 1 + a + b := by
  by_cases hab : a = b
  · subst hab
    have hd : HasDerivAt quadReal (1 + 2 * a) a :=
      ((hasDerivAt_id' a).add (hasDerivAt_pow 2 a)).congr_deriv (by ring)
    rw [genocchiDivDiff_self, hd.hasFDerivAt.fderiv]; simp; ring
  · rw [genocchiDivDiff_real hab
      ((contDiff_quadReal.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).contDiffOn)]
    dsimp [quadReal]; field_simp [sub_ne_zero.mpr hab]; ring

/-- Analytic smoothness (`ContDiff ℝ ⊤`) of `quadCounterexampleMap`. -/
theorem contDiff_quadCounterexampleMap : ContDiff ℝ ⊤ quadCounterexampleMap :=
  contDiff_lift1 contDiff_quadReal

/-- The origin `0` is a root of `quadCounterexampleMap`. -/
@[simp]
theorem quadCounterexampleMap_zero : quadCounterexampleMap 0 = 0 := by
  ext i; simp [quadCounterexampleMap]

/-- The Fréchet derivative of `quadCounterexampleMap` at `0` is invertible. -/
theorem isInvertible_fderiv_quadCounterexampleMap_zero :
    (fderiv ℝ quadCounterexampleMap 0).IsInvertible := by
  have hd : HasDerivAt quadReal 1 0 :=
    ((hasDerivAt_id' (0 : ℝ)).add (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by ring)
  have hF : quadCounterexampleMap = fun x ↦ euc1Equiv.symm (quadReal (euc1Equiv x)) := rfl
  rw [hF, show (0 : EuclideanSpace ℝ (Fin 1)) = euc1Equiv.symm 0 from rfl,
    (hasFDerivAt_lift1 hd).fderiv, one_smul]
  exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩

/-- Analytic smoothness (`ContDiff ℝ ⊤`) of `zeroCenteredWeightMat`. -/
theorem contDiff_zeroCenteredWeightMat : ContDiff ℝ ⊤ zeroCenteredWeightMat :=
  (contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_id)

/-- At `t = 0`, `zeroCenteredWeightMat 0 = 1`. -/
@[simp]
theorem zeroCenteredWeightMat_zero : zeroCenteredWeightMat 0 = 1 := by
  simp [zeroCenteredWeightMat]

private noncomputable def zeroCenteredDerivMap (t : Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
  let B := ContinuousLinearMap.mul ℝ (Matrix (Fin 1) (Fin 1) ℝ);
  -ContinuousLinearMap.id ℝ (Matrix (Fin 1) (Fin 1) ℝ) + (B t + B.flip t)

private lemma hasFDerivAt_zeroCenteredWeightMat (t : Matrix (Fin 1) (Fin 1) ℝ) :
    HasFDerivAt zeroCenteredWeightMat (zeroCenteredDerivMap t) t := by
  let B := ContinuousLinearMap.mul ℝ (Matrix (Fin 1) (Fin 1) ℝ)
  have hsub : HasFDerivAt (fun x : Matrix (Fin 1) (Fin 1) ℝ ↦ 1 - x)
      (-ContinuousLinearMap.id ℝ (Matrix (Fin 1) (Fin 1) ℝ)) t :=
    ((hasFDerivAt_const (1 : Matrix (Fin 1) (Fin 1) ℝ) t).sub
      (hasFDerivAt_id (𝕜 := ℝ) t)).congr_fderiv (by ext u; simp)
  have hmul : HasFDerivAt (fun x : Matrix (Fin 1) (Fin 1) ℝ ↦ x * x) (B t + B.flip t) t :=
    (B.hasFDerivAt_of_bilinear (hasFDerivAt_id (𝕜 := ℝ) t)
      (hasFDerivAt_id (𝕜 := ℝ) t)).congr_fderiv (by ext u; simp [B])
  exact (hsub.add hmul).congr_fderiv (by ext u; simp [zeroCenteredDerivMap, B])

/-- At `t = 0`, the first Fréchet derivative of `zeroCenteredWeightMat` equals `-id`. -/
theorem fderiv_zeroCenteredWeightMat_zero :
    fderiv ℝ zeroCenteredWeightMat 0 =
      (-1 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [(hasFDerivAt_zeroCenteredWeightMat 0).fderiv]; ext u; simp [zeroCenteredDerivMap]

/-- At `t = 0`, the second Fréchet derivative of `zeroCenteredWeightMat` satisfies
`fderiv ℝ (fderiv ℝ zeroCenteredWeightMat) 0 U U = 2 • (U * U)` for all `1 × 1` matrices `U`. -/
theorem fderiv_two_zeroCenteredWeightMat_zero (U : Matrix (Fin 1) (Fin 1) ℝ) :
    fderiv ℝ (fderiv ℝ zeroCenteredWeightMat) 0 U U = (2 : ℝ) • (U * U) := by
  let B := ContinuousLinearMap.mul ℝ (Matrix (Fin 1) (Fin 1) ℝ)
  have hf : fderiv ℝ zeroCenteredWeightMat = zeroCenteredDerivMap :=
    funext fun t ↦ (hasFDerivAt_zeroCenteredWeightMat t).fderiv
  have hd2 : HasFDerivAt zeroCenteredDerivMap (B + B.flip) 0 :=
    ((hasFDerivAt_const (-ContinuousLinearMap.id ℝ _) 0).add
      (B.hasFDerivAt.add B.flip.hasFDerivAt)).congr_fderiv (by ext u v; simp)
  rw [hf, hd2.fderiv]; simp [B, two_smul]

private noncomputable def zeroCenteredRealWeight (M : ℝ →L[ℝ] ℝ) : ℝ →L[ℝ] ℝ :=
  (1 - M 1 + (M 1) ^ 2) • ContinuousLinearMap.id ℝ ℝ

private lemma ofMatrixWeightFun_zeroCentered_unconj (M : ℝ →L[ℝ] ℝ) :
    ofMatrixWeightFun zeroCenteredWeightMat (unconjCLM M) =
      unconjCLM (zeroCenteredRealWeight M) := by
  rw [ofMatrixWeightFun_def, unconjCLM_eq_smul_id, unconjCLM_eq_smul_id]
  let Φ := Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
  have h1 : Φ.symm ((M 1) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) =
      (M 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [map_smul Φ.symm, map_one Φ.symm]
  change Φ (zeroCenteredWeightMat (Φ.symm
    ((M 1) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))))) = _
  rw [h1, zeroCenteredWeightMat_def]
  have halg : (1 : Matrix (Fin 1) (Fin 1) ℝ) - (M 1) • 1 + ((M 1) • 1) * ((M 1) • 1) =
      (1 - M 1 + (M 1) ^ 2) • 1 := by
    ext i j; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0; simp; ring
  rw [halg, map_smul Φ, map_one Φ]
  change (1 - M 1 + (M 1) ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) =
    (zeroCenteredRealWeight M 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  simp [zeroCenteredRealWeight]

private lemma swStep_zeroCentered_quadReal_bounds {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 20)) :
    x ^ 3 ≤ swStep quadReal zeroCenteredRealWeight 2 1 1 x ∧
      swStep quadReal zeroCenteredRealWeight 2 1 1 x ≤ x / 2 := by
  rcases hx with ⟨hx0, hx20⟩
  have hdwx_eq : genocchiDivDiff quadReal
      (x + ((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 * quadReal x) x 1 = 1 + 3 * x + x ^ 2 := by
    rw [genocchiDivDiff_quadReal]; simp [quadReal]; ring
  rw [swStep_def, swOpStep_scalar_eval quadReal zeroCenteredRealWeight 0 _ _ x
    (by rw [hdwx_eq]; nlinarith)]
  rw [hdwx_eq]
  set dwx : ℝ := 1 + 3 * x + x ^ 2
  have hdwx_pos : 0 < dwx := by dsimp [dwx]; nlinarith
  set z₁ : ℝ := x - quadReal x / dwx
  have hz₁_eq : z₁ = x ^ 2 * (2 + x) / dwx := by
    dsimp [z₁, quadReal, dwx]; field_simp [hdwx_pos.ne']; ring
  have hz₁_gt : x ^ 2 < z₁ := by
    rw [hz₁_eq, lt_div_iff₀ hdwx_pos]
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
    have hfac : dwx < 2 + x := by dsimp [dwx]; nlinarith
    exact mul_lt_mul_of_pos_left hfac hx2_pos
  have hz₁_lt_3sq : z₁ < 3 * x ^ 2 := by rw [hz₁_eq, div_lt_iff₀ hdwx_pos]; dsimp [dwx]; nlinarith
  have hz₁_pos : 0 < z₁ := lt_trans (sq_pos_of_pos hx0) hz₁_gt
  have hz₁_lt_x : z₁ < x / 4 := by nlinarith
  have hdzv_eq : genocchiDivDiff quadReal z₁
      (z₁ + ((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 * quadReal z₁) 1 = 1 + 3 * z₁ + z₁ ^ 2 := by
    rw [genocchiDivDiff_quadReal]; simp [quadReal]; ring
  rw [hdzv_eq]; set dzv : ℝ := 1 + 3 * z₁ + z₁ ^ 2
  have ht_pos : 0 < dzv / dwx := div_pos (by dsimp [dzv]; nlinarith) hdwx_pos
  have ht_lt : dzv / dwx < 1 := (div_lt_one hdwx_pos).mpr (by dsimp [dzv, dwx]; nlinarith)
  set Hval : ℝ := zeroCenteredRealWeight ((dzv / dwx) • ContinuousLinearMap.id ℝ ℝ) 1
  have hH_val : Hval = 1 - dzv / dwx + (dzv / dwx) ^ 2 := by simp [Hval, zeroCenteredRealWeight]
  have hH_pos : 0 < Hval := by rw [hH_val]; nlinarith
  have hH_lt : Hval < 1 := by rw [hH_val]; nlinarith [mul_pos ht_pos (sub_pos.mpr ht_lt)]
  rw [Function.iterate_one, show z₁ - Hval / dwx * quadReal z₁ =
    z₁ * (1 - (Hval / dwx) * (1 + z₁)) by dsimp [quadReal]; ring]
  have hfac_gt : x < 1 - (Hval / dwx) * (1 + z₁) := by
    have h1 : (Hval / dwx) * (1 + z₁) < (1 + z₁) / dwx :=
      (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hH_lt hdwx_pos)
        (by linarith)).trans_eq (one_div_mul_eq_div _ _)
    have h2 : (1 + z₁) / dwx < 1 - x := by rw [div_lt_iff₀ hdwx_pos]; dsimp [dwx]; nlinarith
    linarith
  refine ⟨(mul_lt_mul'' hz₁_gt hfac_gt (sq_nonneg x) hx0.le).le.trans_eq' (by ring), ?_⟩
  have hpos : 0 < (Hval / dwx) * (1 + z₁) := by positivity
  nlinarith

/-- In every neighborhood of `0` in `EuclideanSpace ℝ (Fin 1)`, there exists `x₀` from which the
two-step memoryless iteration `SW_2` (`β = 1`, `δ = 1`) for `quadCounterexampleMap` and
`zeroCenteredWeightMat` converges to `0` yet has neither R-order nor Q-order at least `4`,
demonstrating the statement discrepancy when `H` is normalized at `0` rather than `1`. -/
theorem exists_mem_nhds_not_hasOrder_swIterates_zeroCentered :
    ∀ U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 1)), ∃ x₀ ∈ U,
      Tendsto (swIterates quadCounterexampleMap
        (ofMatrixWeightFun zeroCenteredWeightMat) 2 1 1 x₀) atTop (𝓝 0) ∧
      ¬ HasROrderAtLeast (swIterates quadCounterexampleMap
        (ofMatrixWeightFun zeroCenteredWeightMat) 2 1 1 x₀) 0 4 ∧
      ¬ HasQOrderAtLeast (swIterates quadCounterexampleMap
        (ofMatrixWeightFun zeroCenteredWeightMat) 2 1 1 x₀) 0 4 := by
  intro U hU
  obtain ⟨t, ht, htU⟩ := exists_pos_lt_and_symm_mem_nhds hU (by norm_num : (0 : ℝ) < 1 / 20)
  let seq : ℕ → ℝ := swIterates quadReal zeroCenteredRealWeight 2 1 1 t
  have hmem : ∀ k, seq k ∈ Ioo (0 : ℝ) (1 / 20) := fun k ↦ by
    induction k with
    | zero => exact ht
    | succ k ih =>
      obtain ⟨hl, hu⟩ := swStep_zeroCentered_quadReal_bounds ih
      rw [show seq (k + 1) = swStep quadReal zeroCenteredRealWeight 2 1 1 (seq k) from
        swIterates_succ _ _ _ _ _ _ _]
      exact ⟨lt_of_lt_of_le (pow_pos ih.1 3) hl, hu.trans_lt (by linarith [ih.1, ih.2])⟩
  have hhalf : ∀ k, seq (k + 1) ≤ seq k / 2 := fun k ↦ by
    simpa [seq, swIterates_succ] using (swStep_zeroCentered_quadReal_bounds (hmem k)).2
  have hn : ∀ m, ‖seq m - 0‖ = seq m := fun m ↦ by
    rw [sub_zero, Real.norm_of_nonneg (hmem m).1.le]
  have hrec : ∀ k ≥ 1, 1 * ‖seq k - 0‖ ^ 3 * ‖seq (k - 1) - 0‖ ^ 0 ≤ ‖seq (k + 1) - 0‖ := by
    intro k _; simp_rw [hn]; simp only [pow_zero, one_mul, mul_one, seq, swIterates_succ]
    exact (swStep_zeroCentered_quadReal_bounds (hmem k)).1
  have hq : (((3 : ℕ) : ℝ) + Real.sqrt (((3 : ℕ) : ℝ) ^ 2 + 4 * ((0 : ℕ) : ℝ))) / 2 < 4 := by
    push_cast; rw [show (3 : ℝ) ^ 2 + 4 * 0 = 3 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; norm_num
  have hnotR : ¬ HasROrderAtLeast seq 0 4 :=
    not_hasROrderAtLeast_of_lower_monomial_seq (fun k ↦ (hmem k).1.ne') one_pos
      (by omega) (by omega) hrec hq
  have hstep_lift : ∀ a : ℝ, swStep quadCounterexampleMap
      (ofMatrixWeightFun zeroCenteredWeightMat) 2 1 1 (euc1Equiv.symm a) =
        euc1Equiv.symm (swStep quadReal zeroCenteredRealWeight 2 1 1 a) := fun a ↦ by
    rw [swStep_def, swStep_def]
    have h1 : (1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) =
        unconjCLM ((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by rw [unconjCLM_eq_smul_id]; simp
    have hF : quadCounterexampleMap = fun u ↦ euc1Equiv.symm (quadReal (euc1Equiv u)) := rfl
    rw [h1, hF]
    exact swOpStep_lift1 contDiff_quadReal ofMatrixWeightFun_zeroCentered_unconj 0 _ _ a
  have hlift : swIterates quadCounterexampleMap
      (ofMatrixWeightFun zeroCenteredWeightMat) 2 1 1 (euc1Equiv.symm t) =
        fun k ↦ euc1Equiv.symm (seq k) := funext fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [swIterates_succ, ih, hstep_lift]
      exact congrArg euc1Equiv.symm (swIterates_succ _ _ _ _ _ _ _).symm
  refine ⟨euc1Equiv.symm t, htU, ?_, ?_, ?_⟩
  · rw [hlift, tendsto_symm_zero_iff]; exact tendsto_zero_of_pos_le_half (fun k ↦ (hmem k).1) hhalf
  · rwa [hlift, hasROrderAtLeast_symm_zero_iff]
  · rw [hlift]; intro hQ; exact hnotR (by
      rw [← hasROrderAtLeast_symm_zero_iff]
      exact hasROrderAtLeast_of_hasQOrderAtLeast (by norm_num) hQ)

private lemma swd_quadReal_prelim {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 20)) (hy : y ∈ Ioo (0 : ℝ) (1 / 20)) :
    let D := genocchiDivDiff quadReal x y
    let dwx := genocchiDivDiff quadReal (x + (-D.inverse) 1 * quadReal x) x 1
    let z₁ := x - quadReal x / dwx
    let v := z₁ + ((2 : ℝ) • D.inverse) 1 * quadReal z₁
    let dzv := genocchiDivDiff quadReal z₁ v 1
    1 < dwx ∧ dwx < 2 ∧ (1 / 4) * x ^ 2 * y < z₁ ∧ z₁ < x / 400 ∧
      2 * z₁ < v ∧ v < 4 * z₁ ∧ 1 < dzv ∧ dzv < 2 ∧ x / 2 < dwx - dzv := by
  rcases hx with ⟨hx0, hx20⟩; rcases hy with ⟨hy0, hy20⟩
  dsimp only; set D := genocchiDivDiff quadReal x y
  have hd_eq : D 1 = 1 + x + y := genocchiDivDiff_quadReal x y
  have hDinv : D.inverse 1 = (1 + x + y)⁻¹ := by rw [clm_real_inverse_apply_one, hd_eq]
  set w : ℝ := x + (-D.inverse) 1 * quadReal x
  have hw_eq : w = x * y / (1 + x + y) := by
    dsimp [w, quadReal]; rw [neg_apply, hDinv]
    field_simp [show 1 + x + y ≠ 0 by linarith]; ring
  have hw_gt : x * y / 2 < w := by
    rw [hw_eq]; exact div_lt_div_of_pos_left (mul_pos hx0 hy0) (by linarith) (by linarith)
  have hw_lt : w < x / 20 := by rw [hw_eq, div_lt_iff₀ (by linarith)]; nlinarith
  have hw_pos : 0 < w := lt_trans (by positivity) hw_gt
  set dwx : ℝ := genocchiDivDiff quadReal w x 1
  have hdwx_eq : dwx = 1 + w + x := genocchiDivDiff_quadReal w x
  have hdwx_gt : 1 < dwx := by linarith
  have hdwx_lt : dwx < 2 := by linarith
  set z₁ : ℝ := x - quadReal x / dwx
  have hz₁_eq : z₁ = x * w / dwx := by
    dsimp [z₁, quadReal]; rw [hdwx_eq]; field_simp [show 1 + w + x ≠ 0 by linarith]; ring
  have hz₁_gt : (1 / 4) * x ^ 2 * y < z₁ := calc
    (1 / 4) * x ^ 2 * y = (x * (x * y / 2)) / 2 := by ring
    _ < (x * w) / 2 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hw_gt hx0) zero_lt_two
    _ < x * w / dwx := div_lt_div_of_pos_left (mul_pos hx0 hw_pos) (by linarith) hdwx_lt
    _ = z₁ := hz₁_eq.symm
  have hz₁_lt : z₁ < x / 400 := calc
    z₁ = x * w / dwx := hz₁_eq
    _ < x * w / 1 := div_lt_div_of_pos_left (mul_pos hx0 hw_pos) zero_lt_one hdwx_gt
    _ < (1 / 20) * (x / 20) := by rw [div_one]; nlinarith
    _ = x / 400 := by ring
  have hz₁_pos : 0 < z₁ := lt_trans (by positivity) hz₁_gt
  set v : ℝ := z₁ + ((2 : ℝ) • D.inverse) 1 * quadReal z₁
  have hv_eq : v = z₁ + 2 * (z₁ + z₁ ^ 2) / (1 + x + y) := by
    dsimp [v, quadReal]; rw [smul_apply, hDinv, smul_eq_mul]; ring
  have hv_gt : 2 * z₁ < v := by
    have hdiv : z₁ < 2 * (z₁ + z₁ ^ 2) / (1 + x + y) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hv_lt : v < 4 * z₁ := by
    have hdiv : 2 * (z₁ + z₁ ^ 2) / (1 + x + y) < 3 * z₁ := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  set dzv : ℝ := genocchiDivDiff quadReal z₁ v 1
  have hdzv_eq : dzv = 1 + z₁ + v := genocchiDivDiff_quadReal z₁ v
  exact ⟨hdwx_gt, hdwx_lt, hz₁_gt, hz₁_lt, hv_gt, hv_lt, by linarith, by linarith, by linarith⟩

private lemma swdStep_zeroCentered_quadReal_bounds {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 20)) (hy : y ∈ Ioo (0 : ℝ) (1 / 20)) :
    (1 / 16) * x ^ 3 * y ^ 1 ≤ swdStep quadReal zeroCenteredRealWeight 2 x y ∧
      swdStep quadReal zeroCenteredRealWeight 2 x y ≤ x / 2 := by
  obtain ⟨hdwx_gt, hdwx_lt, hz₁_gt, hz₁_lt, _, _, hdzv_gt, _, hgap⟩ := swd_quadReal_prelim hx hy
  rw [swdStep_def, swOpStep_scalar_eval quadReal zeroCenteredRealWeight 0 _ _ x (by linarith)]
  set D := genocchiDivDiff quadReal x y
  set dwx := genocchiDivDiff quadReal (x + (-D.inverse) 1 * quadReal x) x 1
  set z₁ := x - quadReal x / dwx
  set dzv := genocchiDivDiff quadReal z₁ (z₁ + ((2 : ℝ) • D.inverse) 1 * quadReal z₁) 1
  have hz₁_pos : 0 < z₁ := lt_trans (by have := hx.1; have := hy.1; positivity) hz₁_gt
  have ht_pos : 0 < dzv / dwx := div_pos (by linarith) (by linarith)
  have ht_lt : dzv / dwx < 1 := (div_lt_one (by linarith)).mpr (by linarith [hx.1])
  set Hval : ℝ := zeroCenteredRealWeight ((dzv / dwx) • ContinuousLinearMap.id ℝ ℝ) 1
  have hH_val : Hval = 1 - dzv / dwx + (dzv / dwx) ^ 2 := by simp [Hval, zeroCenteredRealWeight]
  have hH_pos : 0 < Hval := by rw [hH_val]; nlinarith
  have hH_lt : Hval < 1 := by rw [hH_val]; nlinarith [mul_pos ht_pos (sub_pos.mpr ht_lt)]
  rw [Function.iterate_one, show z₁ - Hval / dwx * quadReal z₁ =
    z₁ * (1 - (Hval / dwx) * (1 + z₁)) by dsimp [quadReal]; ring]
  have hfac_gt : x / 4 < 1 - (Hval / dwx) * (1 + z₁) := by
    have h1 : (Hval / dwx) * (1 + z₁) < (1 + z₁) / dwx :=
      (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hH_lt (by linarith))
        (by linarith)).trans_eq (one_div_mul_eq_div _ _)
    have h2 : (1 + z₁) / dwx < 1 - x / 4 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith [hx.1, hx.2]
    linarith
  constructor
  · rw [pow_one]
    have hmul := mul_lt_mul'' hz₁_gt hfac_gt (by have := hx.1; have := hy.1; positivity)
      (by linarith [hx.1])
    linarith
  · have hpos : 0 < (Hval / dwx) * (1 + z₁) := by positivity
    nlinarith [hx.1]

/-- In every neighborhood of `0` in `EuclideanSpace ℝ (Fin 1)`, there exist initial points
`xNegOne` and `x₀` from which the memory iteration `SWD_2` for `quadCounterexampleMap` and
`zeroCenteredWeightMat` converges to `0` yet fails to achieve R-order `swdCorrOrder 2` (`2 + √6`),
demonstrating the statement discrepancy when `H` is normalized at `0` rather than `1`. -/
theorem exists_mem_nhds_not_hasROrderAtLeast_swdIterates_zeroCentered :
    ∀ U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 1)), ∃ xNegOne ∈ U, ∃ x₀ ∈ U,
      Tendsto (swdIterates quadCounterexampleMap
        (ofMatrixWeightFun zeroCenteredWeightMat) 2 xNegOne x₀) atTop (𝓝 0) ∧
      ¬ HasROrderAtLeast (swdIterates quadCounterexampleMap
        (ofMatrixWeightFun zeroCenteredWeightMat) 2 xNegOne x₀) 0 (swdCorrOrder 2) := by
  intro U hU
  have hstep : ∀ a b : ℝ, swdStep quadCounterexampleMap
      (ofMatrixWeightFun zeroCenteredWeightMat) 2 (euc1Equiv.symm a) (euc1Equiv.symm b) =
        euc1Equiv.symm (swdStep quadReal zeroCenteredRealWeight 2 a b) := fun a b ↦ by
    rw [swdStep_def, swdStep_def]
    have hF : quadCounterexampleMap = fun u ↦ euc1Equiv.symm (quadReal (euc1Equiv u)) := rfl
    have hneg : ∀ M : ℝ →L[ℝ] ℝ, -unconjCLM M = unconjCLM (-M) := fun _ ↦ by ext x; simp [unconjCLM]
    have hsm : ∀ M : ℝ →L[ℝ] ℝ, (2 : ℝ) • unconjCLM M = unconjCLM ((2 : ℝ) • M) :=
      fun _ ↦ by ext x; simp [unconjCLM]
    rw [hF, genocchiDivDiff_lift1 contDiff_quadReal, unconjCLM_inverse, hneg, hsm]
    exact swOpStep_lift1 contDiff_quadReal ofMatrixWeightFun_zeroCentered_unconj 0 _ _ a
  have hq : (((3 : ℕ) : ℝ) + Real.sqrt (((3 : ℕ) : ℝ) ^ 2 + 4 * ((1 : ℕ) : ℝ))) / 2 <
      swdCorrOrder 2 := by
    have h13 : Real.sqrt (13 : ℝ) < 4 := by
      have h4 : (4 : ℝ) = Real.sqrt 16 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hnum : (((3 : ℕ) : ℝ) + Real.sqrt (((3 : ℕ) : ℝ) ^ 2 + 4 * ((1 : ℕ) : ℝ))) / 2 =
        (3 + Real.sqrt 13) / 2 := by norm_num
    rw [hnum, swdCorrOrder_two_eq]
    have h6 : (2 : ℝ) < Real.sqrt 6 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨y₀, hy₀, x₀, hx₀, ht, hnR⟩ := exists_nhds_twoStep_counterexample hstep
    (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (0 : ℝ) < 1 / 16)
    (by omega) (by omega) (fun _ hx _ hy ↦ swdStep_zeroCentered_quadReal_bounds hx hy) hq hU
  have heq := funext (swdIterates_def quadCounterexampleMap
    (ofMatrixWeightFun zeroCenteredWeightMat) 2 y₀ x₀)
  exact ⟨y₀, hy₀, x₀, hx₀, heq ▸ ht, heq ▸ hnR⟩

/-! ### 2. Discrepancy 2: Sign in `v = z₁ + δ F(z₁)` for `SWD_3` and `SWK_3` -/

/-- Entrywise reciprocal weight `t ↦ ((t 0 0)⁻¹)` on `1 × 1` real matrices. -/
noncomputable def invMatrixWeightFun1 (t : Matrix (Fin 1) (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (t 0 0)⁻¹

/-- Definitional equation for `invMatrixWeightFun1`. -/
theorem invMatrixWeightFun1_def (t : Matrix (Fin 1) (Fin 1) ℝ) :
    invMatrixWeightFun1 t = Matrix.of fun _ _ ↦ (t 0 0)⁻¹ := by
  rw [invMatrixWeightFun1]

/-- On `EuclideanSpace ℝ (Fin 1)`, conjugating `invMatrixWeightFun1` via `Matrix.toEuclideanCLM`
coincides globally with the operator inverse weight `invWeightFun`. -/
theorem ofMatrixWeightFun_invMatrixWeightFun1 :
    ofMatrixWeightFun invMatrixWeightFun1 = invWeightFun := by
  ext t x; rw [ofMatrixWeightFun_def, invWeightFun_def]
  set A := (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).symm t
  have ht : t = (A 0 0) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
    simpa [A, map_smul, map_one] using
      congrArg (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)) (mat1_eq_smul_one A)
  have hinvA : invMatrixWeightFun1 A = (A 0 0)⁻¹ • 1 := by
    ext i j; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
    simp [invMatrixWeightFun1]
  have hid : (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)).inverse = 1 :=
    ContinuousLinearMap.inverse_id
  rw [hinvA, map_smul, map_one, ht, ContinuousLinearMap.inverse_smul, hid]

/-- The `1 × 1` matrix reciprocal weight `invMatrixWeightFun1` satisfies
`IsSecondOrderWeight invMatrixWeightFun1 (-1) 2` at the identity matrix `1`. -/
theorem isSecondOrderWeight_invMatrixWeightFun1 :
    IsSecondOrderWeight invMatrixWeightFun1 (-1) 2 := by
  let Φ : Matrix (Fin 1) (Fin 1) ℝ ≃ₗᵢ[ℝ]
      (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    { toLinearEquiv := (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv
      norm_map' := Matrix.l2_opNorm_toEuclideanCLM }
  let L := Φ.toContinuousLinearMap; let Ls := Φ.symm.toContinuousLinearMap
  let Eop := EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)
  let M₁ := Matrix (Fin 1) (Fin 1) ℝ
  have hH := isSecondOrderWeight_invWeightFun (E := EuclideanSpace ℝ (Fin 1))
  rw [isSecondOrderWeight_iff] at hH ⊢
  have heq : invMatrixWeightFun1 = fun A ↦ Ls (invWeightFun (L A)) := by
    ext A i j
    have h := congrFun ofMatrixWeightFun_invMatrixWeightFun1 (L A)
    have h' : (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)) (invMatrixWeightFun1 A) =
        invWeightFun (L A) := by
      simpa [ofMatrixWeightFun_def, L, Φ] using h
    have hs := congrArg Ls h'
    simpa [L, Ls, Φ] using congrFun (congrFun hs i) j
  have hL1 : L 1 = 1 := (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).map_one
  have hLs1 : Ls 1 = 1 := (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).symm.map_one
  have hcd : ContDiffAt ℝ 3 invMatrixWeightFun1 1 := by
    rw [heq]; exact (Ls.contDiff.contDiffAt.comp (L 1) (by simpa [hL1] using hH.1)).comp 1
      L.contDiff.contDiffAt
  have hval : invMatrixWeightFun1 1 = 1 := by
    rw [heq]; dsimp only; rw [hL1, hH.2.1, hLs1]
  let Ψ : (Eop →L[ℝ] Eop) →L[ℝ] (M₁ →L[ℝ] M₁) :=
    (ContinuousLinearMap.compL ℝ M₁ Eop M₁ Ls).comp
      ((ContinuousLinearMap.compL ℝ M₁ Eop Eop).flip L)
  have hev_diff : ∀ᶠ A in 𝓝 (1 : M₁), DifferentiableAt ℝ invWeightFun (L A) := by
    have hev_cd : ∀ᶠ t in 𝓝 (L 1), ContDiffAt ℝ 3 invWeightFun t := by
      simpa [hL1] using hH.1.eventually (by norm_num)
    exact (L.continuous.continuousAt.eventually hev_cd).mono fun _ ht ↦
      ht.differentiableAt (by norm_num)
  have hcomp_eq : ∀ {A : M₁}, DifferentiableAt ℝ invWeightFun (L A) →
      fderiv ℝ (fun B ↦ Ls (invWeightFun (L B))) A =
        (Ls.comp (fderiv ℝ invWeightFun (L A))).comp L := fun {A} hA ↦
    ((Ls.hasFDerivAt.comp (L A) hA.hasFDerivAt).comp A L.hasFDerivAt).fderiv
  have hev_fd : fderiv ℝ invMatrixWeightFun1 =ᶠ[𝓝 (1 : M₁)] ((Ψ ∘ fderiv ℝ invWeightFun) ∘ L) := by
    filter_upwards [hev_diff] with A hA
    rw [heq, hcomp_eq hA]; rfl
  have hfd1 : fderiv ℝ invMatrixWeightFun1 1 = (-1 : ℝ) • ContinuousLinearMap.id ℝ M₁ := by
    have hdiff1 : DifferentiableAt ℝ invWeightFun (L 1) := by
      rw [hL1]; exact hH.1.differentiableAt (by norm_num)
    rw [heq, hcomp_eq hdiff1]
    refine ContinuousLinearMap.ext fun U ↦ ?_
    simp only [comp_apply, hL1, hH.2.2.1, smul_apply, ContinuousLinearMap.id_apply, map_smul]
    congr 1
    exact StarAlgEquiv.symm_apply_apply (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)) U
  refine ⟨hcd, hval, hfd1, fun U ↦ ?_⟩
  have hdf : DifferentiableAt ℝ (fderiv ℝ invWeightFun) (L 1) := by
    rw [hL1]; exact (hH.1.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have h2 := ((Ψ.hasFDerivAt.comp (L 1) hdf.hasFDerivAt).comp (1 : M₁) L.hasFDerivAt).fderiv
  rw [hev_fd.fderiv_eq, h2]
  simp only [comp_apply, Ψ, compL_apply, flip_apply, hL1, hH.2.2.2 (L U), map_smul]
  congr 1; change (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).symm
    ((Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) U) *
      (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) U)) = U * U
  rw [← map_mul, StarAlgEquiv.symm_apply_apply]

private lemma invWeightFun_unconj (M : ℝ →L[ℝ] ℝ) :
    invWeightFun (unconjCLM M) = unconjCLM (invWeightFun M) := by
  rw [invWeightFun_def, invWeightFun_def, unconjCLM_inverse]

private lemma swdStep_inv_three_quadReal_bounds {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 20)) (hy : y ∈ Ioo (0 : ℝ) (1 / 20)) :
    (1 / 64) * x ^ 6 * y ^ 3 ≤ swdStep quadReal invWeightFun 3 x y ∧
      swdStep quadReal invWeightFun 3 x y ≤ x / 2 := by
  obtain ⟨hdwx_gt, _, hz₁_gt, hz₁_lt, hv_gt, _, hdzv_gt, hdzv_lt, _⟩ := swd_quadReal_prelim hx hy
  rw [swdStep_def, swOpStep_invWeightFun_scalar_eval quadReal 1 _ _ x (by linarith) (by linarith)]
  set D := genocchiDivDiff quadReal x y
  set dwx := genocchiDivDiff quadReal (x + (-D.inverse) 1 * quadReal x) x 1
  set z₁ := x - quadReal x / dwx
  set v := z₁ + ((2 : ℝ) • D.inverse) 1 * quadReal z₁
  set dzv := genocchiDivDiff quadReal z₁ v 1
  have hdzv_eq : dzv = 1 + z₁ + v := genocchiDivDiff_quadReal z₁ v
  have hz₁_pos : 0 < z₁ := lt_trans (by have := hx.1; have := hy.1; positivity) hz₁_gt
  set g : ℝ → ℝ := fun z ↦ z - quadReal z / dzv
  set z₂ : ℝ := g z₁
  have hz₂_eq : z₂ = z₁ * v / (1 + z₁ + v) := by
    dsimp [z₂, g, quadReal]; rw [hdzv_eq]; field_simp [show 1 + z₁ + v ≠ 0 by linarith]; ring
  have hz₂_gt : z₁ ^ 2 < z₂ := by rw [hz₂_eq, lt_div_iff₀ (by linarith)]; nlinarith
  have hz₂_lt_z₁ : z₂ < z₁ := by rw [hz₂_eq, div_lt_iff₀ (by linarith)]; nlinarith
  have hz₂_pos : 0 < z₂ := lt_trans (sq_pos_of_pos hz₁_pos) hz₂_gt
  set z₃ : ℝ := g z₂
  have hz₃_eq : z₃ = z₂ * (z₁ + v - z₂) / (1 + z₁ + v) := by
    dsimp [z₃, g, quadReal]; rw [hdzv_eq]; field_simp [show 1 + z₁ + v ≠ 0 by linarith]; ring
  have hz₃_gt : z₂ * z₁ < z₃ := by
    rw [hz₃_eq, lt_div_iff₀ (by linarith)]
    have hfac : z₁ * (1 + z₁ + v) < z₁ + v - z₂ := by nlinarith
    exact (mul_lt_mul_of_pos_left hfac hz₂_pos).trans_eq' (by ring)
  have hz₃_lt : z₃ < z₂ := by
    dsimp [z₃, g, quadReal]
    linarith [div_pos (by positivity : 0 < z₂ + z₂ ^ 2) (by linarith : 0 < dzv)]
  change (1 / 64) * x ^ 6 * y ^ 3 ≤ z₃ ∧ z₃ ≤ x / 2
  refine ⟨?_, by linarith [hx.1]⟩
  have hcube : ((1 / 4) * x ^ 2 * y) ^ 3 < z₁ ^ 3 :=
    pow_lt_pow_left₀ hz₁_gt (by have := hx.1; have := hy.1; positivity) (by omega)
  have hz₁_cube : z₁ ^ 3 < z₂ * z₁ := by
    simpa [pow_succ] using mul_lt_mul_of_pos_right hz₂_gt hz₁_pos
  linarith [show ((1 / 4) * x ^ 2 * y) ^ 3 = (1 / 64) * x ^ 6 * y ^ 3 by ring]

/-- In every neighborhood of `0` in `EuclideanSpace ℝ (Fin 1)`, there exist initial points
`xNegOne` and `x₀` from which the three-step memory iteration `SWD_3` for `quadCounterexampleMap`
and `invMatrixWeightFun1` converges to `0` yet fails to achieve R-order `swdCorrOrder 3`
(`3 + √13`), demonstrating the statement discrepancy for `m ≥ 3` under `v = z₁ + δ F(z₁)`. -/
theorem exists_mem_nhds_not_hasROrderAtLeast_swdIterates_three :
    ∀ U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 1)), ∃ xNegOne ∈ U, ∃ x₀ ∈ U,
      Tendsto (swdIterates quadCounterexampleMap
        (ofMatrixWeightFun invMatrixWeightFun1) 3 xNegOne x₀) atTop (𝓝 0) ∧
      ¬ HasROrderAtLeast (swdIterates quadCounterexampleMap
        (ofMatrixWeightFun invMatrixWeightFun1) 3 xNegOne x₀) 0 (swdCorrOrder 3) := by
  intro U hU; rw [ofMatrixWeightFun_invMatrixWeightFun1]
  have hstep : ∀ a b : ℝ, swdStep quadCounterexampleMap invWeightFun 3
      (euc1Equiv.symm a) (euc1Equiv.symm b) =
        euc1Equiv.symm (swdStep quadReal invWeightFun 3 a b) := fun a b ↦ by
    rw [swdStep_def, swdStep_def]
    have hF : quadCounterexampleMap = fun u ↦ euc1Equiv.symm (quadReal (euc1Equiv u)) := rfl
    have hneg : ∀ M : ℝ →L[ℝ] ℝ, -unconjCLM M = unconjCLM (-M) := fun _ ↦ by ext x; simp [unconjCLM]
    have hsm : ∀ M : ℝ →L[ℝ] ℝ, (2 : ℝ) • unconjCLM M = unconjCLM ((2 : ℝ) • M) :=
      fun _ ↦ by ext x; simp [unconjCLM]
    rw [hF, genocchiDivDiff_lift1 contDiff_quadReal, unconjCLM_inverse, hneg, hsm]
    exact swOpStep_lift1 contDiff_quadReal invWeightFun_unconj 1 _ _ a
  have hq : (((6 : ℕ) : ℝ) + Real.sqrt (((6 : ℕ) : ℝ) ^ 2 + 4 * ((3 : ℕ) : ℝ))) / 2 <
      swdCorrOrder 3 := by
    rw [pRoot_two_mul 3 3, ← swdOrder_def 3]; exact swdOrder_lt_swdCorrOrder (by norm_num)
  obtain ⟨y₀, hy₀, x₀, hx₀, ht, hnR⟩ := exists_nhds_twoStep_counterexample hstep
    (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (0 : ℝ) < 1 / 64)
    (by omega) (by omega) (fun _ hx _ hy ↦ swdStep_inv_three_quadReal_bounds hx hy) hq hU
  have heq := funext (swdIterates_def quadCounterexampleMap invWeightFun 3 y₀ x₀)
  exact ⟨y₀, hy₀, x₀, hx₀, heq ▸ ht, heq ▸ hnR⟩

/-- One-dimensional cubic test map `x ↦ x + x^2 + x^3` on `EuclideanSpace ℝ (Fin 1)` with simple
root at `0` and nonvanishing third derivative. -/
def cubicCounterexampleMap (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ x 0 + (x 0) ^ 2 + (x 0) ^ 3

/-- Definitional equation for `cubicCounterexampleMap`. -/
theorem cubicCounterexampleMap_def (x : EuclideanSpace ℝ (Fin 1)) :
    cubicCounterexampleMap x = WithLp.toLp 2 fun _ ↦ x 0 + (x 0) ^ 2 + (x 0) ^ 3 := by
  rw [cubicCounterexampleMap]

private def cubicReal (u : ℝ) : ℝ := u + u ^ 2 + u ^ 3

private lemma contDiff_cubicReal : ContDiff ℝ ⊤ cubicReal :=
  (contDiff_id.add (contDiff_id.pow 2)).add (contDiff_id.pow 3)

private lemma genocchiDivDiff_cubicReal (a b : ℝ) :
    genocchiDivDiff cubicReal a b 1 = 1 + a + b + (a ^ 2 + a * b + b ^ 2) := by
  by_cases hab : a = b
  · subst hab
    have hd : HasDerivAt cubicReal (1 + 2 * a + 3 * a ^ 2) a :=
      (((hasDerivAt_id' a).add (hasDerivAt_pow 2 a)).add (hasDerivAt_pow 3 a)).congr_deriv (by ring)
    rw [genocchiDivDiff_self, hd.hasFDerivAt.fderiv]; simp; ring
  · rw [genocchiDivDiff_real hab
      ((contDiff_cubicReal.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).contDiffOn)]
    dsimp [cubicReal]; field_simp [sub_ne_zero.mpr hab]; ring

/-- Analytic smoothness (`ContDiff ℝ ⊤`) of `cubicCounterexampleMap`. -/
theorem contDiff_cubicCounterexampleMap : ContDiff ℝ ⊤ cubicCounterexampleMap :=
  contDiff_lift1 contDiff_cubicReal

/-- The origin `0` is a root of `cubicCounterexampleMap`. -/
@[simp]
theorem cubicCounterexampleMap_zero : cubicCounterexampleMap 0 = 0 := by
  ext i; simp [cubicCounterexampleMap]

/-- The Fréchet derivative of `cubicCounterexampleMap` at `0` is invertible. -/
theorem isInvertible_fderiv_cubicCounterexampleMap_zero :
    (fderiv ℝ cubicCounterexampleMap 0).IsInvertible := by
  have hd : HasDerivAt cubicReal 1 0 :=
    (((hasDerivAt_id' (0 : ℝ)).add (hasDerivAt_pow 2 (0 : ℝ))).add
      (hasDerivAt_pow 3 (0 : ℝ))).congr_deriv (by ring)
  have hF : cubicCounterexampleMap = fun x ↦ euc1Equiv.symm (cubicReal (euc1Equiv x)) := rfl
  rw [hF, show (0 : EuclideanSpace ℝ (Fin 1)) = euc1Equiv.symm 0 from rfl,
    (hasFDerivAt_lift1 hd).fderiv, one_smul]
  exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩

private lemma swkStep_inv_three_cubicReal_bounds {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 20)) (hy : y ∈ Ioo (0 : ℝ) (1 / 20)) :
    (1 / 512) * x ^ 6 * y ^ 6 ≤ swkStep cubicReal invWeightFun 3 x y ∧
      swkStep cubicReal invWeightFun 3 x y ≤ x / 2 := by
  rcases hx with ⟨hx0, hx20⟩; rcases hy with ⟨hy0, hy20⟩
  set K := kurchatovDivDiff cubicReal x y
  have hk_eq : K 1 = 1 + 2 * x + (4 * x ^ 2 - 2 * x * y + y ^ 2) := by
    rw [show K = genocchiDivDiff cubicReal ((2 : ℝ) • x - y) y from kurchatovDivDiff_def _ _ _,
      genocchiDivDiff_cubicReal]; simp [smul_eq_mul]; ring
  have hk_gt : 1 < K 1 := by
    have hxy : 0 ≤ (x - y) ^ 2 := sq_nonneg _
    have h3 : 0 < 2 * x + 3 * x ^ 2 := by positivity
    nlinarith only [hk_eq, hxy, h3]
  have hk_lt : K 1 < 2 := by
    have hx2 : x ^ 2 < 1 / 400 := by nlinarith only [hx0, hx20]
    have hy2 : y ^ 2 < 1 / 400 := by nlinarith only [hy0, hy20]
    have hxy_pos : 0 < 2 * x * y := by positivity
    linarith only [hk_eq, hx0, hx20, hx2, hy2, hxy_pos]
  set q : ℝ := x + 3 * x ^ 2 - 2 * x * y + y ^ 2
  have hq_gt : (1 / 2) * y ^ 2 < q := by
    have h3 : 0 ≤ (3 * x - y) ^ 2 := sq_nonneg _
    dsimp [q]; nlinarith only [hx0, h3]
  have hq_lt : q < 1 / 10 := by
    have hx2 : x ^ 2 < 1 / 400 := by nlinarith only [hx0, hx20]
    have hy2 : y ^ 2 < 1 / 400 := by nlinarith only [hy0, hy20]
    have hxy : 0 < 2 * x * y := by positivity
    dsimp [q]; linarith only [hx20, hx2, hy2, hxy]
  set w : ℝ := x + (-K.inverse) 1 * cubicReal x
  have hw_eq : w = x * q / K 1 := by
    dsimp [w, cubicReal, q]; rw [neg_apply, clm_real_inverse_apply_one]
    field_simp [show K 1 ≠ 0 by linarith only [hk_gt]]; rw [hk_eq]; ring
  have hw_gt : (1 / 4) * x * y ^ 2 < w := calc
    (1 / 4) * x * y ^ 2 = (x * ((1 / 2) * y ^ 2)) / 2 := by ring
    _ < (x * q) / 2 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hq_gt hx0) zero_lt_two
    _ < x * q / K 1 := div_lt_div_of_pos_left (mul_pos hx0 (lt_trans (by positivity) hq_gt))
      (by linarith only [hk_gt]) hk_lt
    _ = w := hw_eq.symm
  have hw_lt : w < x / 10 := calc
    w = x * q / K 1 := hw_eq
    _ < x * q / 1 := div_lt_div_of_pos_left (mul_pos hx0 (lt_trans (by positivity) hq_gt))
      zero_lt_one hk_gt
    _ < x * (1 / 10) := by rw [div_one]; exact mul_lt_mul_of_pos_left hq_lt hx0
    _ = x / 10 := by ring
  have hw_pos : 0 < w := lt_trans (by positivity) hw_gt
  set dwx : ℝ := genocchiDivDiff cubicReal w x 1
  have hdwx_eq : dwx = 1 + w + x + (w ^ 2 + w * x + x ^ 2) := genocchiDivDiff_cubicReal w x
  have hdwx_gt : 1 < dwx := by
    have hsq : 0 ≤ w ^ 2 + w * x + x ^ 2 := by positivity
    linarith only [hdwx_eq, hw_pos, hx0, hsq]
  have hdwx_lt : dwx < 2 := by
    have hw20 : w < 1 / 200 := by linarith only [hw_lt, hx20]
    have hw2 : w ^ 2 < 1 / 40000 :=
      (pow_lt_pow_left₀ hw20 hw_pos.le (by decide : (2 : ℕ) ≠ 0)).trans_eq (by norm_num)
    have hwx : w * x < 1 / 4000 := by
      calc w * x < (1 / 200) * x := mul_lt_mul_of_pos_right hw20 hx0
        _ < (1 / 200) * (1 / 20) := mul_lt_mul_of_pos_left hx20 (by norm_num)
        _ = 1 / 4000 := by norm_num
    have hx2 : x ^ 2 < 1 / 400 :=
      (pow_lt_pow_left₀ hx20 hx0.le (by decide : (2 : ℕ) ≠ 0)).trans_eq (by norm_num)
    linarith only [hdwx_eq, hw20, hx20, hw2, hwx, hx2]
  set z₁ : ℝ := x - cubicReal x / dwx
  have hz₁_eq : z₁ = x * w * (1 + w + x) / dwx := by
    dsimp [z₁, cubicReal]; field_simp [show dwx ≠ 0 by linarith only [hdwx_gt]]; rw [hdwx_eq]; ring
  have hz₁_gt : (1 / 8) * x ^ 2 * y ^ 2 < z₁ := calc
    (1 / 8) * x ^ 2 * y ^ 2 = (x * ((1 / 4) * x * y ^ 2) * 1) / 2 := by ring
    _ < (x * w * (1 + w + x)) / 2 := div_lt_div_of_pos_right
      (mul_lt_mul'' (mul_lt_mul_of_pos_left hw_gt hx0) (by linarith only [hw_pos, hx0])
        (by positivity) zero_le_one) zero_lt_two
    _ < x * w * (1 + w + x) / dwx :=
        div_lt_div_of_pos_left (by positivity) (by linarith only [hdwx_gt]) hdwx_lt
    _ = z₁ := hz₁_eq.symm
  have hz₁_lt : z₁ < x / 10 := calc
    z₁ = x * w * ((1 + w + x) / dwx) := by rw [hz₁_eq, mul_div_assoc]
    _ < x * w * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith only [hdwx_gt])).mpr
      (by rw [hdwx_eq]; linarith only [show 0 < w ^ 2 + w * x + x ^ 2 by positivity]))
      (mul_pos hx0 hw_pos)
    _ = x * w := mul_one _
    _ < 1 * w := mul_lt_mul_of_pos_right (by linarith only [hx20]) hw_pos
    _ < 1 * (x / 10) := mul_lt_mul_of_pos_left hw_lt zero_lt_one
    _ = x / 10 := one_mul _
  have hz₁_lt_200 : z₁ < 1 / 200 := by linarith only [hz₁_lt, hx20]
  have hz₁_pos : 0 < z₁ := lt_trans (by positivity) hz₁_gt
  set v : ℝ := z₁ + ((2 : ℝ) • K.inverse) 1 * cubicReal z₁
  set r₁ : ℝ := 1 + z₁ + z₁ ^ 2
  have hz₁_sq_lt : z₁ ^ 2 < z₁ := calc
    z₁ ^ 2 = z₁ * z₁ := sq z₁
    _ < z₁ * 1 := mul_lt_mul_of_pos_left (by linarith only [hz₁_lt_200]) hz₁_pos
    _ = z₁ := mul_one z₁
  have hr₁_gt : 1 < r₁ := by dsimp [r₁]; linarith only [hz₁_pos, sq_nonneg z₁]
  have hr₁_lt : r₁ < 2 := by dsimp [r₁]; linarith only [hz₁_lt_200, hz₁_sq_lt]
  have hv_eq : v = z₁ + 2 * z₁ * r₁ / K 1 := by
    dsimp [v, cubicReal, r₁]; rw [smul_apply, clm_real_inverse_apply_one, smul_eq_mul]; ring
  have hv_gt : 2 * z₁ < v := by
    have hdiv : z₁ < 2 * z₁ * r₁ / K 1 := calc
      z₁ = (2 * z₁ * 1) / 2 := by ring
      _ < (2 * z₁ * r₁) / 2 := div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left hr₁_gt (by positivity)) zero_lt_two
      _ < 2 * z₁ * r₁ / K 1 := div_lt_div_of_pos_left (by positivity)
        (by linarith only [hk_gt]) hk_lt
    linarith only [hv_eq, hdiv]
  have hv_lt : v < 5 * z₁ := by
    have hdiv : 2 * z₁ * r₁ / K 1 < 4 * z₁ := calc
      2 * z₁ * r₁ / K 1 < 2 * z₁ * r₁ / 1 :=
        div_lt_div_of_pos_left (by positivity) zero_lt_one hk_gt
      _ < 2 * z₁ * 2 := by rw [div_one]; exact mul_lt_mul_of_pos_left hr₁_lt (by positivity)
      _ = 4 * z₁ := by ring
    linarith only [hv_eq, hdiv]
  have hv_pos : 0 < v := by linarith only [hv_gt, hz₁_pos]
  have hv_lt_40 : v < 1 / 40 := by linarith only [hv_lt, hz₁_lt_200]
  set dzv : ℝ := genocchiDivDiff cubicReal z₁ v 1
  have hdzv_eq : dzv = 1 + z₁ + v + (z₁ ^ 2 + z₁ * v + v ^ 2) := genocchiDivDiff_cubicReal z₁ v
  have hdzv_gt : 1 < dzv := by
    have hsq : 0 ≤ z₁ ^ 2 + z₁ * v + v ^ 2 := by positivity
    linarith only [hdzv_eq, hz₁_pos, hv_pos, hsq]
  have hdzv_lt : dzv < 2 := by
    have hzv : z₁ * v < 1 / 8000 := calc
      z₁ * v < (1 / 200) * v := mul_lt_mul_of_pos_right hz₁_lt_200 hv_pos
      _ < (1 / 200) * (1 / 40) := mul_lt_mul_of_pos_left hv_lt_40 (by norm_num)
      _ = 1 / 8000 := by norm_num
    have hv2 : v ^ 2 < 1 / 1600 :=
      (pow_lt_pow_left₀ hv_lt_40 hv_pos.le (by decide : (2 : ℕ) ≠ 0)).trans_eq (by norm_num)
    linarith only [hdzv_eq, hz₁_lt_200, hv_lt_40, hz₁_sq_lt, hzv, hv2]
  rw [swkStep_def, swOpStep_invWeightFun_scalar_eval cubicReal 1 (-K.inverse)
    ((2 : ℝ) • K.inverse) x (by linarith only [hdwx_gt]) (by linarith only [hdzv_gt])]
  set g : ℝ → ℝ := fun z ↦ z - cubicReal z / dzv
  set z₂ : ℝ := g z₁
  have hz₂_eq : z₂ = z₁ * v * (1 + z₁ + v) / dzv := by
    dsimp [z₂, g, cubicReal]; field_simp [show dzv ≠ 0 by linarith only [hdzv_gt]]
    rw [hdzv_eq]; ring
  have hz₂_gt : z₁ ^ 2 < z₂ := calc
    z₁ ^ 2 = (z₁ * (2 * z₁) * 1) / 2 := by ring
    _ < (z₁ * v * (1 + z₁ + v)) / 2 := div_lt_div_of_pos_right
      (mul_lt_mul'' (mul_lt_mul_of_pos_left hv_gt hz₁_pos) (by linarith only [hz₁_pos, hv_pos])
        (by positivity) zero_le_one) zero_lt_two
    _ < z₁ * v * (1 + z₁ + v) / dzv :=
        div_lt_div_of_pos_left (by positivity) (by linarith only [hdzv_gt]) hdzv_lt
    _ = z₂ := hz₂_eq.symm
  have hz₂_lt_z₁ : z₂ < z₁ := calc
    z₂ = z₁ * v * ((1 + z₁ + v) / dzv) := by rw [hz₂_eq, mul_div_assoc]
    _ < z₁ * v * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith only [hdzv_gt])).mpr
      (by rw [hdzv_eq]; linarith only [show 0 < z₁ ^ 2 + z₁ * v + v ^ 2 by positivity]))
      (by positivity)
    _ = z₁ * v := mul_one _
    _ < z₁ * 1 := mul_lt_mul_of_pos_left (by linarith only [hv_lt_40]) hz₁_pos
    _ = z₁ := mul_one _
  have hz₂_pos : 0 < z₂ := lt_trans (sq_pos_of_pos hz₁_pos) hz₂_gt
  set z₃ : ℝ := g z₂
  have hz₃_eq : z₃ = z₂ * ((z₁ - z₂) * (1 + z₁ + z₂) + v * (1 + z₁ + v)) / dzv := by
    dsimp [z₃, g, cubicReal]; field_simp [show dzv ≠ 0 by linarith only [hdzv_gt]]
    rw [hdzv_eq]; ring
  have hz₃_gt : z₂ * z₁ < z₃ := by
    rw [hz₃_eq, lt_div_iff₀ (by linarith only [hdzv_gt])]
    have hdiff_pos : 0 < (z₁ - z₂) * (1 + z₁ + z₂) :=
      mul_pos (by linarith only [hz₂_lt_z₁]) (by linarith only [hz₁_pos, hz₂_pos])
    have hv_prod : z₁ * 2 < v * (1 + z₁ + v) := calc
      z₁ * 2 = (2 * z₁) * 1 := by ring
      _ < v * 1 := mul_lt_mul_of_pos_right hv_gt zero_lt_one
      _ < v * (1 + z₁ + v) := mul_lt_mul_of_pos_left (by linarith only [hz₁_pos, hv_pos]) hv_pos
    have hdzv_prod : z₁ * dzv < z₁ * 2 := mul_lt_mul_of_pos_left hdzv_lt hz₁_pos
    have hsum : z₁ * dzv < (z₁ - z₂) * (1 + z₁ + z₂) + v * (1 + z₁ + v) :=
      by linarith only [hdiff_pos, hv_prod, hdzv_prod]
    exact (mul_lt_mul_of_pos_left hsum hz₂_pos).trans_eq' (by ring)
  have hz₃_lt : z₃ < z₂ := by
    have hpos : 0 < (z₂ + z₂ ^ 2 + z₂ ^ 3) / dzv :=
      div_pos (by positivity) (by linarith only [hdzv_gt])
    change z₂ - (z₂ + z₂ ^ 2 + z₂ ^ 3) / dzv < z₂
    linarith only [hpos]
  change (1 / 512) * x ^ 6 * y ^ 6 ≤ z₃ ∧ z₃ ≤ x / 2
  refine ⟨?_, (hz₃_lt.trans hz₂_lt_z₁).le.trans (hz₁_lt.le.trans (by linarith only [hx0]))⟩
  have hcube : ((1 / 8) * x ^ 2 * y ^ 2) ^ 3 < z₁ ^ 3 :=
    pow_lt_pow_left₀ hz₁_gt (by positivity) (by omega)
  have hz₁_cube : z₁ ^ 3 < z₂ * z₁ := by
    simpa [pow_succ] using mul_lt_mul_of_pos_right hz₂_gt hz₁_pos
  exact (show (1 / 512) * x ^ 6 * y ^ 6 = ((1 / 8) * x ^ 2 * y ^ 2) ^ 3 by ring).le.trans
    (hcube.trans (hz₁_cube.trans hz₃_gt)).le

/-- In every neighborhood of `0` in `EuclideanSpace ℝ (Fin 1)`, there exist initial points
`xNegOne` and `x₀` from which the three-step Kurchatov memory iteration `SWK_3` for
`cubicCounterexampleMap` and `invMatrixWeightFun1` converges to `0` yet fails to achieve R-order
`swkCorrOrder 3` (`3 + √17`), demonstrating the statement discrepancy for `m ≥ 3` under
`v = z₁ + δ F(z₁)`. -/
theorem exists_mem_nhds_not_hasROrderAtLeast_swkIterates_three :
    ∀ U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 1)), ∃ xNegOne ∈ U, ∃ x₀ ∈ U,
      Tendsto (swkIterates cubicCounterexampleMap
        (ofMatrixWeightFun invMatrixWeightFun1) 3 xNegOne x₀) atTop (𝓝 0) ∧
      ¬ HasROrderAtLeast (swkIterates cubicCounterexampleMap
        (ofMatrixWeightFun invMatrixWeightFun1) 3 xNegOne x₀) 0 (swkCorrOrder 3) := by
  intro U hU; rw [ofMatrixWeightFun_invMatrixWeightFun1]
  have hstep : ∀ a b : ℝ, swkStep cubicCounterexampleMap invWeightFun 3
      (euc1Equiv.symm a) (euc1Equiv.symm b) =
        euc1Equiv.symm (swkStep cubicReal invWeightFun 3 a b) := fun a b ↦ by
    rw [swkStep_def, swkStep_def, kurchatovDivDiff_def, kurchatovDivDiff_def]
    have h2 : (2 : ℝ) • euc1Equiv.symm a - euc1Equiv.symm b =
        euc1Equiv.symm ((2 : ℝ) • a - b) := by rw [← map_smul, ← map_sub]
    have hF : cubicCounterexampleMap = fun u ↦ euc1Equiv.symm (cubicReal (euc1Equiv u)) := rfl
    have hneg : ∀ M : ℝ →L[ℝ] ℝ, -unconjCLM M = unconjCLM (-M) := fun _ ↦ by ext x; simp [unconjCLM]
    have hsm : ∀ M : ℝ →L[ℝ] ℝ, (2 : ℝ) • unconjCLM M = unconjCLM ((2 : ℝ) • M) :=
      fun _ ↦ by ext x; simp [unconjCLM]
    rw [h2, hF, genocchiDivDiff_lift1 contDiff_cubicReal, unconjCLM_inverse, hneg, hsm]
    exact swOpStep_lift1 contDiff_cubicReal invWeightFun_unconj 1 _ _ a
  have hq : (((6 : ℕ) : ℝ) + Real.sqrt (((6 : ℕ) : ℝ) ^ 2 + 4 * ((6 : ℕ) : ℝ))) / 2 <
      swkCorrOrder 3 := by
    have hlhs : (((6 : ℕ) : ℝ) + Real.sqrt (((6 : ℕ) : ℝ) ^ 2 + 4 * ((6 : ℕ) : ℝ))) / 2 =
        swkOrder 3 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pRoot_two_mul 3 6, swkOrder_def 3]
      norm_num
    rw [hlhs]
    exact swkOrder_lt_swkCorrOrder (by norm_num)
  obtain ⟨y₀, hy₀, x₀, hx₀, ht, hnR⟩ := exists_nhds_twoStep_counterexample hstep
    (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (0 : ℝ) < 1 / 512)
    (by omega) (by omega) (fun _ hx _ hy ↦ swkStep_inv_three_cubicReal_bounds hx hy) hq hU
  have heq := funext (swkIterates_def cubicCounterexampleMap invWeightFun 3 y₀ x₀)
  exact ⟨y₀, hy₀, x₀, hx₀, heq ▸ ht, heq ▸ hnR⟩

end Papers.arxiv_2301_07991
