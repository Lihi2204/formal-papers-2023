module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Ping Liu, "Stability of the non-Hermitian skin effect",
   arXiv:2308.06124 (v1), https://arxiv.org/abs/2308.06124. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06124.GaugeSpectrum

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Theorem 2.1(ii) Subwavelength Asymptotics Errata Counterexamples

This module establishes explicit standard-Lean-axioms counterexamples (`N = 2`, `ℓ = s = γ = 1`)
for the three discrepancies in Theorem 2.1(ii) of
`stabilityofskineffect2.tex`:

- `Papers.arxiv_2308_06124.errata_subwavelength_fixed_kappa_counterexample`: fixing bulk
  modulus `κ > 0` independent of `δ` forces `m.waveSpeed = √(κ δ) → 0` and breaks the
  asymptotics even under `O(√δ)` spatial error.
- `Papers.arxiv_2308_06124.errata_subwavelength_mode_order_counterexample`: even with fixed
  wave speed `v = 1` (`κ = 1 / δ, ρ = 1 / δ, ρ_b = 1`), the literal `O(δ)` eigenmode error bound
  fails on `[-1, 1]` because outgoing Sommerfeld radiation produces a `Θ(√δ)` spatial shift.
- `Papers.arxiv_2308_06124.errata_subwavelength_rhob_counterexample`: when `ρ_b ≠ 1` (`ρ_b = 2`),
  the interior damped wave ODE yields `𝒞^{γ ρ_b}` rather than `𝒞^γ`, refuting the unrescaled
  matrix `ODE.gaugeCapMat N γ ℓ s` even under fixed `v = 1` and `O(√δ)` mode error.

## Main declarations

- `Papers.arxiv_2308_06124.SubwavelengthModeTracking`: transparent `Prop` predicate capturing
  uniform `δ → 0⁺` tracking of a capacitance eigenpair on `[-R, R]`.
- `Papers.arxiv_2308_06124.errata_subwavelength_fixed_kappa_counterexample`
- `Papers.arxiv_2308_06124.errata_subwavelength_mode_order_counterexample`
- `Papers.arxiv_2308_06124.errata_subwavelength_rhob_counterexample`

## Source correspondence

- `\label{thm:gauge}`(ii) (`stabilityofskineffect2.tex:256, 281–327`):
  `SubwavelengthModeTracking`, `errata_subwavelength_fixed_kappa_counterexample`,
  `errata_subwavelength_mode_order_counterexample`,
  `errata_subwavelength_rhob_counterexample`.
-/

public section

open Filter
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2308_06124

section Helpers

private lemma coth_half_gt_one : 1 < Real.coth (1 / 2) := by
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  set e : ℝ := Real.exp (1 / 2)
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr (by norm_num)
  have he_inv_lt : e⁻¹ < e := by
    have h1 : e⁻¹ < 1 := inv_lt_one_of_one_lt₀ he_gt
    linarith
  have hden : 0 < (e - e⁻¹) / 2 := by linarith
  rw [lt_div_iff₀ hden]
  linarith [inv_pos.mpr (lt_trans zero_lt_one he_gt)]

private lemma coth_half_lt_four : Real.coth (1 / 2) < 4 := by
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  set e : ℝ := Real.exp (1 / 2)
  have he_sq : e ^ 2 = Real.exp 1 := by
    dsimp [e]; rw [← Real.exp_nat_mul]; norm_num
  have he_lb : (14 / 10 : ℝ) < e := by
    have h1 : (14 / 10 : ℝ) ^ 2 < Real.exp 1 := by linarith [Real.exp_one_gt_two]
    rw [← he_sq] at h1
    nlinarith [Real.exp_pos (1 / 2)]
  have he_ub : e < 2 := by
    have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_three]
    rw [← he_sq] at h1
    nlinarith [Real.exp_pos (1 / 2)]
  have he_inv_pos : 0 < e⁻¹ := inv_pos.mpr (Real.exp_pos (1 / 2))
  have he_inv_lt : e⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have he_inv_gt : (1 / 2 : ℝ) < e⁻¹ := by
    rw [one_div]; exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr he_ub
  have hden : 0 < (e - e⁻¹) / 2 := by linarith
  have he_inv_le : e⁻¹ ≤ 5 / 7 := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  rw [div_lt_iff₀ hden]
  linarith

private lemma fin_two_gaugeCapMat_eigenpair :
    let lam : ℝ := Real.coth (1 / 2)
    let a : Fin 2 → ℝ := ![1, -Real.exp (-1)]
    1 < lam ∧ lam < 4 ∧ a ≠ 0 ∧ ODE.gaugeCapMat 2 1 1 1 *ᵥ a = lam • a := by
  dsimp only
  refine ⟨coth_half_gt_one, coth_half_lt_four, fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
  set lam : ℝ := Real.coth (1 / 2)
  set a : Fin 2 → ℝ := ![1, -Real.exp (-1)]
  set e : ℝ := Real.exp (1 / 2)
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr (by norm_num)
  have he_ne0 : e ≠ 0 := ne_of_gt (lt_trans zero_lt_one he_gt)
  have hexp1 : Real.exp 1 = e ^ 2 := by
    dsimp [e]; rw [← Real.exp_nat_mul]; ring_nf
  have hexp_neg1 : Real.exp (-1) = (e ^ 2)⁻¹ := by
    rw [Real.exp_neg, hexp1]
  have hlam : lam = (e ^ 2 + 1) / (e ^ 2 - 1) := by
    dsimp [lam]
    rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    change (e + e⁻¹) / 2 / ((e - e⁻¹) / 2) = (e ^ 2 + 1) / (e ^ 2 - 1)
    have hsub : e - e⁻¹ ≠ 0 := by
      intro h0
      have : e ^ 2 = 1 := by
        calc e ^ 2 = e * e := sq e
          _ = e * e⁻¹ := by nth_rw 2 [sub_eq_zero.mp h0]
          _ = 1 := mul_inv_cancel₀ he_ne0
      nlinarith
    have hsq_ne : e ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [he_ne0, hsub, hsq_ne]
  have hne1 : 1 - (e ^ 2)⁻¹ ≠ 0 := by
    intro h0
    have : e ^ 2 = 1 := inv_eq_one.mp (sub_eq_zero.mp h0).symm
    nlinarith
  have hne2 : 1 - e ^ 2 ≠ 0 := by nlinarith
  have hsq_ne : e ^ 2 - 1 ≠ 0 := by nlinarith
  set C := ODE.gaugeCapMat 2 1 1 1
  have h00 : C 0 0 = (1 - Real.exp (-1))⁻¹ := by
    simp [C, ODE.gaugeCapMat_apply (by decide : 2 ≤ 2) one_ne_zero one_ne_zero]
  have h01 : C 0 1 = -((1 - Real.exp (-1))⁻¹) := by
    simp [C, ODE.gaugeCapMat_apply (by decide : 2 ≤ 2) one_ne_zero one_ne_zero]
  have h10 : C 1 0 = (1 - Real.exp 1)⁻¹ := by
    simp [C, ODE.gaugeCapMat_apply (by decide : 2 ≤ 2) one_ne_zero one_ne_zero]
  have h11 : C 1 1 = -((1 - Real.exp 1)⁻¹) := by
    simp [C, ODE.gaugeCapMat_apply (by decide : 2 ≤ 2) one_ne_zero one_ne_zero]
  ext i
  fin_cases i
  · change (C *ᵥ a) 0 = (lam • a) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.smul_apply,
      smul_eq_mul, h00, h01, a, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_neg, neg_mul, neg_neg]
    rw [hexp_neg1, hlam]
    field_simp [hne1, hsq_ne]
  · change (C *ᵥ a) 1 = (lam • a) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.smul_apply,
      smul_eq_mul, h10, h11, a, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_neg, neg_mul, neg_neg]
    rw [hexp1, hexp_neg1, hlam]
    field_simp [hne2, hsq_ne]
    ring

private lemma uniform_two_exteriorBasis_eval :
    let c := ODE.SubwavelengthChain.uniform 2 1 1 zero_lt_one zero_lt_one
    let a : Fin 2 → ℝ := ![1, -Real.exp (-1)]
    (∀ x ≤ (0 : ℝ), ∑ j : Fin 2, (a j : ℂ) * (ODE.exteriorBasis c j x : ℂ) = 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ j : Fin 2, (a j : ℂ) * (ODE.exteriorBasis c j x : ℂ) = 1) ∧
    (∀ x ∈ Set.Icc (2 : ℝ) 3,
      ∑ j : Fin 2, (a j : ℂ) * (ODE.exteriorBasis c j x : ℂ) = ((-Real.exp (-1) : ℝ) : ℂ)) ∧
    (∀ x : ℝ, ‖∑ j : Fin 2, (a j : ℂ) * (ODE.exteriorBasis c j x : ℂ)‖ ≤ 2) := by
  dsimp only
  set c := ODE.SubwavelengthChain.uniform 2 1 1 zero_lt_one zero_lt_one
  set a : Fin 2 → ℝ := ![1, -Real.exp (-1)]
  have hxL0 : c.xL 0 = 0 := by simp [c]
  have hxR0 : c.xR 0 = 1 := by simp [c]
  have hxL1 : c.xL 1 = 2 := by simp [c]; norm_num
  have hxR1 : c.xR 1 = 3 := by simp [c]; norm_num
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hx' : x ≤ c.xL 0 := by rw [hxL0]; exact hx
    simp [Fin.sum_univ_two, ODE.exteriorBasis_apply_le_first c (by decide) _ hx', a]
  · have hx' : x ∈ Set.Icc (c.xL 0) (c.xR 0) := by rw [hxL0, hxR0]; exact hx
    simp [Fin.sum_univ_two, ODE.exteriorBasis_apply_mem_Icc c 0 _ hx', a]
  · have hx' : x ∈ Set.Icc (c.xL 1) (c.xR 1) := by rw [hxL1, hxR1]; exact hx
    simp [Fin.sum_univ_two, ODE.exteriorBasis_apply_mem_Icc c 1 _ hx', a]
  · have hV0 := ODE.abs_exteriorBasis_le_one c 0 x
    have hV1 := ODE.abs_exteriorBasis_le_one c 1 x
    have hexp_le : Real.exp (-1) ≤ 1 := (Real.exp_le_one_iff.mpr (by norm_num))
    calc ‖∑ j : Fin 2, (a j : ℂ) * (ODE.exteriorBasis c j x : ℂ)‖
        ≤ ∑ j : Fin 2, ‖(a j : ℂ) * (ODE.exteriorBasis c j x : ℂ)‖ := norm_sum_le _ _
      _ = |a 0| * |ODE.exteriorBasis c 0 x| + |a 1| * |ODE.exteriorBasis c 1 x| := by
          simp [Fin.sum_univ_two, Complex.norm_real]
      _ ≤ 1 * 1 + 1 * 1 := by
          have ha0 : |a 0| = 1 := by simp [a]
          have ha1 : |a 1| ≤ 1 := by
            simp only [a, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_neg,
              abs_of_pos (Real.exp_pos _)]
            exact hexp_le
          rw [ha0]
          gcongr
      _ = 2 := by norm_num

private lemma coth_half_exp2_identity :
    Complex.exp 2 * ((-Real.exp (-1) - 1 : ℝ) : ℂ) +
      ((Real.coth (1 / 2) : ℂ) / 2) * (Complex.exp 2 - 1) =
      (-((Real.exp 2 - 1) / 2 : ℝ) : ℂ) := by
  set e : ℝ := Real.exp 1
  have he_gt : 2 < e := Real.exp_one_gt_two
  have hexp2 : Real.exp 2 = e ^ 2 := by dsimp [e]; rw [← Real.exp_nat_mul]; norm_num
  have hexp_neg1 : Real.exp (-1) = e⁻¹ := Real.exp_neg 1
  have hcexp2 : Complex.exp 2 = (Real.exp 2 : ℂ) := (Complex.ofReal_exp 2).symm
  have hlam_eq : Real.coth (1 / 2) = (e + 1) / (e - 1) := by
    rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    set e2 : ℝ := Real.exp (1 / 2)
    have he2_pos : 0 < e2 := Real.exp_pos _
    have he2_sq : e2 ^ 2 = e := by dsimp [e2, e]; rw [← Real.exp_nat_mul]; norm_num
    have he2_gt1 : 1 < e2 := Real.one_lt_exp_iff.mpr (by norm_num)
    change (e2 + e2⁻¹) / 2 / ((e2 - e2⁻¹) / 2) = (e + 1) / (e - 1)
    have hsub1 : e2 - e2⁻¹ ≠ 0 := by
      intro h0
      have : e2 ^ 2 = 1 := by
        calc e2 ^ 2 = e2 * e2 := sq e2
          _ = e2 * e2⁻¹ := by nth_rw 2 [sub_eq_zero.mp h0]
          _ = 1 := mul_inv_cancel₀ (ne_of_gt he2_pos)
      nlinarith only [this, he2_gt1]
    rw [← he2_sq]
    field_simp [ne_of_gt he2_pos, hsub1]
  rw [hcexp2]
  have hid : Real.exp 2 * (-Real.exp (-1) - 1) + Real.coth (1 / 2) / 2 * (Real.exp 2 - 1) =
      -((Real.exp 2 - 1) / 2) := by
    rw [hexp2, hexp_neg1, hlam_eq]
    have hne : e ≠ 0 := by linarith only [he_gt]
    have hne1 : e - 1 ≠ 0 := by linarith only [he_gt]
    field_simp [hne, hne1]
    ring
  exact_mod_cast hid

private lemma norm_sub_le_of_tendsto_hasDerivAt {F F' : ℝ → ℂ} {a b : ℝ} {Fa Fb : ℂ} {B : ℝ}
    (hab : a < b) (hFa : Tendsto F (𝓝[>] a) (𝓝 Fa)) (hFb : Tendsto F (𝓝[<] b) (𝓝 Fb))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hbd : ∀ x ∈ Set.Ioo a b, ‖F' x‖ ≤ B) :
    ‖Fb - Fa‖ ≤ B * (b - a) := by
  let aseq : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 3)
  let bseq : ℕ → ℝ := fun n ↦ b - (b - a) / ((n : ℝ) + 3)
  have ha_tend : Tendsto aseq atTop (𝓝[>] a) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [aseq] using tendsto_const_nhds.add h0
    · dsimp [aseq]
      have : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
      exact Set.mem_Ioi.mpr (by linarith)
  have hb_tend : Tendsto bseq atTop (𝓝[<] b) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [bseq] using tendsto_const_nhds.sub h0
    · dsimp [bseq]
      have : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
      exact Set.mem_Iio.mpr (by linarith)
  have hseg : ∀ n : ℕ, ‖F (bseq n) - F (aseq n)‖ ≤ B * (b - a) := fun n ↦ by
    have hstep_pos : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
    have hstep_lt : 2 * ((b - a) / ((n : ℝ) + 3)) < b - a := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hab_n : aseq n ≤ bseq n := by dsimp [aseq, bseq]; linarith
    have hsub : Set.Icc (aseq n) (bseq n) ⊆ Set.Ioo a b := fun t ht ↦ by
      dsimp [aseq, bseq] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcont : ContinuousOn F (Set.Icc (aseq n) (bseq n)) := fun t ht ↦
      (hderiv t (hsub ht)).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Set.Ico (aseq n) (bseq n),
        HasDerivWithinAt F (F' t) (Set.Ici t) t := fun t ht ↦
      (hderiv t (hsub (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt
    have hbnd := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hd
      (fun t ht ↦ hbd t (hsub (Set.Ico_subset_Icc_self ht))) (bseq n)
      ⟨hab_n, le_rfl⟩
    have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hbd ((a + b) / 2) ⟨by linarith, by linarith⟩)
    have hlen : bseq n - aseq n ≤ b - a := by dsimp [aseq, bseq]; linarith
    exact le_trans hbnd (mul_le_mul_of_nonneg_left hlen hB_nn)
  have hlim : Tendsto (fun n : ℕ ↦ ‖F (bseq n) - F (aseq n)‖) atTop (𝓝 ‖Fb - Fa‖) :=
    ((hFb.comp hb_tend).sub (hFa.comp ha_tend)).norm
  exact le_of_tendsto hlim (Eventually.of_forall hseg)

private lemma sommerfeld_left_eq_mul_exp {u du : ℝ → ℂ} {c : ℂ}
    (hcont : Continuous u)
    (hsol : ∀ x < (0 : ℝ), HasDerivAt u (du x) x ∧ du x + Complex.I * c * u x = 0) :
    ∀ x ≤ (0 : ℝ), u x = u 0 * Complex.exp (-(Complex.I * c * (x : ℂ))) := by
  let f : ℝ → ℂ := fun x ↦ u x * Complex.exp (Complex.I * c * (x : ℂ))
  have hf_cont : Continuous f := by
    refine hcont.mul (Complex.continuous_exp.comp ?_)
    exact continuous_const.mul Complex.continuous_ofReal
  have hf_deriv : ∀ t < (0 : ℝ), HasDerivAt f 0 t := fun t ht ↦ by
    have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id t).smul_const (1 : ℂ)
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * c * (s : ℂ)) (Complex.I * c) t := by
      simpa using hofReal.const_mul (Complex.I * c)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * c * (s : ℂ)))
        (Complex.exp (Complex.I * c * (t : ℂ)) * (Complex.I * c)) t :=
      hlin.cexp
    have hmul := (hsol t ht).1.mul hexp
    have hzero : du t * Complex.exp (Complex.I * c * (t : ℂ)) +
        u t * (Complex.exp (Complex.I * c * (t : ℂ)) * (Complex.I * c)) = 0 := by
      have hsomm := (hsol t ht).2
      calc du t * Complex.exp (Complex.I * c * (t : ℂ)) +
            u t * (Complex.exp (Complex.I * c * (t : ℂ)) * (Complex.I * c))
          = (du t + Complex.I * c * u t) * Complex.exp (Complex.I * c * (t : ℂ)) := by ring
        _ = 0 * Complex.exp (Complex.I * c * (t : ℂ)) := by rw [hsomm]
        _ = 0 := zero_mul _
    rwa [hzero] at hmul
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  · have hnorm : ‖f 0 - f x‖ ≤ 0 * (0 - x) :=
      norm_image_sub_le_of_norm_deriv_right_le_segment hf_cont.continuousOn
        (fun t ht ↦ (hf_deriv t ht.2).hasDerivWithinAt)
        (fun _ _ ↦ by simp) 0 ⟨le_of_lt hlt, le_rfl⟩
    have hfx : f x = f 0 := by
      rw [zero_mul] at hnorm
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)).symm
    have hf0 : f 0 = u 0 := by simp [f]
    rw [hf0] at hfx
    calc u x = u x * (Complex.exp (Complex.I * c * (x : ℂ)) *
          Complex.exp (-(Complex.I * c * (x : ℂ)))) := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = f x * Complex.exp (-(Complex.I * c * (x : ℂ))) := by dsimp [f]; ring
      _ = u 0 * Complex.exp (-(Complex.I * c * (x : ℂ))) := by rw [hfx]

private lemma sommerfeld_left_deriv_zero {u du : ℝ → ℂ} {c lL : ℂ}
    (hcont : Continuous u)
    (hsol : ∀ x < (0 : ℝ), HasDerivAt u (du x) x ∧ du x + Complex.I * c * u x = 0)
    (hlL : HasDerivWithinAt u lL (Set.Iic 0) 0) :
    lL = -(Complex.I * c) * u 0 := by
  have heq := sommerfeld_left_eq_mul_exp hcont hsol
  let g : ℝ → ℂ := fun x ↦ u 0 * Complex.exp (-(Complex.I * c * (x : ℂ)))
  have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)
  have hlin : HasDerivAt (fun s : ℝ ↦ -(Complex.I * c * (s : ℂ))) (-(Complex.I * c)) 0 := by
    simpa [neg_mul] using hofReal.const_mul (-(Complex.I * c))
  have hg : HasDerivWithinAt g (-(Complex.I * c) * u 0) (Set.Iic 0) 0 := by
    have h1 := hlin.cexp.const_mul (u 0)
    have hg0 : HasDerivAt g (-(Complex.I * c) * u 0) 0 := by
      simpa [g, mul_comm, mul_assoc] using h1
    exact hg0.hasDerivWithinAt
  have hg' : HasDerivWithinAt u (-(Complex.I * c) * u 0) (Set.Iic 0) 0 :=
    hg.congr (fun y hy ↦ heq y hy) (heq 0 le_rfl)
  exact (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv (Set.Iic 0) hlL hg'

private lemma tendsto_du_right_of_lip {u du : ℝ → ℂ} {a b L : ℝ} {r : ℂ}
    (hab : a < b) (hL : 0 ≤ L) (hcont : ContinuousOn u (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt u (du x) x)
    (hlip : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, ‖du x - du y‖ ≤ L * |x - y|)
    (hr : HasDerivWithinAt u r (Set.Ici a) a) :
    Tendsto du (𝓝[>] a) (𝓝 r) := by
  have hslope : Tendsto (fun x : ℝ ↦ (x - a)⁻¹ • (u x - u a)) (𝓝[>] a) (𝓝 r) := by
    have hset : Set.Ici a \ {a} = Set.Ioi a := by
      ext t; simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi,
        lt_iff_le_and_ne, ne_comm]
    rw [hasDerivWithinAt_iff_tendsto_slope, hset] at hr
    exact hr.congr fun x ↦ slope_def_module u a x
  have hbound : ∀ x ∈ Set.Ioo a b,
      ‖du x - (x - a)⁻¹ • (u x - u a)‖ ≤ L * (x - a) := fun x hx ↦ by
    let h : ℝ → ℂ := fun t ↦ u t - (t : ℂ) * du x
    have ha_tend : Tendsto h (𝓝[>] a) (𝓝 (u a - (a : ℂ) * du x)) := by
      have hcont_a : ContinuousWithinAt u (Set.Ioi a) a := by
        rw [ContinuousWithinAt, ← nhdsWithin_Ioo_eq_nhdsGT hab]
        exact (hcont a ⟨le_rfl, le_of_lt hab⟩).mono Set.Ioo_subset_Icc_self
      exact hcont_a.sub (ContinuousAt.continuousWithinAt
        ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const))
    have hx_tend : Tendsto h (𝓝[<] x) (𝓝 (u x - (x : ℂ) * du x)) :=
      ((hderiv x hx).continuousAt.continuousWithinAt).sub (ContinuousAt.continuousWithinAt
        ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const))
    have hderiv_h : ∀ t ∈ Set.Ioo a x, HasDerivAt h (du t - du x) t := fun t ht ↦ by
      have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
        simpa using (hasDerivAt_id t).smul_const (1 : ℂ)
      have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * du x) (du x) t := by
        simpa using hofReal.mul_const (du x)
      exact (hderiv t ⟨ht.1, ht.2.trans hx.2⟩).sub hmul
    have hbd_h : ∀ t ∈ Set.Ioo a x, ‖du t - du x‖ ≤ L * (x - a) := fun t ht ↦ by
      have hle : |t - x| ≤ x - a :=
        abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2, hx.1]⟩
      exact le_trans (hlip t ⟨ht.1, ht.2.trans hx.2⟩ x hx) (mul_le_mul_of_nonneg_left hle hL)
    have hseg := norm_sub_le_of_tendsto_hasDerivAt hx.1 ha_tend hx_tend hderiv_h hbd_h
    have hxa_pos : 0 < x - a := sub_pos.mpr hx.1
    have hdiff_eq : (u x - (x : ℂ) * du x) - (u a - (a : ℂ) * du x) =
        (u x - u a) - ((x - a : ℝ) : ℂ) * du x := by
      push_cast; ring
    rw [hdiff_eq] at hseg
    have hnorm_smul : ‖du x - (x - a)⁻¹ • (u x - u a)‖ =
        (x - a)⁻¹ * ‖(u x - u a) - ((x - a : ℝ) : ℂ) * du x‖ := by
      rw [norm_sub_rev]
      have hrew : (x - a)⁻¹ • (u x - u a) - du x =
          (x - a)⁻¹ • ((u x - u a) - ((x - a : ℝ) : ℂ) * du x) := by
        simp_rw [smul_sub, Complex.real_smul, Complex.ofReal_inv]
        have hne : ((x - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hxa_pos)
        field_simp [hne]
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxa_pos)]
    rw [hnorm_smul]
    calc (x - a)⁻¹ * ‖(u x - u a) - ((x - a : ℝ) : ℂ) * du x‖
        ≤ (x - a)⁻¹ * (L * (x - a) * (x - a)) :=
          mul_le_mul_of_nonneg_left hseg (inv_nonneg.mpr hxa_pos.le)
      _ = L * (x - a) := by field_simp [ne_of_gt hxa_pos]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hslope_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (ε / 2) (half_pos hε)
  let δ : ℝ := min δ₁ (min (b - a) (ε / (2 * (L + 1))))
  refine ⟨δ, lt_min hδ₁ (lt_min (sub_pos.mpr hab) (div_pos hε (by positivity))),
    fun x hx hdist ↦ ?_⟩
  have hxa : a < x := hx
  have hx_lt_b : x < b := by
    have : dist x a < b - a := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxa)] at this
    linarith
  have hx_Ioo : x ∈ Set.Ioo a b := ⟨hxa, hx_lt_b⟩
  have h1 : ‖(x - a)⁻¹ • (u x - u a) - r‖ < ε / 2 := by
    simpa [Complex.dist_eq] using hslope_lt hx (lt_of_lt_of_le hdist (min_le_left _ _))
  have h2 : ‖du x - (x - a)⁻¹ • (u x - u a)‖ < ε / 2 := by
    have hxa_lt : x - a < ε / (2 * (L + 1)) := by
      have : dist x a < ε / (2 * (L + 1)) :=
        lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
      rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr hxa)] at this
    have hle : L * (x - a) ≤ (L + 1) * (x - a) := by nlinarith [sub_pos.mpr hxa]
    have hmul : (L + 1) * (x - a) < (L + 1) * (ε / (2 * (L + 1))) :=
      mul_lt_mul_of_pos_left hxa_lt (by linarith)
    have heq : (L + 1) * (ε / (2 * (L + 1))) = ε / 2 := by
      field_simp [show L + 1 ≠ 0 by linarith]
    exact lt_of_le_of_lt (hbound x hx_Ioo) (lt_of_le_of_lt hle (heq ▸ hmul))
  have htri : ‖du x - r‖ ≤ ‖du x - (x - a)⁻¹ • (u x - u a)‖ + ‖(x - a)⁻¹ • (u x - u a) - r‖ := by
    calc ‖du x - r‖ = ‖(du x - (x - a)⁻¹ • (u x - u a)) + ((x - a)⁻¹ • (u x - u a) - r)‖ := by
          ring_nf
      _ ≤ _ := norm_add_le _ _
  rw [Complex.dist_eq]
  linarith

private lemma tendsto_du_left_of_lip {u du : ℝ → ℂ} {a b L : ℝ} {l : ℂ}
    (hab : a < b) (hL : 0 ≤ L) (hcont : ContinuousOn u (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt u (du x) x)
    (hlip : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, ‖du x - du y‖ ≤ L * |x - y|)
    (hl : HasDerivWithinAt u l (Set.Iic b) b) :
    Tendsto du (𝓝[<] b) (𝓝 l) := by
  let u' : ℝ → ℂ := fun t ↦ u (-t)
  let du' : ℝ → ℂ := fun t ↦ -du (-t)
  have hneg_ab : -b < -a := neg_lt_neg hab
  have hcont' : ContinuousOn u' (Set.Icc (-b) (-a)) := by
    refine hcont.comp continuous_neg.continuousOn fun t ht ↦ ?_
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hderiv' : ∀ x ∈ Set.Ioo (-b) (-a), HasDerivAt u' (du' x) x := fun x hx ↦ by
    have h1 : HasDerivAt u (du (-x)) (-x) := hderiv (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h2 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    convert h1.scomp x h2 using 1
    · rfl
    · simp [du']
  have hlip' : ∀ x ∈ Set.Ioo (-b) (-a), ∀ y ∈ Set.Ioo (-b) (-a), ‖du' x - du' y‖ ≤ L * |x - y| :=
    fun x hx y hy ↦ by
      have h1 := hlip (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hnorm : ‖du' x - du' y‖ = ‖du (-x) - du (-y)‖ := by
        dsimp [du']; rw [neg_sub_neg, norm_sub_rev]
      have habs : |-x - -y| = |x - y| := by rw [show -x - -y = -(x - y) by ring, abs_neg]
      rw [hnorm, ← habs]
      exact h1
  have hr' : HasDerivWithinAt u' (-l) (Set.Ici (-b)) (-b) := by
    have h2 : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Set.Ici (-b)) (-b) :=
      ((hasDerivAt_id (-b)).neg).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun t : ℝ ↦ -t) (Set.Ici (-b)) (Set.Iic b) := fun t ht ↦ by
      simp only [Set.mem_Ici, Set.mem_Iic] at ht ⊢; linarith
    have hl_neg : HasDerivWithinAt u l (Set.Iic b) (- -b) := by simpa [neg_neg] using hl
    convert hl_neg.scomp (-b) h2 hmaps using 1
    · rfl
    · simp
  have htend' := tendsto_du_right_of_lip hneg_ab hL hcont' hderiv' hlip' hr'
  have hmap_neg : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] b) (𝓝[>] (-b)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨continuous_neg.continuousWithinAt, ?_⟩
    exact eventually_nhdsWithin_of_forall fun t ht ↦ by simpa [Set.mem_Ioi, Set.mem_Iio] using ht
  have hneg_l := (htend'.comp hmap_neg).neg
  simpa [du', neg_neg] using hneg_l

end Helpers

section ErrataCounterexamples

/-- Uniform subwavelength resonance tracking over `δ ∈ (0, δ₀)` on `[-R, R]` for an
eigenpair `(lam, a)` of a resonator chain `c` and `δ`-indexed medium family `medium`, with
frequency error `C * δ` and spatial eigenmode error `C * spatialErr δ`. -/
def SubwavelengthModeTracking {N : ℕ} (c : ODE.SubwavelengthChain N)
    (medium : ∀ δ : ℝ, 0 < δ → ODE.SubwavelengthMedium)
    (lam : ℝ) (a : Fin N → ℝ) (R : ℝ) (spatialErr : ℝ → ℝ) : Prop :=
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 ≤ C ∧
    ∀ δ, (hδ : δ ∈ Set.Ioo 0 δ₀) →
      let m := medium δ hδ.1
      ∃ (ω : ℂ) (u : ℝ → ℂ),
        u ≠ 0 ∧ ODE.IsSubwavelengthResonance c m ω u ∧
        ‖ω - ((m.resonatorWaveSpeed * Real.sqrt (δ * lam) : ℝ) : ℂ)‖ ≤ C * δ ∧
        ∀ x ∈ Set.Icc (-R) R,
          ‖u x - ∑ j : Fin N, (a j : ℂ) * (ODE.exteriorBasis c j x : ℂ)‖ ≤
            C * spatialErr δ

/-- Unfolding lemma for `SubwavelengthModeTracking`. -/
theorem subwavelengthModeTracking_def {N : ℕ} (c : ODE.SubwavelengthChain N)
    (medium : ∀ δ : ℝ, 0 < δ → ODE.SubwavelengthMedium)
    (lam : ℝ) (a : Fin N → ℝ) (R : ℝ) (spatialErr : ℝ → ℝ) :
    SubwavelengthModeTracking c medium lam a R spatialErr =
      (∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 ≤ C ∧
        ∀ δ, (hδ : δ ∈ Set.Ioo 0 δ₀) →
          let m := medium δ hδ.1
          ∃ (ω : ℂ) (u : ℝ → ℂ),
            u ≠ 0 ∧ ODE.IsSubwavelengthResonance c m ω u ∧
            ‖ω - ((m.resonatorWaveSpeed * Real.sqrt (δ * lam) : ℝ) : ℂ)‖ ≤ C * δ ∧
            ∀ x ∈ Set.Icc (-R) R,
              ‖u x - ∑ j : Fin N, (a j : ℂ) * (ODE.exteriorBasis c j x : ℂ)‖ ≤
                C * spatialErr δ) := by rfl

/-- Simplification lemma for `SubwavelengthModeTracking`. -/
@[simp]
theorem subwavelengthModeTracking_iff {N : ℕ} (c : ODE.SubwavelengthChain N)
    (medium : ∀ δ : ℝ, 0 < δ → ODE.SubwavelengthMedium)
    (lam : ℝ) (a : Fin N → ℝ) (R : ℝ) (spatialErr : ℝ → ℝ) :
    SubwavelengthModeTracking c medium lam a R spatialErr ↔
      ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 ≤ C ∧
        ∀ δ, (hδ : δ ∈ Set.Ioo 0 δ₀) →
          let m := medium δ hδ.1
          ∃ (ω : ℂ) (u : ℝ → ℂ),
            u ≠ 0 ∧ ODE.IsSubwavelengthResonance c m ω u ∧
            ‖ω - ((m.resonatorWaveSpeed * Real.sqrt (δ * lam) : ℝ) : ℂ)‖ ≤ C * δ ∧
            ∀ x ∈ Set.Icc (-R) R,
              ‖u x - ∑ j : Fin N, (a j : ℂ) * (ODE.exteriorBasis c j x : ℂ)‖ ≤
                C * spatialErr δ := by rfl

/-- Explicit `N = 2, ℓ = s = γ = κ = κ_b = 1` counterexample showing that fixing `κ > 0`
independent of `δ` (forcing `m.waveSpeed = √(κ δ) → 0`) makes the subwavelength asymptotic tracking
(`\label{thm:gauge}`(ii)) false even for relaxed `O(√δ)` spatial error: `ODE.gaugeCapMat 2 1 1 1`
has eigenpair `(coth(1/2), (1, -e⁻¹))`, yet on `[-R, R]` with `R = π / √(coth(1/2)) + 1` no
uniform `(δ₀, C)` exists. -/
theorem errata_subwavelength_fixed_kappa_counterexample :
    let lam : ℝ := Real.coth (1 / 2)
    let a : Fin 2 → ℝ := ![1, -Real.exp (-1)]
    let R : ℝ := Real.pi / Real.sqrt lam + 1
    let c := ODE.SubwavelengthChain.uniform 2 1 1 zero_lt_one zero_lt_one
    let medium : ∀ δ : ℝ, 0 < δ → ODE.SubwavelengthMedium := fun δ hδ ↦
      ⟨1, 1, 1 / δ, 1, 1, zero_lt_one, zero_lt_one, div_pos zero_lt_one hδ, zero_lt_one⟩
    0 < lam ∧ a ≠ 0 ∧ ODE.gaugeCapMat 2 1 1 1 *ᵥ a = lam • a ∧ 0 < R ∧
      ¬ SubwavelengthModeTracking c medium lam a R Real.sqrt := by
  dsimp only
  obtain ⟨hlam_gt, -, ha_ne, hmv⟩ := fin_two_gaugeCapMat_eigenpair
  set lam : ℝ := Real.coth (1 / 2)
  set a : Fin 2 → ℝ := ![1, -Real.exp (-1)]
  set R : ℝ := Real.pi / Real.sqrt lam + 1
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt
  have hR_pos : 0 < R := by dsimp [R]; positivity
  refine ⟨hlam_pos, ha_ne, hmv, hR_pos, ?_⟩
  rw [subwavelengthModeTracking_iff]
  rintro ⟨δ₀, C, hδ₀, hC, htrack⟩
  let x₁ : ℝ := -(Real.pi / Real.sqrt lam)
  have hx₁_neg : x₁ < 0 := neg_neg_of_pos (div_pos Real.pi_pos (Real.sqrt_pos.mpr hlam_pos))
  have hx₁_mem : x₁ ∈ Set.Icc (-R) R := by
    dsimp [x₁, R]
    constructor <;> linarith [div_pos Real.pi_pos (Real.sqrt_pos.mpr hlam_pos)]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, le_of_lt hR_pos⟩
  let s : ℝ := 1 / (8 * (C + 1) * (1 + |x₁|) + 1)
  have hs_pos : 0 < s := by positivity
  have hs_le_one : s ≤ 1 := by
    dsimp [s]; rw [div_le_one (by positivity)]; nlinarith [abs_nonneg x₁]
  let δ : ℝ := min (δ₀ / 2) (s ^ 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (sq_pos_of_ne_zero (ne_of_gt hs_pos))
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  have hsqrt_δ_le : Real.sqrt δ ≤ s :=
    Real.sqrt_le_iff.mpr ⟨hs_pos.le, min_le_right _ _⟩
  have hsqrt_δ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
  obtain ⟨ω, u, _, hres, hω, hu⟩ := htrack δ ⟨hδ_pos, hδ_lt⟩
  let c := ODE.SubwavelengthChain.uniform 2 1 1 zero_lt_one zero_lt_one
  let m : ODE.SubwavelengthMedium :=
    ⟨1, 1, 1 / δ, 1, 1, zero_lt_one, zero_lt_one, div_pos zero_lt_one hδ_pos, zero_lt_one⟩
  have hv_m : m.waveSpeed = Real.sqrt δ := by
    rw [ODE.SubwavelengthMedium.waveSpeed_def]
    simp [m]
  have hvb_m : m.resonatorWaveSpeed = 1 := by
    rw [ODE.SubwavelengthMedium.resonatorWaveSpeed_def]
    simp [m]
  rw [hvb_m, one_mul, Real.sqrt_mul hδ_pos.le] at hω
  rw [ODE.isSubwavelengthResonance_def] at hres
  rcases hres with ⟨hcont, du, _, _, hsomm, _⟩
  have hs0 := (hsomm (by decide : 0 < 2)).1
  have hc_xL0 : c.xL ⟨0, by decide⟩ = 0 := by simp [c]
  have hsol_neg : ∀ x < (0 : ℝ), HasDerivAt u (du x) x ∧
      du x + Complex.I * (ω / (Real.sqrt δ : ℂ)) * u x = 0 := fun x hx ↦ by
    have h := hs0 x (by simpa [hc_xL0] using hx)
    rw [hv_m] at h
    exact ⟨h.1, h.2.2⟩
  have hu_x₁ := sommerfeld_left_eq_mul_exp hcont hsol_neg x₁ (le_of_lt hx₁_neg)
  let z : ℂ := ω / (Real.sqrt δ : ℂ) - (Real.sqrt lam : ℂ)
  have hz_norm : ‖z‖ ≤ C * Real.sqrt δ := by
    have hz_eq : z = (ω - ((Real.sqrt δ * Real.sqrt lam : ℝ) : ℂ)) / (Real.sqrt δ : ℂ) := by
      dsimp [z]
      have hne : (Real.sqrt δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrt_δ_pos)
      push_cast
      field_simp [hne]
    rw [hz_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_δ_pos.le]
    have hCδ : C * δ = C * Real.sqrt δ * Real.sqrt δ := by
      rw [mul_assoc, Real.mul_self_sqrt hδ_pos.le]
    rw [div_le_iff₀ hsqrt_δ_pos]
    linarith
  have hC_sqrt_le : C * Real.sqrt δ ≤ 1 / 8 := by
    calc C * Real.sqrt δ ≤ C * s := mul_le_mul_of_nonneg_left hsqrt_δ_le hC
      _ ≤ (C + 1) * (1 + |x₁|) * s := by
          have hle1 : C ≤ (C + 1) * (1 + |x₁|) := by nlinarith [abs_nonneg x₁, hC]
          exact mul_le_mul_of_nonneg_right hle1 hs_pos.le
      _ ≤ 1 / 8 := by
          dsimp [s]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg x₁]
  have harg : -(Complex.I * (ω / (Real.sqrt δ : ℂ)) * (x₁ : ℂ)) =
      Complex.I * (Real.pi : ℂ) - Complex.I * (x₁ : ℂ) * z := by
    have hsq_ne : (Real.sqrt lam : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hlam_pos))
    have hω_eq : ω / (Real.sqrt δ : ℂ) = (Real.sqrt lam : ℂ) + z := by dsimp [z]; ring
    rw [hω_eq]
    have hx₁_c : (x₁ : ℂ) = -((Real.pi : ℂ) / (Real.sqrt lam : ℂ)) := by
      dsimp [x₁]; push_cast; ring
    rw [hx₁_c]
    field_simp [hsq_ne]
    ring
  have hexp_split : Complex.exp (-(Complex.I * (ω / (Real.sqrt δ : ℂ)) * (x₁ : ℂ))) =
      -Complex.exp (-(Complex.I * (x₁ : ℂ) * z)) := by
    rw [harg, sub_eq_add_neg, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I]
    ring
  rw [hexp_split] at hu_x₁
  have hxz_norm : ‖-(Complex.I * (x₁ : ℂ) * z)‖ ≤ 1 / 8 := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |x₁| * ‖z‖ ≤ |x₁| * (C * Real.sqrt δ) := mul_le_mul_of_nonneg_left hz_norm (abs_nonneg _)
      _ ≤ |x₁| * (C * s) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_δ_le hC)
          (abs_nonneg _)
      _ = (|x₁| * C) * s := by ring
      _ ≤ (C + 1) * (1 + |x₁|) * s := by
          have hle1 : |x₁| * C ≤ (C + 1) * (1 + |x₁|) := by nlinarith [abs_nonneg x₁, hC]
          exact mul_le_mul_of_nonneg_right hle1 hs_pos.le
      _ ≤ 1 / 8 := by
          dsimp [s]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg x₁]
  have hexp_diff : ‖Complex.exp (-(Complex.I * (x₁ : ℂ) * z)) - 1‖ ≤ 1 / 4 := by
    have hb := Complex.norm_exp_sub_one_le (le_trans hxz_norm (by norm_num))
    linarith
  have hu0 := hu 0 h0_mem
  have hux1 := hu x₁ hx₁_mem
  rw [uniform_two_exteriorBasis_eval.1 0 le_rfl] at hu0
  rw [uniform_two_exteriorBasis_eval.1 x₁ (le_of_lt hx₁_neg)] at hux1
  have hu0_norm : ‖u 0‖ ≤ 9 / 8 := by
    have h1 : ‖u 0‖ - ‖(1 : ℂ)‖ ≤ ‖u 0 - 1‖ := norm_sub_norm_le _ _
    simp only [norm_one] at h1
    linarith
  have hsum_norm : ‖u x₁ + u 0‖ ≤ 9 / 32 := by
    have heq : u x₁ + u 0 = u 0 * (1 - Complex.exp (-(Complex.I * (x₁ : ℂ) * z))) := by
      rw [hu_x₁]; ring
    rw [heq, norm_mul, norm_sub_rev]
    calc ‖u 0‖ * ‖Complex.exp (-(Complex.I * (x₁ : ℂ) * z)) - 1‖
        ≤ (9 / 8) * (1 / 4) := mul_le_mul hu0_norm hexp_diff (norm_nonneg _) (by norm_num)
      _ = 9 / 32 := by norm_num
  have hsum_near2 : ‖u x₁ + u 0 - 2‖ ≤ 1 / 4 := by
    have heq : u x₁ + u 0 - 2 = (u x₁ - 1) + (u 0 - 1) := by ring
    rw [heq]
    calc ‖(u x₁ - 1) + (u 0 - 1)‖ ≤ ‖u x₁ - 1‖ + ‖u 0 - 1‖ := norm_add_le _ _
      _ ≤ C * Real.sqrt δ + C * Real.sqrt δ := add_le_add hux1 hu0
      _ ≤ 1 / 4 := by linarith
  have h2 : ‖(2 : ℂ)‖ ≤ ‖u x₁ + u 0‖ + ‖u x₁ + u 0 - 2‖ := by
    have heq : (2 : ℂ) = (u x₁ + u 0) - (u x₁ + u 0 - 2) := by ring
    calc ‖(2 : ℂ)‖ = ‖(u x₁ + u 0) - (u x₁ + u 0 - 2)‖ := by rw [← heq]
      _ ≤ ‖u x₁ + u 0‖ + ‖u x₁ + u 0 - 2‖ := norm_sub_le _ _
  have h2_val : ‖(2 : ℂ)‖ = 2 := by norm_num
  linarith

/-- Explicit `N = 2, ℓ = s = γ = v = κ_b = ρ_b = 1` counterexample showing that even with fixed
background wave speed `v = 1` (`κ = 1 / δ, ρ = 1 / δ`), the literal `O(δ)` spatial eigenmode
error bound printed in `\label{thm:gauge}`(ii) (`‖u x - ∑_j a_j V_j x‖ ≤ C * δ`) fails on
`[-1, 1]`. -/
theorem errata_subwavelength_mode_order_counterexample :
    let lam : ℝ := Real.coth (1 / 2)
    let a : Fin 2 → ℝ := ![1, -Real.exp (-1)]
    let R : ℝ := 1
    let c := ODE.SubwavelengthChain.uniform 2 1 1 zero_lt_one zero_lt_one
    let medium : ∀ δ : ℝ, 0 < δ → ODE.SubwavelengthMedium := fun δ hδ ↦
      ⟨1 / δ, 1, 1 / δ, 1, 1, div_pos zero_lt_one hδ, zero_lt_one,
        div_pos zero_lt_one hδ, zero_lt_one⟩
    0 < lam ∧ a ≠ 0 ∧ ODE.gaugeCapMat 2 1 1 1 *ᵥ a = lam • a ∧ 0 < R ∧
      ¬ SubwavelengthModeTracking c medium lam a R id := by
  dsimp only
  obtain ⟨hlam_gt, -, ha_ne, hmv⟩ := fin_two_gaugeCapMat_eigenpair
  set lam : ℝ := Real.coth (1 / 2)
  set a : Fin 2 → ℝ := ![1, -Real.exp (-1)]
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt
  refine ⟨hlam_pos, ha_ne, hmv, zero_lt_one, ?_⟩
  rw [subwavelengthModeTracking_iff]
  rintro ⟨δ₀, C, hδ₀, hC, htrack⟩
  let s : ℝ := min (1 / 4) (1 / (16 * (C + 1)))
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_le1 : s ≤ 1 / 4 := min_le_left _ _
  have hs_le2 : s ≤ 1 / (16 * (C + 1)) := min_le_right _ _
  let δ : ℝ := min (δ₀ / 2) (s ^ 2 / lam)
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hδ₀) (div_pos (sq_pos_of_ne_zero (ne_of_gt hs_pos)) hlam_pos)
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  have hsq_dl : Real.sqrt (δ * lam) ≤ s := by
    rw [Real.sqrt_le_iff]
    refine ⟨hs_pos.le, ?_⟩
    have hle : δ ≤ s ^ 2 / lam := min_le_right _ _
    calc δ * lam ≤ (s ^ 2 / lam) * lam := mul_le_mul_of_nonneg_right hle hlam_pos.le
      _ = s ^ 2 := div_mul_cancel₀ _ (ne_of_gt hlam_pos)
  have hsq_dl_pos : 0 < Real.sqrt (δ * lam) := Real.sqrt_pos.mpr (mul_pos hδ_pos hlam_pos)
  have hCδ_le : C * δ ≤ (1 / 16) * Real.sqrt (δ * lam) := by
    have h1 : δ * lam = Real.sqrt (δ * lam) * Real.sqrt (δ * lam) :=
      (Real.mul_self_sqrt (mul_pos hδ_pos hlam_pos).le).symm
    have h2 : δ ≤ Real.sqrt (δ * lam) * s := by
      have := mul_le_mul_of_nonneg_left hsq_dl hsq_dl_pos.le
      have hlam_ge : Real.sqrt (δ * lam) * Real.sqrt (δ * lam) ≤ Real.sqrt (δ * lam) * s := this
      nlinarith [h1, hlam_gt]
    calc C * δ ≤ C * (Real.sqrt (δ * lam) * s) := mul_le_mul_of_nonneg_left h2 hC
      _ = (C * s) * Real.sqrt (δ * lam) := by ring
      _ ≤ (1 / 16) * Real.sqrt (δ * lam) := by
          have hCs : C * s ≤ 1 / 16 := by
            have := mul_le_mul_of_nonneg_left hs_le2 hC
            calc C * s ≤ C * (1 / (16 * (C + 1))) := this
              _ ≤ 1 / 16 := by
                rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          exact mul_le_mul_of_nonneg_right hCs hsq_dl_pos.le
  have hCδ_small : C * δ ≤ 1 / 64 := by linarith
  obtain ⟨ω, u, _, hres, hω, hu⟩ := htrack δ ⟨hδ_pos, hδ_lt⟩
  let c := ODE.SubwavelengthChain.uniform 2 1 1 zero_lt_one zero_lt_one
  let m : ODE.SubwavelengthMedium :=
    ⟨1 / δ, 1, 1 / δ, 1, 1, div_pos zero_lt_one hδ_pos, zero_lt_one,
      div_pos zero_lt_one hδ_pos, zero_lt_one⟩
  have hv_m : m.waveSpeed = 1 := by
    rw [ODE.SubwavelengthMedium.waveSpeed_def]
    simp only [m]
    rw [div_self (ne_of_gt (div_pos zero_lt_one hδ_pos)), Real.sqrt_one]
  have hvb_m : m.resonatorWaveSpeed = 1 := by
    rw [ODE.SubwavelengthMedium.resonatorWaveSpeed_def]
    simp [m]
  rw [hvb_m, one_mul] at hω
  rw [ODE.isSubwavelengthResonance_def] at hres
  rcases hres with ⟨hcont, du, _, _, hsomm, _⟩
  have hs0 := (hsomm (by decide : 0 < 2)).1
  have hc_xL0 : c.xL ⟨0, by decide⟩ = 0 := by simp [c]
  have hsol_neg : ∀ x < (0 : ℝ), HasDerivAt u (du x) x ∧
      du x + Complex.I * ω * u x = 0 := fun x hx ↦ by
    have h := hs0 x (by simpa [hc_xL0] using hx)
    rw [hv_m, Complex.ofReal_one, div_one] at h
    exact ⟨h.1, h.2.2⟩
  have hu_neg1 := sommerfeld_left_eq_mul_exp hcont hsol_neg (-1) (by norm_num)
  rw [Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one, neg_neg] at hu_neg1
  have hω_ub : ‖ω‖ ≤ 5 / 16 := by
    have h1 : ‖ω‖ - ‖((Real.sqrt (δ * lam) : ℝ) : ℂ)‖ ≤
        ‖ω - ((Real.sqrt (δ * lam) : ℝ) : ℂ)‖ := norm_sub_norm_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg hsq_dl_pos.le] at h1
    linarith
  have hω_lb : (15 / 16) * Real.sqrt (δ * lam) ≤ ‖ω‖ := by
    have h1 : ‖((Real.sqrt (δ * lam) : ℝ) : ℂ)‖ - ‖ω‖ ≤
        ‖ω - ((Real.sqrt (δ * lam) : ℝ) : ℂ)‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg hsq_dl_pos.le] at h1
    linarith
  have hexp_tay := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * ω) (by
    rw [norm_mul, Complex.norm_I, one_mul]; linarith)
  rw [norm_mul, Complex.norm_I, one_mul] at hexp_tay
  have hexp_lb : (1 / 2) * Real.sqrt (δ * lam) ≤ ‖Complex.exp (Complex.I * ω) - 1‖ := by
    have h1 : ‖Complex.I * ω‖ - ‖Complex.exp (Complex.I * ω) - 1‖ ≤
        ‖Complex.exp (Complex.I * ω) - 1 - Complex.I * ω‖ := by
      simpa [norm_sub_rev] using
        norm_sub_norm_le (Complex.I * ω) (Complex.exp (Complex.I * ω) - 1)
    rw [norm_mul, Complex.norm_I, one_mul] at h1
    have h2 : ‖ω‖ * (1 - ‖ω‖) ≤ ‖Complex.exp (Complex.I * ω) - 1‖ := by
      nlinarith [norm_nonneg ω]
    have h3 : (11 / 16 : ℝ) * ((15 / 16) * Real.sqrt (δ * lam)) ≤ ‖ω‖ * (1 - ‖ω‖) := by
      nlinarith [norm_nonneg ω]
    linarith
  have hu0 := hu 0 ⟨by norm_num, by norm_num⟩
  have hu1 := hu (-1) ⟨by norm_num, by norm_num⟩
  simp only [id_eq] at hu0 hu1
  rw [uniform_two_exteriorBasis_eval.1 0 le_rfl] at hu0
  rw [uniform_two_exteriorBasis_eval.1 (-1) (by norm_num)] at hu1
  have hu0_lb : (7 / 8 : ℝ) ≤ ‖u 0‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖u 0‖ ≤ ‖u 0 - 1‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    simp only [norm_one] at h1
    linarith
  have hdiff_ub : ‖u (-1) - u 0‖ ≤ (1 / 8) * Real.sqrt (δ * lam) := by
    calc ‖u (-1) - u 0‖ = ‖(u (-1) - 1) - (u 0 - 1)‖ := by ring_nf
      _ ≤ ‖u (-1) - 1‖ + ‖u 0 - 1‖ := norm_sub_le _ _
      _ ≤ C * δ + C * δ := add_le_add hu1 hu0
      _ ≤ (1 / 8) * Real.sqrt (δ * lam) := by linarith
  have hdiff_lb : (7 / 16) * Real.sqrt (δ * lam) ≤ ‖u (-1) - u 0‖ := by
    have heq : u (-1) - u 0 = u 0 * (Complex.exp (Complex.I * ω) - 1) := by
      rw [hu_neg1]; ring
    rw [heq, norm_mul]
    calc (7 / 16) * Real.sqrt (δ * lam) = (7 / 8) * ((1 / 2) * Real.sqrt (δ * lam)) := by ring
      _ ≤ ‖u 0‖ * ‖Complex.exp (Complex.I * ω) - 1‖ :=
          mul_le_mul hu0_lb hexp_lb (by positivity) (norm_nonneg _)
  linarith

/-- Explicit `N = 2, ℓ = s = γ = v = 1, κ_b = ρ_b = 2` counterexample showing that when
`ρ_b ≠ 1`, the subwavelength asymptotic tracking (`\label{thm:gauge}`(ii)) fails if `𝒞^γ`
(`ODE.gaugeCapMat N γ ℓ s`) is used without rescaling `γ` to `γ * ρ_b` (even under fixed wave speed
`v = 1` and `O(√δ)` spatial error). -/
theorem errata_subwavelength_rhob_counterexample :
    let lam : ℝ := Real.coth (1 / 2)
    let a : Fin 2 → ℝ := ![1, -Real.exp (-1)]
    let R : ℝ := 3
    let c := ODE.SubwavelengthChain.uniform 2 1 1 zero_lt_one zero_lt_one
    let medium : ∀ δ : ℝ, 0 < δ → ODE.SubwavelengthMedium := fun δ hδ ↦
      ⟨2 / δ, 2, 2 / δ, 2, 1, div_pos two_pos hδ, two_pos, div_pos two_pos hδ, two_pos⟩
    0 < lam ∧ a ≠ 0 ∧ ODE.gaugeCapMat 2 1 1 1 *ᵥ a = lam • a ∧ 0 < R ∧
      ¬ SubwavelengthModeTracking c medium lam a R Real.sqrt := by
  dsimp only
  obtain ⟨hlam_gt, hlam_lt, ha_ne, hmv⟩ := fin_two_gaugeCapMat_eigenpair
  set lam : ℝ := Real.coth (1 / 2)
  set a : Fin 2 → ℝ := ![1, -Real.exp (-1)]
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt
  refine ⟨hlam_pos, ha_ne, hmv, by norm_num, ?_⟩
  rw [subwavelengthModeTracking_iff]
  rintro ⟨δ₀, C, hδ₀, hC, htrack⟩
  let s : ℝ := 1 / (100 * (C + 1))
  have hs_pos : 0 < s := by positivity
  have hs_le1 : s ≤ 1 / 100 := by
    dsimp [s]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let δ : ℝ := min (δ₀ / 2) (s ^ 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (sq_pos_of_ne_zero (ne_of_gt hs_pos))
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  have hsqrt_δ_le : Real.sqrt δ ≤ s := Real.sqrt_le_iff.mpr ⟨hs_pos.le, min_le_right _ _⟩
  have hsqrt_δ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
  have hδ_lt_one : δ < 1 := by
    have h1 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ_pos.le
    nlinarith
  have hCsqrt_le : (C + 1) * Real.sqrt δ ≤ 1 / 100 := by
    calc (C + 1) * Real.sqrt δ ≤ (C + 1) * s := mul_le_mul_of_nonneg_left hsqrt_δ_le (by linarith)
      _ = 1 / 100 := by dsimp [s]; field_simp [show C + 1 ≠ 0 by linarith]
  have hCδ_le : C * Real.sqrt δ ≤ 1 / 100 := by nlinarith [hsqrt_δ_pos]
  obtain ⟨ω, u, _, hres, hω, hu⟩ := htrack δ ⟨hδ_pos, hδ_lt⟩
  let c := ODE.SubwavelengthChain.uniform 2 1 1 zero_lt_one zero_lt_one
  let m : ODE.SubwavelengthMedium :=
    ⟨2 / δ, 2, 2 / δ, 2, 1, div_pos two_pos hδ_pos, two_pos, div_pos two_pos hδ_pos, two_pos⟩
  have hv_m : m.waveSpeed = 1 := by
    rw [ODE.SubwavelengthMedium.waveSpeed_def]
    simp only [m]
    rw [div_self (ne_of_gt (div_pos two_pos hδ_pos)), Real.sqrt_one]
  have hvb_m : m.resonatorWaveSpeed = 1 := by
    rw [ODE.SubwavelengthMedium.resonatorWaveSpeed_def]
    simp [m]
  rw [hvb_m, one_mul] at hω
  have hsq_dl : Real.sqrt (δ * lam) ≤ 2 * Real.sqrt δ := by
    rw [Real.sqrt_mul hδ_pos.le]
    have hsq_lam : Real.sqrt lam ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    exact (mul_le_mul_of_nonneg_left hsq_lam hsqrt_δ_pos.le).trans_eq (mul_comm _ _)
  have hω_ub : ‖ω‖ ≤ 3 * Real.sqrt δ := by
    have h1 : ‖ω‖ - ‖((Real.sqrt (δ * lam) : ℝ) : ℂ)‖ ≤
        ‖ω - ((Real.sqrt (δ * lam) : ℝ) : ℂ)‖ := norm_sub_norm_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
    have hCδ' : C * δ ≤ Real.sqrt δ := by
      calc C * δ = C * (Real.sqrt δ * Real.sqrt δ) := by rw [Real.mul_self_sqrt hδ_pos.le]
        _ = (C * Real.sqrt δ) * Real.sqrt δ := by ring
        _ ≤ 1 * Real.sqrt δ := mul_le_mul_of_nonneg_right (by linarith [hCδ_le]) hsqrt_δ_pos.le
        _ = Real.sqrt δ := one_mul _
    linarith
  have hω_sq_ub : ‖ω‖ ^ 2 ≤ 9 * δ := by
    calc ‖ω‖ ^ 2 ≤ (3 * Real.sqrt δ) ^ 2 := by nlinarith [norm_nonneg ω]
      _ = 9 * δ := by rw [mul_pow, Real.sq_sqrt hδ_pos.le]; norm_num
  have hu_bdd : ∀ x ∈ Set.Icc (0 : ℝ) 3, ‖u x‖ ≤ 3 := fun x hx ↦ by
    have hxm : x ∈ Set.Icc (-3 : ℝ) 3 := ⟨by linarith [hx.1], hx.2⟩
    have hx_err := hu x hxm
    have hV := uniform_two_exteriorBasis_eval.2.2.2 x
    calc ‖u x‖ ≤ ‖u x - ∑ j : Fin 2, (a j : ℂ) * (ODE.exteriorBasis c j x : ℂ)‖ +
          ‖∑ j : Fin 2, (a j : ℂ) * (ODE.exteriorBasis c j x : ℂ)‖ := by
          have := norm_add_le (u x - ∑ j : Fin 2, (a j : ℂ) * (ODE.exteriorBasis c j x : ℂ))
            (∑ j : Fin 2, (a j : ℂ) * (ODE.exteriorBasis c j x : ℂ))
          simpa using this
      _ ≤ C * Real.sqrt δ + 2 := add_le_add hx_err hV
      _ ≤ 3 := by linarith
  rw [ODE.isSubwavelengthResonance_def] at hres
  rcases hres with ⟨hcont, du, hres_in, hres_gap, hsomm, hflux⟩
  have h0_res := hres_in ⟨0, by decide⟩
  have h0_flux := hflux ⟨0, by decide⟩
  have hgap_in := hres_gap ⟨0, by decide⟩
  rcases h0_flux with ⟨lL, rL, lR, rR, hlL, hrL, hfluxL, hlR, hrR, hfluxR⟩
  simp only [ODE.SubwavelengthChain.uniform_xL, ODE.SubwavelengthChain.uniform_xR,
    Nat.cast_zero, zero_add, Nat.cast_one, zero_mul, one_mul]
    at h0_res hgap_in hlL hrL hlR hrR
  norm_num at h0_res hgap_in hlL hrL hlR hrR
  have hsol_neg : ∀ x < (0 : ℝ), HasDerivAt u (du x) x ∧ du x + Complex.I * ω * u x = 0 := by
    intro x hx
    have h := (hsomm (by decide : 0 < 2)).1 x (by
      simpa [c, ODE.SubwavelengthChain.uniform_xL] using hx)
    rw [hv_m, Complex.ofReal_one, div_one] at h
    exact ⟨h.1, h.2.2⟩
  have hlL_eq : lL = -(Complex.I * ω) * u 0 := sommerfeld_left_deriv_zero hcont hsol_neg hlL
  have hrL_eq : rL = (δ : ℂ) * lL := by
    dsimp only [m] at hfluxL
    push_cast at hfluxL
    rw [div_div_eq_mul_div, div_eq_div_iff two_ne_zero two_ne_zero] at hfluxL
    linear_combination hfluxL / 2
  have hlR_eq : lR = (δ : ℂ) * rR := by
    dsimp only [m] at hfluxR
    push_cast at hfluxR
    rw [div_div_eq_mul_div, div_eq_div_iff two_ne_zero two_ne_zero] at hfluxR
    linear_combination hfluxR / 2
  have hrL_div_ub : ‖rL / (δ : ℂ)‖ ≤ 9 * Real.sqrt δ := by
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδ_pos)
    rw [hrL_eq, mul_div_cancel_left₀ _ hδc, hlL_eq, norm_mul, norm_neg, norm_mul, Complex.norm_I,
      one_mul]
    have hu0 : ‖u 0‖ ≤ 3 := hu_bdd 0 ⟨le_rfl, by norm_num⟩
    calc ‖ω‖ * ‖u 0‖ ≤ (3 * Real.sqrt δ) * 3 := mul_le_mul hω_ub hu0 (norm_nonneg _) (by positivity)
      _ = 9 * Real.sqrt δ := by ring
  let g : ℝ → ℂ := fun x ↦ Complex.exp (2 * (x : ℂ)) * du x
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (-(ω ^ 2 * Complex.exp (2 * (x : ℂ)) * u x)) x := fun x hx ↦ by
    have h := h0_res x hx.1 hx.2
    have hdu' : HasDerivAt du (-(ω ^ 2 * u x + 2 * du x)) x := by
      have h' := h.2
      convert h' using 1
      ring
    have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) x := by
      simpa using (hasDerivAt_id x).smul_const (1 : ℂ)
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (s : ℂ)) 2 x := by simpa using hofReal.const_mul 2
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * (s : ℂ)))
        (Complex.exp (2 * (x : ℂ)) * 2) x :=
      hlin.cexp
    have hmul := hexp.mul hdu'
    convert hmul using 1
    ring
  have hg_lip : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      ‖g x - g y‖ ≤ (‖ω‖ ^ 2 * Real.exp 2 * 3) * |x - y| := by
    have hseg : ∀ x y : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 → x ≤ y →
        ‖g y - g x‖ ≤ (‖ω‖ ^ 2 * Real.exp 2 * 3) * (y - x) := fun x y hx hy hxy ↦ by
      have hsub : Set.Icc x y ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨by linarith [hx.1, ht.1],
        by linarith [hy.2, ht.2]⟩
      have hcont_g : ContinuousOn g (Set.Icc x y) := fun t ht ↦
        (hg_deriv t (hsub ht)).continuousAt.continuousWithinAt
      have hd_g : ∀ t ∈ Set.Ico x y, HasDerivWithinAt g
          (-(ω ^ 2 * Complex.exp (2 * (t : ℂ)) * u t)) (Set.Ici t) t := fun t ht ↦
        (hg_deriv t (hsub (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt
      have hbd_g : ∀ t ∈ Set.Ico x y, ‖-(ω ^ 2 * Complex.exp (2 * (t : ℂ)) * u t)‖ ≤
          ‖ω‖ ^ 2 * Real.exp 2 * 3 := fun t ht ↦ by
        have ht_mem := hsub (Set.Ico_subset_Icc_self ht)
        rw [norm_neg, norm_mul, norm_mul, norm_pow]
        have hexp_norm : ‖Complex.exp (2 * (t : ℂ))‖ ≤ Real.exp 2 := by
          have hre : (2 * (t : ℂ)).re = 2 * t := by simp
          rw [Complex.norm_exp, hre]
          exact Real.exp_le_exp.mpr (by linarith [ht_mem.2])
        have hu_norm : ‖u t‖ ≤ 3 := hu_bdd t ⟨le_of_lt ht_mem.1, by linarith [ht_mem.2]⟩
        exact mul_le_mul (mul_le_mul (le_rfl) hexp_norm (norm_nonneg _) (by positivity)) hu_norm
          (norm_nonneg _) (by positivity)
      exact norm_image_sub_le_of_norm_deriv_right_le_segment hcont_g hd_g hbd_g y ⟨hxy, le_rfl⟩
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hseg x y hx hy hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hseg y x hy hx hyx
  let Bg : ℝ := ‖ω‖ ^ 2 * Real.exp 2 * 3
  let K : ℝ := ‖g (1 / 2)‖ + Bg
  have hBg_nn : 0 ≤ Bg := by positivity
  have hK_nn : 0 ≤ K := add_nonneg (norm_nonneg _) hBg_nn
  have hg_ub : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ‖g x‖ ≤ K := fun x hx ↦ by
    have hdiff := hg_lip x hx (1 / 2) ⟨by norm_num, by norm_num⟩
    have habs : |x - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : ‖g x‖ - ‖g (1 / 2)‖ ≤ ‖g x - g (1 / 2)‖ := norm_sub_norm_le _ _
    linarith [mul_le_mul_of_nonneg_left habs hBg_nn]
  have hdu_lip_01 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      ‖du x - du y‖ ≤ (Bg + 2 * K) * |x - y| := fun x hx y hy ↦ by
    have hexp_inv_norm : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖Complex.exp (-(2 * (t : ℂ)))‖ ≤ 1 :=
      fun t ht ↦ by
        rw [Complex.norm_exp]
        have : (-(2 * (t : ℂ))).re = -2 * t := by simp
        rw [this, Real.exp_le_one_iff]
        linarith [ht.1]
    have hexp_inv_lip : ‖Complex.exp (-(2 * (x : ℂ))) - Complex.exp (-(2 * (y : ℂ)))‖ ≤
        2 * |x - y| := by
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (-(2 * (s : ℂ))))
          ((-2 : ℂ) * Complex.exp (-(2 * (t : ℂ)))) t := fun t ↦ by
        have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
          simpa using (hasDerivAt_id t).smul_const (1 : ℂ)
        have hlin : HasDerivAt (fun s : ℝ ↦ -(2 * (s : ℂ))) (-2 : ℂ) t := by
          simpa [neg_mul] using hofReal.const_mul (-2 : ℂ)
        simpa [mul_comm] using hlin.cexp
      have hbd : ∀ t ∈ Set.Icc (min x y) (max x y),
          ‖(-2 : ℂ) * Complex.exp (-(2 * (t : ℂ)))‖ ≤ 2 := fun t ht ↦ by
        rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_exp]
        have hre : (-(2 * (t : ℂ))).re = -2 * t := by simp
        rw [hre]
        have ht0 : 0 ≤ t := le_trans (le_min (le_of_lt hx.1) (le_of_lt hy.1)) ht.1
        have hle1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have hconv : Convex ℝ (Set.Icc (min x y) (max x y)) := convex_Icc _ _
      have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ ↦ (hd t).hasDerivWithinAt) hbd
        ⟨min_le_right x y, le_max_right x y⟩ ⟨min_le_left x y, le_max_left x y⟩
      simpa [Real.norm_eq_abs] using hmv
    have hsplit : du x - du y = Complex.exp (-(2 * (x : ℂ))) * (g x - g y) +
        (Complex.exp (-(2 * (x : ℂ))) - Complex.exp (-(2 * (y : ℂ)))) * g y := by
      dsimp [g]
      have hx1 : Complex.exp (-(2 * (x : ℂ))) * Complex.exp (2 * (x : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      have hy1 : Complex.exp (-(2 * (y : ℂ))) * Complex.exp (2 * (y : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      calc du x - du y
          = (Complex.exp (-(2 * (x : ℂ))) * Complex.exp (2 * (x : ℂ))) * du x -
              (Complex.exp (-(2 * (y : ℂ))) * Complex.exp (2 * (y : ℂ))) * du y := by
              rw [hx1, hy1, one_mul, one_mul]
        _ = Complex.exp (-(2 * (x : ℂ))) * (Complex.exp (2 * (x : ℂ)) * du x -
              Complex.exp (2 * (y : ℂ)) * du y) +
            (Complex.exp (-(2 * (x : ℂ))) - Complex.exp (-(2 * (y : ℂ)))) *
              (Complex.exp (2 * (y : ℂ)) * du y) := by ring
    rw [hsplit]
    calc ‖Complex.exp (-(2 * (x : ℂ))) * (g x - g y) +
          (Complex.exp (-(2 * (x : ℂ))) - Complex.exp (-(2 * (y : ℂ)))) * g y‖
        ≤ ‖Complex.exp (-(2 * (x : ℂ)))‖ * ‖g x - g y‖ +
            ‖Complex.exp (-(2 * (x : ℂ))) - Complex.exp (-(2 * (y : ℂ)))‖ * ‖g y‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ 1 * (Bg * |x - y|) + (2 * |x - y|) * K :=
          add_le_add
            (mul_le_mul (hexp_inv_norm x hx) (hg_lip x hx y hy) (norm_nonneg _) zero_le_one)
            (mul_le_mul hexp_inv_lip (hg_ub y hy) (norm_nonneg _) (by positivity))
      _ = (Bg + 2 * K) * |x - y| := by ring
  have hdu_0 : Tendsto du (𝓝[>] (0 : ℝ)) (𝓝 rL) :=
    tendsto_du_right_of_lip zero_lt_one (by positivity) (hcont.continuousOn)
      (fun x hx ↦ (h0_res x hx.1 hx.2).1) hdu_lip_01 hrL
  have hdu_1 : Tendsto du (𝓝[<] (1 : ℝ)) (𝓝 lR) :=
    tendsto_du_left_of_lip zero_lt_one (by positivity) (hcont.continuousOn)
      (fun x hx ↦ (h0_res x hx.1 hx.2).1) hdu_lip_01 hlR
  let F : ℝ → ℂ := fun x ↦ g x + (ω ^ 2 / 2) * Complex.exp (2 * (x : ℂ))
  have hF_0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (rL + ω ^ 2 / 2)) := by
    have hexp0 : Tendsto (fun x : ℝ ↦ Complex.exp (2 * (x : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ ↦ Complex.exp (2 * (x : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hg0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 rL) := by
      simpa [g] using hexp0.mul hdu_0
    simpa [F] using hg0.add (tendsto_const_nhds.mul hexp0)
  have hF_1 : Tendsto F (𝓝[<] (1 : ℝ))
      (𝓝 (Complex.exp 2 * lR + (ω ^ 2 / 2) * Complex.exp 2)) := by
    have hexp1 : Tendsto (fun x : ℝ ↦ Complex.exp (2 * (x : ℂ))) (𝓝[<] (1 : ℝ))
        (𝓝 (Complex.exp 2)) := by
      have hc : Continuous (fun x : ℝ ↦ Complex.exp (2 * (x : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hg1 : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (Complex.exp 2 * lR)) := by
      simpa [g] using hexp1.mul hdu_1
    simpa [F] using hg1.add (tendsto_const_nhds.mul hexp1)
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (-(ω ^ 2 * Complex.exp (2 * (x : ℂ)) * (u x - 1))) x := fun x hx ↦ by
    have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) x := by
      simpa using (hasDerivAt_id x).smul_const (1 : ℂ)
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (s : ℂ)) 2 x := by simpa using hofReal.const_mul 2
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * (s : ℂ)))
        (Complex.exp (2 * (x : ℂ)) * 2) x :=
      hlin.cexp
    have h2 : HasDerivAt (fun s : ℝ ↦ (ω ^ 2 / 2) * Complex.exp (2 * (s : ℂ)))
        (ω ^ 2 * Complex.exp (2 * (x : ℂ))) x := by
      convert hexp.const_mul (ω ^ 2 / 2) using 1; ring
    have hadd := (hg_deriv x hx).add h2
    convert hadd using 1; ring
  have hF_seg := norm_sub_le_of_tendsto_hasDerivAt zero_lt_one hF_0 hF_1 hF_deriv
    (B := ‖ω‖ ^ 2 * Real.exp 2 * (C * Real.sqrt δ)) fun x hx ↦ by
      rw [norm_neg, norm_mul, norm_mul, norm_pow]
      have hexp_norm : ‖Complex.exp (2 * (x : ℂ))‖ ≤ Real.exp 2 := by
        have hre : (2 * (x : ℂ)).re = 2 * x := by simp
        rw [Complex.norm_exp, hre]
        exact Real.exp_le_exp.mpr (by linarith [hx.2])
      have hu_err := hu x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [uniform_two_exteriorBasis_eval.2.1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩] at hu_err
      exact mul_le_mul (mul_le_mul le_rfl hexp_norm (norm_nonneg _) (by positivity)) hu_err
        (norm_nonneg _) (by positivity)
  have hdu_gap_deriv : ∀ x ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt du (-(ω ^ 2 * u x)) x := fun x hx ↦ by
    have h := (hgap_in x hx.1 hx.2).2
    convert h using 1
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδ_pos)
    field_simp [hδc]
  have hdu_gap_lip : ∀ x ∈ Set.Ioo (1 : ℝ) 2, ∀ y ∈ Set.Ioo (1 : ℝ) 2,
      ‖du x - du y‖ ≤ (‖ω‖ ^ 2 * 3) * |x - y| := by
    have hseg : ∀ x y : ℝ, x ∈ Set.Ioo (1 : ℝ) 2 → y ∈ Set.Ioo (1 : ℝ) 2 → x ≤ y →
        ‖du y - du x‖ ≤ (‖ω‖ ^ 2 * 3) * (y - x) := fun x y hx hy hxy ↦ by
      have hsub : Set.Icc x y ⊆ Set.Ioo (1 : ℝ) 2 := fun t ht ↦ ⟨by linarith [hx.1, ht.1],
        by linarith [hy.2, ht.2]⟩
      have hcont_du : ContinuousOn du (Set.Icc x y) := fun t ht ↦
        (hdu_gap_deriv t (hsub ht)).continuousAt.continuousWithinAt
      have hd_du : ∀ t ∈ Set.Ico x y, HasDerivWithinAt du (-(ω ^ 2 * u t)) (Set.Ici t) t :=
        fun t ht ↦ (hdu_gap_deriv t (hsub (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt
      have hbd_du : ∀ t ∈ Set.Ico x y, ‖-(ω ^ 2 * u t)‖ ≤ ‖ω‖ ^ 2 * 3 := fun t ht ↦ by
        have ht_mem := hsub (Set.Ico_subset_Icc_self ht)
        rw [norm_neg, norm_mul, norm_pow]
        have hu_norm : ‖u t‖ ≤ 3 := hu_bdd t ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
        exact mul_le_mul_of_nonneg_left hu_norm (by positivity)
      exact norm_image_sub_le_of_norm_deriv_right_le_segment hcont_du hd_du hbd_du y ⟨hxy, le_rfl⟩
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hseg x y hx hy hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hseg y x hy hx hyx
  have hdu_1_plus : Tendsto du (𝓝[>] (1 : ℝ)) (𝓝 rR) :=
    tendsto_du_right_of_lip (by norm_num) (by positivity) hcont.continuousOn
      (fun x hx ↦ (hgap_in x hx.1 hx.2).1) hdu_gap_lip hrR
  have hdu_rR_ub : ∀ x ∈ Set.Ioo (1 : ℝ) 2, ‖du x - rR‖ ≤ ‖ω‖ ^ 2 * 3 := fun x hx ↦ by
    have h1x : 1 < x := hx.1
    have hle := norm_sub_le_of_tendsto_hasDerivAt h1x hdu_1_plus
      (hdu_gap_deriv x hx).continuousAt.continuousWithinAt
      (fun t ht ↦ hdu_gap_deriv t ⟨ht.1, ht.2.trans hx.2⟩)
      (fun t ht ↦ by
        have ht_mem : t ∈ Set.Ioo (1 : ℝ) 2 := ⟨ht.1, ht.2.trans hx.2⟩
        rw [norm_neg, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (hu_bdd t ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩)
          (by positivity))
    have hx1_le : x - 1 ≤ 1 := by linarith [hx.2]
    exact le_trans hle
      ((mul_le_mul_of_nonneg_left hx1_le (by positivity : 0 ≤ ‖ω‖ ^ 2 * 3)).trans_eq (mul_one _))
  have hgap_mvt : ‖u 2 - u 1 - rR‖ ≤ ‖ω‖ ^ 2 * 3 := by
    let h : ℝ → ℂ := fun t ↦ u t - (t : ℂ) * rR
    have hh_cont : Continuous h := hcont.sub (Complex.continuous_ofReal.mul continuous_const)
    have ha_tend : Tendsto h (𝓝[>] (1 : ℝ)) (𝓝 (u 1 - rR)) := by
      simpa [h] using (hh_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hb_tend : Tendsto h (𝓝[<] (2 : ℝ)) (𝓝 (u 2 - 2 * rR)) := by
      simpa [h] using (hh_cont.tendsto 2).mono_left nhdsWithin_le_nhds
    have hd_h : ∀ t ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt h (du t - rR) t := fun t ht ↦ by
      have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
        simpa using (hasDerivAt_id t).smul_const (1 : ℂ)
      have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * rR) rR t := by
        simpa using hofReal.mul_const rR
      exact (hgap_in t ht.1 ht.2).1.sub hmul
    have hseg := norm_sub_le_of_tendsto_hasDerivAt (by norm_num : (1 : ℝ) < 2) ha_tend hb_tend
      hd_h hdu_rR_ub
    norm_num at hseg
    have hdiff : (u 2 - 2 * rR) - (u 1 - rR) = u 2 - u 1 - rR := by ring
    simpa [hdiff] using hseg
  have hu1_err : ‖u 1 - 1‖ ≤ C * Real.sqrt δ := by
    have h := hu 1 ⟨by norm_num, by norm_num⟩
    rwa [uniform_two_exteriorBasis_eval.2.1 1 ⟨by norm_num, le_rfl⟩] at h
  have hu2_err : ‖u 2 - ((-Real.exp (-1) : ℝ) : ℂ)‖ ≤ C * Real.sqrt δ := by
    have h := hu 2 ⟨by norm_num, by norm_num⟩
    rwa [uniform_two_exteriorBasis_eval.2.2.1 2 ⟨le_rfl, by norm_num⟩] at h
  have hrR_err : ‖lR / (δ : ℂ) - ((-Real.exp (-1) - 1 : ℝ) : ℂ)‖ ≤
      2 * (C * Real.sqrt δ) + ‖ω‖ ^ 2 * 3 := by
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδ_pos)
    rw [hlR_eq, mul_div_cancel_left₀ _ hδc]
    have heq : rR - ((-Real.exp (-1) - 1 : ℝ) : ℂ) =
        (u 2 - ((-Real.exp (-1) : ℝ) : ℂ)) - (u 1 - 1) - (u 2 - u 1 - rR) := by
      push_cast; ring
    rw [heq]
    calc ‖(u 2 - ((-Real.exp (-1) : ℝ) : ℂ)) - (u 1 - 1) - (u 2 - u 1 - rR)‖
        ≤ ‖(u 2 - ((-Real.exp (-1) : ℝ) : ℂ)) - (u 1 - 1)‖ + ‖u 2 - u 1 - rR‖ := norm_sub_le _ _
      _ ≤ (‖u 2 - ((-Real.exp (-1) : ℝ) : ℂ)‖ + ‖u 1 - 1‖) + ‖u 2 - u 1 - rR‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (C * Real.sqrt δ + C * Real.sqrt δ) + ‖ω‖ ^ 2 * 3 :=
          add_le_add (add_le_add hu2_err hu1_err) hgap_mvt
      _ = 2 * (C * Real.sqrt δ) + ‖ω‖ ^ 2 * 3 := by ring
  have hω_sq_err : ‖ω ^ 2 / (δ : ℂ) - (lam : ℂ)‖ ≤ 5 * C * Real.sqrt δ := by
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδ_pos)
    have heq : ω ^ 2 / (δ : ℂ) - (lam : ℂ) =
        ((ω - ((Real.sqrt (δ * lam) : ℝ) : ℂ)) * (ω + ((Real.sqrt (δ * lam) : ℝ) : ℂ))) /
          (δ : ℂ) := by
      have hsq : ((Real.sqrt (δ * lam) : ℝ) : ℂ) ^ 2 = (δ : ℂ) * (lam : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_pos hδ_pos hlam_pos).le]; push_cast; ring
      field_simp [hδc]
      rw [← hsq]; ring
    rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    have hadd : ‖ω + ((Real.sqrt (δ * lam) : ℝ) : ℂ)‖ ≤ 5 * Real.sqrt δ := by
      calc ‖ω + ((Real.sqrt (δ * lam) : ℝ) : ℂ)‖
          ≤ ‖ω‖ + ‖((Real.sqrt (δ * lam) : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = ‖ω‖ + Real.sqrt (δ * lam) := by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ 3 * Real.sqrt δ + 2 * Real.sqrt δ := add_le_add hω_ub hsq_dl
        _ = 5 * Real.sqrt δ := by ring
    calc ‖ω - ((Real.sqrt (δ * lam) : ℝ) : ℂ)‖ * ‖ω + ((Real.sqrt (δ * lam) : ℝ) : ℂ)‖ / δ
        ≤ (C * δ) * (5 * Real.sqrt δ) / δ :=
          div_le_div_of_nonneg_right
            (mul_le_mul hω hadd (norm_nonneg _) (mul_nonneg hC hδ_pos.le)) hδ_pos.le
      _ = 5 * C * Real.sqrt δ := by field_simp [ne_of_gt hδ_pos]
  have hF_div : ‖Complex.exp 2 * (lR / (δ : ℂ)) - rL / (δ : ℂ) +
      (ω ^ 2 / (δ : ℂ) / 2) * (Complex.exp 2 - 1)‖ ≤
      9 * Real.exp 2 * (C * Real.sqrt δ) := by
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδ_pos)
    have h1 : Complex.exp 2 * (lR / (δ : ℂ)) - rL / (δ : ℂ) +
        (ω ^ 2 / (δ : ℂ) / 2) * (Complex.exp 2 - 1) =
        ((Complex.exp 2 * lR + (ω ^ 2 / 2) * Complex.exp 2) - (rL + ω ^ 2 / 2)) / (δ : ℂ) := by
      field_simp [hδc]; ring
    rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    norm_num at hF_seg
    calc ‖Complex.exp 2 * lR + ω ^ 2 / 2 * Complex.exp 2 - (rL + ω ^ 2 / 2)‖ / δ
        ≤ (‖ω‖ ^ 2 * Real.exp 2 * (C * Real.sqrt δ)) / δ :=
          div_le_div_of_nonneg_right hF_seg hδ_pos.le
      _ ≤ (9 * δ * Real.exp 2 * (C * Real.sqrt δ)) / δ := by
          gcongr
      _ = 9 * Real.exp 2 * (C * Real.sqrt δ) := by field_simp [ne_of_gt hδ_pos]
  have hexp2_ub : Real.exp 2 ≤ 9 := by
    have heq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [heq]; nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have hexp2_lb : 4 < Real.exp 2 := by
    have heq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [heq]; nlinarith [Real.exp_one_gt_two]
  have hexact_val : Complex.exp 2 * ((-Real.exp (-1) - 1 : ℝ) : ℂ) +
      ((lam : ℂ) / 2) * (Complex.exp 2 - 1) =
      (-((Real.exp 2 - 1) / 2 : ℝ) : ℂ) := by
    exact coth_half_exp2_identity
  have hmain_lb : (3 / 2 : ℝ) <
      ‖Complex.exp 2 * ((-Real.exp (-1) - 1 : ℝ) : ℂ) +
        ((lam : ℂ) / 2) * (Complex.exp 2 - 1)‖ := by
    rw [hexact_val, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hmain_ub : ‖Complex.exp 2 * ((-Real.exp (-1) - 1 : ℝ) : ℂ) +
      ((lam : ℂ) / 2) * (Complex.exp 2 - 1)‖ ≤ 3 / 2 := by
    have hcexp2_norm : ‖Complex.exp 2‖ ≤ 9 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_exp]; simp [hexp2_ub]
    have hcexp2_sub_norm : ‖Complex.exp 2 - 1‖ ≤ 10 := by
      calc ‖Complex.exp 2 - 1‖ ≤ ‖Complex.exp 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 9 + 1 := add_le_add hcexp2_norm (by simp)
        _ = 10 := by norm_num
    have h1 : ‖Complex.exp 2 * ((-Real.exp (-1) - 1 : ℝ) : ℂ) -
        Complex.exp 2 * (lR / (δ : ℂ))‖ ≤ 9 * (2 * (C * Real.sqrt δ) + ‖ω‖ ^ 2 * 3) := by
      rw [← mul_sub, norm_mul, norm_sub_rev]
      exact mul_le_mul hcexp2_norm hrR_err (norm_nonneg _) (by norm_num)
    have h2 : ‖((lam : ℂ) / 2) * (Complex.exp 2 - 1) -
        ((ω ^ 2 / (δ : ℂ)) / 2) * (Complex.exp 2 - 1)‖ ≤
        (5 * C * Real.sqrt δ / 2) * 10 := by
      rw [← sub_mul, norm_mul, ← sub_div, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_sub_rev]
      exact mul_le_mul (div_le_div_of_nonneg_right hω_sq_err (by norm_num)) hcexp2_sub_norm
        (norm_nonneg _) (by positivity)
    have hid : Complex.exp 2 * ((-Real.exp (-1) - 1 : ℝ) : ℂ) +
        ((lam : ℂ) / 2) * (Complex.exp 2 - 1) =
        (Complex.exp 2 * (lR / (δ : ℂ)) - rL / (δ : ℂ) +
          (ω ^ 2 / (δ : ℂ) / 2) * (Complex.exp 2 - 1)) +
        (Complex.exp 2 * ((-Real.exp (-1) - 1 : ℝ) : ℂ) - Complex.exp 2 * (lR / (δ : ℂ))) +
        rL / (δ : ℂ) +
        (((lam : ℂ) / 2) * (Complex.exp 2 - 1) -
          ((ω ^ 2 / (δ : ℂ)) / 2) * (Complex.exp 2 - 1)) := by ring
    have htri : ‖Complex.exp 2 * ((-Real.exp (-1) - 1 : ℝ) : ℂ) +
        ((lam : ℂ) / 2) * (Complex.exp 2 - 1)‖ ≤
        9 * Real.exp 2 * (C * Real.sqrt δ) + 9 * (2 * (C * Real.sqrt δ) + ‖ω‖ ^ 2 * 3) +
        9 * Real.sqrt δ + (5 * C * Real.sqrt δ / 2) * 10 := by
      rw [hid]
      have htri1 := norm_add_le
        ((Complex.exp 2 * (lR / (δ : ℂ)) - rL / (δ : ℂ) +
            (ω ^ 2 / (δ : ℂ) / 2) * (Complex.exp 2 - 1)) +
          (Complex.exp 2 * ((-Real.exp (-1) - 1 : ℝ) : ℂ) - Complex.exp 2 * (lR / (δ : ℂ))) +
          rL / (δ : ℂ))
        (((lam : ℂ) / 2) * (Complex.exp 2 - 1) -
          ((ω ^ 2 / (δ : ℂ)) / 2) * (Complex.exp 2 - 1))
      have htri2 := norm_add_le
        ((Complex.exp 2 * (lR / (δ : ℂ)) - rL / (δ : ℂ) +
            (ω ^ 2 / (δ : ℂ) / 2) * (Complex.exp 2 - 1)) +
          (Complex.exp 2 * ((-Real.exp (-1) - 1 : ℝ) : ℂ) - Complex.exp 2 * (lR / (δ : ℂ))))
        (rL / (δ : ℂ))
      have htri3 := norm_add_le
        (Complex.exp 2 * (lR / (δ : ℂ)) - rL / (δ : ℂ) +
          (ω ^ 2 / (δ : ℂ) / 2) * (Complex.exp 2 - 1))
        (Complex.exp 2 * ((-Real.exp (-1) - 1 : ℝ) : ℂ) - Complex.exp 2 * (lR / (δ : ℂ)))
      linarith
    have hnum_err : 9 * Real.exp 2 * (C * Real.sqrt δ) + 9 * (2 * (C * Real.sqrt δ) + ‖ω‖ ^ 2 * 3) +
        9 * Real.sqrt δ + (5 * C * Real.sqrt δ / 2) * 10 ≤ 3 / 2 := by
      have hsqrt_le : Real.sqrt δ ≤ 1 / 100 := by
        nlinarith only [hCsqrt_le, hC, hsqrt_δ_pos]
      have hδ_le : δ ≤ 1 / 10000 := by
        have h1 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ_pos.le
        nlinarith only [h1, hsqrt_le, hsqrt_δ_pos]
      have h9e : 9 * Real.exp 2 * (C * Real.sqrt δ) ≤ 81 * (1 / 100) := by
        have hCδ_nn : 0 ≤ C * Real.sqrt δ := mul_nonneg hC hsqrt_δ_pos.le
        nlinarith only [hexp2_ub, hCδ_le, hCδ_nn]
      have hω9 : ‖ω‖ ^ 2 ≤ 9 / 10000 := by linarith only [hω_sq_ub, hδ_le]
      linarith only [h9e, hCδ_le, hω9, hsqrt_le]
    exact le_trans htri hnum_err
  linarith

end ErrataCounterexamples

end Papers.arxiv_2308_06124
