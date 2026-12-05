module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Holleran, Susan E. Martonosi,
   Michael Veatch, "International Vaccine Allocation: An Optimization Framework",
   arXiv:2303.05917 (v3), https://arxiv.org/abs/2303.05917v3. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2303_05917.CompartmentalODE

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Herd Immunity Thresholds, Jacobian Stability, and Stationary Infectious Ratio

Formalizes Section 3.4 (, lines 724–773), Equations (16)–(18), and Table 6 (, lines 1012–1024) of
Holleran, Martonosi, and Veatch (`arXiv:2303.05917v3`, `sn-article-ARXIV-2024_08_20_SIM.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations and source correspondence

- Linearized ODE: `Papers.arxiv_2303_05917.LinearizedInfectiousOde`.
- Equations (16)–(17): `unvaccR0`, `vaccR0`,
  `unvaccCriticalProp`, `vaccCriticalProp`, `clampedCriticalProp`, `unvacc_stability_iff`,
  `unvacc_threshold_equivalences`, `unvacc_exponential_decay`, `vacc_stability_iff`,
  `vacc_threshold_equivalences`, `vacc_exponential_decay`, `vacc_reduces_threshold`.
- Jacobian & Equation (18): `herdJacobian`, `herdJacobianPrinted`,
  `herdJacobian_det_sub_smul`, `herdJacobianPrinted_det_sub_smul`,
  `herdJacobian_eigenvector_neg_gamma`, `herdJacobian_eigenvector_dominant`,
  `rescaled_herdJacobianPrinted_det_sub_smul`, `jacobian_printed_eigenvalue_counterexample`,
  `mixed_eigenvalues_neg_iff`, `linearized_eigenmodes`, `mixed_exponential_decay`,
  `mixed_instability_of_gt`.
- Stationary ratio (, lines 762–772): `stableInfectiousRatio`,
  `relative_growth_rate_eq_iff_stableRatio`, `relative_growth_ratio_eq_one_iff_stableRatio`,
  `ode_relative_growth_rate_eq_iff_stableRatio`, `equilibrium_relative_risk`,
  `equilibrium_vacc_case_proportion`, `tendsto_infectiousRatio_stableInfectiousRatio`.
- Table 6 & witnesses: `table6_donor_accuracy`,
  `table6_nondonor_accuracy`, `exists_linearizedInfectiousOde_decay`,
  `exists_linearizedInfectiousOde_mixed_decay_and_ratio`.

## Formalization Notes

- Section 3.4 (, lines 750–756 of `sn-article-ARXIV-2024_08_20_SIM.tex`,
  `arXiv:2303.05917v3`) prints the unrescaled Jacobian `herdJacobianPrinted` (in transposed entry
  layout) alongside the rescaled eigenvalues `-1` and
  `p^r p^e β S^V / (γ N) + β S / (γ N) - 1`. Those are the exact eigenvalues of `γ⁻¹ • J`
  (`rescaled_herdJacobianPrinted_eigenvalues`), whereas `J` itself has eigenvalues `-γ` and
  `(β S + p^r p^e β S^V) / N - γ` (`herdJacobian_det_sub_smul`), witnessed on baseline donor
  parameters in `jacobian_printed_eigenvalue_counterexample`. Since `γ > 0`, Equation (18) holds
  unconditionally (`mixed_eigenvalues_neg_iff`).
-/

public section

namespace Papers.arxiv_2303_05917

/-! ### Linearized infectious ODE subsystem -/

/-- Linearized infectious ODE system around constant susceptible counts `(S, S^V)`:
`dI/dt = β (S / N) (I + p^e I^V) - γ I` and
`dI^V/dt = p^r β (S^V / N) (I + p^e I^V) - γ I^V`. -/
@[ext] structure LinearizedInfectiousOde (N γ pr pe β S SV : ℝ) where
  /-- Unvaccinated infectious trajectory `I(t)`. -/
  I : ℝ → ℝ
  /-- Vaccinated infectious trajectory `I^V(t)`. -/
  IV : ℝ → ℝ
  /-- Differential equation for `dI/dt`. -/
  hasDerivAt_I : ∀ t, HasDerivAt I (β * (S / N) * (I t + pe * IV t) - γ * I t) t
  /-- Differential equation for `dI^V/dt`. -/
  hasDerivAt_IV : ∀ t, HasDerivAt IV (pr * β * (SV / N) * (I t + pe * IV t) - γ * IV t) t

/-! ### Reproduction numbers and critical proportions -/

/-- Unvaccinated basic reproduction number `R_0 = β / γ`. -/
noncomputable def unvaccR0 (β γ : ℝ) : ℝ := β / γ
lemma unvaccR0_def (β γ : ℝ) : unvaccR0 β γ = β / γ := by rfl

/-- Vaccinated basic reproduction number `R_0^V = p^r p^e β / γ`. -/
noncomputable def vaccR0 (pr pe β γ : ℝ) : ℝ := pr * pe * β / γ
lemma vaccR0_def (pr pe β γ : ℝ) : vaccR0 pr pe β γ = pr * pe * β / γ := by rfl

/-- Unvaccinated herd immunity critical proportion `1 - γ / β`. -/
noncomputable def unvaccCriticalProp (β γ : ℝ) : ℝ := 1 - γ / β
lemma unvaccCriticalProp_def (β γ : ℝ) : unvaccCriticalProp β γ = 1 - γ / β := by rfl

/-- Vaccinated herd immunity critical proportion `1 - γ / (p^r p^e β)`. -/
noncomputable def vaccCriticalProp (pr pe β γ : ℝ) : ℝ := 1 - γ / (pr * pe * β)
lemma vaccCriticalProp_def (pr pe β γ : ℝ) :
    vaccCriticalProp pr pe β γ = 1 - γ / (pr * pe * β) := by rfl

/-- Nonnegative critical proportion `max 0 c`. -/
def clampedCriticalProp (c : ℝ) : ℝ := max 0 c
lemma clampedCriticalProp_def (c : ℝ) : clampedCriticalProp c = max 0 c := by rfl

private lemma exp_decay_of_hasDerivAt_linear {f : ℝ → ℝ} {k : ℝ}
    (hf : ∀ t, HasDerivAt f (k * f t) t) (t : ℝ) : f t = f 0 * Real.exp (k * t) := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (-k * s)
  have hg : ∀ s, HasDerivAt g 0 s := fun s ↦
    ((hf s).mul ((hasDerivAt_id s).const_mul (-k)).exp).congr_deriv
      (by simp only [id_eq]; ring)
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  simp only [g, mul_zero, Real.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Real.exp_add, show -k * t + k * t = 0 by ring, Real.exp_zero, mul_one]

private lemma tendsto_const_mul_exp_atTop (c : ℝ) {k : ℝ} (hk : k < 0) :
    Filter.Tendsto (fun t : ℝ ↦ c * Real.exp (k * t)) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (k * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hk)
  simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul hexp

private lemma linear_exp_forcing_decay {f : ℝ → ℝ} {c γ : ℝ} (hγ : 0 < γ)
    (hf : ∀ t, HasDerivAt f (c * Real.exp (-γ * t) - γ * f t) t) :
    (∀ t, f t = (f 0 + c * t) * Real.exp (-γ * t)) ∧
      Filter.Tendsto f Filter.atTop (nhds 0) := by
  let h : ℝ → ℝ := fun t ↦ f t * Real.exp (γ * t) - c * t
  have hh : ∀ s, HasDerivAt h 0 s := fun s ↦ by
    have hdiff := ((hf s).mul ((hasDerivAt_id s).const_mul γ).exp).sub
      ((hasDerivAt_id s).const_mul c)
    refine hdiff.congr_deriv ?_
    have hid : Real.exp (-γ * s) * Real.exp (γ * s) = 1 := by
      rw [← Real.exp_add, show -γ * s + γ * s = 0 by ring, Real.exp_zero]
    simp only [id_eq]
    calc
      ((c * Real.exp (-γ * s) - γ * f s) * Real.exp (γ * s) +
          f s * (Real.exp (γ * s) * (γ * 1))) - c * 1
          = c * (Real.exp (-γ * s) * Real.exp (γ * s)) - c := by ring
      _ = 0 := by rw [hid]; ring
  have hform : ∀ t, f t = (f 0 + c * t) * Real.exp (-γ * t) := fun t ↦ by
    have hconst : h t = h 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hh s).differentiableAt) (fun s ↦ (hh s).deriv) t 0
    simp only [h, mul_zero, Real.exp_zero, mul_one, sub_zero] at hconst
    have hmul : f t * Real.exp (γ * t) = f 0 + c * t := by linarith
    rw [← hmul, mul_assoc, ← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero, mul_one]
  refine ⟨hform, ?_⟩
  have ht2 : Filter.Tendsto (fun t : ℝ ↦ t * Real.exp (-γ * t)) Filter.atTop (nhds 0) := by
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (Filter.tendsto_id.const_mul_atTop hγ)
    have hcongr : ∀ t : ℝ, γ⁻¹ * ((γ * t) ^ 1 * Real.exp (-(γ * t))) = t * Real.exp (-γ * t) :=
      fun t ↦ by rw [pow_one, show -(γ * t) = -γ * t by ring]; field_simp [hγ.ne']
    simpa only [mul_zero] using ((tendsto_const_nhds (x := γ⁻¹)).mul hbase).congr hcongr
  have hsum := (tendsto_const_mul_exp_atTop (f 0) (neg_neg_of_pos hγ)).add
    ((tendsto_const_nhds (x := c)).mul ht2)
  simpa only [mul_zero, add_zero] using hsum.congr (fun t ↦ by rw [hform t]; ring)

/-- Unvaccinated herd immunity threshold: when `S^V = 0` and `I^V(t) = 0`, for
positive `β` and `I(t)` we have `dI/dt < 0` iff `S / N < γ / β`. -/
theorem unvacc_stability_iff {N γ pr pe β S : ℝ}
    (sys : LinearizedInfectiousOde N γ pr pe β S 0)
    (hβ : 0 < β) {t : ℝ} (hIV : sys.IV t = 0) (hI : 0 < sys.I t) :
    deriv sys.I t < 0 ↔ S / N < γ / β := by
  rw [(sys.hasDerivAt_I t).deriv, hIV, mul_zero, add_zero,
    show β * (S / N) * sys.I t - γ * sys.I t = (β * (S / N) - γ) * sys.I t by ring, mul_neg_iff]
  have hpos : ¬ (0 < β * (S / N) - γ ∧ sys.I t < 0) := by rintro ⟨_, hlt⟩; linarith
  simp only [hpos, false_or]
  exact ⟨fun ⟨hsub, _⟩ ↦ (lt_div_iff₀' hβ).mpr (by linarith),
    fun hlt ↦ ⟨by have := (lt_div_iff₀' hβ).mp hlt; linarith, hI⟩⟩

/-- Equivalence of `S / N < γ / β` with `S / N < 1 / R_0` and
`1 - S / N > unvaccCriticalProp β γ`. -/
theorem unvacc_threshold_equivalences {S N β γ : ℝ} :
    (S / N < γ / β ↔ S / N < 1 / unvaccR0 β γ) ∧
      (S / N < γ / β ↔ unvaccCriticalProp β γ < 1 - S / N) := by
  rw [unvaccR0_def, unvaccCriticalProp_def, one_div_div]
  exact ⟨Iff.rfl, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- Exponential decay under unvaccinated herd immunity. -/
theorem unvacc_exponential_decay {N γ pr pe β S : ℝ}
    (sys : LinearizedInfectiousOde N γ pr pe β S 0)
    (hIV : ∀ t, sys.IV t = 0) (hβ : 0 < β) (hthr : S / N < γ / β) :
    (∀ t, sys.I t = sys.I 0 * Real.exp ((β * (S / N) - γ) * t)) ∧
      Filter.Tendsto sys.I Filter.atTop (nhds 0) := by
  have hlin : ∀ t, HasDerivAt sys.I ((β * (S / N) - γ) * sys.I t) t := fun t ↦ by
    have h := sys.hasDerivAt_I t
    rw [hIV t, mul_zero, add_zero] at h
    rwa [show β * (S / N) * sys.I t - γ * sys.I t = (β * (S / N) - γ) * sys.I t by ring] at h
  have hform := exp_decay_of_hasDerivAt_linear hlin
  have hk : β * (S / N) - γ < 0 := by have := (lt_div_iff₀' hβ).mp hthr; linarith
  exact ⟨hform, (tendsto_const_mul_exp_atTop (sys.I 0) hk).congr (fun t ↦ (hform t).symm)⟩

/-- Vaccinated herd immunity threshold: when `S = 0` and `I(t) = 0`, for
positive `p^r`, `p^e`, `β`, and `I^V(t)` we have `dI^V/dt < 0` iff
`S^V / N < γ / (p^r p^e β)`. -/
theorem vacc_stability_iff {N γ pr pe β SV : ℝ}
    (sys : LinearizedInfectiousOde N γ pr pe β 0 SV)
    (hpr : 0 < pr) (hpe : 0 < pe) (hβ : 0 < β)
    {t : ℝ} (hI : sys.I t = 0) (hIV : 0 < sys.IV t) :
    deriv sys.IV t < 0 ↔ SV / N < γ / (pr * pe * β) := by
  rw [(sys.hasDerivAt_IV t).deriv, hI, zero_add,
    show pr * β * (SV / N) * (pe * sys.IV t) - γ * sys.IV t =
      (pr * pe * β * (SV / N) - γ) * sys.IV t by ring, mul_neg_iff]
  have hpos : ¬ (0 < pr * pe * β * (SV / N) - γ ∧ sys.IV t < 0) := by rintro ⟨_, hlt⟩; linarith
  simp only [hpos, false_or]
  have hcoef : 0 < pr * pe * β := mul_pos (mul_pos hpr hpe) hβ
  exact ⟨fun ⟨hsub, _⟩ ↦ (lt_div_iff₀' hcoef).mpr (by linarith),
    fun hlt ↦ ⟨by have := (lt_div_iff₀' hcoef).mp hlt; linarith, hIV⟩⟩

/-- Equivalence of `S^V / N < γ / (p^r p^e β)` with `S^V / N < 1 / R_0^V` and
`1 - S^V / N > vaccCriticalProp p^r p^e β γ`. -/
theorem vacc_threshold_equivalences {SV N pr pe β γ : ℝ} :
    (SV / N < γ / (pr * pe * β) ↔ SV / N < 1 / vaccR0 pr pe β γ) ∧
      (SV / N < γ / (pr * pe * β) ↔ vaccCriticalProp pr pe β γ < 1 - SV / N) := by
  rw [vaccR0_def, vaccCriticalProp_def, one_div_div]
  exact ⟨Iff.rfl, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- Exponential decay under vaccinated herd immunity. -/
theorem vacc_exponential_decay {N γ pr pe β SV : ℝ}
    (sys : LinearizedInfectiousOde N γ pr pe β 0 SV)
    (hI : ∀ t, sys.I t = 0) (hpr : 0 < pr) (hpe : 0 < pe) (hβ : 0 < β)
    (hthr : SV / N < γ / (pr * pe * β)) :
    (∀ t, sys.IV t = sys.IV 0 * Real.exp ((pr * pe * β * (SV / N) - γ) * t)) ∧
      Filter.Tendsto sys.IV Filter.atTop (nhds 0) := by
  have hlin : ∀ t, HasDerivAt sys.IV ((pr * pe * β * (SV / N) - γ) * sys.IV t) t := fun t ↦ by
    have h := sys.hasDerivAt_IV t
    rw [hI t, zero_add] at h
    rwa [show pr * β * (SV / N) * (pe * sys.IV t) - γ * sys.IV t =
        (pr * pe * β * (SV / N) - γ) * sys.IV t by ring] at h
  have hform := exp_decay_of_hasDerivAt_linear hlin
  have hk : pr * pe * β * (SV / N) - γ < 0 := by
    have := (lt_div_iff₀' (mul_pos (mul_pos hpr hpe) hβ)).mp hthr; linarith
  exact ⟨hform, (tendsto_const_mul_exp_atTop (sys.IV 0) hk).congr (fun t ↦ (hform t).symm)⟩

/-- When `0 < p^r < 1`, `0 < p^e < 1`, `0 < β`, and `0 < γ`, vaccination strictly lowers the basic
reproduction number (`R_0^V < R_0`) and the critical proportion. -/
theorem vacc_reduces_threshold {pr pe β γ : ℝ}
    (hpr0 : 0 < pr) (hpr1 : pr < 1) (hpe0 : 0 < pe) (hpe1 : pe < 1)
    (hβ : 0 < β) (hγ : 0 < γ) :
    vaccR0 pr pe β γ < unvaccR0 β γ ∧
      vaccCriticalProp pr pe β γ < unvaccCriticalProp β γ := by
  have hprod0 : 0 < pr * pe := mul_pos hpr0 hpe0
  have hprod1 : pr * pe < 1 := by nlinarith
  rw [vaccR0_def, unvaccR0_def, vaccCriticalProp_def, unvaccCriticalProp_def]
  refine ⟨div_lt_div_of_pos_right (mul_lt_of_lt_one_left hβ hprod1) hγ, ?_⟩
  have hlt : γ / β < γ / (pr * pe * β) :=
    div_lt_div_of_pos_left hγ (mul_pos hprod0 hβ) (mul_lt_of_lt_one_left hβ hprod1)
  linarith

/-! ### Exact Jacobian stability analysis and Case-1 eigenvalue note -/

/-- Standard `2 × 2` Jacobian matrix of `(dI/dt, dI^V/dt)` with respect to `(I, I^V)`. -/
noncomputable def herdJacobian (N γ pr pe β S SV : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![β * S / N - γ, pe * β * S / N; pr * β * SV / N, pr * pe * β * SV / N - γ]

lemma herdJacobian_def (N γ pr pe β S SV : ℝ) : herdJacobian N γ pr pe β S SV =
    !![β * S / N - γ, pe * β * S / N; pr * β * SV / N, pr * pe * β * SV / N - γ] := by rfl

/-- Printed matrix in Section 3.4 (, lines 750–753), equal to the transpose
of `herdJacobian`. -/
noncomputable def herdJacobianPrinted (N γ pr pe β S SV : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![β * S / N - γ, pr * β * SV / N; pe * β * S / N, pr * pe * β * SV / N - γ]

lemma herdJacobianPrinted_def (N γ pr pe β S SV : ℝ) : herdJacobianPrinted N γ pr pe β S SV =
    !![β * S / N - γ, pr * β * SV / N; pe * β * S / N, pr * pe * β * SV / N - γ] := by rfl

/-- The printed matrix `herdJacobianPrinted` equals `Matrix.transpose (herdJacobian ...)`. -/
theorem herdJacobianPrinted_eq_transpose (N γ pr pe β S SV : ℝ) :
    herdJacobianPrinted N γ pr pe β S SV =
      Matrix.transpose (herdJacobian N γ pr pe β S SV) := by
  rw [herdJacobianPrinted_def, herdJacobian_def]
  ext i j; match i, j with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl

/-- Applying `herdJacobian` to `![I, I^V]` recovers the right-hand side of
`LinearizedInfectiousOde`. -/
theorem herdJacobian_mulVec_state (N γ pr pe β S SV I IV : ℝ) :
    (herdJacobian N γ pr pe β S SV).mulVec ![I, IV] =
      ![β * (S / N) * (I + pe * IV) - γ * I,
        pr * β * (SV / N) * (I + pe * IV) - γ * IV] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, herdJacobian_def]; ring)

/-- Exact characteristic determinant factorization for `herdJacobian`:
`det (herdJacobian - λ I) = (λ + γ) * (λ - (β S / N + p^r p^e β S^V / N - γ))`. -/
theorem herdJacobian_det_sub_smul (N γ pr pe β S SV lam : ℝ) :
    Matrix.det (herdJacobian N γ pr pe β S SV - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (lam + γ) * (lam - (β * S / N + pr * pe * β * SV / N - γ)) := by
  rw [herdJacobian_def, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_ne_zero, zero_ne_one, ↓reduceIte, mul_one, mul_zero, sub_zero]
  ring

/-- Exact characteristic determinant factorization for `herdJacobianPrinted`. -/
theorem herdJacobianPrinted_det_sub_smul (N γ pr pe β S SV lam : ℝ) :
    Matrix.det (herdJacobianPrinted N γ pr pe β S SV - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (lam + γ) * (lam - (β * S / N + pr * pe * β * SV / N - γ)) := by
  rw [herdJacobianPrinted_eq_transpose, ← Matrix.transpose_one, ← Matrix.transpose_smul,
    ← Matrix.transpose_sub, Matrix.det_transpose]
  exact herdJacobian_det_sub_smul N γ pr pe β S SV lam

/-- Characteristic root characterization for `herdJacobian`: `λ = -γ` or
`λ = (β S + p^r p^e β S^V) / N - γ`. -/
theorem herdJacobian_det_sub_smul_eq_zero_iff (N γ pr pe β S SV lam : ℝ) :
    Matrix.det (herdJacobian N γ pr pe β S SV - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 ↔
      lam = -γ ∨ lam = (β * S + pr * pe * β * SV) / N - γ := by
  rw [herdJacobian_det_sub_smul, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero]
  simp only [add_div]

/-- Characteristic root characterization for `herdJacobianPrinted`. -/
theorem herdJacobianPrinted_det_sub_smul_eq_zero_iff (N γ pr pe β S SV lam : ℝ) :
    Matrix.det (herdJacobianPrinted N γ pr pe β S SV - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 ↔
      lam = -γ ∨ lam = (β * S + pr * pe * β * SV) / N - γ := by
  rw [herdJacobianPrinted_det_sub_smul, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero]
  simp only [add_div]

/-- Factorization of `(β S + p^r p^e β S^V) / N - γ` in terms of `γ` for `γ ≠ 0`. -/
theorem dominantEigenvalue_eq_gamma_mul {N γ pr pe β S SV : ℝ} (hγ : γ ≠ 0) :
    (β * S + pr * pe * β * SV) / N - γ =
      γ * (pr * pe * β * SV / (γ * N) + β * S / (γ * N) - 1) := by
  field_simp [hγ]; ring

/-- Explicit nonzero eigenvector `![-p^e, 1]` of `herdJacobian` for eigenvalue `-γ`. -/
theorem herdJacobian_eigenvector_neg_gamma (N γ pr pe β S SV : ℝ) :
    (![-pe, 1] : Fin 2 → ℝ) ≠ 0 ∧
      (herdJacobian N γ pr pe β S SV).mulVec ![-pe, 1] = (-γ) • ![-pe, 1] := by
  refine ⟨fun h ↦ by have h1 := congrFun h 1; simp at h1,
    funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩ <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, herdJacobian_def]; ring)

/-- Explicit eigenvector `![S, p^r S^V]` of `herdJacobian` for eigenvalue
`(β S + p^r p^e β S^V) / N - γ` (nonzero whenever `S ≠ 0 ∨ p^r S^V ≠ 0`). -/
theorem herdJacobian_eigenvector_dominant (N γ pr pe β S SV : ℝ) :
    ((S ≠ 0 ∨ pr * SV ≠ 0) → (![S, pr * SV] : Fin 2 → ℝ) ≠ 0) ∧
      (herdJacobian N γ pr pe β S SV).mulVec ![S, pr * SV] =
        ((β * S + pr * pe * β * SV) / N - γ) • ![S, pr * SV] := by
  refine ⟨fun hne h ↦ ?_, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
  · rcases hne with hS | hSV
    · have h0 := congrFun h 0; simp [hS] at h0
    · have h1 := congrFun h 1; simp [hSV] at h1
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, herdJacobian_def]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, herdJacobian_def]; ring

/-- Characteristic determinant of the rescaled matrix `γ⁻¹ • herdJacobianPrinted` for `γ ≠ 0`. -/
theorem rescaled_herdJacobianPrinted_det_sub_smul {N γ pr pe β S SV : ℝ} (hγ : γ ≠ 0)
    (lam : ℝ) :
    Matrix.det
        (γ⁻¹ • herdJacobianPrinted N γ pr pe β S SV - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (lam + 1) * (lam - (pr * pe * β * SV / (γ * N) + β * S / (γ * N) - 1)) := by
  rw [herdJacobianPrinted_def, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_ne_zero, zero_ne_one, ↓reduceIte, mul_one, mul_zero, sub_zero]
  field_simp [hγ]; ring

/-- For `γ ≠ 0`, `γ⁻¹ • herdJacobianPrinted` has eigenvalues `-1` and
`p^r p^e β S^V / (γ N) + β S / (γ N) - 1`. -/
theorem rescaled_herdJacobianPrinted_eigenvalues {N γ pr pe β S SV : ℝ} (hγ : γ ≠ 0) :
    Matrix.det
        (γ⁻¹ • herdJacobianPrinted N γ pr pe β S SV -
          (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 ∧
      Matrix.det
        (γ⁻¹ • herdJacobianPrinted N γ pr pe β S SV -
          (pr * pe * β * SV / (γ * N) + β * S / (γ * N) - 1) •
            (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  rw [rescaled_herdJacobianPrinted_det_sub_smul hγ,
    rescaled_herdJacobianPrinted_det_sub_smul hγ]
  constructor <;> ring

/-- Case-1 counterexample (`sn-article-ARXIV-2024_08_20_SIM.tex:755-756`, `arXiv:2303.05917v3`):
on `baselineDonorArea` and `baselineEpidemicRates` (`S = 50000`, `S^V = 25000`), all standing
bounds hold, `-1` and `p^r p^e β S^V / (γ N) + β S / (γ N) - 1` are NOT eigenvalues of
`herdJacobianPrinted`, `-γ` IS an eigenvalue of `herdJacobianPrinted`, and `-1` IS an eigenvalue of
`γ⁻¹ • herdJacobianPrinted`. -/
theorem jacobian_printed_eigenvalue_counterexample :
    let N := baselineDonorArea.N
    let γ := baselineDonorArea.γ
    let pr := baselineEpidemicRates.pr
    let pe := baselineEpidemicRates.pe
    let β := baselineEpidemicRates.α0
    let S : ℝ := 50000
    let SV : ℝ := 25000
    (0 < N ∧ 0 < γ ∧ γ ≠ 1 ∧ 0 < pr ∧ pr < 1 ∧ 0 < pe ∧ pe < 1 ∧
      0 < β ∧ 0 < S ∧ 0 < SV ∧ S + SV ≤ N) ∧
    Matrix.det
        (herdJacobianPrinted N γ pr pe β S SV - (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ 0 ∧
    Matrix.det
        (herdJacobianPrinted N γ pr pe β S SV - (-γ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 ∧
    Matrix.det
        (γ⁻¹ • herdJacobianPrinted N γ pr pe β S SV -
          (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 ∧
    Matrix.det
        (herdJacobianPrinted N γ pr pe β S SV -
          (pr * pe * β * SV / (γ * N) + β * S / (γ * N) - 1) •
            (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ 0 := by
  intro N gam pr pe β S SV
  have hγne : gam ≠ 0 := by norm_num [gam, baselineDonorArea_def, AreaRates.γ_def]
  refine ⟨?_, ?_, ?_, (rescaled_herdJacobianPrinted_eigenvalues hγne).1, ?_⟩
  · norm_num [N, gam, pr, pe, β, S, SV, baselineDonorArea_def, baselineEpidemicRates_def,
      AreaRates.γ_def]
  · rw [herdJacobianPrinted_det_sub_smul]
    norm_num [N, gam, pr, pe, β, S, SV, baselineDonorArea_def, baselineEpidemicRates_def,
      AreaRates.γ_def]
  · rw [herdJacobianPrinted_det_sub_smul]; ring
  · rw [herdJacobianPrinted_det_sub_smul]
    norm_num [N, gam, pr, pe, β, S, SV, baselineDonorArea_def, baselineEpidemicRates_def,
      AreaRates.γ_def]

/-- Exact necessary and sufficient mixed-population stability condition:
for `0 < γ` and `0 < β`, both eigenvalues of `herdJacobian` are strictly negative iff
`(S + p^e p^r S^V) / N < γ / β`. -/
theorem mixed_eigenvalues_neg_iff {N γ pr pe β S SV : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) :
    (-γ < 0 ∧ (β * S + pr * pe * β * SV) / N - γ < 0) ↔
      (S + pe * pr * SV) / N < γ / β := by
  have hid : (β * S + pr * pe * β * SV) / N = β * ((S + pe * pr * SV) / N) := by ring
  rw [hid, sub_lt_zero, ← lt_div_iff₀' hβ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨neg_neg_of_pos hγ, h⟩⟩

/-- Matrix characteristic-root form of `mixed_eigenvalues_neg_iff`. -/
theorem mixed_charRoots_neg_iff {N γ pr pe β S SV : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) :
    (∀ lam : ℝ,
      Matrix.det (herdJacobian N γ pr pe β S SV - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 →
        lam < 0) ↔
      (S + pe * pr * SV) / N < γ / β := by
  rw [← mixed_eigenvalues_neg_iff (N := N) (pr := pr) (pe := pe) (S := S) (SV := SV) hγ hβ]
  constructor
  · intro h
    refine ⟨h (-γ) ?_, h ((β * S + pr * pe * β * SV) / N - γ) ?_⟩ <;>
      rw [herdJacobian_det_sub_smul_eq_zero_iff] <;> [exact Or.inl rfl; exact Or.inr rfl]
  · rintro ⟨h1, h2⟩ lam hroot
    rw [herdJacobian_det_sub_smul_eq_zero_iff] at hroot
    rcases hroot with rfl | rfl <;> assumption

/-- Exact closed-form eigenmode solution of `LinearizedInfectiousOde` via
`u(t) = I(t) + p^e I^V(t)` (`du/dt = λ₂ u`) and `w(t) = p^r S^V I(t) - S I^V(t)`
(`dw/dt = -γ w`). -/
theorem linearized_eigenmodes {N γ pr pe β S SV : ℝ}
    (sys : LinearizedInfectiousOde N γ pr pe β S SV) :
    (∀ t, sys.I t + pe * sys.IV t =
      (sys.I 0 + pe * sys.IV 0) * Real.exp (((β * S + pr * pe * β * SV) / N - γ) * t)) ∧
    (∀ t, pr * SV * sys.I t - S * sys.IV t =
      (pr * SV * sys.I 0 - S * sys.IV 0) * Real.exp (-γ * t)) := by
  refine ⟨exp_decay_of_hasDerivAt_linear fun t ↦ ?_, exp_decay_of_hasDerivAt_linear fun t ↦ ?_⟩
  · have heq : (β * (S / N) * (sys.I t + pe * sys.IV t) - γ * sys.I t) +
        pe * (pr * β * (SV / N) * (sys.I t + pe * sys.IV t) - γ * sys.IV t) =
        ((β * S + pr * pe * β * SV) / N - γ) * (sys.I t + pe * sys.IV t) := by ring
    exact heq ▸ (sys.hasDerivAt_I t).fun_add ((sys.hasDerivAt_IV t).const_mul pe)
  · have heq : pr * SV * (β * (S / N) * (sys.I t + pe * sys.IV t) - γ * sys.I t) -
        S * (pr * β * (SV / N) * (sys.I t + pe * sys.IV t) - γ * sys.IV t) =
        -γ * (pr * SV * sys.I t - S * sys.IV t) := by ring
    exact heq ▸ ((sys.hasDerivAt_I t).const_mul (pr * SV)).fun_sub
      ((sys.hasDerivAt_IV t).const_mul S)

/-- Exact mixed-population exponential decay: under minimal hypotheses
`0 < γ`, `0 < β`, and `(S + p^e p^r S^V) / N < γ / β`, both `I(t) → 0` and `I^V(t) → 0` as
`t → ∞` (including the Jordan-block case `S + p^e p^r S^V = 0`). -/
theorem mixed_exponential_decay {N γ pr pe β S SV : ℝ}
    (sys : LinearizedInfectiousOde N γ pr pe β S SV)
    (hγ : 0 < γ) (hβ : 0 < β) (hthr : (S + pe * pr * SV) / N < γ / β) :
    Filter.Tendsto sys.I Filter.atTop (nhds 0) ∧
      Filter.Tendsto sys.IV Filter.atTop (nhds 0) := by
  obtain ⟨hU, hW⟩ := linearized_eigenmodes sys
  let U : ℝ → ℝ := fun t ↦ sys.I t + pe * sys.IV t
  let W : ℝ → ℝ := fun t ↦ pr * SV * sys.I t - S * sys.IV t
  by_cases hD : S + pe * pr * SV = 0
  · have hlam2 : (β * S + pr * pe * β * SV) / N - γ = -γ := by
      rw [show β * S + pr * pe * β * SV = β * (S + pe * pr * SV) by ring, hD, mul_zero, zero_div,
        zero_sub]
    have hU_exp : ∀ t, U t = U 0 * Real.exp (-γ * t) := fun t ↦ by simpa only [U, hlam2] using hU t
    have hI_ode : ∀ t, HasDerivAt sys.I
        ((β * (S / N) * U 0) * Real.exp (-γ * t) - γ * sys.I t) t := fun t ↦ by
      have heq : β * (S / N) * (sys.I t + pe * sys.IV t) - γ * sys.I t =
          (β * (S / N) * U 0) * Real.exp (-γ * t) - γ * sys.I t := by
        change β * (S / N) * U t - γ * sys.I t = _; rw [hU_exp t]; ring
      exact heq ▸ sys.hasDerivAt_I t
    have hIV_ode : ∀ t, HasDerivAt sys.IV
        ((pr * β * (SV / N) * U 0) * Real.exp (-γ * t) - γ * sys.IV t) t := fun t ↦ by
      have heq : pr * β * (SV / N) * (sys.I t + pe * sys.IV t) - γ * sys.IV t =
          (pr * β * (SV / N) * U 0) * Real.exp (-γ * t) - γ * sys.IV t := by
        change pr * β * (SV / N) * U t - γ * sys.IV t = _; rw [hU_exp t]; ring
      exact heq ▸ sys.hasDerivAt_IV t
    exact ⟨(linear_exp_forcing_decay hγ hI_ode).2, (linear_exp_forcing_decay hγ hIV_ode).2⟩
  · have hrate : (β * S + pr * pe * β * SV) / N - γ < 0 := by
      have := (lt_div_iff₀' hβ).mp hthr
      have hid : (β * S + pr * pe * β * SV) / N = β * ((S + pe * pr * SV) / N) := by ring
      linarith
    have hU_tend := (tendsto_const_mul_exp_atTop (U 0) hrate).congr (fun t ↦ (hU t).symm)
    have hW_tend :=
      (tendsto_const_mul_exp_atTop (W 0) (neg_neg_of_pos hγ)).congr (fun t ↦ (hW t).symm)
    have hI_eq : ∀ t, sys.I t = (S * U t + pe * W t) / (S + pe * pr * SV) := fun t ↦ by
      rw [show S * U t + pe * W t = (S + pe * pr * SV) * sys.I t by simp only [U, W]; ring,
        mul_div_cancel_left₀ _ hD]
    have hIV_eq : ∀ t, sys.IV t = (pr * SV * U t - W t) / (S + pe * pr * SV) := fun t ↦ by
      rw [show pr * SV * U t - W t = (S + pe * pr * SV) * sys.IV t by simp only [U, W]; ring,
        mul_div_cancel_left₀ _ hD]
    refine ⟨?_, ?_⟩
    · simpa only [mul_zero, add_zero, zero_div] using (((tendsto_const_nhds (x := S)).mul
        hU_tend).add ((tendsto_const_nhds (x := pe)).mul hW_tend)).div_const
        (S + pe * pr * SV) |>.congr (fun t ↦ (hI_eq t).symm)
    · simpa only [mul_zero, sub_zero, zero_div] using (((tendsto_const_nhds (x := pr * SV)).mul
        hU_tend).sub hW_tend).div_const (S + pe * pr * SV) |>.congr (fun t ↦ (hIV_eq t).symm)

/-- Supercritical instability: when `0 < β`, `(S + p^e p^r S^V) / N > γ / β`,
and `0 < I(0) + p^e I^V(0)`, `I(t) + p^e I^V(t) → +∞`. -/
theorem mixed_instability_of_gt {N γ pr pe β S SV : ℝ}
    (sys : LinearizedInfectiousOde N γ pr pe β S SV)
    (hβ : 0 < β) (hgt : γ / β < (S + pe * pr * SV) / N)
    (hinit : 0 < sys.I 0 + pe * sys.IV 0) :
    Filter.Tendsto (fun t ↦ sys.I t + pe * sys.IV t) Filter.atTop Filter.atTop := by
  have hrate : 0 < (β * S + pr * pe * β * SV) / N - γ := by
    have := (div_lt_iff₀' hβ).mp hgt
    have hid : (β * S + pr * pe * β * SV) / N = β * ((S + pe * pr * SV) / N) := by ring
    linarith
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (((β * S + pr * pe * β * SV) / N - γ) * t))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hrate)
  exact (hexp.const_mul_atTop hinit).congr (fun t ↦ ((linearized_eigenmodes sys).1 t).symm)

/-! ### Stationary infectious ratio, relative risk, and asymptotic convergence -/

/-- Stationary ratio `ψ = p^r S^V / S` of vaccinated to unvaccinated infectious populations
(`Section 3.4`, ). -/
noncomputable def stableInfectiousRatio (pr S SV : ℝ) : ℝ := pr * SV / S
lemma stableInfectiousRatio_def (pr S SV : ℝ) :
    stableInfectiousRatio pr S SV = pr * SV / S := by rfl

/-- Equality of relative growth rates occurs at `ψ = p^r S^V / S` (`lines 762–767`). -/
theorem relative_growth_rate_eq_iff_stableRatio {N γ pr pe β S SV ψ : ℝ}
    (hβ : 0 < β) (hN : 0 < N) (hS : 0 < S) (hpe : 0 ≤ pe) (hψ : 0 < ψ) :
    (pr * β * (1 / ψ + pe) * (SV / N) - γ) = (β * (1 + pe * ψ) * (S / N) - γ) ↔
      ψ = stableInfectiousRatio pr S SV := by
  rw [stableInfectiousRatio_def]
  have hid : (pr * β * (1 / ψ + pe) * (SV / N) - γ) - (β * (1 + pe * ψ) * (S / N) - γ) =
      (β * (1 + pe * ψ) / (N * ψ)) * (pr * SV - S * ψ) := by
    field_simp [hN.ne', hψ.ne']; ring
  have hfac : β * (1 + pe * ψ) / (N * ψ) ≠ 0 :=
    div_ne_zero (mul_pos hβ (by nlinarith)).ne' (mul_pos hN hψ).ne'
  rw [← sub_eq_zero, hid, mul_eq_zero]
  simp only [hfac, false_or, sub_eq_zero, eq_div_iff hS.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Quotient form of `relative_growth_rate_eq_iff_stableRatio` (`lines 763–765`). -/
theorem relative_growth_ratio_eq_one_iff_stableRatio {N γ pr pe β S SV ψ : ℝ}
    (hβ : 0 < β) (hN : 0 < N) (hS : 0 < S)
    (hpe : 0 ≤ pe) (hψ : 0 < ψ) (hden : β * (1 + pe * ψ) * (S / N) - γ ≠ 0) :
    (pr * β * (1 / ψ + pe) * (SV / N) - γ) / (β * (1 + pe * ψ) * (S / N) - γ) = 1 ↔
      ψ = stableInfectiousRatio pr S SV := by
  rw [div_eq_one_iff_eq hden]
  exact relative_growth_rate_eq_iff_stableRatio hβ hN hS hpe hψ

/-- Trajectory form of `relative_growth_rate_eq_iff_stableRatio` for `LinearizedInfectiousOde`:
`(dI^V/dt)/I^V = (dI/dt)/I` iff `I^V(t) / I(t) = p^r S^V / S`. -/
theorem ode_relative_growth_rate_eq_iff_stableRatio {N γ pr pe β S SV : ℝ}
    (sys : LinearizedInfectiousOde N γ pr pe β S SV)
    (hβ : 0 < β) (hN : 0 < N) (hS : 0 < S) (hpe : 0 ≤ pe)
    {t : ℝ} (hI : 0 < sys.I t) (hIV : 0 < sys.IV t) :
    deriv sys.IV t / sys.IV t = deriv sys.I t / sys.I t ↔
      sys.IV t / sys.I t = stableInfectiousRatio pr S SV := by
  set ψ := sys.IV t / sys.I t
  have hψpos : 0 < ψ := div_pos hIV hI
  have hψne : ψ ≠ 0 := hψpos.ne'
  have hIVeq : sys.IV t = ψ * sys.I t := (div_eq_iff hI.ne').mp rfl
  rw [(sys.hasDerivAt_IV t).deriv, (sys.hasDerivAt_I t).deriv, hIVeq]
  have hL : (pr * β * (SV / N) * (sys.I t + pe * (ψ * sys.I t)) - γ * (ψ * sys.I t)) /
      (ψ * sys.I t) = pr * β * (1 / ψ + pe) * (SV / N) - γ := by
    field_simp [hI.ne', hψne]
  have hR : (β * (S / N) * (sys.I t + pe * (ψ * sys.I t)) - γ * sys.I t) / sys.I t =
      β * (1 + pe * ψ) * (S / N) - γ := by
    field_simp [hI.ne']
  rw [hL, hR]
  exact relative_growth_rate_eq_iff_stableRatio hβ hN hS hpe hψpos

/-- Relative risk of a new infection at equilibrium `I^V / I = p^r S^V / S` (`line 769`). -/
theorem equilibrium_relative_risk {pr S SV I IV : ℝ}
    (hI : I ≠ 0) (hS : S ≠ 0) (hSV : SV ≠ 0) (hratio : IV / I = pr * SV / S) :
    (IV / SV) / (I / S) = pr := by
  rw [(div_eq_iff hI).mp hratio]; field_simp [hI, hS, hSV]

/-- Vaccinated proportion of infectious cases at `I^V / I = p^r S^V / S` (`line 771`). -/
theorem equilibrium_vacc_case_proportion {pr S SV I IV : ℝ}
    (hI : 0 < I) (hS : 0 < S) (hprSV : 0 ≤ pr * SV) (hratio : IV / I = pr * SV / S) :
    IV / (I + IV) = pr * SV / (pr * SV + S) := by
  have hden : pr * SV + S ≠ 0 := by linarith
  rw [(div_eq_iff hI.ne').mp hratio]; field_simp [hI.ne', hS.ne', hden]; ring

/-- Unconditional proof of the stability conjecture in Section 3.4 (`line 772`): for
`0 < N, β, S, S^V, p^r, p^e` and `0 < I(0) + p^e I^V(0)`, `I^V(t) / I(t) → p^r S^V / S` and
`I^V(t) / (I(t) + I^V(t)) → p^r S^V / (p^r S^V + S)` as `t → ∞`. -/
theorem tendsto_infectiousRatio_stableInfectiousRatio {N γ pr pe β S SV : ℝ}
    (sys : LinearizedInfectiousOde N γ pr pe β S SV)
    (hN : 0 < N) (hβ : 0 < β) (hS : 0 < S) (hSV : 0 < SV)
    (hpr : 0 < pr) (hpe : 0 < pe) (hinit : 0 < sys.I 0 + pe * sys.IV 0) :
    Filter.Tendsto (fun t ↦ sys.IV t / sys.I t) Filter.atTop
        (nhds (stableInfectiousRatio pr S SV)) ∧
      Filter.Tendsto (fun t ↦ sys.IV t / (sys.I t + sys.IV t)) Filter.atTop
        (nhds (pr * SV / (pr * SV + S))) := by
  let D : ℝ := S + pe * pr * SV
  have hD : 0 < D := add_pos hS (mul_pos (mul_pos hpe hpr) hSV)
  let δ : ℝ := (β * S + pr * pe * β * SV) / N
  have hδ : 0 < δ := by
    rw [show δ = β * D / N by simp only [δ, D]; ring]; exact div_pos (mul_pos hβ hD) hN
  let lam2 : ℝ := δ - γ
  let U0 : ℝ := sys.I 0 + pe * sys.IV 0
  let W0 : ℝ := pr * SV * sys.I 0 - S * sys.IV 0
  have hSu0 : 0 < S * U0 := mul_pos hS hinit
  let E1 : ℝ → ℝ := fun t ↦ Real.exp (-δ * t)
  let E2 : ℝ → ℝ := fun t ↦ Real.exp (lam2 * t)
  let num : ℝ → ℝ := fun t ↦ pr * SV * U0 - W0 * E1 t
  let den : ℝ → ℝ := fun t ↦ S * U0 + pe * W0 * E1 t
  have hE1 : Filter.Tendsto E1 Filter.atTop (nhds 0) := by
    simpa only [one_mul] using tendsto_const_mul_exp_atTop 1 (neg_neg_of_pos hδ)
  have hnum : Filter.Tendsto num Filter.atTop (nhds (pr * SV * U0)) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := pr * SV * U0)).sub ((tendsto_const_nhds (x := W0)).mul hE1)
  have hden : Filter.Tendsto den Filter.atTop (nhds (S * U0)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := S * U0)).add ((tendsto_const_nhds (x := pe * W0)).mul hE1)
  have hq : Filter.Tendsto (fun t ↦ num t / den t) Filter.atTop
      (nhds (stableInfectiousRatio pr S SV)) := by
    have hU0ne : U0 ≠ 0 := hinit.ne'
    have hlim : (pr * SV * U0) / (S * U0) = stableInfectiousRatio pr S SV := by
      rw [stableInfectiousRatio_def]; field_simp [hU0ne, hS.ne']
    have hdiv := hnum.div hden hSu0.ne'
    rwa [hlim] at hdiv
  obtain ⟨hU, hW⟩ := linearized_eigenmodes sys
  have hexp : ∀ t, Real.exp (-γ * t) = E1 t * E2 t := fun t ↦ by
    simp only [E1, E2, lam2, ← Real.exp_add]; congr 1; ring
  have hI_form : ∀ t, sys.I t = (den t * E2 t) / D := fun t ↦ by
    have hid : D * sys.I t = S * (sys.I t + pe * sys.IV t) +
        pe * (pr * SV * sys.I t - S * sys.IV t) := by simp only [D]; ring
    rw [eq_div_iff hD.ne', mul_comm, hid, hU t, hW t, hexp t]
    simp only [den, U0, W0, E2, lam2, δ]; ring
  have hIV_form : ∀ t, sys.IV t = (num t * E2 t) / D := fun t ↦ by
    have hid : D * sys.IV t = pr * SV * (sys.I t + pe * sys.IV t) -
        (pr * SV * sys.I t - S * sys.IV t) := by simp only [D]; ring
    rw [eq_div_iff hD.ne', mul_comm, hid, hU t, hW t, hexp t]
    simp only [num, U0, W0, E2, lam2, δ]; ring
  have hI_pos : ∀ᶠ t in Filter.atTop, 0 < sys.I t := by
    filter_upwards [hden.eventually (lt_mem_nhds hSu0)] with t ht
    rw [hI_form t]; exact div_pos (mul_pos ht (Real.exp_pos _)) hD
  have hratio_tend : Filter.Tendsto (fun t ↦ sys.IV t / sys.I t) Filter.atTop
      (nhds (stableInfectiousRatio pr S SV)) := by
    have hev : (fun t ↦ sys.IV t / sys.I t) =ᶠ[Filter.atTop] fun t ↦ num t / den t := by
      filter_upwards [hI_pos] with t _
      rw [hIV_form t, hI_form t, div_div_div_cancel_right₀ hD.ne',
        mul_div_mul_right _ _ (Real.exp_pos _).ne']
    exact hq.congr' hev.symm
  refine ⟨hratio_tend, ?_⟩
  have hden' : pr * SV + S ≠ 0 := (add_pos (mul_pos hpr hSV) hS).ne'
  have hshare_lim : stableInfectiousRatio pr S SV / (1 + stableInfectiousRatio pr S SV) =
      pr * SV / (pr * SV + S) := by
    rw [stableInfectiousRatio_def]; field_simp [hS.ne', hden']; ring
  have hone_add_ne : 1 + stableInfectiousRatio pr S SV ≠ 0 := by
    rw [stableInfectiousRatio_def]
    exact (add_pos zero_lt_one (div_pos (mul_pos hpr hSV) hS)).ne'
  have hshare_q : Filter.Tendsto (fun t ↦ (sys.IV t / sys.I t) / (1 + sys.IV t / sys.I t))
      Filter.atTop (nhds (pr * SV / (pr * SV + S))) := by
    have h := hratio_tend.div ((tendsto_const_nhds (x := (1 : ℝ))).add hratio_tend) hone_add_ne
    rwa [hshare_lim] at h
  have hshare_ev : (fun t ↦ sys.IV t / (sys.I t + sys.IV t)) =ᶠ[Filter.atTop]
      fun t ↦ (sys.IV t / sys.I t) / (1 + sys.IV t / sys.I t) := by
    have hsum_pos : ∀ᶠ t in Filter.atTop, 0 < 1 + sys.IV t / sys.I t :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add hratio_tend).eventually
        (lt_mem_nhds (by rw [stableInfectiousRatio_def]; linarith [div_pos (mul_pos hpr hSV) hS]))
    filter_upwards [hI_pos, hsum_pos] with t htI htsum
    field_simp [htI.ne', htsum.ne']
  exact hshare_q.congr' hshare_ev.symm

/-! ### Exact critical-proportion verification and intended-domain witnesses -/

/-- Exact rational verification of the six donor-area critical proportions (`γ = 1/3.9 + 0.035`,
`p^r = p^e = 0.6`, `β ∈ {0.6, 0.9, 1.2}`) in Table 6. -/
theorem table6_donor_accuracy :
    let γ := baselineDonorArea.γ
    let pr := baselineEpidemicRates.pr
    let pe := baselineEpidemicRates.pe
    |clampedCriticalProp (unvaccCriticalProp 0.6 γ) - 0.51| < 0.005 ∧
    clampedCriticalProp (vaccCriticalProp pr pe 0.6 γ) = 0 ∧
    |clampedCriticalProp (unvaccCriticalProp 0.9 γ) - 0.68| < 0.005 ∧
    |clampedCriticalProp (vaccCriticalProp pr pe 0.9 γ) - 0.10| < 0.005 ∧
    |clampedCriticalProp (unvaccCriticalProp 1.2 γ) - 0.76| < 0.005 ∧
    |clampedCriticalProp (vaccCriticalProp pr pe 1.2 γ) - 0.33| < 0.005 := by
  have hpr : baselineEpidemicRates.pr = 0.6 := by rw [baselineEpidemicRates_def]
  have hpe : baselineEpidemicRates.pe = 0.6 := by rw [baselineEpidemicRates_def]
  simp only [baselineDonorArea_γ_eq, hpr, hpe, clampedCriticalProp_def,
    unvaccCriticalProp_def, vaccCriticalProp_def]
  norm_num [abs_lt]

/-- Exact rational verification of the six nondonor-area critical proportions (`γ = 1/3.9`,
`p^r = p^e = 0.6`, `β ∈ {0.6, 0.9, 1.2}`) in Table 6. -/
theorem table6_nondonor_accuracy :
    let γ := baselineNondonorArea.γ
    let pr := baselineEpidemicRates.pr
    let pe := baselineEpidemicRates.pe
    |clampedCriticalProp (unvaccCriticalProp 0.6 γ) - 0.57| < 0.005 ∧
    clampedCriticalProp (vaccCriticalProp pr pe 0.6 γ) = 0 ∧
    |clampedCriticalProp (unvaccCriticalProp 0.9 γ) - 0.72| < 0.005 ∧
    |clampedCriticalProp (vaccCriticalProp pr pe 0.9 γ) - 0.21| < 0.005 ∧
    |clampedCriticalProp (unvaccCriticalProp 1.2 γ) - 0.79| < 0.005 ∧
    |clampedCriticalProp (vaccCriticalProp pr pe 1.2 γ) - 0.41| < 0.005 := by
  have hpr : baselineEpidemicRates.pr = 0.6 := by rw [baselineEpidemicRates_def]
  have hpe : baselineEpidemicRates.pe = 0.6 := by rw [baselineEpidemicRates_def]
  simp only [baselineNondonorArea_γ_eq, hpr, hpe, clampedCriticalProp_def,
    unvaccCriticalProp_def, vaccCriticalProp_def]
  norm_num [abs_lt]

/-- Non-vacuity witness: nontrivial exponentially decaying unvaccinated infectious trajectory
satisfying the donor herd immunity threshold. -/
theorem exists_linearizedInfectiousOde_decay :
    ∃ sys : LinearizedInfectiousOde baselineDonorArea.N baselineDonorArea.γ
      baselineEpidemicRates.pr baselineEpidemicRates.pe 0.6 40000 0,
      sys.I 0 = 100 ∧ (∀ t, sys.IV t = 0) ∧ Filter.Tendsto sys.I Filter.atTop (nhds 0) := by
  let k : ℝ := (0.6 : ℝ) * (40000 / baselineDonorArea.N) - baselineDonorArea.γ
  let sys : LinearizedInfectiousOde baselineDonorArea.N baselineDonorArea.γ
      baselineEpidemicRates.pr baselineEpidemicRates.pe 0.6 40000 0 := {
    I := fun t ↦ 100 * Real.exp (k * t)
    IV := fun _ ↦ 0
    hasDerivAt_I := fun t ↦ (((hasDerivAt_id t).const_mul k).exp.const_mul 100).congr_deriv
      (by simp only [k, id_eq]; ring)
    hasDerivAt_IV := fun t ↦ (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring) }
  have hN : baselineDonorArea.N = 100000 := by rw [baselineDonorArea_def]
  have hthr : (40000 : ℝ) / baselineDonorArea.N < baselineDonorArea.γ / 0.6 := by
    rw [hN, baselineDonorArea_γ_eq]; norm_num
  exact ⟨sys, by simp [sys], fun _ ↦ rfl,
    (unvacc_exponential_decay sys (fun _ ↦ rfl) (by norm_num) hthr).2⟩

/-- Intended-domain mixed-population witness on `baselineDonorArea` and `baselineEpidemicRates`
(`S = 20000 > 0`, `S^V = 30000 > 0`, `I(0) = 100 > 0`, `I^V(0) = 50 > 0`). -/
theorem exists_linearizedInfectiousOde_mixed_decay_and_ratio :
    let N := baselineDonorArea.N
    let γ := baselineDonorArea.γ
    let pr := baselineEpidemicRates.pr
    let pe := baselineEpidemicRates.pe
    let S : ℝ := 20000
    let SV : ℝ := 30000
    (S + pe * pr * SV) / N < γ / 0.6 ∧
    ∃ sys : LinearizedInfectiousOde N γ pr pe 0.6 S SV,
      sys.I 0 = 100 ∧ sys.IV 0 = 50 ∧
      Filter.Tendsto sys.I Filter.atTop (nhds 0) ∧
      Filter.Tendsto sys.IV Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t ↦ sys.IV t / sys.I t) Filter.atTop
        (nhds (stableInfectiousRatio pr S SV)) ∧
      Filter.Tendsto (fun t ↦ sys.IV t / (sys.I t + sys.IV t)) Filter.atTop
        (nhds (pr * SV / (pr * SV + S))) := by
  intro N gam pr pe S SV
  have hthr : (S + pe * pr * SV) / N < gam / 0.6 := by
    norm_num [S, SV, N, gam, pr, pe, baselineDonorArea_def, baselineEpidemicRates_def,
      AreaRates.γ_def]
  let D : ℝ := S + pe * pr * SV
  let lam2 : ℝ := (0.6 * S + pr * pe * 0.6 * SV) / N - gam
  let U0 : ℝ := 100 + pe * 50
  let W0 : ℝ := pr * SV * 100 - S * 50
  have hD : D ≠ 0 := by norm_num [D, S, SV, pr, pe, baselineEpidemicRates_def]
  let U : ℝ → ℝ := fun t ↦ U0 * Real.exp (lam2 * t)
  let W : ℝ → ℝ := fun t ↦ W0 * Real.exp (-gam * t)
  have hdU : ∀ t, HasDerivAt U (lam2 * U t) t := fun t ↦
    (((hasDerivAt_id t).const_mul lam2).exp.const_mul U0).congr_deriv
      (by simp only [U, id_eq]; ring)
  have hdW : ∀ t, HasDerivAt W (-gam * W t) t := fun t ↦
    (((hasDerivAt_id t).const_mul (-gam)).exp.const_mul W0).congr_deriv
      (by simp only [W, id_eq]; ring)
  let sys : LinearizedInfectiousOde N gam pr pe 0.6 S SV := {
    I := fun t ↦ (S * U t + pe * W t) / D
    IV := fun t ↦ (pr * SV * U t - W t) / D
    hasDerivAt_I := fun t ↦
      ((((hdU t).const_mul S).add ((hdW t).const_mul pe)).div_const D).congr_deriv
        (by field_simp [hD]; simp only [lam2]; ring)
    hasDerivAt_IV := fun t ↦
      ((((hdU t).const_mul (pr * SV)).sub (hdW t)).div_const D).congr_deriv
        (by field_simp [hD]; simp only [lam2]; ring) }
  have hI0 : sys.I 0 = 100 := by
    simp only [sys, U, W, U0, W0, D, mul_zero, Real.exp_zero, mul_one]
    norm_num [S, SV, pr, pe, baselineEpidemicRates_def]
  have hIV0 : sys.IV 0 = 50 := by
    simp only [sys, U, W, U0, W0, D, mul_zero, Real.exp_zero, mul_one]
    norm_num [S, SV, pr, pe, baselineEpidemicRates_def]
  have hdec := mixed_exponential_decay sys
    (by norm_num [gam, baselineDonorArea_def, AreaRates.γ_def]) (by norm_num) hthr
  have hrat := tendsto_infectiousRatio_stableInfectiousRatio sys
    (by norm_num [N, baselineDonorArea_def]) (by norm_num) (by norm_num [S]) (by norm_num [SV])
    (by norm_num [pr, baselineEpidemicRates_def]) (by norm_num [pe, baselineEpidemicRates_def])
    (by rw [hI0, hIV0]; norm_num [pe, baselineEpidemicRates_def])
  exact ⟨hthr, sys, hI0, hIV0, hdec.1, hdec.2, hrat.1, hrat.2⟩

end Papers.arxiv_2303_05917
