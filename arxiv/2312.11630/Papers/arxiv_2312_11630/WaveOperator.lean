module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Destounis, Valentin Boyanov,
   Rodrigo Panosso Macedo, "Pseudospectrum of de Sitter black holes", arXiv:2312.11630 (v1),
   https://arxiv.org/abs/2312.11630v1, DOI: https://doi.org/10.1103/PhysRevD.109.044023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11630.Spacetime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperboloidal Scalar Potential, Evolution Operator `L`, and Energy Norm

This module formalizes the rescaled scalar effective potential `q(χ)`, the first-order
hyperboloidal evolution operator `L` (along with its self-adjoint `L₂ = 0` truncation and
potential perturbation operator), the energy inner product and energy norm, positive
definiteness of the energy norm for `ℓ ≥ 1`, and the horizon-flux dissipation identity.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `potentialQ`, `potentialQ_eq_rescaled_V`, `six_mass_r_sub_four_chargeSq_pos`,
  `two_add_r_redshiftDeriv_eq`, `potentialQ_pos_on_Icc`, `contDiffAt_potentialQ`,
  `contDiffOn_potentialQ`, `potentialQ_continuousOn_Icc`: hyperboloidal scalar potential and its
  strict positivity and smoothness on `[χ_Λ, 1]` for `ℓ ≥ 1`.
- `opL1`, `opL2`, `opL`, `opLZeroL2`, `opL_add`, `opL_smul`, `opLZeroL2_add`, `opLZeroL2_smul`,
  `waveEvolution_fourier_iff`, `hyperboloidal_wave_eq_iff_opL`, `potentialPertOp`,
  `opL_potential_pert_eq`, `opL_potential_pert_naive_ne`: differential operators, linearity,
  PDE/Fourier mode equivalences, and potential perturbations.
- `energyInner`, `energyNormSq`, `energyInner_self_eq_energyNormSq`, `energyInner_conj_symm`,
  `energyInner_add_left`, `energyInner_add_right`, `energyInner_smul_left`,
  `energyInner_smul_right`, `energyNormSq_nonneg_of_ell_pos`, `energyNormSq_eq_zero_iff_of_ell_pos`:
  energy sesquilinear form and positive-definiteness for `ℓ ≥ 1`.
- `energyInner_opLZeroL2_eq`, `energyInner_opL_sub`, `energyNormSq_dissipation_eq`,
  `energyNormSq_dissipation_nonpos`, `rndsSample_energyNormSq_pos`,
  `rndsSample_energyNormSq_dissipation_neg`, `energyInner_paper_sesq_false`: `L₂ = 0` symmetry,
  horizon flux identity, energy dissipation law, and non-vacuity / errata checks on `rndsSample`.

## Source correspondence

Formalizes Sections 2.3–2.4 and 3.1.2 (`waveeq`, `Vsc`, `matrix_evolution`,
`eq:Operators_L1_L2`, `eq:hyp_pot`, `energy norm`, `energy norm scalar`,
`perturbed potential normalisation`, `sec:l0_selfadjoint`) of `arXiv:2312.11630v1`
(`dS_pseudospectrum.tex`).

## Formalization Notes

- `energy norm scalar` (`dS_pseudospectrum.tex:251-256`) writes `|\langle u,v\rangle|_E` on the
  left-hand side and `ϕ_v^* ϕ_u` in the first term instead of `\langle u,v\rangle_E` and
  `ϕ_u^* ϕ_v`, which breaks sesquilinearity (`energyInner_paper_sesq_false`).
- `perturbed potential normalisation` (`dS_pseudospectrum.tex:348-358`) writes `δL₁` without the
  `1/i = -i` prefactor present in `matrix_evolution` when `q` is shifted by `δq`;
  `opL_potential_pert_eq` makes the exact `-Complex.I • potentialPertOp` shift explicit, and
  `opL_potential_pert_naive_ne` disproves the unscaled sum on `rndsSample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_11630

open scoped Topology Interval

/-! ## Local Regularity Helpers -/

private lemma contDiffAt_deriv_of_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {χ : ℝ} {m : ℕ} (hf : ContDiffAt ℝ (m + 1 : ℕ) f χ) :
    ContDiffAt ℝ m (deriv f) χ :=
  ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt).comp χ
    (hf.fderiv_right (m := m) (by norm_num))

private lemma continuousOn_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : Set ℝ} (hf : ∀ χ ∈ s, ContDiffAt ℝ 1 f χ) : ContinuousOn f s :=
  fun χ hχ ↦ (hf χ hχ).continuousAt.continuousWithinAt

private lemma continuousOn_deriv_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s : Set ℝ} (hf : ∀ χ ∈ s, ContDiffAt ℝ 1 f χ) :
    ContinuousOn (deriv f) s :=
  fun χ hχ ↦ (contDiffAt_deriv_of_ge (m := 0) (hf χ hχ)).continuousAt.continuousWithinAt

private lemma contDiffAt_ofReal_complex (f : ℝ → ℝ) {k : WithTop ℕ∞} {χ : ℝ}
    (hf : ContDiffAt ℝ k f χ) : ContDiffAt ℝ k (fun x ↦ (f x : ℂ)) χ :=
  (Complex.ofRealCLM.contDiff.contDiffAt).comp χ hf

/-! ## Hyperboloidal Scalar Potential `q(χ)` and Positivity for `ℓ ≥ 1` -/

/-- Hyperboloidal rescaled scalar effective potential `q(χ) = λ^2 V(r_h / χ) / p(χ)`, written in
horizon-regular form without dividing by `p(χ)`. -/
def potentialQ (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (χ : ℝ) : ℝ :=
  (lam / p.rh) * (((ℓ * (ℓ + 1) : ℕ) : ℝ) + (p.rh / χ) * p.redshiftDeriv (p.rh / χ))

theorem potentialQ_def (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) : potentialQ p lam ℓ = fun χ ↦
    (lam / p.rh) * (((ℓ * (ℓ + 1) : ℕ) : ℝ) + (p.rh / χ) * p.redshiftDeriv (p.rh / χ)) := by rfl

@[simp] theorem potentialQ_apply (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (χ : ℝ) :
    potentialQ p lam ℓ χ = (lam / p.rh) *
      (((ℓ * (ℓ + 1) : ℕ) : ℝ) + (p.rh / χ) * p.redshiftDeriv (p.rh / χ)) := by rfl

/-- Inside `(χ_Λ, 1)`, `potentialQ` equals the rescaled effective potential
`λ^2 V(r_h / χ) / p(χ)`. -/
theorem potentialQ_eq_rescaled_V (p : SubextremalRNdS) {lam χ : ℝ} (hlam : 0 < lam) (ℓ : ℕ)
    (hχ : χ ∈ Set.Ioo p.chiL 1) :
    potentialQ p lam ℓ χ = lam ^ 2 * (p.redshift (p.rh / χ) *
      (((ℓ * (ℓ + 1) : ℕ) : ℝ) / (p.rh / χ) ^ 2 + p.redshiftDeriv (p.rh / χ) / (p.rh / χ))) /
      p.metricP lam χ := by
  have hχ_pos : 0 < χ := lt_trans p.chiL_pos hχ.1
  have hp_pos : 0 < p.metricP lam χ := p.metricP_pos_on_Ioo hlam hχ
  have hp_eq := p.metricP_eq_redshift lam hχ_pos.ne'
  have hf_ne : p.redshift (p.rh / χ) ≠ 0 := by
    intro hf; rw [hf, mul_zero, zero_div] at hp_eq; exact hp_pos.ne' hp_eq
  rw [potentialQ_apply, hp_eq]; field_simp [hlam.ne', hχ_pos.ne', p.rh_ne_zero, hf_ne]

/-- Outside and on the event horizon (`r ≥ r_h`), `6 M r - 4 Q^2` is strictly positive. -/
theorem six_mass_r_sub_four_chargeSq_pos (p : SubextremalRNdS) {r : ℝ} (hr : p.rh ≤ r) :
    0 < 6 * p.mass * r - 4 * p.chargeSq := by
  have h_num : p.denom * (6 * p.mass * p.rh - 4 * p.chargeSq) =
      p.rh * (3 * p.rc * p.rh * (p.rc + p.rh) + 2 * p.rc * p.rh * p.rL +
        p.rL * (3 * p.rh ^ 2 - p.rc ^ 2 + (3 * p.rh - p.rc) * p.rL)) := by
    rw [p.mass_def, p.chargeSq_def]; field_simp [p.denom_ne_zero]; ring
  have h1 : 0 < 3 * p.rh ^ 2 - p.rc ^ 2 := by nlinarith [p.rc_nonneg, p.rc_lt_rh]
  have h2 : 0 < (3 * p.rh - p.rc) * p.rL := mul_pos (by linarith [p.rc_nonneg, p.rc_lt_rh]) p.rL_pos
  have h_pos_rh : 0 < 6 * p.mass * p.rh - 4 * p.chargeSq := by
    have := p.rc_nonneg; have := p.rh_pos; have := p.rL_pos
    exact pos_of_mul_pos_right (h_num.symm ▸ (by positivity : 0 < p.rh * _)) p.denom_pos.le
  have := p.mass_pos; nlinarith

/-- Polynomial identity relating `2 + r f'(r)` to `f(r)` and `6 M r - 4 Q^2`. -/
theorem two_add_r_redshiftDeriv_eq (p : SubextremalRNdS) {r : ℝ} (hr : r ≠ 0) :
    r ^ 2 * (2 + r * p.redshiftDeriv r) =
      2 * r ^ 2 * p.redshift r + (6 * p.mass * r - 4 * p.chargeSq) := by
  rw [p.redshift_apply, p.redshiftDeriv_apply]; field_simp [hr]; ring

/-- For `λ > 0` and `ℓ ≥ 1`, `q(χ)` is strictly positive everywhere on `[χ_Λ, 1]`. -/
theorem potentialQ_pos_on_Icc (p : SubextremalRNdS) {lam χ : ℝ} (hlam : 0 < lam) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hχ : χ ∈ Set.Icc p.chiL 1) : 0 < potentialQ p lam ℓ χ := by
  have hχ_pos : 0 < χ := lt_of_lt_of_le p.chiL_pos hχ.1
  have hr_ge : p.rh ≤ p.rh / χ := (le_div_iff₀ hχ_pos).mpr (by nlinarith [hχ.2, p.rh_pos])
  have hr_le : p.rh / χ ≤ p.rL := by
    rw [div_le_iff₀ hχ_pos]
    have h1 : p.rh / p.rL ≤ χ := by simpa [p.chiL_def] using hχ.1
    linarith [(div_le_iff₀ p.rL_pos).mp h1]
  have hr_pos : 0 < p.rh / χ := div_pos p.rh_pos hχ_pos
  have hf_nn : 0 ≤ p.redshift (p.rh / χ) := by
    rcases eq_or_lt_of_le hr_ge with h_eq | h_gt
    · rw [← h_eq]; simp
    · rcases eq_or_lt_of_le hr_le with h_eq' | h_lt
      · rw [h_eq']; simp
      · exact (p.redshift_pos_on_Ioo ⟨h_gt, h_lt⟩).le
  have h2 : 0 < 2 + (p.rh / χ) * p.redshiftDeriv (p.rh / χ) := by
    have hmul : 0 < (p.rh / χ) ^ 2 * (2 + (p.rh / χ) * p.redshiftDeriv (p.rh / χ)) := by
      rw [two_add_r_redshiftDeriv_eq p hr_pos.ne']
      have := six_mass_r_sub_four_chargeSq_pos p hr_ge
      have : 0 ≤ 2 * (p.rh / χ) ^ 2 * p.redshift (p.rh / χ) := by positivity
      linarith
    exact pos_of_mul_pos_right hmul (sq_nonneg _)
  have hℓ2 : (2 : ℝ) ≤ ((ℓ * (ℓ + 1) : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 2 ≤ ℓ * (ℓ + 1))
  rw [potentialQ_apply]; have h_fac : 0 < lam / p.rh := div_pos hlam p.rh_pos; nlinarith

/-- Smoothness of `potentialQ p lam ℓ` away from `χ = 0`. -/
theorem contDiffAt_potentialQ (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (k : WithTop ℕ∞)
    {χ : ℝ} (hχ : χ ≠ 0) : ContDiffAt ℝ k (potentialQ p lam ℓ) χ := by
  have hfun : potentialQ p lam ℓ = fun x ↦ (lam / p.rh) * (((ℓ * (ℓ + 1) : ℕ) : ℝ) +
      (p.rh / x) * (2 * p.mass / (p.rh / x) ^ 2 - 2 * p.chargeSq / (p.rh / x) ^ 3 -
        2 * p.cosmConst * (p.rh / x) / 3)) := by
    ext x; rw [potentialQ_apply, p.redshiftDeriv_apply]
  rw [hfun]; have hr_ne : p.rh / χ ≠ 0 := div_ne_zero p.rh_ne_zero hχ
  fun_prop (disch := simp [hr_ne])

/-- Smoothness of `potentialQ p lam ℓ` on `[χ_Λ, 1]`. -/
theorem contDiffOn_potentialQ (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (potentialQ p lam ℓ) (Set.Icc p.chiL 1) := fun _ hχ ↦
  (contDiffAt_potentialQ p lam ℓ k (lt_of_lt_of_le p.chiL_pos hχ.1).ne').contDiffWithinAt

/-- Continuity of `potentialQ p lam ℓ` on `[χ_Λ, 1]`. -/
theorem potentialQ_continuousOn_Icc (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) :
    ContinuousOn (potentialQ p lam ℓ) (Set.Icc p.chiL 1) :=
  (contDiffOn_potentialQ p lam ℓ 0).continuousOn

/-! ## Hyperboloidal Differential Operators `L₁`, `L₂`, `L`, and Perturbations -/

/-- Spatial second-order operator `L₁ ψ = w⁻¹ (∂_χ (p ∂_χ ψ) - q ψ)`. -/
def opL1 (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (ψ : ℝ → ℂ) (χ : ℝ) : ℂ :=
  (p.metricW lam χ : ℂ)⁻¹ *
    (deriv (fun x ↦ (p.metricP lam x : ℂ) * deriv ψ x) χ - (potentialQ p lam ℓ χ : ℂ) * ψ χ)

theorem opL1_def (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (ψ : ℝ → ℂ) : opL1 p lam ℓ ψ = fun χ ↦
    (p.metricW lam χ : ℂ)⁻¹ * (deriv (fun x ↦ (p.metricP lam x : ℂ) * deriv ψ x) χ -
      (potentialQ p lam ℓ χ : ℂ) * ψ χ) := by rfl

theorem opL1_apply (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (ψ : ℝ → ℂ) (χ : ℝ) :
    opL1 p lam ℓ ψ χ = (p.metricW lam χ : ℂ)⁻¹ * (deriv (fun x ↦ (p.metricP lam x : ℂ) *
      deriv ψ x) χ - (potentialQ p lam ℓ χ : ℂ) * ψ χ) := by rfl

/-- Dissipative first-order operator `L₂ φ = w⁻¹ (2 γ ∂_χ φ + γ' φ)`. -/
def opL2 (p : SubextremalRNdS) (lam : ℝ) (φ : ℝ → ℂ) (χ : ℝ) : ℂ :=
  (p.metricW lam χ : ℂ)⁻¹ *
    (2 * (p.metricGamma χ : ℂ) * deriv φ χ + ((deriv p.metricGamma χ : ℝ) : ℂ) * φ χ)

theorem opL2_def (p : SubextremalRNdS) (lam : ℝ) (φ : ℝ → ℂ) : opL2 p lam φ = fun χ ↦
    (p.metricW lam χ : ℂ)⁻¹ * (2 * (p.metricGamma χ : ℂ) * deriv φ χ +
      ((deriv p.metricGamma χ : ℝ) : ℂ) * φ χ) := by rfl

theorem opL2_apply (p : SubextremalRNdS) (lam : ℝ) (φ : ℝ → ℂ) (χ : ℝ) :
    opL2 p lam φ χ = (p.metricW lam χ : ℂ)⁻¹ * (2 * (p.metricGamma χ : ℂ) * deriv φ χ +
      ((deriv p.metricGamma χ : ℝ) : ℂ) * φ χ) := by rfl

/-- First-order hyperboloidal evolution generator `L = (1/i) [[0, 1], [L₁, L₂]]`. -/
def opL (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (u : (ℝ → ℂ) × (ℝ → ℂ)) : (ℝ → ℂ) × (ℝ → ℂ) :=
  (fun χ ↦ -Complex.I * u.2 χ, fun χ ↦ -Complex.I * (opL1 p lam ℓ u.1 χ + opL2 p lam u.2 χ))

theorem opL_def (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (u : (ℝ → ℂ) × (ℝ → ℂ)) :
    opL p lam ℓ u = (fun χ ↦ -Complex.I * u.2 χ,
      fun χ ↦ -Complex.I * (opL1 p lam ℓ u.1 χ + opL2 p lam u.2 χ)) := by rfl

@[simp] theorem opL_fst (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (u : (ℝ → ℂ) × (ℝ → ℂ)) :
    (opL p lam ℓ u).1 = fun χ ↦ -Complex.I * u.2 χ := by rfl

@[simp] theorem opL_snd (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (u : (ℝ → ℂ) × (ℝ → ℂ)) :
    (opL p lam ℓ u).2 = fun χ ↦ -Complex.I * (opL1 p lam ℓ u.1 χ + opL2 p lam u.2 χ) := by rfl

/-- Conservative (`L₂ = 0`) truncation `L_sa = (1/i) [[0, 1], [L₁, 0]]` of `opL`. -/
def opLZeroL2 (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (u : (ℝ → ℂ) × (ℝ → ℂ)) : (ℝ → ℂ) × (ℝ → ℂ) :=
  (fun χ ↦ -Complex.I * u.2 χ, fun χ ↦ -Complex.I * opL1 p lam ℓ u.1 χ)

theorem opLZeroL2_def (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (u : (ℝ → ℂ) × (ℝ → ℂ)) :
    opLZeroL2 p lam ℓ u = (fun χ ↦ -Complex.I * u.2 χ,
      fun χ ↦ -Complex.I * opL1 p lam ℓ u.1 χ) := by rfl

@[simp] theorem opLZeroL2_fst (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (u : (ℝ → ℂ) × (ℝ → ℂ)) : (opLZeroL2 p lam ℓ u).1 = fun χ ↦ -Complex.I * u.2 χ := by rfl

@[simp] theorem opLZeroL2_snd (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (u : (ℝ → ℂ) × (ℝ → ℂ)) :
    (opLZeroL2 p lam ℓ u).2 = fun χ ↦ -Complex.I * opL1 p lam ℓ u.1 χ := by rfl

private lemma deriv_p_mul_deriv_add (p : SubextremalRNdS) (lam : ℝ) {ψ₁ ψ₂ : ℝ → ℂ} {χ : ℝ}
    (h1 : ContDiffAt ℝ 2 ψ₁ χ) (h2 : ContDiffAt ℝ 2 ψ₂ χ) :
    deriv (fun x ↦ (p.metricP lam x : ℂ) * deriv (ψ₁ + ψ₂) x) χ =
      deriv (fun x ↦ (p.metricP lam x : ℂ) * deriv ψ₁ x) χ +
        deriv (fun x ↦ (p.metricP lam x : ℂ) * deriv ψ₂ x) χ := by
  have hev : (fun x ↦ (p.metricP lam x : ℂ) * deriv (ψ₁ + ψ₂) x) =ᶠ[𝓝 χ]
      fun x ↦ (p.metricP lam x : ℂ) * deriv ψ₁ x + (p.metricP lam x : ℂ) * deriv ψ₂ x := by
    filter_upwards [(h1.eventually (by simp)), (h2.eventually (by simp))] with x hx1 hx2
    simp [deriv_add (hx1.differentiableAt two_ne_zero) (hx2.differentiableAt two_ne_zero), mul_add]
  have hpC := contDiffAt_ofReal_complex (p.metricP lam)
    ((p.contDiff_metricP lam 1).contDiffAt (x := χ))
  have hd1 := (hpC.differentiableAt one_ne_zero).mul
    ((contDiffAt_deriv_of_ge (m := 1) h1).differentiableAt one_ne_zero)
  have hd2 := (hpC.differentiableAt one_ne_zero).mul
    ((contDiffAt_deriv_of_ge (m := 1) h2).differentiableAt one_ne_zero)
  rw [hev.deriv_eq]; exact deriv_add hd1 hd2

private lemma deriv_p_mul_deriv_smul (p : SubextremalRNdS) (lam : ℝ) (c : ℂ) {ψ : ℝ → ℂ} {χ : ℝ}
    (h : ContDiffAt ℝ 2 ψ χ) :
    deriv (fun x ↦ (p.metricP lam x : ℂ) * deriv (c • ψ) x) χ =
      c * deriv (fun x ↦ (p.metricP lam x : ℂ) * deriv ψ x) χ := by
  have hev : (fun x ↦ (p.metricP lam x : ℂ) * deriv (c • ψ) x) =ᶠ[𝓝 χ]
      fun x ↦ c * ((p.metricP lam x : ℂ) * deriv ψ x) := by
    filter_upwards [h.eventually (by simp)] with x hx
    change (p.metricP lam x : ℂ) * deriv (fun y ↦ c * ψ y) x = _
    rw [deriv_const_mul c (hx.differentiableAt two_ne_zero)]; ring
  rw [hev.deriv_eq, deriv_const_mul_field]

theorem opL1_add_apply (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) {ψ₁ ψ₂ : ℝ → ℂ} {χ : ℝ}
    (h1 : ContDiffAt ℝ 2 ψ₁ χ) (h2 : ContDiffAt ℝ 2 ψ₂ χ) :
    opL1 p lam ℓ (ψ₁ + ψ₂) χ = opL1 p lam ℓ ψ₁ χ + opL1 p lam ℓ ψ₂ χ := by
  simp only [opL1_apply, Pi.add_apply, deriv_p_mul_deriv_add p lam h1 h2]; ring

theorem opL1_smul_apply (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (c : ℂ) {ψ : ℝ → ℂ} {χ : ℝ}
    (h : ContDiffAt ℝ 2 ψ χ) : opL1 p lam ℓ (c • ψ) χ = c * opL1 p lam ℓ ψ χ := by
  simp only [opL1_apply, Pi.smul_apply, smul_eq_mul, deriv_p_mul_deriv_smul p lam c h]; ring

theorem opL2_add_apply (p : SubextremalRNdS) (lam : ℝ) {φ₁ φ₂ : ℝ → ℂ} {χ : ℝ}
    (h1 : ContDiffAt ℝ 1 φ₁ χ) (h2 : ContDiffAt ℝ 1 φ₂ χ) :
    opL2 p lam (φ₁ + φ₂) χ = opL2 p lam φ₁ χ + opL2 p lam φ₂ χ := by
  simp only [opL2_apply, Pi.add_apply,
    deriv_add (h1.differentiableAt one_ne_zero) (h2.differentiableAt one_ne_zero)]; ring

theorem opL2_smul_apply (p : SubextremalRNdS) (lam : ℝ) (c : ℂ) {φ : ℝ → ℂ} {χ : ℝ}
    (h : ContDiffAt ℝ 1 φ χ) : opL2 p lam (c • φ) χ = c * opL2 p lam φ χ := by
  simp only [opL2_apply, Pi.smul_apply, smul_eq_mul]
  change (p.metricW lam χ : ℂ)⁻¹ * (2 * (p.metricGamma χ : ℂ) * deriv (fun y ↦ c * φ y) χ +
    ((deriv p.metricGamma χ : ℝ) : ℂ) * (c * φ χ)) = _
  rw [deriv_const_mul c (h.differentiableAt one_ne_zero)]; ring

theorem opL_add_apply (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) {u₁ u₂ : (ℝ → ℂ) × (ℝ → ℂ)} {χ : ℝ}
    (h1₁ : ContDiffAt ℝ 2 u₁.1 χ) (h1₂ : ContDiffAt ℝ 2 u₂.1 χ)
    (h2₁ : ContDiffAt ℝ 1 u₁.2 χ) (h2₂ : ContDiffAt ℝ 1 u₂.2 χ) :
    (opL p lam ℓ (u₁ + u₂)).1 χ = (opL p lam ℓ u₁ + opL p lam ℓ u₂).1 χ ∧
      (opL p lam ℓ (u₁ + u₂)).2 χ = (opL p lam ℓ u₁ + opL p lam ℓ u₂).2 χ := by
  refine ⟨by simp [opL_fst]; ring, ?_⟩
  simp [opL_snd, opL1_add_apply p lam ℓ h1₁ h1₂, opL2_add_apply p lam h2₁ h2₂]; ring

theorem opL_smul_apply (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (c : ℂ)
    {u : (ℝ → ℂ) × (ℝ → ℂ)} {χ : ℝ} (h1 : ContDiffAt ℝ 2 u.1 χ) (h2 : ContDiffAt ℝ 1 u.2 χ) :
    (opL p lam ℓ (c • u)).1 χ = (c • opL p lam ℓ u).1 χ ∧
      (opL p lam ℓ (c • u)).2 χ = (c • opL p lam ℓ u).2 χ := by
  refine ⟨by simp [opL_fst]; ring, ?_⟩
  simp [opL_snd, opL1_smul_apply p lam ℓ c h1, opL2_smul_apply p lam c h2]; ring

theorem opL_add (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) {u₁ u₂ : (ℝ → ℂ) × (ℝ → ℂ)}
    (h1₁ : ContDiff ℝ 2 u₁.1) (h1₂ : ContDiff ℝ 2 u₂.1)
    (h2₁ : ContDiff ℝ 1 u₁.2) (h2₂ : ContDiff ℝ 1 u₂.2) :
    opL p lam ℓ (u₁ + u₂) = opL p lam ℓ u₁ + opL p lam ℓ u₂ := by
  ext χ <;> [exact (opL_add_apply p lam ℓ h1₁.contDiffAt h1₂.contDiffAt h2₁.contDiffAt
    h2₂.contDiffAt).1; exact (opL_add_apply p lam ℓ h1₁.contDiffAt h1₂.contDiffAt h2₁.contDiffAt
    h2₂.contDiffAt).2]

theorem opL_smul (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (c : ℂ) {u : (ℝ → ℂ) × (ℝ → ℂ)}
    (h1 : ContDiff ℝ 2 u.1) (h2 : ContDiff ℝ 1 u.2) : opL p lam ℓ (c • u) = c • opL p lam ℓ u := by
  ext χ <;> [exact (opL_smul_apply p lam ℓ c h1.contDiffAt h2.contDiffAt).1;
    exact (opL_smul_apply p lam ℓ c h1.contDiffAt h2.contDiffAt).2]

theorem opLZeroL2_add (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) {u₁ u₂ : (ℝ → ℂ) × (ℝ → ℂ)}
    (h1₁ : ContDiff ℝ 2 u₁.1) (h1₂ : ContDiff ℝ 2 u₂.1) :
    opLZeroL2 p lam ℓ (u₁ + u₂) = opLZeroL2 p lam ℓ u₁ + opLZeroL2 p lam ℓ u₂ := by
  ext χ
  · simp [opLZeroL2_fst]; ring
  · simp [opLZeroL2_snd, opL1_add_apply p lam ℓ h1₁.contDiffAt h1₂.contDiffAt]; ring

theorem opLZeroL2_smul (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (c : ℂ) {u : (ℝ → ℂ) × (ℝ → ℂ)}
    (h1 : ContDiff ℝ 2 u.1) : opLZeroL2 p lam ℓ (c • u) = c • opLZeroL2 p lam ℓ u := by
  ext χ
  · simp [opLZeroL2_fst]; ring
  · simp [opLZeroL2_snd, opL1_smul_apply p lam ℓ c h1.contDiffAt]; ring

/-- Fourier mode reduction: `u(τ) = e^{i ω τ} u₀` solves `u_{,τ} = i L u` at `(τ, χ)` iff
`L u₀ = ω u₀` at `χ`. -/
theorem waveEvolution_fourier_iff (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (u₀ : (ℝ → ℂ) × (ℝ → ℂ)) (ω : ℂ) {τ χ : ℝ}
    (h1 : ContDiffAt ℝ 2 u₀.1 χ) (h2 : ContDiffAt ℝ 1 u₀.2 χ) :
    let u : ℝ → (ℝ → ℂ) × (ℝ → ℂ) := fun t ↦
      (fun x ↦ Complex.exp (Complex.I * ω * (t : ℂ)) * u₀.1 x,
       fun x ↦ Complex.exp (Complex.I * ω * (t : ℂ)) * u₀.2 x)
    (deriv (fun t ↦ (u t).1 χ) τ = Complex.I * (opL p lam ℓ (u τ)).1 χ ∧
     deriv (fun t ↦ (u t).2 χ) τ = Complex.I * (opL p lam ℓ (u τ)).2 χ) ↔
    ((opL p lam ℓ u₀).1 χ = ω * u₀.1 χ ∧ (opL p lam ℓ u₀).2 χ = ω * u₀.2 χ) := by
  intro u; set c : ℂ := Complex.exp (Complex.I * ω * (τ : ℂ))
  have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ω * (t : ℂ)))
      (c * (Complex.I * ω)) τ :=
    (Complex.hasDerivAt_exp _).comp τ (by simpa only [mul_one] using hof.const_mul (Complex.I * ω))
  have hd1 : deriv (fun t ↦ (u t).1 χ) τ = Complex.I * c * (ω * u₀.1 χ) := by
    simpa [u, c, mul_assoc, mul_left_comm, mul_comm] using (hexp.mul_const (u₀.1 χ)).deriv
  have hd2 : deriv (fun t ↦ (u t).2 χ) τ = Complex.I * c * (ω * u₀.2 χ) := by
    simpa [u, c, mul_assoc, mul_left_comm, mul_comm] using (hexp.mul_const (u₀.2 χ)).deriv
  have hl := opL_smul_apply p lam ℓ c h1 h2
  rw [hd1, hd2, show u τ = c • u₀ from rfl, hl.1, hl.2]
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  have hIc : Complex.I * c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨(mul_left_cancel₀ hIc (by linear_combination ha)).symm,
    (mul_left_cancel₀ hIc (by linear_combination hb)).symm⟩, fun ⟨ha, hb⟩ ↦
    ⟨by linear_combination -(Complex.I * c) * ha, by linear_combination -(Complex.I * c) * hb⟩⟩

/-- Equivalence between the second-order hyperboloidal scalar wave equation at `(τ, χ)` (for
`λ > 0`, `χ ∈ [χ_Λ, 1]`, and `C^2` field `u`) and the first-order evolution system
`pair_{,τ} = i L pair` with `pair s = (u(s, ·), ∂_τ u(s, ·))`. -/
theorem hyperboloidal_wave_eq_iff_opL (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) (ℓ : ℕ)
    {u : ℝ → ℝ → ℂ} {τ χ : ℝ} (hχ : χ ∈ Set.Icc p.chiL 1) :
    ContDiffAt ℝ 2 (Function.uncurry u) (τ, χ) →
    let pair : ℝ → (ℝ → ℂ) × (ℝ → ℂ) :=
      fun s ↦ (fun c ↦ u s c, fun c ↦ deriv (fun t ↦ u t c) s)
    (((p.metricW lam χ : ℂ) * deriv (fun s ↦ deriv (fun s' ↦ u s' χ) s) τ -
      deriv (fun c ↦ (p.metricP lam c : ℂ) * deriv (fun c' ↦ u τ c') c) χ +
      (potentialQ p lam ℓ χ : ℂ) * u τ χ -
      (2 * (p.metricGamma χ : ℂ) * deriv (fun c ↦ deriv (fun s ↦ u s c) τ) χ +
        ((deriv p.metricGamma χ : ℝ) : ℂ) * deriv (fun s ↦ u s χ) τ) = 0) ↔
    (deriv (fun s ↦ (pair s).1 χ) τ = Complex.I * (opL p lam ℓ (pair τ)).1 χ ∧
      deriv (fun s ↦ (pair s).2 χ) τ = Complex.I * (opL p lam ℓ (pair τ)).2 χ)) := by
  intro _ pair
  have hw : (p.metricW lam χ : ℂ) ≠ 0 := by exact_mod_cast (p.metricW_pos_on_Icc hlam hχ).ne'
  have hfst : deriv (fun s ↦ (pair s).1 χ) τ = Complex.I * (opL p lam ℓ (pair τ)).1 χ := by
    simp [pair, opL_fst, ← mul_assoc]
  have hsnd : Complex.I * (opL p lam ℓ (pair τ)).2 χ = (p.metricW lam χ : ℂ)⁻¹ *
      (deriv (fun c ↦ (p.metricP lam c : ℂ) * deriv (fun c' ↦ u τ c') c) χ -
        (potentialQ p lam ℓ χ : ℂ) * u τ χ +
        (2 * (p.metricGamma χ : ℂ) * deriv (fun c ↦ deriv (fun s ↦ u s c) τ) χ +
          ((deriv p.metricGamma χ : ℝ) : ℂ) * deriv (fun s ↦ u s χ) τ)) := by
    simp only [pair, opL_snd, opL1_apply, opL2_apply, mul_neg, ← mul_assoc, Complex.I_mul_I,
      neg_neg, one_mul]
    ring
  rw [hsnd]
  constructor
  · intro hpde
    refine ⟨hfst, ?_⟩
    change deriv (fun s ↦ deriv (fun t ↦ u t χ) s) τ = _
    apply mul_left_cancel₀ hw
    rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
    linear_combination hpde
  · intro ⟨_, hsnd_eq⟩
    change deriv (fun s ↦ deriv (fun t ↦ u t χ) s) τ = _ at hsnd_eq
    have hmul := congrArg (fun z : ℂ ↦ (p.metricW lam χ : ℂ) * z) hsnd_eq
    rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul] at hmul
    linear_combination hmul

/-- Potential perturbation operator `δL₁ u = (0, -(δq / w) ψ)` associated with a shift `δq`. -/
def potentialPertOp (p : SubextremalRNdS) (lam : ℝ) (δq : ℝ → ℂ)
    (u : (ℝ → ℂ) × (ℝ → ℂ)) : (ℝ → ℂ) × (ℝ → ℂ) :=
  (fun _ ↦ 0, fun χ ↦ -(δq χ / (p.metricW lam χ : ℂ)) * u.1 χ)

theorem potentialPertOp_def (p : SubextremalRNdS) (lam : ℝ) (δq : ℝ → ℂ) (u : (ℝ → ℂ) × (ℝ → ℂ)) :
    potentialPertOp p lam δq u =
      (fun _ ↦ 0, fun χ ↦ -(δq χ / (p.metricW lam χ : ℂ)) * u.1 χ) := by rfl

@[simp] theorem potentialPertOp_fst (p : SubextremalRNdS) (lam : ℝ) (δq : ℝ → ℂ)
    (u : (ℝ → ℂ) × (ℝ → ℂ)) : (potentialPertOp p lam δq u).1 = fun _ ↦ 0 := by rfl

@[simp] theorem potentialPertOp_snd (p : SubextremalRNdS) (lam : ℝ) (δq : ℝ → ℂ)
    (u : (ℝ → ℂ) × (ℝ → ℂ)) :
    (potentialPertOp p lam δq u).2 = fun χ ↦ -(δq χ / (p.metricW lam χ : ℂ)) * u.1 χ := by rfl

/-- Shifting the potential `q ↦ q + δq` in `opL` adds `-Complex.I • potentialPertOp`. -/
theorem opL_potential_pert_eq (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (δq : ℝ → ℂ)
    (u : (ℝ → ℂ) × (ℝ → ℂ)) :
    (fun χ ↦ -Complex.I * u.2 χ, fun χ ↦ -Complex.I * ((p.metricW lam χ : ℂ)⁻¹ *
      (deriv (fun x ↦ (p.metricP lam x : ℂ) * deriv u.1 x) χ -
        ((potentialQ p lam ℓ χ : ℂ) + δq χ) * u.1 χ) + opL2 p lam u.2 χ)) =
      opL p lam ℓ u + (-Complex.I) • potentialPertOp p lam δq u := by
  ext χ
  · simp [opL_fst, potentialPertOp_fst]
  · simp [opL_snd, opL1_apply, potentialPertOp_snd, div_eq_mul_inv]; ring

/-! ## Energy Inner Product and Energy Norm -/

/-- Hyperboloidal energy inner product `⟨u, v⟩_E` on `[χ_Λ, 1]` (conjugate-linear in `u`, linear
in `v`). -/
def energyInner (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (u v : (ℝ → ℂ) × (ℝ → ℂ)) : ℂ :=
  (1 / 2 : ℂ) * ∫ χ in p.chiL..1,
    ((p.metricW lam χ : ℂ) * star (u.2 χ) * v.2 χ +
     (p.metricP lam χ : ℂ) * star (deriv u.1 χ) * deriv v.1 χ +
     (potentialQ p lam ℓ χ : ℂ) * star (u.1 χ) * v.1 χ)

theorem energyInner_def (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (u v : (ℝ → ℂ) × (ℝ → ℂ)) :
    energyInner p lam ℓ u v = (1 / 2 : ℂ) * ∫ χ in p.chiL..1,
      ((p.metricW lam χ : ℂ) * star (u.2 χ) * v.2 χ +
       (p.metricP lam χ : ℂ) * star (deriv u.1 χ) * deriv v.1 χ +
       (potentialQ p lam ℓ χ : ℂ) * star (u.1 χ) * v.1 χ) := by rfl

/-- Squared hyperboloidal energy norm `‖u‖_E^2` on `[χ_Λ, 1]`. -/
def energyNormSq (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (u : (ℝ → ℂ) × (ℝ → ℂ)) : ℝ :=
  (1 / 2 : ℝ) * ∫ χ in p.chiL..1, (p.metricW lam χ * ‖u.2 χ‖ ^ 2 +
    p.metricP lam χ * ‖deriv u.1 χ‖ ^ 2 + potentialQ p lam ℓ χ * ‖u.1 χ‖ ^ 2)

theorem energyNormSq_def (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (u : (ℝ → ℂ) × (ℝ → ℂ)) :
    energyNormSq p lam ℓ u = (1 / 2 : ℝ) * ∫ χ in p.chiL..1,
      (p.metricW lam χ * ‖u.2 χ‖ ^ 2 + p.metricP lam χ * ‖deriv u.1 χ‖ ^ 2 +
        potentialQ p lam ℓ χ * ‖u.1 χ‖ ^ 2) := by rfl

private lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']; norm_cast

theorem energyInner_self_eq_energyNormSq (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (u : (ℝ → ℂ) × (ℝ → ℂ)) : energyInner p lam ℓ u u = (energyNormSq p lam ℓ u : ℂ) := by
  rw [energyInner_def, energyNormSq_def]
  have h_eq : (fun χ ↦ (p.metricW lam χ : ℂ) * star (u.2 χ) * u.2 χ +
        (p.metricP lam χ : ℂ) * star (deriv u.1 χ) * deriv u.1 χ +
        (potentialQ p lam ℓ χ : ℂ) * star (u.1 χ) * u.1 χ) =
      fun χ ↦ ((p.metricW lam χ * ‖u.2 χ‖ ^ 2 + p.metricP lam χ * ‖deriv u.1 χ‖ ^ 2 +
        potentialQ p lam ℓ χ * ‖u.1 χ‖ ^ 2 : ℝ) : ℂ) := by
    ext χ; simp only [mul_assoc, complex_star_mul_self, Complex.ofReal_add, Complex.ofReal_mul]
  rw [h_eq, intervalIntegral.integral_ofReal]; push_cast; rfl

theorem energyInner_conj_symm (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (u v : (ℝ → ℂ) × (ℝ → ℂ)) : star (energyInner p lam ℓ u v) = energyInner p lam ℓ v u := by
  have h_half : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [energyInner_def, energyInner_def, star_mul, h_half, mul_comm, Complex.star_def,
    ← intervalIntegral.intervalIntegral_conj]
  congr 1; refine intervalIntegral.integral_congr fun χ _ ↦ ?_
  simp only [map_add, map_mul, Complex.conj_ofReal, ← Complex.star_def, star_star]; ring

private lemma intervalIntegrable_energyIntegrand (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    {u v : (ℝ → ℂ) × (ℝ → ℂ)}
    (hu1 : ContinuousOn u.1 (Set.Icc p.chiL 1)) (hu1' : ContinuousOn (deriv u.1) (Set.Icc p.chiL 1))
    (hu2 : ContinuousOn u.2 (Set.Icc p.chiL 1)) (hv1 : ContinuousOn v.1 (Set.Icc p.chiL 1))
    (hv1' : ContinuousOn (deriv v.1) (Set.Icc p.chiL 1))
    (hv2 : ContinuousOn v.2 (Set.Icc p.chiL 1)) :
    IntervalIntegrable (fun χ ↦
      (p.metricW lam χ : ℂ) * star (u.2 χ) * v.2 χ +
      (p.metricP lam χ : ℂ) * star (deriv u.1 χ) * deriv v.1 χ +
      (potentialQ p lam ℓ χ : ℂ) * star (u.1 χ) * v.1 χ) MeasureTheory.volume p.chiL 1 := by
  have hw : ContinuousOn (fun χ ↦ (p.metricW lam χ : ℂ)) (Set.Icc p.chiL 1) :=
    Complex.continuous_ofReal.comp_continuousOn (p.contDiff_metricW lam 0).continuous.continuousOn
  have hp : ContinuousOn (fun χ ↦ (p.metricP lam χ : ℂ)) (Set.Icc p.chiL 1) :=
    Complex.continuous_ofReal.comp_continuousOn (p.contDiff_metricP lam 0).continuous.continuousOn
  have hq : ContinuousOn (fun χ ↦ (potentialQ p lam ℓ χ : ℂ)) (Set.Icc p.chiL 1) :=
    Complex.continuous_ofReal.comp_continuousOn (potentialQ_continuousOn_Icc p lam ℓ)
  exact (((hw.mul hu2.star).mul hv2).add ((hp.mul hu1'.star).mul hv1') |>.add
    ((hq.mul hu1.star).mul hv1)).intervalIntegrable_of_Icc p.chiL_lt_one.le

theorem energyInner_add_left (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    {u₁ u₂ v : (ℝ → ℂ) × (ℝ → ℂ)}
    (hu₁1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u₁.1 χ)
    (hu₁2 : ContinuousOn u₁.2 (Set.Icc p.chiL 1))
    (hu₂1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u₂.1 χ)
    (hu₂2 : ContinuousOn u₂.2 (Set.Icc p.chiL 1))
    (hv1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 v.1 χ)
    (hv2 : ContinuousOn v.2 (Set.Icc p.chiL 1)) :
    energyInner p lam ℓ (u₁ + u₂) v = energyInner p lam ℓ u₁ v + energyInner p lam ℓ u₂ v := by
  have hint1 := intervalIntegrable_energyIntegrand p lam ℓ (continuousOn_of_contDiffAt hu₁1)
    (continuousOn_deriv_of_contDiffAt hu₁1) hu₁2 (continuousOn_of_contDiffAt hv1)
    (continuousOn_deriv_of_contDiffAt hv1) hv2
  have hint2 := intervalIntegrable_energyIntegrand p lam ℓ (continuousOn_of_contDiffAt hu₂1)
    (continuousOn_deriv_of_contDiffAt hu₂1) hu₂2 (continuousOn_of_contDiffAt hv1)
    (continuousOn_deriv_of_contDiffAt hv1) hv2
  rw [energyInner_def, energyInner_def, energyInner_def, ← mul_add,
    ← intervalIntegral.integral_add hint1 hint2]
  congr 1; refine intervalIntegral.integral_congr fun χ hχ ↦ ?_
  rw [Set.uIcc_of_le p.chiL_lt_one.le] at hχ
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, deriv_add ((hu₁1 χ hχ).differentiableAt
    one_ne_zero) ((hu₂1 χ hχ).differentiableAt one_ne_zero), star_add]; ring

theorem energyInner_add_right (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    {u v₁ v₂ : (ℝ → ℂ) × (ℝ → ℂ)}
    (hu1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u.1 χ)
    (hu2 : ContinuousOn u.2 (Set.Icc p.chiL 1))
    (hv₁1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 v₁.1 χ)
    (hv₁2 : ContinuousOn v₁.2 (Set.Icc p.chiL 1))
    (hv₂1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 v₂.1 χ)
    (hv₂2 : ContinuousOn v₂.2 (Set.Icc p.chiL 1)) :
    energyInner p lam ℓ u (v₁ + v₂) = energyInner p lam ℓ u v₁ + energyInner p lam ℓ u v₂ := by
  apply star_injective
  rw [energyInner_conj_symm, star_add, energyInner_conj_symm, energyInner_conj_symm]
  exact energyInner_add_left p lam ℓ hv₁1 hv₁2 hv₂1 hv₂2 hu1 hu2

theorem energyInner_smul_left (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (c : ℂ)
    {u v : (ℝ → ℂ) × (ℝ → ℂ)} (hu1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u.1 χ) :
    energyInner p lam ℓ (c • u) v = star c * energyInner p lam ℓ u v := by
  have hcongr : ∫ χ in p.chiL..1, ((p.metricW lam χ : ℂ) * star ((c • u).2 χ) * v.2 χ +
      (p.metricP lam χ : ℂ) * star (deriv (c • u).1 χ) * deriv v.1 χ +
      (potentialQ p lam ℓ χ : ℂ) * star ((c • u).1 χ) * v.1 χ) = ∫ χ in p.chiL..1, star c *
      ((p.metricW lam χ : ℂ) * star (u.2 χ) * v.2 χ + (p.metricP lam χ : ℂ) *
        star (deriv u.1 χ) * deriv v.1 χ + (potentialQ p lam ℓ χ : ℂ) * star (u.1 χ) * v.1 χ) := by
    refine intervalIntegral.integral_congr fun χ hχ ↦ ?_
    rw [Set.uIcc_of_le p.chiL_lt_one.le] at hχ
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    change (p.metricW lam χ : ℂ) * star (c * u.2 χ) * v.2 χ + (p.metricP lam χ : ℂ) *
      star (deriv (fun y ↦ c * u.1 y) χ) * deriv v.1 χ +
      (potentialQ p lam ℓ χ : ℂ) * star (c * u.1 χ) * v.1 χ = _
    rw [deriv_const_mul c ((hu1 χ hχ).differentiableAt one_ne_zero), star_mul, star_mul, star_mul]
    ring
  rw [energyInner_def, energyInner_def, hcongr, intervalIntegral.integral_const_mul]; ring

theorem energyInner_smul_right (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ) (c : ℂ)
    {u v : (ℝ → ℂ) × (ℝ → ℂ)} (hv1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 v.1 χ) :
    energyInner p lam ℓ u (c • v) = c * energyInner p lam ℓ u v := by
  apply star_injective
  rw [energyInner_conj_symm, star_mul, energyInner_conj_symm,
    energyInner_smul_left p lam ℓ c hv1, mul_comm]

/-- For `λ > 0` and `ℓ ≥ 1`, the squared energy norm is non-negative. -/
theorem energyNormSq_nonneg_of_ell_pos (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (u : (ℝ → ℂ) × (ℝ → ℂ)) : 0 ≤ energyNormSq p lam ℓ u := by
  rw [energyNormSq_def]
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg p.chiL_lt_one.le fun χ hχ ↦ ?_)
  have := (p.metricW_pos_on_Icc hlam hχ).le; have := p.metricP_nonneg_on_Icc hlam.le hχ
  have := (potentialQ_pos_on_Icc p hlam hℓ hχ).le; positivity

/-- For `λ > 0` and `ℓ ≥ 1`, the energy norm is positive-definite on regular pairs on
`[χ_Λ, 1]`. -/
theorem energyNormSq_eq_zero_iff_of_ell_pos (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {u : (ℝ → ℂ) × (ℝ → ℂ)}
    (h1 : ContinuousOn u.1 (Set.Icc p.chiL 1))
    (h1' : ContinuousOn (deriv u.1) (Set.Icc p.chiL 1))
    (h2 : ContinuousOn u.2 (Set.Icc p.chiL 1)) :
    energyNormSq p lam ℓ u = 0 ↔ ∀ χ ∈ Set.Icc p.chiL 1, u.1 χ = 0 ∧ u.2 χ = 0 := by
  constructor
  · intro hz; by_contra! hne; rcases hne with ⟨χ, hχ, hne⟩
    have hg_cont : ContinuousOn (fun x ↦ p.metricW lam x * ‖u.2 x‖ ^ 2 +
        p.metricP lam x * ‖deriv u.1 x‖ ^ 2 + potentialQ p lam ℓ x * ‖u.1 x‖ ^ 2)
        (Set.Icc p.chiL 1) :=
      (((p.contDiff_metricW lam 0).continuous.continuousOn.mul (h2.norm.pow 2)).add
        ((p.contDiff_metricP lam 0).continuous.continuousOn.mul (h1'.norm.pow 2))).add
        ((potentialQ_continuousOn_Icc p lam ℓ).mul (h1.norm.pow 2))
    have hg_nn : ∀ x ∈ Set.Ioc p.chiL 1, 0 ≤ p.metricW lam x * ‖u.2 x‖ ^ 2 +
        p.metricP lam x * ‖deriv u.1 x‖ ^ 2 + potentialQ p lam ℓ x * ‖u.1 x‖ ^ 2 := fun x hx ↦ by
      have hx' := Set.Ioc_subset_Icc_self hx
      have := (p.metricW_pos_on_Icc hlam hx').le; have := p.metricP_nonneg_on_Icc hlam.le hx'
      have := (potentialQ_pos_on_Icc p hlam hℓ hx').le; positivity
    have hg_pos : 0 < p.metricW lam χ * ‖u.2 χ‖ ^ 2 + p.metricP lam χ * ‖deriv u.1 χ‖ ^ 2 +
        potentialQ p lam ℓ χ * ‖u.1 χ‖ ^ 2 := by
      have hw := p.metricW_pos_on_Icc hlam hχ; have hp := p.metricP_nonneg_on_Icc hlam.le hχ
      have hq := potentialQ_pos_on_Icc p hlam hℓ hχ
      by_cases h10 : u.1 χ = 0
      · have : 0 < p.metricW lam χ * ‖u.2 χ‖ ^ 2 :=
          mul_pos hw (sq_pos_of_pos (norm_pos_iff.mpr (hne h10)))
        have : 0 ≤ p.metricP lam χ * ‖deriv u.1 χ‖ ^ 2 := by positivity
        have : 0 ≤ potentialQ p lam ℓ χ * ‖u.1 χ‖ ^ 2 := by positivity
        linarith
      · have : 0 < potentialQ p lam ℓ χ * ‖u.1 χ‖ ^ 2 :=
          mul_pos hq (sq_pos_of_pos (norm_pos_iff.mpr h10))
        have : 0 ≤ p.metricW lam χ * ‖u.2 χ‖ ^ 2 := by positivity
        have : 0 ≤ p.metricP lam χ * ‖deriv u.1 χ‖ ^ 2 := by positivity
        linarith
    have hint_pos := intervalIntegral.integral_pos p.chiL_lt_one hg_cont hg_nn ⟨χ, hχ, hg_pos⟩
    rw [energyNormSq_def] at hz; linarith
  · intro hz; rw [energyNormSq_def]
    have hzero : ∫ χ in p.chiL..1, (p.metricW lam χ * ‖u.2 χ‖ ^ 2 +
        p.metricP lam χ * ‖deriv u.1 χ‖ ^ 2 + potentialQ p lam ℓ χ * ‖u.1 χ‖ ^ 2) = 0 := by
      trans ∫ _ in p.chiL..1, (0 : ℝ)
      · refine intervalIntegral.integral_congr_Ioo_of_le p.chiL_lt_one.le fun χ hχ ↦ ?_
        have hd0 : deriv u.1 χ = 0 := by
          have h_ev : u.1 =ᶠ[𝓝 χ] 0 := by
            filter_upwards [Ioo_mem_nhds hχ.1 hχ.2] with y hy
            exact (hz y ⟨hy.1.le, hy.2.le⟩).1
          simpa using h_ev.deriv_eq
        simp [(hz χ (Set.Ioo_subset_Icc_self hχ)).1, (hz χ (Set.Ioo_subset_Icc_self hχ)).2, hd0]
      · simp
    rw [hzero, mul_zero]

/-! ## Self-Adjoint `L₂ = 0` Variant and Horizon Dissipation Identities -/

private lemma hasDerivAt_p_mul_deriv (p : SubextremalRNdS) (lam : ℝ) {ψ : ℝ → ℂ} {χ : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ χ) :
    HasDerivAt (fun x ↦ (p.metricP lam x : ℂ) * deriv ψ x)
      (deriv (fun x ↦ (p.metricP lam x : ℂ) * deriv ψ x) χ) χ :=
  (((contDiffAt_ofReal_complex (p.metricP lam)
    (p.contDiff_metricP lam 1).contDiffAt).differentiableAt one_ne_zero).mul
    ((contDiffAt_deriv_of_ge (m := 1) hψ).differentiableAt one_ne_zero)).hasDerivAt

private lemma hasDerivAt_p_mul_star_deriv (p : SubextremalRNdS) (lam : ℝ) {ψ : ℝ → ℂ} {χ : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ χ) :
    HasDerivAt (fun x ↦ (p.metricP lam x : ℂ) * star (deriv ψ x))
      (star (deriv (fun x ↦ (p.metricP lam x : ℂ) * deriv ψ x) χ)) χ := by
  have hs := (hasDerivAt_p_mul_deriv p lam hψ).star
  have hfun : (fun x ↦ star ((p.metricP lam x : ℂ) * deriv ψ x)) =
      fun x ↦ (p.metricP lam x : ℂ) * star (deriv ψ x) := by
    ext x; rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
  rwa [hfun] at hs

private lemma continuousOn_inv_metricW (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (fun χ ↦ (p.metricW lam χ : ℂ)⁻¹) (Set.Icc p.chiL 1) :=
  (Complex.continuous_ofReal.comp_continuousOn
    (p.contDiff_metricW lam 0).continuous.continuousOn).inv₀ fun χ hχ ↦ by
    simpa using (p.metricW_pos_on_Icc hlam hχ).ne'

private lemma continuousOn_opL1 (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) (ℓ : ℕ)
    {ψ : ℝ → ℂ} (hψ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 2 ψ χ) :
    ContinuousOn (opL1 p lam ℓ ψ) (Set.Icc p.chiL 1) := by
  have hdp := continuousOn_deriv_of_contDiffAt fun χ hχ ↦
    (contDiffAt_ofReal_complex (p.metricP lam) (p.contDiff_metricP lam 1).contDiffAt).mul
      (contDiffAt_deriv_of_ge (m := 1) (hψ χ hχ))
  have hq : ContinuousOn (fun χ ↦ (potentialQ p lam ℓ χ : ℂ)) (Set.Icc p.chiL 1) :=
    Complex.continuous_ofReal.comp_continuousOn (potentialQ_continuousOn_Icc p lam ℓ)
  exact (continuousOn_inv_metricW p hlam).mul
    (hdp.sub (hq.mul (continuousOn_of_contDiffAt fun χ hχ ↦ (hψ χ hχ).of_le (by simp))))

private lemma continuousOn_opL2 (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    {φ : ℝ → ℂ} (hφ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 φ χ) :
    ContinuousOn (opL2 p lam φ) (Set.Icc p.chiL 1) := by
  have hg : ContinuousOn (fun χ ↦ (p.metricGamma χ : ℂ)) (Set.Icc p.chiL 1) :=
    Complex.continuous_ofReal.comp_continuousOn (p.contDiff_metricGamma 0).continuous.continuousOn
  have hgd : ContinuousOn (fun χ ↦ ((deriv p.metricGamma χ : ℝ) : ℂ)) (Set.Icc p.chiL 1) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_deriv_of_contDiffAt fun _ _ ↦ (p.contDiff_metricGamma 1).contDiffAt)
  exact (continuousOn_inv_metricW p hlam).mul
    (((continuousOn_const.mul hg).mul (continuousOn_deriv_of_contDiffAt hφ)).add
      (hgd.mul (continuousOn_of_contDiffAt hφ)))

private lemma intervalIntegrable_opL_cross (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    {u₁ u₂ : (ℝ → ℂ) × (ℝ → ℂ)}
    (h1₁ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 2 u₁.1 χ)
    (h2₁ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u₁.2 χ)
    (h2₂ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u₂.2 χ)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc p.chiL 1)) :
    IntervalIntegrable (fun χ ↦
        (p.metricW lam χ : ℂ) * star (u₁.2 χ) * (-Complex.I * f χ) +
        (p.metricP lam χ : ℂ) * star (deriv u₁.1 χ) * deriv (fun x ↦ -Complex.I * u₂.2 x) χ +
        (potentialQ p lam ℓ χ : ℂ) * star (u₁.1 χ) * (-Complex.I * u₂.2 χ))
      MeasureTheory.volume p.chiL 1 :=
  intervalIntegrable_energyIntegrand p lam ℓ (u := u₁)
    (v := (fun x ↦ -Complex.I * u₂.2 x, fun χ ↦ -Complex.I * f χ))
    (continuousOn_of_contDiffAt fun χ hχ ↦ (h1₁ χ hχ).of_le (by simp))
    (continuousOn_deriv_of_contDiffAt fun χ hχ ↦ (h1₁ χ hχ).of_le (by simp))
    (continuousOn_of_contDiffAt h2₁) (continuousOn_const.mul (continuousOn_of_contDiffAt h2₂))
    (continuousOn_deriv_of_contDiffAt fun χ hχ ↦ contDiffAt_const.mul (h2₂ χ hχ))
    (continuousOn_const.mul hf)

private lemma intervalIntegrable_opL_cross_symm (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    {u₁ u₂ : (ℝ → ℂ) × (ℝ → ℂ)}
    (h2₁ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u₁.2 χ)
    (h1₂ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 2 u₂.1 χ)
    (h2₂ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u₂.2 χ)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc p.chiL 1)) :
    IntervalIntegrable (fun χ ↦
        (p.metricW lam χ : ℂ) * star (-Complex.I * f χ) * u₂.2 χ +
        (p.metricP lam χ : ℂ) * star (deriv (fun x ↦ -Complex.I * u₁.2 x) χ) * deriv u₂.1 χ +
        (potentialQ p lam ℓ χ : ℂ) * star (-Complex.I * u₁.2 χ) * u₂.1 χ)
      MeasureTheory.volume p.chiL 1 :=
  intervalIntegrable_energyIntegrand p lam ℓ
    (u := (fun x ↦ -Complex.I * u₁.2 x, fun χ ↦ -Complex.I * f χ)) (v := u₂)
    (continuousOn_const.mul (continuousOn_of_contDiffAt h2₁))
    (continuousOn_deriv_of_contDiffAt fun χ hχ ↦ contDiffAt_const.mul (h2₁ χ hχ))
    (continuousOn_const.mul hf) (continuousOn_of_contDiffAt fun χ hχ ↦ (h1₂ χ hχ).of_le (by simp))
    (continuousOn_deriv_of_contDiffAt fun χ hχ ↦ (h1₂ χ hχ).of_le (by simp))
    (continuousOn_of_contDiffAt h2₂)

private lemma hasDerivAt_opLZeroL2_bracket (p : SubextremalRNdS) (lam : ℝ)
    {u₁ u₂ : (ℝ → ℂ) × (ℝ → ℂ)} {χ : ℝ}
    (h1₁ : ContDiffAt ℝ 2 u₁.1 χ) (h2₁ : ContDiffAt ℝ 1 u₁.2 χ)
    (h1₂ : ContDiffAt ℝ 2 u₂.1 χ) (h2₂ : ContDiffAt ℝ 1 u₂.2 χ) :
    HasDerivAt (fun x ↦ -Complex.I *
        (star (u₁.2 x) * ((p.metricP lam x : ℂ) * deriv u₂.1 x) +
          (p.metricP lam x : ℂ) * star (deriv u₁.1 x) * u₂.2 x))
      (-Complex.I *
        ((star (deriv u₁.2 χ) * ((p.metricP lam χ : ℂ) * deriv u₂.1 χ) +
            star (u₁.2 χ) * deriv (fun x ↦ (p.metricP lam x : ℂ) * deriv u₂.1 x) χ) +
          (star (deriv (fun x ↦ (p.metricP lam x : ℂ) * deriv u₁.1 x) χ) * u₂.2 χ +
            (p.metricP lam χ : ℂ) * star (deriv u₁.1 χ) * deriv u₂.2 χ))) χ :=
  ((((h2₁.differentiableAt one_ne_zero).hasDerivAt.star.mul (hasDerivAt_p_mul_deriv p lam h1₂)).add
    ((hasDerivAt_p_mul_star_deriv p lam h1₁).mul
      (h2₂.differentiableAt one_ne_zero).hasDerivAt)).const_mul (-Complex.I))

/-- The `L₂ = 0` truncation `opLZeroL2` is symmetric with respect to `energyInner` on pairs
regular on `[χ_Λ, 1]`. -/
theorem energyInner_opLZeroL2_eq (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) (ℓ : ℕ)
    {u₁ u₂ : (ℝ → ℂ) × (ℝ → ℂ)}
    (h1₁ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 2 u₁.1 χ)
    (h2₁ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u₁.2 χ)
    (h1₂ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 2 u₂.1 χ)
    (h2₂ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u₂.2 χ) :
    energyInner p lam ℓ u₁ (opLZeroL2 p lam ℓ u₂) =
      energyInner p lam ℓ (opLZeroL2 p lam ℓ u₁) u₂ := by
  apply sub_eq_zero.mp
  have hint1 := intervalIntegrable_opL_cross p lam ℓ h1₁ h2₁ h2₂ (continuousOn_opL1 p hlam ℓ h1₂)
  have hint2 := intervalIntegrable_opL_cross_symm p lam ℓ h2₁ h1₂ h2₂
    (continuousOn_opL1 p hlam ℓ h1₁)
  rw [energyInner_def, energyInner_def]
  simp_rw [opLZeroL2_fst, opLZeroL2_snd]
  rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2]
  let G : ℝ → ℂ := fun x ↦ -Complex.I * (star (u₁.2 x) * ((p.metricP lam x : ℂ) * deriv u₂.1 x) +
    (p.metricP lam x : ℂ) * star (deriv u₁.1 x) * u₂.2 x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun χ hχ ↦ ?_) (hint1.sub hint2)]
  · simp [G, p.metricP_one, p.metricP_chiL]
  · rw [Set.uIcc_of_le p.chiL_lt_one.le] at hχ
    refine (hasDerivAt_opLZeroL2_bracket p lam (h1₁ χ hχ) (h2₁ χ hχ) (h1₂ χ hχ)
      (h2₂ χ hχ)).congr_deriv ?_
    have hw : (p.metricW lam χ : ℂ) ≠ 0 := by exact_mod_cast (p.metricW_pos_on_Icc hlam hχ).ne'
    have hd1 : deriv (fun x ↦ -Complex.I * u₁.2 x) χ = -Complex.I * deriv u₁.2 χ :=
      deriv_const_mul (-Complex.I) ((h2₁ χ hχ).differentiableAt one_ne_zero)
    have hd2 : deriv (fun x ↦ -Complex.I * u₂.2 x) χ = -Complex.I * deriv u₂.2 χ :=
      deriv_const_mul (-Complex.I) ((h2₂ χ hχ).differentiableAt one_ne_zero)
    simp only [opL1_apply, hd1, hd2, Complex.star_def, map_neg, map_sub, map_mul, map_inv₀,
      Complex.conj_I, Complex.conj_ofReal, neg_neg]
    field_simp [hw]; ring

/-- Skew-Hermitian boundary flux identity for `opL`: the anti-Hermitian defect of `opL` reduces
to the horizon boundary flux at `χ = 1` and `χ = χ_Λ`. -/
theorem energyInner_opL_sub (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) (ℓ : ℕ)
    {u₁ u₂ : (ℝ → ℂ) × (ℝ → ℂ)}
    (h1₁ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 2 u₁.1 χ)
    (h2₁ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u₁.2 χ)
    (h1₂ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 2 u₂.1 χ)
    (h2₂ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u₂.2 χ) :
    energyInner p lam ℓ u₁ (opL p lam ℓ u₂) - energyInner p lam ℓ (opL p lam ℓ u₁) u₂ =
      Complex.I * (star (u₁.2 1) * u₂.2 1 + star (u₁.2 p.chiL) * u₂.2 p.chiL) := by
  have hint1 := intervalIntegrable_opL_cross p lam ℓ h1₁ h2₁ h2₂
    ((continuousOn_opL1 p hlam ℓ h1₂).add (continuousOn_opL2 p hlam h2₂))
  have hint2 := intervalIntegrable_opL_cross_symm p lam ℓ h2₁ h1₂ h2₂
    ((continuousOn_opL1 p hlam ℓ h1₁).add (continuousOn_opL2 p hlam h2₁))
  simp only [Pi.add_apply] at hint1 hint2
  rw [energyInner_def, energyInner_def]
  simp_rw [opL_fst, opL_snd]
  rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2]
  let G : ℝ → ℂ := fun x ↦ -Complex.I * (star (u₁.2 x) * ((p.metricP lam x : ℂ) * deriv u₂.1 x) +
    (p.metricP lam x : ℂ) * star (deriv u₁.1 x) * u₂.2 x +
    2 * (p.metricGamma x : ℂ) * star (u₁.2 x) * u₂.2 x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun χ hχ ↦ ?_) (hint1.sub hint2)]
  · simp [G, p.metricP_one, p.metricP_chiL, p.metricGamma_one, p.metricGamma_chiL]; ring
  · rw [Set.uIcc_of_le p.chiL_lt_one.le] at hχ
    have hg_d := (p.contDiff_metricGamma 1).contDiffAt (x := χ) |>.differentiableAt one_ne_zero
      |>.hasDerivAt
    have hdG : HasDerivAt (fun x ↦ 2 * (p.metricGamma x : ℂ))
        (2 * ((deriv p.metricGamma χ : ℝ) : ℂ)) χ := by
      simpa [hg_d.deriv] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt χ hg_d).const_mul 2
    have hL2 := ((hdG.mul ((h2₁ χ hχ).differentiableAt one_ne_zero).hasDerivAt.star).mul
      ((h2₂ χ hχ).differentiableAt one_ne_zero).hasDerivAt).const_mul (-Complex.I)
    have htot := ((hasDerivAt_opLZeroL2_bracket p lam (h1₁ χ hχ) (h2₁ χ hχ) (h1₂ χ hχ)
      (h2₂ χ hχ)).add hL2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
        show G x = _ by dsimp [G]; ring)
    refine htot.congr_deriv ?_
    have hw : (p.metricW lam χ : ℂ) ≠ 0 := by exact_mod_cast (p.metricW_pos_on_Icc hlam hχ).ne'
    have hd1 : deriv (fun x ↦ -Complex.I * u₁.2 x) χ = -Complex.I * deriv u₁.2 χ :=
      deriv_const_mul (-Complex.I) ((h2₁ χ hχ).differentiableAt one_ne_zero)
    have hd2 : deriv (fun x ↦ -Complex.I * u₂.2 x) χ = -Complex.I * deriv u₂.2 χ :=
      deriv_const_mul (-Complex.I) ((h2₂ χ hχ).differentiableAt one_ne_zero)
    simp only [opL1_apply, opL2_apply, hd1, hd2, Complex.star_def, map_neg, map_add, map_sub,
      map_mul, map_inv₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal, neg_neg, Pi.mul_apply]
    field_simp [hw]; ring

private lemma hasDerivAt_norm_sq_complex {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ‖g s‖ ^ 2) (2 * (star (g t) * g').re) t := by
  have hre : HasDerivAt (fun s ↦ Complex.reCLM (star (g s) * g s))
      (Complex.reCLM (star g' * g t + star (g t) * g')) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg.star.mul hg)
  have hfun : (fun s ↦ Complex.reCLM (star (g s) * g s)) = fun s ↦ ‖g s‖ ^ 2 := by
    ext s; rw [Complex.reCLM_apply, complex_star_mul_self, Complex.ofReal_re]
  rw [hfun] at hre
  convert hre using 1
  rw [Complex.reCLM_apply, Complex.add_re]
  have hconj : (star g' * g t).re = (star (g t) * g').re := by
    rw [← Complex.conj_re (star g' * g t), ← Complex.star_def, star_mul, star_star, mul_comm]
  linarith

private lemma contDiff_norm_sq_complex : ContDiff ℝ 1 (fun z : ℂ ↦ ‖z‖ ^ 2) := by
  have hfun : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z ↦ Complex.reCLM z ^ 2 + Complex.imCLM z ^ 2 := by
    ext z; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two, pow_two]; rfl
  rw [hfun]; fun_prop

private lemma contDiffAt_deriv_snd {U : ℝ × ℝ → ℂ} {τ χ : ℝ} (hU : ContDiffAt ℝ 2 U (τ, χ)) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ deriv (fun y ↦ U (q.1, y)) q.2) (τ, χ) := by
  have h_ev : ∀ᶠ q in 𝓝 (τ, χ), DifferentiableAt ℝ U q :=
    (hU.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun y ↦ U (q.1, y)) q.2) =ᶠ[𝓝 (τ, χ)]
      fun q ↦ fderiv ℝ U q ((0 : ℝ), (1 : ℝ)) := by
    refine h_ev.mono fun q hq ↦ ?_
    have hc := hq.hasFDerivAt.comp q.2
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2))
    simpa [Function.comp_def] using hc.hasDerivAt.deriv
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  exact ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt).comp (τ, χ)
    (hU.fderiv_right (m := 1) (by norm_num))

private lemma schwarz_mixed_deriv {U : ℝ × ℝ → ℂ} {τ₀ χ : ℝ} (hU : ContDiffAt ℝ 2 U (τ₀, χ)) :
    deriv (fun t ↦ deriv (fun y ↦ U (t, y)) χ) τ₀ =
      deriv (fun x ↦ deriv (fun t ↦ U (t, x)) τ₀) χ := by
  have h_ev : ∀ᶠ q in 𝓝 (τ₀, χ), DifferentiableAt ℝ U q :=
    (hU.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero
  have h_fd : DifferentiableAt ℝ (fderiv ℝ U) (τ₀, χ) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ht_eq : (fun t ↦ deriv (fun y ↦ U (t, y)) χ) =ᶠ[𝓝 τ₀]
      fun t ↦ fderiv ℝ U (t, χ) (0, 1) := by
    refine (continuousAt_id.prodMk continuousAt_const |>.eventually h_ev).mono fun t ht ↦ ?_
    have hc := ht.hasFDerivAt.comp χ
      ((hasFDerivAt_const (𝕜 := ℝ) t χ).prodMk (hasFDerivAt_id (𝕜 := ℝ) χ))
    simpa [Function.comp_def] using hc.hasDerivAt.deriv
  have hx_eq : (fun x ↦ deriv (fun t ↦ U (t, x)) τ₀) =ᶠ[𝓝 χ]
      fun x ↦ fderiv ℝ U (τ₀, x) (1, 0) := by
    refine (continuousAt_const.prodMk continuousAt_id |>.eventually h_ev).mono fun x hx ↦ ?_
    have hc := hx.hasFDerivAt.comp τ₀
      ((hasFDerivAt_id (𝕜 := ℝ) τ₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) x τ₀))
    simpa [Function.comp_def] using hc.hasDerivAt.deriv
  have hdt : HasDerivAt (fun t ↦ fderiv ℝ U (t, χ) (0, 1))
      (fderiv ℝ (fderiv ℝ U) (τ₀, χ) (1, 0) (0, 1)) τ₀ := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt).comp τ₀
      (h_fd.hasFDerivAt.comp τ₀ ((hasFDerivAt_id (𝕜 := ℝ) τ₀).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) χ τ₀)))
    simpa [Function.comp_def] using h1.hasDerivAt
  have hdx : HasDerivAt (fun x ↦ fderiv ℝ U (τ₀, x) (1, 0))
      (fderiv ℝ (fderiv ℝ U) (τ₀, χ) (0, 1) (1, 0)) χ := by
    have h2 := ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt).comp χ
      (h_fd.hasFDerivAt.comp χ ((hasFDerivAt_const (𝕜 := ℝ) τ₀ χ).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) χ)))
    simpa [Function.comp_def] using h2.hasDerivAt
  rw [ht_eq.deriv_eq, hdt.deriv, (hU.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1),
    ← hdx.deriv, ← hx_eq.deriv_eq]

/-- Energy dissipation law: if `u(τ)` solves `u_{,τ} = i L u` at `τ₀`, the time derivative of
`energyNormSq p lam ℓ (u τ)` equals `-(‖(u τ₀).2 1‖ ^ 2 + ‖(u τ₀).2 χ_Λ‖ ^ 2)`. -/
theorem energyNormSq_dissipation_eq (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) (ℓ : ℕ)
    {u : ℝ → (ℝ → ℂ) × (ℝ → ℂ)} {τ₀ : ℝ}
    (hu1 : ∀ τ, ∀ χ ∈ Set.Icc p.chiL 1,
      ContDiffAt ℝ 2 (Function.uncurry fun t x ↦ (u t).1 x) (τ, χ))
    (hu2 : ∀ τ, ∀ χ ∈ Set.Icc p.chiL 1,
      ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ (u t).2 x) (τ, χ))
    (hpde1 : ∀ χ ∈ Set.Icc p.chiL 1,
      deriv (fun t ↦ (u t).1 χ) τ₀ = Complex.I * (opL p lam ℓ (u τ₀)).1 χ)
    (hpde2 : ∀ χ ∈ Set.Icc p.chiL 1,
      deriv (fun t ↦ (u t).2 χ) τ₀ = Complex.I * (opL p lam ℓ (u τ₀)).2 χ) :
    deriv (fun τ ↦ energyNormSq p lam ℓ (u τ)) τ₀ =
      -(‖(u τ₀).2 1‖ ^ 2 + ‖(u τ₀).2 p.chiL‖ ^ 2) := by
  let U₁ : ℝ × ℝ → ℂ := Function.uncurry fun t x ↦ (u t).1 x
  let f : ℝ → ℝ → ℝ := fun t χ ↦ p.metricW lam χ * ‖(u t).2 χ‖ ^ 2 +
    p.metricP lam χ * ‖deriv (u t).1 χ‖ ^ 2 + potentialQ p lam ℓ χ * ‖(u t).1 χ‖ ^ 2
  have hf_at : ∀ τ, ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 f.uncurry (τ, χ) := fun τ χ hχ ↦ by
    have hw := ((p.contDiff_metricW lam 1).contDiffAt (x := χ)).comp (τ, χ) contDiffAt_snd
    have hp := ((p.contDiff_metricP lam 1).contDiffAt (x := χ)).comp (τ, χ) contDiffAt_snd
    have hq := (contDiffAt_potentialQ p lam ℓ 1
      (lt_of_lt_of_le p.chiL_pos hχ.1).ne').comp (τ, χ) contDiffAt_snd
    have h1 := contDiff_norm_sq_complex.contDiffAt.comp (τ, χ) ((hu1 τ χ hχ).of_le (by simp))
    have h2 := contDiff_norm_sq_complex.contDiffAt.comp (τ, χ) (hu2 τ χ hχ)
    have h1' := contDiff_norm_sq_complex.contDiffAt.comp (τ, χ) (contDiffAt_deriv_snd (hu1 τ χ hχ))
    exact ((hw.mul h2).add (hp.mul h1')).add (hq.mul h1)
  have hf_cd : ContDiffOn ℝ 1 f.uncurry (Set.univ ×ˢ [[p.chiL, 1]]) := fun ⟨τ, χ⟩ hmem ↦ by
    rw [Set.uIcc_of_le p.chiL_lt_one.le] at hmem; exact (hf_at τ χ hmem.2).contDiffWithinAt
  have hint_fd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := MeasureTheory.volume) (x₀ := τ₀) (a := p.chiL) (b := 1) Filter.univ_mem hf_cd
  have h_cont_fd : ContinuousOn (fun χ ↦ fderiv ℝ (fun t ↦ f t χ) τ₀) (Set.Icc p.chiL 1) := by
    have h_eq : Set.EqOn (fun χ ↦ fderiv ℝ (fun t ↦ f t χ) τ₀)
        (fun χ ↦ (fderiv ℝ f.uncurry (τ₀, χ)).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0))
        (Set.Icc p.chiL 1) := fun χ hχ ↦ by
      have hd : DifferentiableAt ℝ f.uncurry (τ₀, χ) := (hf_at τ₀ χ hχ).differentiableAt one_ne_zero
      exact (hd.hasFDerivAt.comp τ₀ ((hasFDerivAt_id (𝕜 := ℝ) τ₀).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) χ τ₀))).fderiv
    have hc : ContinuousOn (fun χ ↦ fderiv ℝ f.uncurry (τ₀, χ)) (Set.Icc p.chiL 1) := fun χ hχ ↦
      (((hf_at τ₀ χ hχ).fderiv_right (m := 0) (by simp)).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    exact (hc.clm_comp continuousOn_const).congr h_eq
  have h_int_deriv : HasDerivAt (fun t ↦ ∫ χ in p.chiL..1, f t χ)
      (∫ χ in p.chiL..1, deriv (fun t ↦ f t χ) τ₀) τ₀ := by
    have h_app := ContinuousLinearMap.intervalIntegral_apply (μ := MeasureTheory.volume)
      (h_cont_fd.intervalIntegrable_of_Icc p.chiL_lt_one.le) (1 : ℝ)
    simpa [h_app] using hint_fd.hasDerivAt
  have h1₀ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 2 (u τ₀).1 χ := fun χ hχ ↦
    (hu1 τ₀ χ hχ).comp χ (contDiffAt_const.prodMk contDiffAt_id)
  have h2₀ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 (u τ₀).2 χ := fun χ hχ ↦
    (hu2 τ₀ χ hχ).comp χ (contDiffAt_const.prodMk contDiffAt_id)
  let H : ℝ → ℂ := fun χ ↦
    (p.metricW lam χ : ℂ) * star ((u τ₀).2 χ) * (Complex.I * (opL p lam ℓ (u τ₀)).2 χ) +
    (p.metricP lam χ : ℂ) * star (deriv (u τ₀).1 χ) *
      deriv (fun x ↦ Complex.I * (opL p lam ℓ (u τ₀)).1 x) χ +
    (potentialQ p lam ℓ χ : ℂ) * star ((u τ₀).1 χ) * (Complex.I * (opL p lam ℓ (u τ₀)).1 χ)
  have hH_int : IntervalIntegrable H MeasureTheory.volume p.chiL 1 :=
    intervalIntegrable_energyIntegrand p lam ℓ (u := u τ₀) (v := Complex.I • opL p lam ℓ (u τ₀))
      (continuousOn_of_contDiffAt fun χ hχ ↦ (h1₀ χ hχ).of_le (by simp))
      (continuousOn_deriv_of_contDiffAt fun χ hχ ↦ (h1₀ χ hχ).of_le (by simp))
      (continuousOn_of_contDiffAt h2₀)
      (continuousOn_const.mul (continuousOn_const.mul (continuousOn_of_contDiffAt h2₀)))
      (continuousOn_deriv_of_contDiffAt fun χ hχ ↦
        contDiffAt_const.mul (contDiffAt_const.mul (h2₀ χ hχ)))
      (continuousOn_const.mul (continuousOn_const.mul
        ((continuousOn_opL1 p hlam ℓ h1₀).add (continuousOn_opL2 p hlam h2₀))))
  have h_re_int : (1 / 2 : ℝ) * ∫ χ in p.chiL..1, deriv (fun t ↦ f t χ) τ₀ =
      (∫ χ in p.chiL..1, H χ).re := by
    rw [← RCLike.re_eq_complex_re, ← intervalIntegral.intervalIntegral_re hH_int,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le p.chiL_lt_one.le fun χ hχ ↦ ?_
    have hχ_icc := Set.Ioo_subset_Icc_self hχ
    have hd1 : HasDerivAt (fun t ↦ (u t).1 χ) (Complex.I * (opL p lam ℓ (u τ₀)).1 χ) τ₀ := by
      rw [← hpde1 χ hχ_icc]
      exact ((((hu1 τ₀ χ hχ_icc).differentiableAt two_ne_zero).hasFDerivAt.comp τ₀
        ((hasFDerivAt_id (𝕜 := ℝ) τ₀).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) χ τ₀))).hasDerivAt).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun t ↦ (u t).2 χ) (Complex.I * (opL p lam ℓ (u τ₀)).2 χ) τ₀ := by
      rw [← hpde2 χ hχ_icc]
      exact ((((hu2 τ₀ χ hχ_icc).differentiableAt one_ne_zero).hasFDerivAt.comp τ₀
        ((hasFDerivAt_id (𝕜 := ℝ) τ₀).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) χ τ₀))).hasDerivAt).differentiableAt.hasDerivAt
    have hd1' : HasDerivAt (fun t ↦ deriv (u t).1 χ)
        (deriv (fun x ↦ Complex.I * (opL p lam ℓ (u τ₀)).1 x) χ) τ₀ := by
      have hpde_ev : (fun x ↦ deriv (fun t ↦ U₁ (t, x)) τ₀) =ᶠ[𝓝 χ]
          fun x ↦ Complex.I * (opL p lam ℓ (u τ₀)).1 x :=
        Filter.Eventually.mono (Ioo_mem_nhds hχ.1 hχ.2) fun x hx ↦
          hpde1 x (Set.Ioo_subset_Icc_self hx)
      rw [← hpde_ev.deriv_eq, ← schwarz_mixed_deriv (hu1 τ₀ χ hχ_icc)]
      exact ((((contDiffAt_deriv_snd (hu1 τ₀ χ hχ_icc)).differentiableAt
        one_ne_zero).hasFDerivAt.comp τ₀ ((hasFDerivAt_id (𝕜 := ℝ) τ₀).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) χ τ₀))).hasDerivAt).differentiableAt.hasDerivAt
    have hft := (((hasDerivAt_norm_sq_complex hd2).const_mul (p.metricW lam χ)).add
      ((hasDerivAt_norm_sq_complex hd1').const_mul (p.metricP lam χ))).add
      ((hasDerivAt_norm_sq_complex hd1).const_mul (potentialQ p lam ℓ χ))
    rw [show (deriv (fun t ↦ f t χ) τ₀) = _ from hft.deriv]
    simp [H, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h_inner_eq : ∫ χ in p.chiL..1, H χ =
      2 * energyInner p lam ℓ (u τ₀) (Complex.I • opL p lam ℓ (u τ₀)) := by
    rw [energyInner_def, ← mul_assoc, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_mul]
    simp only [H, Prod.smul_fst, Prod.smul_snd, Pi.smul_def, smul_eq_mul]
  have hL_cont : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 (opL p lam ℓ (u τ₀)).1 χ := fun χ hχ ↦
    contDiffAt_const.mul (h2₀ χ hχ)
  simp_rw [energyNormSq_def]
  rw [(h_int_deriv.const_mul (1 / 2 : ℝ)).deriv, h_re_int, h_inner_eq,
    energyInner_smul_right p lam ℓ Complex.I hL_cont]
  set z : ℂ := energyInner p lam ℓ (u τ₀) (opL p lam ℓ (u τ₀))
  have hsub := energyInner_opL_sub p hlam ℓ h1₀ h2₀ h1₀ h2₀
  have hstar : star z = energyInner p lam ℓ (opL p lam ℓ (u τ₀)) (u τ₀) :=
    energyInner_conj_symm p lam ℓ (u τ₀) (opL p lam ℓ (u τ₀))
  have him : z - star z = 2 * (z.im : ℂ) * Complex.I := by
    rw [Complex.star_def, Complex.sub_conj z]; push_cast; ring
  rw [← hstar, him, complex_star_mul_self, complex_star_mul_self] at hsub
  have him_eq : 2 * z.im = ‖(u τ₀).2 1‖ ^ 2 + ‖(u τ₀).2 p.chiL‖ ^ 2 := by
    simpa [← Complex.ofReal_pow] using congrArg Complex.im hsub
  have hre_eq : (2 * (Complex.I * z)).re = -2 * z.im := by simp [Complex.mul_re]
  rw [hre_eq, ← him_eq]; ring

/-- Non-positivity of the time derivative of `energyNormSq` along smooth solutions of
`u_{,τ} = i L u`. -/
theorem energyNormSq_dissipation_nonpos (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) (ℓ : ℕ)
    {u : ℝ → (ℝ → ℂ) × (ℝ → ℂ)} {τ₀ : ℝ}
    (hu1 : ∀ τ, ∀ χ ∈ Set.Icc p.chiL 1,
      ContDiffAt ℝ 2 (Function.uncurry fun t x ↦ (u t).1 x) (τ, χ))
    (hu2 : ∀ τ, ∀ χ ∈ Set.Icc p.chiL 1,
      ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ (u t).2 x) (τ, χ))
    (hpde1 : ∀ χ ∈ Set.Icc p.chiL 1,
      deriv (fun t ↦ (u t).1 χ) τ₀ = Complex.I * (opL p lam ℓ (u τ₀)).1 χ)
    (hpde2 : ∀ χ ∈ Set.Icc p.chiL 1,
      deriv (fun t ↦ (u t).2 χ) τ₀ = Complex.I * (opL p lam ℓ (u τ₀)).2 χ) :
    deriv (fun τ ↦ energyNormSq p lam ℓ (u τ)) τ₀ ≤ 0 := by
  rw [energyNormSq_dissipation_eq p hlam ℓ hu1 hu2 hpde1 hpde2]
  have : 0 ≤ ‖(u τ₀).2 1‖ ^ 2 + ‖(u τ₀).2 p.chiL‖ ^ 2 := by positivity
  linarith

/-! ## Non-Vacuity Checks on `rndsSample` -/

private lemma contDiffAt_opL1 (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) (ℓ : ℕ)
    {ψ : ℝ → ℂ} {χ : ℝ} (hχ : χ ∈ Set.Icc p.chiL 1) (hψ : ContDiffAt ℝ 3 ψ χ) :
    ContDiffAt ℝ 1 (opL1 p lam ℓ ψ) χ := by
  have hw_ne : (p.metricW lam χ : ℂ) ≠ 0 := by exact_mod_cast (p.metricW_pos_on_Icc hlam hχ).ne'
  have hw_inv := (contDiffAt_ofReal_complex (p.metricW lam)
    (p.contDiff_metricW lam 1).contDiffAt (χ := χ)).inv hw_ne
  have hdp := contDiffAt_deriv_of_ge (m := 1) ((contDiffAt_ofReal_complex (p.metricP lam)
    (p.contDiff_metricP lam 2).contDiffAt (χ := χ)).mul (contDiffAt_deriv_of_ge (m := 2) hψ))
  have hq := contDiffAt_ofReal_complex (potentialQ p lam ℓ)
    (contDiffAt_potentialQ p lam ℓ 1 (lt_of_lt_of_le p.chiL_pos hχ.1).ne')
  exact hw_inv.mul (hdp.sub (hq.mul (hψ.of_le (by simp))))

private lemma contDiffAt_opL2 (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    {φ : ℝ → ℂ} {χ : ℝ} (hχ : χ ∈ Set.Icc p.chiL 1) (hφ : ContDiffAt ℝ 2 φ χ) :
    ContDiffAt ℝ 1 (opL2 p lam φ) χ := by
  have hw_ne : (p.metricW lam χ : ℂ) ≠ 0 := by exact_mod_cast (p.metricW_pos_on_Icc hlam hχ).ne'
  have hw_inv := (contDiffAt_ofReal_complex (p.metricW lam)
    (p.contDiff_metricW lam 1).contDiffAt (χ := χ)).inv hw_ne
  have hg := contDiffAt_ofReal_complex p.metricGamma
    (p.contDiff_metricGamma 1).contDiffAt (χ := χ)
  have hdg := contDiffAt_ofReal_complex (deriv p.metricGamma)
    (contDiffAt_deriv_of_ge (m := 1) (p.contDiff_metricGamma 2).contDiffAt (χ := χ))
  exact hw_inv.mul (((contDiffAt_const.mul hg).mul (contDiffAt_deriv_of_ge (m := 1) hφ)).add
    (hdg.mul (hφ.of_le (by simp))))

/-- Concrete non-vacuity check: on `rndsSample` with `λ = 1`, `ℓ = 1`, the smooth wave pair
`(χ, χ)` has strictly positive energy norm. -/
theorem rndsSample_energyNormSq_pos :
    let u₀ : (ℝ → ℂ) × (ℝ → ℂ) := (fun χ ↦ (χ : ℂ), fun χ ↦ (χ : ℂ))
    0 < energyNormSq rndsSample 1 1 u₀ := by
  intro u₀
  refine lt_of_le_of_ne (energyNormSq_nonneg_of_ell_pos rndsSample one_pos (le_refl 1) u₀)
    (Ne.symm fun hz ↦ ?_)
  have hc : ContinuousOn u₀.1 (Set.Icc rndsSample.chiL 1) :=
    Complex.continuous_ofReal.continuousOn
  have hc' : ContinuousOn (deriv u₀.1) (Set.Icc rndsSample.chiL 1) := by
    rw [show deriv u₀.1 = fun _ ↦ (1 : ℂ) from by ext x; exact Complex.ofRealCLM.hasDerivAt.deriv]
    exact continuousOn_const
  have h1 := ((energyNormSq_eq_zero_iff_of_ell_pos rndsSample one_pos (le_refl 1) hc hc' hc).mp hz
    1 ⟨rndsSample.chiL_lt_one.le, le_rfl⟩).1
  simp [u₀] at h1

/-- Concrete non-vacuity check: on `rndsSample` with `λ = 1`, `ℓ = 1`, the linearized evolution
trajectory through `(χ, χ)` experiences strictly negative energy dissipation at `τ₀ = 0`. -/
theorem rndsSample_energyNormSq_dissipation_neg :
    let u₀ : (ℝ → ℂ) × (ℝ → ℂ) := (fun χ ↦ (χ : ℂ), fun χ ↦ (χ : ℂ))
    let u : ℝ → (ℝ → ℂ) × (ℝ → ℂ) := fun τ ↦
      (fun χ ↦ u₀.1 χ + (τ : ℂ) * (Complex.I * (opL rndsSample 1 1 u₀).1 χ),
       fun χ ↦ u₀.2 χ + (τ : ℂ) * (Complex.I * (opL rndsSample 1 1 u₀).2 χ))
    deriv (fun τ ↦ energyNormSq rndsSample 1 1 (u τ)) 0 < 0 := by
  intro u₀ u
  have hu1 : ∀ τ, ∀ χ ∈ Set.Icc rndsSample.chiL 1,
      ContDiffAt ℝ 2 (Function.uncurry fun t x ↦ (u t).1 x) (τ, χ) := fun τ χ _ ↦ by
    have hfun : (Function.uncurry fun t x ↦ (u t).1 x) =
        fun q : ℝ × ℝ ↦ (q.2 : ℂ) + (q.1 : ℂ) * (q.2 : ℂ) := by
      ext ⟨t, x⟩; simp [u, u₀, opL_fst, ← mul_assoc]
    rw [hfun]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp (τ, χ) contDiffAt_snd).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp (τ, χ) contDiffAt_fst).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp (τ, χ) contDiffAt_snd))
  have hu2 : ∀ τ, ∀ χ ∈ Set.Icc rndsSample.chiL 1,
      ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ (u t).2 x) (τ, χ) := fun τ χ hχ ↦ by
    have hL2 : ContDiffAt ℝ 1 (opL rndsSample 1 1 u₀).2 χ := by
      rw [opL_snd]
      exact contDiffAt_const.mul ((contDiffAt_opL1 rndsSample one_pos 1 hχ
        Complex.ofRealCLM.contDiff.contDiffAt).add
        (contDiffAt_opL2 rndsSample one_pos hχ Complex.ofRealCLM.contDiff.contDiffAt))
    have hI : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ Complex.I * (opL rndsSample 1 1 u₀).2 q.2)
        (τ, χ) :=
      contDiffAt_const.mul (hL2.comp (τ, χ) (contDiff_snd.contDiffAt (x := (τ, χ))))
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp (τ, χ) contDiffAt_snd).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp (τ, χ) contDiffAt_fst).mul hI)
  have hpde1 : ∀ χ ∈ Set.Icc rndsSample.chiL 1,
      deriv (fun t ↦ (u t).1 χ) 0 = Complex.I * (opL rndsSample 1 1 (u 0)).1 χ := fun χ _ ↦ by
    have h0 : u 0 = u₀ := by ext x <;> simp [u]
    let b := Complex.I * (opL rndsSample 1 1 u₀).1 χ
    rw [h0]
    have hd : HasDerivAt (fun t : ℝ ↦ u₀.1 χ + (t : ℂ) * b) b 0 := by
      simpa only [zero_add, one_mul, Complex.ofRealCLM_apply, Complex.ofReal_one] using
        (hasDerivAt_const (0 : ℝ) (u₀.1 χ)).fun_add (Complex.ofRealCLM.hasDerivAt.mul_const b)
    exact hd.deriv
  have hpde2 : ∀ χ ∈ Set.Icc rndsSample.chiL 1,
      deriv (fun t ↦ (u t).2 χ) 0 = Complex.I * (opL rndsSample 1 1 (u 0)).2 χ := fun χ _ ↦ by
    have h0 : u 0 = u₀ := by ext x <;> simp [u]
    let b := Complex.I * (opL rndsSample 1 1 u₀).2 χ
    rw [h0]
    have hd : HasDerivAt (fun t : ℝ ↦ u₀.2 χ + (t : ℂ) * b) b 0 := by
      simpa only [zero_add, one_mul, Complex.ofRealCLM_apply, Complex.ofReal_one] using
        (hasDerivAt_const (0 : ℝ) (u₀.2 χ)).fun_add (Complex.ofRealCLM.hasDerivAt.mul_const b)
    exact hd.deriv
  rw [energyNormSq_dissipation_eq rndsSample one_pos 1 hu1 hu2 hpde1 hpde2]
  have hu0 : (u 0).2 1 = 1 := by simp [u, u₀]
  rw [hu0]
  have hsq : 0 ≤ ‖(u 0).2 rndsSample.chiL‖ ^ 2 := sq_nonneg _
  norm_num; linarith

/-- Concrete disproof of the sesquilinear expression in `energy norm scalar`
(`dS_pseudospectrum.tex`) on `rndsSample` (`λ = 1`, `ℓ = 1`): swapping `ϕ_u^* ϕ_v` to
`ϕ_v^* ϕ_u` yields a non-real value for `((0, 1), (0, i))`, disagrees with `energyInner`, and
fails both linearity in the second argument and conjugate-linearity in the first argument. -/
theorem energyInner_paper_sesq_false :
    let p := rndsSample
    let paperInner : (ℝ → ℂ) × (ℝ → ℂ) → (ℝ → ℂ) × (ℝ → ℂ) → ℂ := fun u v ↦
      (1 / 2 : ℂ) * ∫ χ in p.chiL..1,
        ((p.metricW 1 χ : ℂ) * star (v.2 χ) * u.2 χ +
         (p.metricP 1 χ : ℂ) * star (deriv u.1 χ) * deriv v.1 χ +
         (potentialQ p 1 1 χ : ℂ) * star (u.1 χ) * v.1 χ)
    let u₁ : (ℝ → ℂ) × (ℝ → ℂ) := (fun _ ↦ 0, fun _ ↦ 1)
    let v₁ : (ℝ → ℂ) × (ℝ → ℂ) := (fun _ ↦ 0, fun _ ↦ Complex.I)
    let u₂ : (ℝ → ℂ) × (ℝ → ℂ) := (fun _ ↦ 1, fun _ ↦ 1)
    let v₂ : (ℝ → ℂ) × (ℝ → ℂ) := (fun _ ↦ 1, fun _ ↦ 1)
    (paperInner u₁ v₁).im ≠ 0 ∧
      paperInner u₁ v₁ ≠ energyInner p 1 1 u₁ v₁ ∧
      paperInner u₂ (Complex.I • v₂) ≠ Complex.I * paperInner u₂ v₂ ∧
      paperInner (Complex.I • u₂) v₂ ≠ (-Complex.I) * paperInner u₂ v₂ := by
  intro p paperInner u₁ v₁ u₂ v₂
  let W : ℝ := ∫ χ in p.chiL..1, p.metricW 1 χ
  let Q : ℝ := ∫ χ in p.chiL..1, potentialQ p 1 1 χ
  have hw_cont : ContinuousOn (p.metricW 1) (Set.Icc p.chiL 1) :=
    (p.contDiff_metricW 1 0).continuous.continuousOn
  have hW_pos : 0 < W := intervalIntegral.integral_pos p.chiL_lt_one hw_cont
    (fun χ hx ↦ (p.metricW_pos_on_Icc one_pos ⟨hx.1.le, hx.2⟩).le)
    ⟨1, ⟨p.chiL_lt_one.le, le_rfl⟩, p.metricW_pos_on_Icc one_pos ⟨p.chiL_lt_one.le, le_rfl⟩⟩
  have hw_int : IntervalIntegrable (fun χ ↦ (p.metricW 1 χ : ℂ)) MeasureTheory.volume p.chiL 1 :=
    (Complex.continuous_ofReal.comp_continuousOn hw_cont).intervalIntegrable_of_Icc
      p.chiL_lt_one.le
  have hq_int : IntervalIntegrable (fun χ ↦ (potentialQ p 1 1 χ : ℂ))
      MeasureTheory.volume p.chiL 1 :=
    (Complex.continuous_ofReal.comp_continuousOn
      (potentialQ_continuousOn_Icc p 1 1)).intervalIntegrable_of_Icc p.chiL_lt_one.le
  have hd0 : deriv (fun _ : ℝ ↦ (0 : ℂ)) = 0 := by ext x; simp
  have hd1 : ∀ x, deriv (fun _ : ℝ ↦ (1 : ℂ)) x = 0 := fun x ↦ by simp
  have hdI : ∀ x, deriv (Complex.I • fun _ : ℝ ↦ (1 : ℂ)) x = 0 := fun x ↦ by
    change deriv (fun _ : ℝ ↦ Complex.I * 1) x = 0; simp
  have hp₁ : paperInner u₁ v₁ = (1 / 2 : ℂ) * (-Complex.I * (W : ℂ)) := by
    have hfun : (fun χ ↦ (p.metricW 1 χ : ℂ) * star (v₁.2 χ) * u₁.2 χ +
        (p.metricP 1 χ : ℂ) * star (deriv u₁.1 χ) * deriv v₁.1 χ +
        (potentialQ p 1 1 χ : ℂ) * star (u₁.1 χ) * v₁.1 χ) =
        fun χ ↦ -Complex.I * (p.metricW 1 χ : ℂ) := by
      ext χ; simp [u₁, v₁, hd0]; ring
    dsimp only [paperInner]
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have he₁ : energyInner p 1 1 u₁ v₁ = (1 / 2 : ℂ) * (Complex.I * (W : ℂ)) := by
    have hfun : (fun χ ↦ (p.metricW 1 χ : ℂ) * star (u₁.2 χ) * v₁.2 χ +
        (p.metricP 1 χ : ℂ) * star (deriv u₁.1 χ) * deriv v₁.1 χ +
        (potentialQ p 1 1 χ : ℂ) * star (u₁.1 χ) * v₁.1 χ) =
        fun χ ↦ Complex.I * (p.metricW 1 χ : ℂ) := by
      ext χ; simp [u₁, v₁, hd0]; ring
    rw [energyInner_def, hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  have hp₂ : paperInner u₂ v₂ = (1 / 2 : ℂ) * ((W : ℂ) + (Q : ℂ)) := by
    have hfun : (fun χ ↦ (p.metricW 1 χ : ℂ) * star (v₂.2 χ) * u₂.2 χ +
        (p.metricP 1 χ : ℂ) * star (deriv u₂.1 χ) * deriv v₂.1 χ +
        (potentialQ p 1 1 χ : ℂ) * star (u₂.1 χ) * v₂.1 χ) =
        fun χ ↦ (p.metricW 1 χ : ℂ) + (potentialQ p 1 1 χ : ℂ) := by
      ext χ
      simp only [u₂, v₂, hd1, star_one, star_zero, mul_zero, add_zero, mul_one]
    dsimp only [paperInner]
    rw [hfun, intervalIntegral.integral_add hw_int hq_int,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hp₂_r : paperInner u₂ (Complex.I • v₂) =
      (1 / 2 : ℂ) * (-Complex.I * (W : ℂ) + Complex.I * (Q : ℂ)) := by
    have hfun : (fun χ ↦ (p.metricW 1 χ : ℂ) * star ((Complex.I • v₂).2 χ) * u₂.2 χ +
        (p.metricP 1 χ : ℂ) * star (deriv u₂.1 χ) * deriv (Complex.I • v₂).1 χ +
        (potentialQ p 1 1 χ : ℂ) * star (u₂.1 χ) * (Complex.I • v₂).1 χ) =
        fun χ ↦ -Complex.I * (p.metricW 1 χ : ℂ) + Complex.I * (potentialQ p 1 1 χ : ℂ) := by
      ext χ
      simp only [u₂, v₂, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hd1, hdI,
        star_zero, mul_zero, add_zero, mul_one, star_one, Complex.star_def, Complex.conj_I]
      ring
    dsimp only [paperInner]
    rw [hfun, intervalIntegral.integral_add (hw_int.const_mul _) (hq_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hp₂_l : paperInner (Complex.I • u₂) v₂ =
      (1 / 2 : ℂ) * (Complex.I * (W : ℂ) + (-Complex.I) * (Q : ℂ)) := by
    have hfun : (fun χ ↦ (p.metricW 1 χ : ℂ) * star (v₂.2 χ) * (Complex.I • u₂).2 χ +
        (p.metricP 1 χ : ℂ) * star (deriv (Complex.I • u₂).1 χ) * deriv v₂.1 χ +
        (potentialQ p 1 1 χ : ℂ) * star ((Complex.I • u₂).1 χ) * v₂.1 χ) =
        fun χ ↦ Complex.I * (p.metricW 1 χ : ℂ) + (-Complex.I) * (potentialQ p 1 1 χ : ℂ) := by
      ext χ
      simp only [u₂, v₂, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hd1, hdI,
        star_zero, mul_zero, add_zero, mul_one, star_one, Complex.star_def, Complex.conj_I]
      ring
    dsimp only [paperInner]
    rw [hfun, intervalIntegral.integral_add (hw_int.const_mul _) (hq_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp₁]; simp; linarith
  · intro h; rw [hp₁, he₁] at h
    have him := congrArg Complex.im h
    simp at him; linarith
  · intro h; rw [hp₂_r, hp₂] at h
    have him := congrArg Complex.im h
    simp at him; linarith
  · intro h; rw [hp₂_l, hp₂] at h
    have him := congrArg Complex.im h
    simp at him; linarith

/-- Concrete disproof of the unscaled perturbation formula in `perturbed potential normalisation`
(`dS_pseudospectrum.tex`) on `rndsSample` (`λ = 1`, `ℓ = 1`, `δq = 1`, `u = (1, 0)`) at
`χ = 1/2`: shifting `q ↦ q + δq` in `opL` does not equal `opL + potentialPertOp` because
`opL_potential_pert_eq` carries the `-i` prefactor from `opL`. -/
theorem opL_potential_pert_naive_ne :
    let p := rndsSample
    let δq : ℝ → ℂ := fun _ ↦ 1
    let u : (ℝ → ℂ) × (ℝ → ℂ) := (fun _ ↦ 1, fun _ ↦ 0)
    let opLShifted : (ℝ → ℂ) × (ℝ → ℂ) :=
      (fun χ ↦ -Complex.I * u.2 χ, fun χ ↦ -Complex.I * ((p.metricW 1 χ : ℂ)⁻¹ *
        (deriv (fun x ↦ (p.metricP 1 x : ℂ) * deriv u.1 x) χ -
          ((potentialQ p 1 1 χ : ℂ) + δq χ) * u.1 χ) + opL2 p 1 u.2 χ))
    opLShifted.2 (1 / 2) ≠ (opL p 1 1 u + potentialPertOp p 1 δq u).2 (1 / 2) ∧
      opLShifted ≠ opL p 1 1 u + potentialPertOp p 1 δq u := by
  intro p δq u opLShifted
  have hχ : (1 / 2 : ℝ) ∈ Set.Icc p.chiL 1 := by
    rw [SubextremalRNdS.chiL_def]
    simp only [p, rndsSample_rh, rndsSample_rL]
    constructor <;> norm_num
  have hw_ne : (p.metricW 1 (1 / 2) : ℂ) ≠ 0 := by
    exact_mod_cast (p.metricW_pos_on_Icc one_pos hχ).ne'
  have hne : opLShifted.2 (1 / 2) ≠ (opL p 1 1 u + potentialPertOp p 1 δq u).2 (1 / 2) := by
    have heq := congrArg (fun f : (ℝ → ℂ) × (ℝ → ℂ) ↦ f.2 (1 / 2))
      (opL_potential_pert_eq p 1 1 δq u)
    change opLShifted.2 (1 / 2) =
      (opL p 1 1 u + (-Complex.I) • potentialPertOp p 1 δq u).2 (1 / 2) at heq
    intro h
    rw [heq] at h
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    have hdiff := add_left_cancel h
    have hp_val : (potentialPertOp p 1 δq u).2 (1 / 2) = -(p.metricW 1 (1 / 2) : ℂ)⁻¹ := by
      simp [potentialPertOp_snd, δq, u]
    rw [hp_val] at hdiff
    have hI : -Complex.I = 1 := by
      apply mul_right_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hw_ne))
      simpa [one_mul] using hdiff
    have him := congrArg Complex.im hI
    norm_num at him
  exact ⟨hne, fun h ↦ hne (congrArg (fun f ↦ f.2 (1 / 2)) h)⟩

end Papers.arxiv_2312_11630
