module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, "Existence of Traveling in
   a Nicholson Blowfies Model with Delayed Diffusion Term", arXiv:2304.04847,
   https://arxiv.org/abs/2304.04847v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04847.Defs
public import Papers.arxiv_2304_04847.GreenZero
public import Papers.arxiv_2304_04847.GreenFunction
public import Papers.arxiv_2304_04847.PerronInversion

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Nicholson Perron Operator, Lemma 3.4, and Monotone Iteration (Theorem 3.5)

Formalizes the delayed Nicholson Perron operator `nicholsonPerron` (`Eq. (Solution)`), its
`[0, U_e]` invariance and monotonicity properties, **Lemma 3.4** mapping quasi-upper/quasi-lower
solutions to `BC²` upper/lower solutions, and **Theorem 3.5** establishing convergence of the
monotone iteration scheme to a `BC²` monotone traveling wave `IsTravelingWave` (`arXiv:2304.04847`).

## Main declarations

- `nicholsonPerron`: Perron integral operator `F(φ) = G(·, r₁) * H(φ)` for Eq. `(Wave1)`.
- `nicholsonPerron_isBC2_and_ode`, `nicholsonPerron_bounds`, `nicholsonPerron_mono`,
  `nicholsonPerron_monotone_in_t`, `nicholsonPerron_mem_gammaProfile`: regularity, `[0, Uₑ]`
  invariance, order monotonicity, `t`-monotonicity, and `Γ`-invariance.
- `lemma_3_4_quasiUpper_of_kernel`, `lemma_3_4_quasiLower_of_kernel`, `lemma_3_4`: Lemma 3.4.
- `theorem_3_5_of_quasi_of_kernel`, `theorem_3_5_of_kernel`, `theorem_3_5_quasi`, `theorem_3_5`:
  monotone iteration convergence to a monotone `BC²` traveling-wave solution (Theorem 3.5).

## Source correspondence

- Monotone conditions `(H1)`–`(H2)`, Eq. `(Wave1)`, and Eq. `(Solution)`:
  `main.tex` lines 171–186, 229–233.
- Lemma 3.4 and Theorem 3.5: `main.tex` lines 234–241.
-/

namespace Papers.arxiv_2304_04847

open Filter MeasureTheory Set
open scoped Topology

public section

/-- Delayed Nicholson Perron integral operator `F(φ)(t) = ∫ s, G(t - s, r₁) H(φ)(s) ds`
for Eq. `(Wave1)` (`Eq. (Solution)`, `main.tex:229–231`). -/
noncomputable def nicholsonPerron (P : Params) (β : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  perronOp P.c (P.δ + β) P.r₁ (nicholsonH P β φ) t

theorem nicholsonPerron_def (P : Params) (β : ℝ) (φ : ℝ → ℝ) :
    nicholsonPerron P β φ = perronOp P.c (P.δ + β) P.r₁ (nicholsonH P β φ) := by
  unfold nicholsonPerron
  rfl

@[simp]
theorem nicholsonPerron_apply (P : Params) (β : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    nicholsonPerron P β φ t = perronOp P.c (P.δ + β) P.r₁ (nicholsonH P β φ) t := by
  unfold nicholsonPerron
  rfl

/-! ### 1. Properties of `nicholsonH` and `nicholsonPerron` -/

private lemma tendsto_sub_const_atBot (c : ℝ) : Tendsto (fun t : ℝ ↦ t - c) atBot atBot :=
  (tendsto_id.atBot_add (tendsto_const_nhds (x := -c))).congr fun x ↦ by dsimp [id_eq]; ring

private lemma tendsto_sub_const_atTop (c : ℝ) : Tendsto (fun t : ℝ ↦ t - c) atTop atTop :=
  (tendsto_id.atTop_add (tendsto_const_nhds (x := -c))).congr fun x ↦ by dsimp [id_eq]; ring

private lemma nicholsonH_continuous (P : Params) (β : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (nicholsonH P β φ) := by
  rw [show nicholsonH P β φ = fun t : ℝ ↦
      P.p * φ (t + (P.r₁ - P.r₂)) * Real.exp (-P.a * φ (t + (P.r₁ - P.r₂))) +
        β * φ (t + P.r₁) from funext (nicholsonH_apply P β φ)]
  have h1 : Continuous (fun t : ℝ ↦ φ (t + (P.r₁ - P.r₂))) :=
    hφ.comp (continuous_id.add continuous_const)
  have h2 : Continuous (fun t : ℝ ↦ φ (t + P.r₁)) :=
    hφ.comp (continuous_id.add continuous_const)
  fun_prop

private lemma nicholsonH_bounds (P : Params) {β : ℝ} (hβ : 0 ≤ β) {φ : ℝ → ℝ}
    (hφ : ∀ s : ℝ, 0 ≤ φ s ∧ φ s ≤ P.Uₑ) (s : ℝ) :
    0 ≤ nicholsonH P β φ s ∧ nicholsonH P β φ s ≤ (P.δ + β) * P.Uₑ := by
  have hmono := birth_monotoneOn P.p P.a P.hp.le P.ha
  set x : ℝ := φ (s + (P.r₁ - P.r₂))
  set y : ℝ := φ (s + P.r₁)
  have hx := hφ (s + (P.r₁ - P.r₂))
  have hy := hφ (s + P.r₁)
  have hx_mem : x ∈ Icc 0 (1 / P.a) := ⟨hx.1, hx.2.trans P.Uₑ_le_inv_a⟩
  have hU_mem : P.Uₑ ∈ Icc 0 (1 / P.a) := ⟨P.Uₑ_pos.le, P.Uₑ_le_inv_a⟩
  have hbirth_hi : P.p * x * Real.exp (-P.a * x) ≤ P.δ * P.Uₑ := by
    have hm := hmono hx_mem hU_mem hx.2
    linarith [P.reaction_at_Uₑ]
  have hbirth_lo : 0 ≤ P.p * x * Real.exp (-P.a * x) :=
    mul_nonneg (mul_nonneg P.hp.le hx.1) (Real.exp_pos _).le
  have hβy_lo : 0 ≤ β * y := mul_nonneg hβ hy.1
  have hβy_hi : β * y ≤ β * P.Uₑ := mul_le_mul_of_nonneg_left hy.2 hβ
  rw [nicholsonH_apply]
  exact ⟨add_nonneg hbirth_lo hβy_lo, by linarith⟩

private lemma nicholsonH_mono (P : Params) {β : ℝ} (hβ : 0 ≤ β) {φ ψ : ℝ → ℝ}
    (hφ : ∀ s : ℝ, 0 ≤ φ s ∧ φ s ≤ P.Uₑ) (hψ : ∀ s : ℝ, 0 ≤ ψ s ∧ ψ s ≤ P.Uₑ)
    (hle : ∀ s : ℝ, φ s ≤ ψ s) (s : ℝ) :
    nicholsonH P β φ s ≤ nicholsonH P β ψ s := by
  have hmono := birth_monotoneOn P.p P.a P.hp.le P.ha
  have hxφ := hφ (s + (P.r₁ - P.r₂))
  have hxψ := hψ (s + (P.r₁ - P.r₂))
  have hbirth : P.p * φ (s + (P.r₁ - P.r₂)) * Real.exp (-P.a * φ (s + (P.r₁ - P.r₂))) ≤
      P.p * ψ (s + (P.r₁ - P.r₂)) * Real.exp (-P.a * ψ (s + (P.r₁ - P.r₂))) :=
    hmono ⟨hxφ.1, hxφ.2.trans P.Uₑ_le_inv_a⟩ ⟨hxψ.1, hxψ.2.trans P.Uₑ_le_inv_a⟩ (hle _)
  have hβ_le : β * φ (s + P.r₁) ≤ β * ψ (s + P.r₁) :=
    mul_le_mul_of_nonneg_left (hle _) hβ
  rw [nicholsonH_apply, nicholsonH_apply]
  exact add_le_add hbirth hβ_le

private lemma nicholsonH_monotone_in_t (P : Params) {β : ℝ} (hβ : 0 ≤ β) {φ : ℝ → ℝ}
    (hmono_φ : Monotone φ) (hφ : ∀ s : ℝ, 0 ≤ φ s ∧ φ s ≤ P.Uₑ) :
    Monotone (nicholsonH P β φ) := by
  intro t₁ t₂ ht
  have hmono := birth_monotoneOn P.p P.a P.hp.le P.ha
  have h1 := hφ (t₁ + (P.r₁ - P.r₂))
  have h2 := hφ (t₂ + (P.r₁ - P.r₂))
  have hbirth : P.p * φ (t₁ + (P.r₁ - P.r₂)) * Real.exp (-P.a * φ (t₁ + (P.r₁ - P.r₂))) ≤
      P.p * φ (t₂ + (P.r₁ - P.r₂)) * Real.exp (-P.a * φ (t₂ + (P.r₁ - P.r₂))) :=
    hmono ⟨h1.1, h1.2.trans P.Uₑ_le_inv_a⟩ ⟨h2.1, h2.2.trans P.Uₑ_le_inv_a⟩
      (hmono_φ (by linarith))
  have hβ_le : β * φ (t₁ + P.r₁) ≤ β * φ (t₂ + P.r₁) :=
    mul_le_mul_of_nonneg_left (hmono_φ (by linarith)) hβ
  rw [nicholsonH_apply, nicholsonH_apply]
  exact add_le_add hbirth hβ_le

/-- Forward $BC^2$ regularity and wave differential evaluation for `nicholsonPerron P β φ`. -/
theorem nicholsonPerron_isBC2_and_ode (P : Params) {β : ℝ} (hβ : 0 ≤ β)
    (hne : ∀ ξ : ℝ, greenDenom P.c (P.δ + β) P.r₁ (ξ : ℂ) ≠ 0)
    (hdecG : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenKernel P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecDD : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenDiffDeriv P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecRD : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenRemDeriv P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    {φ : ℝ → ℝ} (hc_φ : Continuous φ) (hφ : ∀ s : ℝ, 0 ≤ φ s ∧ φ s ≤ P.Uₑ) :
    IsBC2 (nicholsonPerron P β φ) ∧
      ∀ t : ℝ, nicholsonWaveEval P (nicholsonPerron P β φ)
        (deriv (deriv (nicholsonPerron P β φ)) t) t =
        -nicholsonH P β φ t + nicholsonH P β (nicholsonPerron P β φ) t := by
  have hM : ∀ s : ℝ, |nicholsonH P β φ s| ≤ (P.δ + β) * P.Uₑ := fun s ↦ by
    have hb := nicholsonH_bounds P hβ hφ s
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have hode := perronOp_isBC2_and_ode (by linarith [P.hδ] : 0 < P.δ + β) hne hdecG hdecDD hdecRD
    (nicholsonH_continuous P β hc_φ) ⟨(P.δ + β) * P.Uₑ, hM⟩
  refine ⟨hode.1, fun t ↦ ?_⟩
  rw [nicholsonWaveEval_eq_linear_add_H P β (nicholsonPerron P β φ) _ t, nicholsonPerron_def]
  linarith [hode.2 t]

/-- Invariance of `[0, Uₑ]` under `nicholsonPerron P β`. -/
theorem nicholsonPerron_bounds (P : Params) {β : ℝ} (hβ : 0 ≤ β)
    (hG_pos : ∀ u : ℝ, 0 ≤ greenKernel P.c (P.δ + β) P.r₁ u)
    (hG_int : Integrable (greenKernel P.c (P.δ + β) P.r₁) volume)
    (hG_mass : ∫ u : ℝ, greenKernel P.c (P.δ + β) P.r₁ u = (P.δ + β)⁻¹)
    {φ : ℝ → ℝ} (hc_φ : Continuous φ) (hφ : ∀ s : ℝ, 0 ≤ φ s ∧ φ s ≤ P.Uₑ) (t : ℝ) :
    0 ≤ nicholsonPerron P β φ t ∧ nicholsonPerron P β φ t ≤ P.Uₑ := by
  have hg_sh : Integrable (fun s : ℝ ↦ greenKernel P.c (P.δ + β) P.r₁ (t - s)) volume := by
    simpa [sub_eq_add_neg] using (hG_int.comp_add_left t).comp_neg
  have hH_cont : Continuous (nicholsonH P β φ) := nicholsonH_continuous P β hc_φ
  have hH_int : Integrable (fun s : ℝ ↦ greenKernel P.c (P.δ + β) P.r₁ (t - s) *
      nicholsonH P β φ s) volume := by
    refine (hg_sh.norm.const_mul ((P.δ + β) * P.Uₑ)).mono'
      (hg_sh.aestronglyMeasurable.mul hH_cont.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ?_)
    have hb := nicholsonH_bounds P hβ hφ s
    rw [Real.norm_eq_abs, abs_mul, mul_comm ((P.δ + β) * P.Uₑ)]
    exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hb.1]; exact hb.2) (abs_nonneg _)
  have hlo : 0 ≤ nicholsonPerron P β φ t := by
    rw [nicholsonPerron_apply, perronOp_apply]
    exact integral_nonneg fun s ↦ mul_nonneg (hG_pos _) (nicholsonH_bounds P hβ hφ s).1
  have hhi : nicholsonPerron P β φ t ≤ P.Uₑ := by
    rw [nicholsonPerron_apply, perronOp_apply]
    have hconst_int : Integrable (fun s : ℝ ↦ greenKernel P.c (P.δ + β) P.r₁ (t - s) *
        ((P.δ + β) * P.Uₑ)) volume := hg_sh.mul_const _
    have hle := integral_mono hH_int hconst_int fun s ↦
      mul_le_mul_of_nonneg_left (nicholsonH_bounds P hβ hφ s).2 (hG_pos _)
    have heval : ∫ s : ℝ, greenKernel P.c (P.δ + β) P.r₁ (t - s) * ((P.δ + β) * P.Uₑ) =
        P.Uₑ := by
      rw [integral_mul_const,
        integral_sub_left_eq_self (greenKernel P.c (P.δ + β) P.r₁) volume t, hG_mass]
      have hd0 : P.δ + β ≠ 0 := (by linarith [P.hδ] : 0 < P.δ + β).ne'
      field_simp [hd0]
    exact hle.trans_eq heval
  exact ⟨hlo, hhi⟩

/-- Order monotonicity of `nicholsonPerron P β` on `[0, Uₑ]`. -/
theorem nicholsonPerron_mono (P : Params) {β : ℝ} (hβ : 0 ≤ β)
    (hG_pos : ∀ u : ℝ, 0 ≤ greenKernel P.c (P.δ + β) P.r₁ u)
    (hG_int : Integrable (greenKernel P.c (P.δ + β) P.r₁) volume)
    {φ ψ : ℝ → ℝ} (hc_φ : Continuous φ) (hc_ψ : Continuous ψ)
    (hφ : ∀ s : ℝ, 0 ≤ φ s ∧ φ s ≤ P.Uₑ) (hψ : ∀ s : ℝ, 0 ≤ ψ s ∧ ψ s ≤ P.Uₑ)
    (hle : ∀ s : ℝ, φ s ≤ ψ s) (t : ℝ) :
    nicholsonPerron P β φ t ≤ nicholsonPerron P β ψ t := by
  have hb_φ : ∀ᵐ s ∂volume, |nicholsonH P β φ s| ≤ (P.δ + β) * P.Uₑ :=
    Eventually.of_forall fun s ↦ by
      have hb := nicholsonH_bounds P hβ hφ s; rw [abs_of_nonneg hb.1]; exact hb.2
  have hb_ψ : ∀ᵐ s ∂volume, |nicholsonH P β ψ s| ≤ (P.δ + β) * P.Uₑ :=
    Eventually.of_forall fun s ↦ by
      have hb := nicholsonH_bounds P hβ hψ s; rw [abs_of_nonneg hb.1]; exact hb.2
  exact perronOp_mono hG_pos hG_int
    (nicholsonH_continuous P β hc_φ).aestronglyMeasurable
    (nicholsonH_continuous P β hc_ψ).aestronglyMeasurable
    hb_φ hb_ψ (Eventually.of_forall fun s ↦ nicholsonH_mono P hβ hφ hψ hle s) t

/-- Spatial monotonicity preservation: `Monotone φ → Monotone (nicholsonPerron P β φ)`. -/
theorem nicholsonPerron_monotone_in_t (P : Params) {β : ℝ} (hβ : 0 ≤ β)
    (hG_pos : ∀ u : ℝ, 0 ≤ greenKernel P.c (P.δ + β) P.r₁ u)
    (hG_int : Integrable (greenKernel P.c (P.δ + β) P.r₁) volume)
    {φ : ℝ → ℝ} (hc_φ : Continuous φ) (hmono_φ : Monotone φ)
    (hφ : ∀ s : ℝ, 0 ≤ φ s ∧ φ s ≤ P.Uₑ) :
    Monotone (nicholsonPerron P β φ) := by
  intro t₁ t₂ ht
  have hH_cont := nicholsonH_continuous P β hc_φ
  have hH_mono := nicholsonH_monotone_in_t P hβ hmono_φ hφ
  have hint : ∀ t : ℝ, Integrable (fun u : ℝ ↦ greenKernel P.c (P.δ + β) P.r₁ u *
      nicholsonH P β φ (t - u)) volume := fun t ↦ by
    refine (hG_int.norm.const_mul ((P.δ + β) * P.Uₑ)).mono'
      (hG_int.aestronglyMeasurable.mul
        (hH_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ ?_)
    have hb := nicholsonH_bounds P hβ hφ (t - u)
    rw [Real.norm_eq_abs, abs_mul, mul_comm ((P.δ + β) * P.Uₑ)]
    exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hb.1]; exact hb.2) (abs_nonneg _)
  have hrew : ∀ t : ℝ, nicholsonPerron P β φ t =
      ∫ u : ℝ, greenKernel P.c (P.δ + β) P.r₁ u * nicholsonH P β φ (t - u) := fun t ↦ by
    rw [nicholsonPerron_apply, perronOp_apply]
    simpa only [sub_sub_cancel] using integral_sub_left_eq_self
      (fun u : ℝ ↦ greenKernel P.c (P.δ + β) P.r₁ u * nicholsonH P β φ (t - u)) volume t
  rw [hrew t₁, hrew t₂]
  exact integral_mono (hint t₁) (hint t₂) fun u ↦
    mul_le_mul_of_nonneg_left (hH_mono (by linarith)) (hG_pos u)

/-- Profile-space invariance `nicholsonPerron P β φ ∈ GammaProfile P` for `φ ∈ GammaProfile P`. -/
theorem nicholsonPerron_mem_gammaProfile (P : Params) {β : ℝ} (hβ : 0 ≤ β)
    (hG_pos : ∀ u : ℝ, 0 ≤ greenKernel P.c (P.δ + β) P.r₁ u)
    (hG_cont : Continuous (greenKernel P.c (P.δ + β) P.r₁))
    (hG_dec : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenKernel P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hG_mass : ∫ u : ℝ, greenKernel P.c (P.δ + β) P.r₁ u = (P.δ + β)⁻¹)
    {φ : ℝ → ℝ} (hφ : φ ∈ GammaProfile P) :
    nicholsonPerron P β φ ∈ GammaProfile P := by
  rw [mem_gammaProfile_iff] at hφ ⊢
  rcases hφ with ⟨hc_φ, hmono_φ, hbd_φ, hbot_φ, htop_φ⟩
  rcases hG_dec with ⟨σ, hσ, K, hdec⟩
  have hG_int : Integrable (greenKernel P.c (P.δ + β) P.r₁) volume :=
    integrable_of_exp_decay hσ hG_cont.aestronglyMeasurable hdec
  have hH_cont := nicholsonH_continuous P β hc_φ
  have hM : ∀ᵐ s ∂volume, |nicholsonH P β φ s| ≤ (P.δ + β) * P.Uₑ :=
    Eventually.of_forall fun s ↦ by
      have hb := nicholsonH_bounds P hβ hbd_φ s; rw [abs_of_nonneg hb.1]; exact hb.2
  have hc_F : Continuous (nicholsonPerron P β φ) :=
    (perronOp_continuous_of_decay hσ hG_cont hdec hH_cont.aestronglyMeasurable hM).1
  have hrew : ∀ t : ℝ, nicholsonPerron P β φ t =
      ∫ u : ℝ, greenKernel P.c (P.δ + β) P.r₁ u * nicholsonH P β φ (t - u) := fun t ↦ by
    rw [nicholsonPerron_apply, perronOp_apply]
    simpa only [sub_sub_cancel] using integral_sub_left_eq_self
      (fun u : ℝ ↦ greenKernel P.c (P.δ + β) P.r₁ u * nicholsonH P β φ (t - u)) volume t
  have hbound_int : Integrable (fun u : ℝ ↦
      greenKernel P.c (P.δ + β) P.r₁ u * ((P.δ + β) * P.Uₑ)) volume := hG_int.mul_const _
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun u : ℝ ↦
      greenKernel P.c (P.δ + β) P.r₁ u * nicholsonH P β φ (t - u)) volume := fun t ↦
    hG_int.aestronglyMeasurable.mul
      (hH_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbd_u : ∀ t u : ℝ, ‖greenKernel P.c (P.δ + β) P.r₁ u * nicholsonH P β φ (t - u)‖ ≤
      greenKernel P.c (P.δ + β) P.r₁ u * ((P.δ + β) * P.Uₑ) := fun t u ↦ by
    have hb := nicholsonH_bounds P hβ hbd_φ (t - u)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_pos u), abs_of_nonneg hb.1]
    exact mul_le_mul_of_nonneg_left hb.2 (hG_pos u)
  have hlim_bot : Tendsto (nicholsonPerron P β φ) atBot (𝓝 0) := by
    rw [show nicholsonPerron P β φ = fun t ↦ ∫ u : ℝ,
        greenKernel P.c (P.δ + β) P.r₁ u * nicholsonH P β φ (t - u) from funext hrew]
    have hpt : ∀ᵐ u ∂volume, Tendsto (fun t : ℝ ↦ greenKernel P.c (P.δ + β) P.r₁ u *
        nicholsonH P β φ (t - u)) atBot (𝓝 (0 : ℝ)) := Eventually.of_forall fun u ↦ by
      have h1 : Tendsto (fun t : ℝ ↦ φ (t - (u - (P.r₁ - P.r₂)))) atBot (𝓝 0) :=
        hbot_φ.comp (tendsto_sub_const_atBot _)
      have h2 : Tendsto (fun t : ℝ ↦ φ (t - (u - P.r₁))) atBot (𝓝 0) :=
        hbot_φ.comp (tendsto_sub_const_atBot _)
      have hH_bot : Tendsto (fun t : ℝ ↦ nicholsonH P β φ (t - u)) atBot (𝓝 0) := by
        have hid : (fun t : ℝ ↦ nicholsonH P β φ (t - u)) = fun t ↦
            P.p * φ (t - (u - (P.r₁ - P.r₂))) * Real.exp (-P.a * φ (t - (u - (P.r₁ - P.r₂)))) +
              β * φ (t - (u - P.r₁)) := by ext t; simp [nicholsonH_apply]; ring_nf
        rw [hid]
        have hlim : Tendsto (fun t : ℝ ↦
            P.p * φ (t - (u - (P.r₁ - P.r₂))) * Real.exp (-P.a * φ (t - (u - (P.r₁ - P.r₂)))) +
              β * φ (t - (u - P.r₁))) atBot
            (𝓝 (P.p * 0 * Real.exp (-P.a * 0) + β * 0)) :=
          (((tendsto_const_nhds.mul h1).mul
            (Real.continuous_exp.continuousAt.tendsto.comp
              (tendsto_const_nhds.mul h1))).add (tendsto_const_nhds.mul h2))
        simpa using hlim
      simpa using tendsto_const_nhds.mul hH_bot
    simpa using tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ greenKernel P.c (P.δ + β) P.r₁ u * ((P.δ + β) * P.Uₑ))
      (Eventually.of_forall hmeas)
      (Eventually.of_forall fun t ↦ Eventually.of_forall (hbd_u t)) hbound_int hpt
  have hlim_top : Tendsto (nicholsonPerron P β φ) atTop (𝓝 P.Uₑ) := by
    rw [show nicholsonPerron P β φ = fun t ↦ ∫ u : ℝ,
        greenKernel P.c (P.δ + β) P.r₁ u * nicholsonH P β φ (t - u) from funext hrew]
    have hpt_top : ∀ᵐ u ∂volume, Tendsto (fun t : ℝ ↦ greenKernel P.c (P.δ + β) P.r₁ u *
        nicholsonH P β φ (t - u)) atTop
        (𝓝 (greenKernel P.c (P.δ + β) P.r₁ u * ((P.δ + β) * P.Uₑ))) :=
      Eventually.of_forall fun u ↦ by
        have h1 : Tendsto (fun t : ℝ ↦ φ (t - (u - (P.r₁ - P.r₂)))) atTop (𝓝 P.Uₑ) :=
          htop_φ.comp (tendsto_sub_const_atTop _)
        have h2 : Tendsto (fun t : ℝ ↦ φ (t - (u - P.r₁))) atTop (𝓝 P.Uₑ) :=
          htop_φ.comp (tendsto_sub_const_atTop _)
        have hH_top : Tendsto (fun t : ℝ ↦ nicholsonH P β φ (t - u)) atTop
            (𝓝 ((P.δ + β) * P.Uₑ)) := by
          have hid : (fun t : ℝ ↦ nicholsonH P β φ (t - u)) = fun t ↦
              P.p * φ (t - (u - (P.r₁ - P.r₂))) *
                Real.exp (-P.a * φ (t - (u - (P.r₁ - P.r₂)))) + β * φ (t - (u - P.r₁)) := by
            ext t; simp [nicholsonH_apply]; ring_nf
          rw [hid]
          have hlim : Tendsto (fun t : ℝ ↦
              P.p * φ (t - (u - (P.r₁ - P.r₂))) *
                Real.exp (-P.a * φ (t - (u - (P.r₁ - P.r₂)))) + β * φ (t - (u - P.r₁))) atTop
              (𝓝 (P.p * P.Uₑ * Real.exp (-P.a * P.Uₑ) + β * P.Uₑ)) :=
            (((tendsto_const_nhds.mul h1).mul
              (Real.continuous_exp.continuousAt.tendsto.comp
                (tendsto_const_nhds.mul h1))).add (tendsto_const_nhds.mul h2))
          have hval : P.p * P.Uₑ * Real.exp (-P.a * P.Uₑ) + β * P.Uₑ = (P.δ + β) * P.Uₑ := by
            linarith [P.reaction_at_Uₑ]
          rw [hval] at hlim
          exact hlim
        exact tendsto_const_nhds.mul hH_top
    have ht := tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ greenKernel P.c (P.δ + β) P.r₁ u * ((P.δ + β) * P.Uₑ))
      (Eventually.of_forall hmeas)
      (Eventually.of_forall fun t ↦ Eventually.of_forall (hbd_u t)) hbound_int hpt_top
    have heval : ∫ u : ℝ, greenKernel P.c (P.δ + β) P.r₁ u * ((P.δ + β) * P.Uₑ) = P.Uₑ := by
      rw [integral_mul_const, hG_mass]
      have hd0 : P.δ + β ≠ 0 := (by linarith [P.hδ] : 0 < P.δ + β).ne'
      field_simp [hd0]
    rw [heval] at ht
    exact ht
  exact ⟨hc_F, nicholsonPerron_monotone_in_t P hβ hG_pos hG_int hc_φ hmono_φ hbd_φ,
    fun t ↦ nicholsonPerron_bounds P hβ hG_pos hG_int hG_mass hc_φ hbd_φ t, hlim_bot, hlim_top⟩

/-! ### 2. Lemma 3.4 (`main.tex:234–236`) -/

/-- Lemma 3.4 (quasi-upper part): if `φ` is a quasi-upper solution in `[0, Uₑ]` and `G ≥ 0`
satisfies Perron inversion, then `F(φ)` is a `BC²` upper solution with `0 ≤ F(φ) ≤ φ`. -/
theorem lemma_3_4_quasiUpper_of_kernel (P : Params) {β : ℝ} (hβ : 0 ≤ β)
    (hG_pos : ∀ u : ℝ, 0 ≤ greenKernel P.c (P.δ + β) P.r₁ u)
    (hG_int : Integrable (greenKernel P.c (P.δ + β) P.r₁) volume)
    (hG_mass : ∫ u : ℝ, greenKernel P.c (P.δ + β) P.r₁ u = (P.δ + β)⁻¹)
    (hne : ∀ ξ : ℝ, greenDenom P.c (P.δ + β) P.r₁ (ξ : ℂ) ≠ 0)
    (hdecG : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenKernel P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecDD : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenDiffDeriv P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecRD : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenRemDeriv P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    {φ : ℝ → ℝ} (hqu : IsWaveQuasiUpperSolution P φ)
    (hbd : ∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ P.Uₑ) :
    IsWaveUpperSolution P (nicholsonPerron P β φ) ∧
      ∀ t : ℝ, 0 ≤ nicholsonPerron P β φ t ∧ nicholsonPerron P β φ t ≤ φ t := by
  rw [isWaveQuasiUpperSolution_iff] at hqu
  rcases hqu with ⟨φ'', hw, hae⟩
  rcases hw with ⟨hc1, hb0, hb1, hloc, ⟨M, hM⟩, hftc⟩
  have hw0 : HasWeakSecondDeriv φ φ'' := ⟨hc1, hb0, hb1, hloc, ⟨M, hM⟩, hftc⟩
  have hc_φ : Continuous φ := hc1.continuous
  have hd_pos : 0 < P.δ + β := by linarith [P.hδ]
  let rhs : ℝ → ℝ := fun s ↦ -φ'' s + P.c * deriv φ (s + P.r₁) + (P.δ + β) * φ (s + P.r₁)
  have h_ae_le : ∀ᵐ s ∂volume, nicholsonH P β φ s ≤ rhs s := by
    filter_upwards [hae] with s hs
    rw [nicholsonWaveEval_eq_linear_add_H P β φ (φ'' s) s] at hs
    dsimp only [rhs]; linarith
  rcases hb0 with ⟨C₀, hC₀⟩; rcases hb1 with ⟨C₁, hC₁⟩
  have h_rhs_meas : AEStronglyMeasurable rhs volume :=
    (hloc.aestronglyMeasurable.neg.add
      ((hc1.continuous_deriv le_rfl).comp (continuous_id.add continuous_const)
        |>.aestronglyMeasurable.const_mul P.c)).add
      ((hc_φ.comp (continuous_id.add continuous_const)).aestronglyMeasurable.const_mul (P.δ + β))
  have h_rhs_bd : ∀ᵐ s ∂volume, |rhs s| ≤ M + |P.c| * C₁ + (P.δ + β) * C₀ := by
    filter_upwards [hM] with s hs
    dsimp only [rhs]
    calc |-φ'' s + P.c * deriv φ (s + P.r₁) + (P.δ + β) * φ (s + P.r₁)|
        ≤ |-φ'' s + P.c * deriv φ (s + P.r₁)| + |(P.δ + β) * φ (s + P.r₁)| := abs_add_le _ _
      _ ≤ (|-φ'' s| + |P.c * deriv φ (s + P.r₁)|) + |(P.δ + β) * φ (s + P.r₁)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ M + |P.c| * C₁ + (P.δ + β) * C₀ := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos hd_pos]
          exact add_le_add (add_le_add hs (mul_le_mul_of_nonneg_left (hC₁ _) (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left (hC₀ _) hd_pos.le)
  have hH_bd : ∀ᵐ s ∂volume, |nicholsonH P β φ s| ≤ (P.δ + β) * P.Uₑ :=
    Eventually.of_forall fun s ↦ by
      have hb := nicholsonH_bounds P hβ hbd s; rw [abs_of_nonneg hb.1]; exact hb.2
  have hF_le : ∀ t : ℝ, nicholsonPerron P β φ t ≤ φ t := fun t ↦ by
    have hm := perronOp_mono hG_pos hG_int (nicholsonH_continuous P β hc_φ).aestronglyMeasurable
      h_rhs_meas hH_bd h_rhs_bd h_ae_le t
    have hibp := perronOp_ibp_identity hd_pos hne hdecG hdecDD hdecRD hw0 t
    rw [← hibp]; exact hm
  have hF_bd : ∀ t : ℝ, 0 ≤ nicholsonPerron P β φ t ∧ nicholsonPerron P β φ t ≤ P.Uₑ :=
    fun t ↦ nicholsonPerron_bounds P hβ hG_pos hG_int hG_mass hc_φ hbd t
  have hF_ode := nicholsonPerron_isBC2_and_ode P hβ hne hdecG hdecDD hdecRD hc_φ hbd
  refine ⟨?_, fun t ↦ ⟨(hF_bd t).1, hF_le t⟩⟩
  rw [isWaveUpperSolution_iff]
  refine ⟨hF_ode.1, fun t ↦ ?_⟩
  rw [hF_ode.2 t]
  have hmono := nicholsonH_mono P hβ hF_bd hbd hF_le t
  linarith

/-- Lemma 3.4 (quasi-lower part): if `φ` is a quasi-lower solution in `[0, Uₑ]` and `G ≥ 0`
satisfies Perron inversion, then `F(φ)` is a `BC²` lower solution with `φ ≤ F(φ) ≤ Uₑ`. -/
theorem lemma_3_4_quasiLower_of_kernel (P : Params) {β : ℝ} (hβ : 0 ≤ β)
    (hG_pos : ∀ u : ℝ, 0 ≤ greenKernel P.c (P.δ + β) P.r₁ u)
    (hG_int : Integrable (greenKernel P.c (P.δ + β) P.r₁) volume)
    (hG_mass : ∫ u : ℝ, greenKernel P.c (P.δ + β) P.r₁ u = (P.δ + β)⁻¹)
    (hne : ∀ ξ : ℝ, greenDenom P.c (P.δ + β) P.r₁ (ξ : ℂ) ≠ 0)
    (hdecG : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenKernel P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecDD : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenDiffDeriv P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecRD : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenRemDeriv P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    {φ : ℝ → ℝ} (hql : IsWaveQuasiLowerSolution P φ)
    (hbd : ∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ P.Uₑ) :
    IsWaveLowerSolution P (nicholsonPerron P β φ) ∧
      ∀ t : ℝ, φ t ≤ nicholsonPerron P β φ t ∧ nicholsonPerron P β φ t ≤ P.Uₑ := by
  rw [isWaveQuasiLowerSolution_iff] at hql
  rcases hql with ⟨φ'', hw, hae⟩
  rcases hw with ⟨hc1, hb0, hb1, hloc, ⟨M, hM⟩, hftc⟩
  have hw0 : HasWeakSecondDeriv φ φ'' := ⟨hc1, hb0, hb1, hloc, ⟨M, hM⟩, hftc⟩
  have hc_φ : Continuous φ := hc1.continuous
  have hd_pos : 0 < P.δ + β := by linarith [P.hδ]
  let lhs : ℝ → ℝ := fun s ↦ -φ'' s + P.c * deriv φ (s + P.r₁) + (P.δ + β) * φ (s + P.r₁)
  have h_ae_le : ∀ᵐ s ∂volume, lhs s ≤ nicholsonH P β φ s := by
    filter_upwards [hae] with s hs
    rw [nicholsonWaveEval_eq_linear_add_H P β φ (φ'' s) s] at hs
    dsimp only [lhs]; linarith
  rcases hb0 with ⟨C₀, hC₀⟩; rcases hb1 with ⟨C₁, hC₁⟩
  have h_lhs_meas : AEStronglyMeasurable lhs volume :=
    (hloc.aestronglyMeasurable.neg.add
      ((hc1.continuous_deriv le_rfl).comp (continuous_id.add continuous_const)
        |>.aestronglyMeasurable.const_mul P.c)).add
      ((hc_φ.comp (continuous_id.add continuous_const)).aestronglyMeasurable.const_mul (P.δ + β))
  have h_lhs_bd : ∀ᵐ s ∂volume, |lhs s| ≤ M + |P.c| * C₁ + (P.δ + β) * C₀ := by
    filter_upwards [hM] with s hs
    dsimp only [lhs]
    calc |-φ'' s + P.c * deriv φ (s + P.r₁) + (P.δ + β) * φ (s + P.r₁)|
        ≤ |-φ'' s + P.c * deriv φ (s + P.r₁)| + |(P.δ + β) * φ (s + P.r₁)| := abs_add_le _ _
      _ ≤ (|-φ'' s| + |P.c * deriv φ (s + P.r₁)|) + |(P.δ + β) * φ (s + P.r₁)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ M + |P.c| * C₁ + (P.δ + β) * C₀ := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos hd_pos]
          exact add_le_add (add_le_add hs (mul_le_mul_of_nonneg_left (hC₁ _) (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left (hC₀ _) hd_pos.le)
  have hH_bd : ∀ᵐ s ∂volume, |nicholsonH P β φ s| ≤ (P.δ + β) * P.Uₑ :=
    Eventually.of_forall fun s ↦ by
      have hb := nicholsonH_bounds P hβ hbd s; rw [abs_of_nonneg hb.1]; exact hb.2
  have h_le_F : ∀ t : ℝ, φ t ≤ nicholsonPerron P β φ t := fun t ↦ by
    have hm := perronOp_mono hG_pos hG_int h_lhs_meas
      (nicholsonH_continuous P β hc_φ).aestronglyMeasurable h_lhs_bd hH_bd h_ae_le t
    have hibp := perronOp_ibp_identity hd_pos hne hdecG hdecDD hdecRD hw0 t
    rw [hibp] at hm; exact hm
  have hF_bd : ∀ t : ℝ, 0 ≤ nicholsonPerron P β φ t ∧ nicholsonPerron P β φ t ≤ P.Uₑ :=
    fun t ↦ nicholsonPerron_bounds P hβ hG_pos hG_int hG_mass hc_φ hbd t
  have hF_ode := nicholsonPerron_isBC2_and_ode P hβ hne hdecG hdecDD hdecRD hc_φ hbd
  refine ⟨?_, fun t ↦ ⟨h_le_F t, (hF_bd t).2⟩⟩
  rw [isWaveLowerSolution_iff]
  refine ⟨hF_ode.1, fun t ↦ ?_⟩
  rw [hF_ode.2 t]
  have hmono := nicholsonH_mono P hβ hbd hF_bd h_le_F t
  linarith

/-- Lemma 3.4 (`main.tex:234–236`, small-delay regime): for any `β ≥ 0` (in particular `β ≥ δ`
from `(H2)`) and sufficiently small `r₁ = c * τ₁ > 0`, `nicholsonPerron P β` maps quasi-upper
(resp. quasi-lower) solutions in `[0, Uₑ]` to `BC²` upper (resp. lower) solutions with
`0 ≤ F(φ) ≤ φ` (resp. `φ ≤ F(φ) ≤ Uₑ`). -/
theorem lemma_3_4 (p δ a c β : ℝ) (hp : 0 < p) (hδ : 0 < δ) (ha : 0 < a) (hgt : 1 < p / δ)
    (hle : p / δ ≤ Real.exp 1) (hc : 0 < c) (hβ : 0 ≤ β) :
    ∃ R₀ > 0, ∀ (τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂), c * τ₁ < R₀ →
      let P : Params :=
        { p := p, δ := δ, a := a, c := c, τ₁ := τ₁, τ₂ := τ₂, hp := hp, hδ := hδ, ha := ha,
          hc := hc, hτ₁ := hτ₁, hτ₂ := hτ₂, h_ratio_gt := hgt, h_ratio_le := hle }
      (∀ φ : ℝ → ℝ, IsWaveQuasiUpperSolution P φ → (∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ P.Uₑ) →
        IsWaveUpperSolution P (nicholsonPerron P β φ) ∧
          ∀ t : ℝ, 0 ≤ nicholsonPerron P β φ t ∧ nicholsonPerron P β φ t ≤ φ t) ∧
      (∀ φ : ℝ → ℝ, IsWaveQuasiLowerSolution P φ → (∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ P.Uₑ) →
        IsWaveLowerSolution P (nicholsonPerron P β φ) ∧
          ∀ t : ℝ, φ t ≤ nicholsonPerron P β φ t ∧ nicholsonPerron P β φ t ≤ P.Uₑ) := by
  obtain ⟨R₀, hR₀, hreg⟩ := perron_small_delay_regime c (δ + β) hc (by linarith)
  refine ⟨R₀, hR₀, fun τ₁ τ₂ hτ₁ hτ₂ hr₁_lt ↦ ?_⟩
  intro P
  have hr₁_mem : P.r₁ ∈ Ico 0 R₀ := ⟨P.r₁_pos.le, by simpa [Params.r₁_def] using hr₁_lt⟩
  rcases hreg P.r₁ hr₁_mem with
    ⟨hG_pos, _, hG_int, hG_mass, hne, ⟨σG, hσG, KG, _, hdecG⟩,
      ⟨σD, hσD, KD, _, hdecDD⟩, ⟨σR, hσR, KR, _, hdecRD⟩⟩
  exact ⟨fun φ hqu hbd ↦ lemma_3_4_quasiUpper_of_kernel P hβ (fun u ↦ (hG_pos u).le) hG_int
      hG_mass hne ⟨σG, hσG, KG, hdecG⟩ ⟨σD, hσD, KD, hdecDD⟩ ⟨σR, hσR, KR, hdecRD⟩ hqu hbd,
    fun φ hql hbd ↦ lemma_3_4_quasiLower_of_kernel P hβ (fun u ↦ (hG_pos u).le) hG_int
      hG_mass hne ⟨σG, hσG, KG, hdecG⟩ ⟨σD, hσD, KD, hdecDD⟩ ⟨σR, hσR, KR, hdecRD⟩ hql hbd⟩

/-! ### 3. Monotone Iteration Convergence (Theorem 3.5) -/

private lemma lipschitz_of_abs_deriv_le {f : ℝ → ℝ} {L : ℝ} (hc2 : ContDiff ℝ 2 f)
    (hL : ∀ x : ℝ, |deriv f x| ≤ L) (x y : ℝ) : |f y - f x| ≤ L * |y - x| := by
  have hdiff : Differentiable ℝ f := (hc2.of_le (by norm_num)).differentiable one_ne_zero
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hxy hdiff.continuous.continuousOn
      hdiff.differentiableOn
    have hsub : 0 < y - x := sub_pos.mpr hxy
    have hfy : f y - f x = deriv f c * (y - x) := by
      rw [hc, div_mul_cancel₀ _ hsub.ne']
    rw [hfy, abs_mul, abs_of_pos hsub]
    exact mul_le_mul_of_nonneg_right (hL c) hsub.le
  · simp
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hyx hdiff.continuous.continuousOn
      hdiff.differentiableOn
    have hsub : 0 < x - y := sub_pos.mpr hyx
    have hfx : f x - f y = deriv f c * (x - y) := by
      rw [hc, div_mul_cancel₀ _ hsub.ne']
    rw [abs_sub_comm, abs_sub_comm y x, hfx, abs_mul, abs_of_pos hsub]
    exact mul_le_mul_of_nonneg_right (hL c) hsub.le

/-- Generalized Theorem 3.5 (kernel-hypothesis form): starting from a monotone quasi-lower
solution `φ_lo` (positive somewhere) and a quasi-upper solution `φ_hi` tending to `0` at `-∞`
with `0 ≤ φ_lo ≤ φ_hi ≤ Uₑ`, monotone Perron iteration converges to a `BC²` monotone
traveling wave `IsTravelingWave P φ` sandwiched between `φ_lo` and `φ_hi`. -/
theorem theorem_3_5_of_quasi_of_kernel (P : Params) {β : ℝ} (hβ : 0 ≤ β)
    (hG_pos : ∀ u : ℝ, 0 ≤ greenKernel P.c (P.δ + β) P.r₁ u)
    (hG_int : Integrable (greenKernel P.c (P.δ + β) P.r₁) volume)
    (hG_mass : ∫ u : ℝ, greenKernel P.c (P.δ + β) P.r₁ u = (P.δ + β)⁻¹)
    (hne : ∀ ξ : ℝ, greenDenom P.c (P.δ + β) P.r₁ (ξ : ℂ) ≠ 0)
    (hdecG : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenKernel P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecDD : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenDiffDeriv P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecRD : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenRemDeriv P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    {φ_lo φ_hi : ℝ → ℝ}
    (h_lo : IsWaveQuasiLowerSolution P φ_lo)
    (h_hi : IsWaveQuasiUpperSolution P φ_hi)
    (h_mono_lo : Monotone φ_lo)
    (h_pos_lo : ∃ t₀ : ℝ, 0 < φ_lo t₀)
    (h_bot_hi : Tendsto φ_hi atBot (𝓝 0))
    (h_sandwich : ∀ t : ℝ, 0 ≤ φ_lo t ∧ φ_lo t ≤ φ_hi t ∧ φ_hi t ≤ P.Uₑ) :
    ∃ φ : ℝ → ℝ, IsTravelingWave P φ ∧ ∀ t : ℝ, φ_lo t ≤ φ t ∧ φ t ≤ φ_hi t := by
  have hc_lo : Continuous φ_lo := by
    rcases (isWaveQuasiLowerSolution_iff.mp h_lo) with ⟨_, hw, _⟩
    exact hw.1.continuous
  have hlo_bd : ∀ t : ℝ, 0 ≤ φ_lo t ∧ φ_lo t ≤ P.Uₑ :=
    fun t ↦ ⟨(h_sandwich t).1, (h_sandwich t).2.1.trans (h_sandwich t).2.2⟩
  have hhi_bd : ∀ t : ℝ, 0 ≤ φ_hi t ∧ φ_hi t ≤ P.Uₑ :=
    fun t ↦ ⟨(h_sandwich t).1.trans (h_sandwich t).2.1, (h_sandwich t).2.2⟩
  have hlo_step := (lemma_3_4_quasiLower_of_kernel P hβ hG_pos hG_int hG_mass hne
    hdecG hdecDD hdecRD h_lo hlo_bd).2
  have hhi_step := (lemma_3_4_quasiUpper_of_kernel P hβ hG_pos hG_int hG_mass hne
    hdecG hdecDD hdecRD h_hi hhi_bd).2
  let seq : ℕ → ℝ → ℝ := Nat.rec φ_lo (fun _ ψ ↦ nicholsonPerron P β ψ)
  have hseq_prop : ∀ n : ℕ, Continuous (seq n) ∧ Monotone (seq n) ∧
      (∀ t : ℝ, 0 ≤ seq n t ∧ seq n t ≤ seq (n + 1) t ∧ seq (n + 1) t ≤ φ_hi t) := by
    intro n
    induction n with
    | zero =>
        refine ⟨hc_lo, h_mono_lo, fun t ↦ ⟨(h_sandwich t).1, (hlo_step t).1, ?_⟩⟩
        exact (nicholsonPerron_mono P hβ hG_pos hG_int hc_lo
          ((isWaveQuasiUpperSolution_iff.mp h_hi).choose_spec.1.1.continuous)
          hlo_bd hhi_bd (fun s ↦ (h_sandwich s).2.1) t).trans (hhi_step t).2
    | succ n ih =>
        rcases ih with ⟨hc_n, hmono_n, hbd_n⟩
        have hbd_n_Ue : ∀ s : ℝ, 0 ≤ seq n s ∧ seq n s ≤ P.Uₑ := fun s ↦
          ⟨(hbd_n s).1, (hbd_n s).2.1.trans ((hbd_n s).2.2.trans (h_sandwich s).2.2)⟩
        have hbd_succ_Ue : ∀ s : ℝ, 0 ≤ seq (n + 1) s ∧ seq (n + 1) s ≤ P.Uₑ := fun s ↦
          ⟨(hbd_n s).1.trans (hbd_n s).2.1, (hbd_n s).2.2.trans (h_sandwich s).2.2⟩
        have hc_succ : Continuous (seq (n + 1)) :=
          (nicholsonPerron_isBC2_and_ode P hβ hne hdecG hdecDD hdecRD hc_n hbd_n_Ue).1.1.continuous
        have hmono_succ : Monotone (seq (n + 1)) :=
          nicholsonPerron_monotone_in_t P hβ hG_pos hG_int hc_n hmono_n hbd_n_Ue
        refine ⟨hc_succ, hmono_succ, fun t ↦ ⟨(hbd_succ_Ue t).1, ?_, ?_⟩⟩
        · exact nicholsonPerron_mono P hβ hG_pos hG_int hc_n hc_succ hbd_n_Ue hbd_succ_Ue
            (fun s ↦ (hbd_n s).2.1) t
        · exact (nicholsonPerron_mono P hβ hG_pos hG_int hc_succ
            ((isWaveQuasiUpperSolution_iff.mp h_hi).choose_spec.1.1.continuous)
            hbd_succ_Ue hhi_bd (fun s ↦ (hbd_n s).2.2) t).trans (hhi_step t).2
  have hseq_mono : ∀ t : ℝ, Monotone (fun n : ℕ ↦ seq n t) :=
    fun t ↦ monotone_nat_of_le_succ fun n ↦ (hseq_prop n).2.2 t |>.2.1
  have hseq_bdd : ∀ t : ℝ, BddAbove (range (fun n : ℕ ↦ seq n t)) := fun t ↦
    ⟨P.Uₑ, by
      rintro _ ⟨n, rfl⟩
      exact ((hseq_prop n).2.2 t).2.1.trans (((hseq_prop n).2.2 t).2.2.trans (h_sandwich t).2.2)⟩
  let φ : ℝ → ℝ := fun t ↦ ⨆ n : ℕ, seq n t
  have hφ_lim : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ seq n t) atTop (𝓝 (φ t)) :=
    fun t ↦ tendsto_atTop_ciSup (hseq_mono t) (hseq_bdd t)
  have hφ_sandwich : ∀ t : ℝ, φ_lo t ≤ φ t ∧ φ t ≤ φ_hi t := fun t ↦
    ⟨le_ciSup (hseq_bdd t) 0, ciSup_le fun n ↦
      ((hseq_prop n).2.2 t).2.1.trans ((hseq_prop n).2.2 t).2.2⟩
  have hφ_bd : ∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ P.Uₑ :=
    fun t ↦ ⟨(h_sandwich t).1.trans (hφ_sandwich t).1, (hφ_sandwich t).2.trans (h_sandwich t).2.2⟩
  have hφ_mono : Monotone φ := fun t₁ t₂ ht ↦
    ciSup_mono (hseq_bdd t₂) fun n ↦ (hseq_prop n).2.1 ht
  have hd_pos : 0 < P.δ + β := by linarith [P.hδ]
  rcases hdecG with ⟨σG, hσG, KG, hG_dec⟩
  rcases hdecDD with ⟨σD, hσD, KD, hDD_dec⟩
  let L_const : ℝ := ((P.δ + β) * P.Uₑ) *
    ((∫ s : ℝ, |greenZeroDeriv P.c (P.δ + β) s|) +
      (∫ v : ℝ, |greenDiffDeriv P.c (P.δ + β) P.r₁ v|))
  have hseq_lip : ∀ n : ℕ, ∀ x y : ℝ, |seq (n + 1) y - seq (n + 1) x| ≤ L_const * |y - x| := by
    intro n x y
    have hc_n := (hseq_prop n).1
    have hbd_n : ∀ s : ℝ, 0 ≤ seq n s ∧ seq n s ≤ P.Uₑ := fun s ↦
      ⟨(hseq_prop n).2.2 s |>.1,
        ((hseq_prop n).2.2 s |>.2.1).trans (((hseq_prop n).2.2 s |>.2.2).trans (h_sandwich s).2.2)⟩
    have hbc_succ := (nicholsonPerron_isBC2_and_ode P hβ hne
      ⟨σG, hσG, KG, hG_dec⟩ ⟨σD, hσD, KD, hDD_dec⟩ hdecRD hc_n hbd_n).1
    have hH_cont := nicholsonH_continuous P β hc_n
    have hH_bd : ∀ s : ℝ, |nicholsonH P β (seq n) s| ≤ (P.δ + β) * P.Uₑ := fun s ↦ by
      have hb := nicholsonH_bounds P hβ hbd_n s; rw [abs_of_nonneg hb.1]; exact hb.2
    have hderiv_bd : ∀ z : ℝ, |deriv (seq (n + 1)) z| ≤ L_const := fun z ↦
      perronOp_abs_deriv_le hd_pos hne ⟨σG, hσG, KG, hG_dec⟩ ⟨σD, hσD, KD, hDD_dec⟩
        hH_cont hH_bd z
    exact lipschitz_of_abs_deriv_le hbc_succ.1 hderiv_bd x y
  have hφ_lip : ∀ x y : ℝ, |φ y - φ x| ≤ L_const * |y - x| := fun x y ↦ by
    have hlim_sub : Tendsto (fun n : ℕ ↦ |seq (n + 1) y - seq (n + 1) x|) atTop
        (𝓝 |φ y - φ x|) :=
      ((hφ_lim y).comp (tendsto_add_atTop_nat 1)).sub
        ((hφ_lim x).comp (tendsto_add_atTop_nat 1)) |>.abs
    exact le_of_tendsto hlim_sub (Eventually.of_forall fun n ↦ hseq_lip n x y)
  have hc_φ : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hL_pos : 0 < max L_const 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨ε / max L_const 1, div_pos hε hL_pos, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |φ y - φ x| ≤ L_const * |y - x| := hφ_lip x y
      _ ≤ max L_const 1 * |y - x| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      _ < max L_const 1 * (ε / max L_const 1) := mul_lt_mul_of_pos_left hy hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  have hφ_fixed : ∀ t : ℝ, φ t = nicholsonPerron P β φ t := fun t ↦ by
    have hg_sh : Integrable (fun s : ℝ ↦ greenKernel P.c (P.δ + β) P.r₁ (t - s)) volume := by
      simpa [sub_eq_add_neg] using (hG_int.comp_add_left t).comp_neg
    have hmeas_n : ∀ n : ℕ, AEStronglyMeasurable (fun s : ℝ ↦
        greenKernel P.c (P.δ + β) P.r₁ (t - s) * nicholsonH P β (seq n) s) volume := fun n ↦
      hg_sh.aestronglyMeasurable.mul
        (nicholsonH_continuous P β (hseq_prop n).1).aestronglyMeasurable
    have hbd_n : ∀ n : ℕ, ∀ᵐ s ∂volume, ‖greenKernel P.c (P.δ + β) P.r₁ (t - s) *
        nicholsonH P β (seq n) s‖ ≤
        greenKernel P.c (P.δ + β) P.r₁ (t - s) * ((P.δ + β) * P.Uₑ) := fun n ↦
      Eventually.of_forall fun s ↦ by
        have hbd_ns : ∀ r : ℝ, 0 ≤ seq n r ∧ seq n r ≤ P.Uₑ := fun r ↦
          ⟨(hseq_prop n).2.2 r |>.1,
            ((hseq_prop n).2.2 r |>.2.1).trans
              (((hseq_prop n).2.2 r |>.2.2).trans (h_sandwich r).2.2)⟩
        have hb := nicholsonH_bounds P hβ hbd_ns s
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_pos _), abs_of_nonneg hb.1]
        exact mul_le_mul_of_nonneg_left hb.2 (hG_pos _)
    have hpt : ∀ᵐ s ∂volume, Tendsto (fun n : ℕ ↦ greenKernel P.c (P.δ + β) P.r₁ (t - s) *
        nicholsonH P β (seq n) s) atTop
        (𝓝 (greenKernel P.c (P.δ + β) P.r₁ (t - s) * nicholsonH P β φ s)) :=
      Eventually.of_forall fun s ↦ by
        have h1 := hφ_lim (s + (P.r₁ - P.r₂))
        have h2 := hφ_lim (s + P.r₁)
        have hH_lim : Tendsto (fun n : ℕ ↦ nicholsonH P β (seq n) s) atTop
            (𝓝 (nicholsonH P β φ s)) := by
          simp only [nicholsonH_apply]
          exact (((tendsto_const_nhds.mul h1).mul
            (Real.continuous_exp.continuousAt.tendsto.comp
              (tendsto_const_nhds.mul h1))).add (tendsto_const_nhds.mul h2))
        exact tendsto_const_nhds.mul hH_lim
    have ht_int := tendsto_integral_of_dominated_convergence
      (fun s ↦ greenKernel P.c (P.δ + β) P.r₁ (t - s) * ((P.δ + β) * P.Uₑ))
      hmeas_n (hg_sh.mul_const _) hbd_n hpt
    have ht_lhs : Tendsto (fun n : ℕ ↦ ∫ s : ℝ,
        greenKernel P.c (P.δ + β) P.r₁ (t - s) * nicholsonH P β (seq n) s) atTop (𝓝 (φ t)) := by
      have h0 : Tendsto (fun n : ℕ ↦ seq (n + 1) t) atTop (𝓝 (φ t)) :=
        (hφ_lim t).comp (tendsto_add_atTop_nat 1)
      refine h0.congr fun n ↦ ?_
      change nicholsonPerron P β (seq n) t = _
      rw [nicholsonPerron_apply, perronOp_apply]
    rw [nicholsonPerron_apply, perronOp_apply]
    exact tendsto_nhds_unique ht_lhs ht_int
  have hφ_ode := nicholsonPerron_isBC2_and_ode P hβ hne ⟨σG, hσG, KG, hG_dec⟩
    ⟨σD, hσD, KD, hDD_dec⟩ hdecRD hc_φ hφ_bd
  have hφ_bc2 : IsBC2 φ := by
    rw [show φ = nicholsonPerron P β φ from funext hφ_fixed]
    exact hφ_ode.1
  have hφ_wave : ∀ t : ℝ, nicholsonWaveEval P φ (deriv (deriv φ) t) t = 0 := fun t ↦ by
    have hfun : φ = nicholsonPerron P β φ := funext hφ_fixed
    rw [hfun, hφ_ode.2 t]
    have hF_eq : nicholsonPerron P β φ = φ := (funext hφ_fixed).symm
    rw [hF_eq]; ring
  have hφ_bot : Tendsto φ atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_bot_hi
      (fun t ↦ (hφ_bd t).1) (fun t ↦ (hφ_sandwich t).2)
  have hφ_top : Tendsto φ atTop (𝓝 P.Uₑ) := by
    let L : ℝ := ⨆ t : ℝ, φ t
    have hφ_bdd_t : BddAbove (range φ) := ⟨P.Uₑ, by rintro _ ⟨t, rfl⟩; exact (hφ_bd t).2⟩
    have ht_L : Tendsto φ atTop (𝓝 L) := tendsto_atTop_ciSup hφ_mono hφ_bdd_t
    rcases h_pos_lo with ⟨t₀, ht₀⟩
    have hL_pos : 0 < L := lt_of_lt_of_le (lt_of_lt_of_le ht₀ (hφ_sandwich t₀).1)
      (le_ciSup hφ_bdd_t t₀)
    have hL_le : L ≤ P.Uₑ := ciSup_le fun t ↦ (hφ_bd t).2
    have hH_cont := nicholsonH_continuous P β hc_φ
    have hmeas_t : ∀ t : ℝ, AEStronglyMeasurable (fun u : ℝ ↦
        greenKernel P.c (P.δ + β) P.r₁ u * nicholsonH P β φ (t - u)) volume := fun t ↦
      hG_int.aestronglyMeasurable.mul
        (hH_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hbd_t : ∀ t u : ℝ, ‖greenKernel P.c (P.δ + β) P.r₁ u * nicholsonH P β φ (t - u)‖ ≤
        greenKernel P.c (P.δ + β) P.r₁ u * ((P.δ + β) * P.Uₑ) := fun t u ↦ by
      have hb := nicholsonH_bounds P hβ hφ_bd (t - u)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_pos u), abs_of_nonneg hb.1]
      exact mul_le_mul_of_nonneg_left hb.2 (hG_pos u)
    have hpt_t : ∀ᵐ u ∂volume, Tendsto (fun t : ℝ ↦ greenKernel P.c (P.δ + β) P.r₁ u *
        nicholsonH P β φ (t - u)) atTop
        (𝓝 (greenKernel P.c (P.δ + β) P.r₁ u *
          (P.p * L * Real.exp (-P.a * L) + β * L))) := Eventually.of_forall fun u ↦ by
      have h1 : Tendsto (fun t : ℝ ↦ φ (t - (u - (P.r₁ - P.r₂)))) atTop (𝓝 L) :=
        ht_L.comp (tendsto_sub_const_atTop _)
      have h2 : Tendsto (fun t : ℝ ↦ φ (t - (u - P.r₁))) atTop (𝓝 L) :=
        ht_L.comp (tendsto_sub_const_atTop _)
      have hH_L : Tendsto (fun t : ℝ ↦ nicholsonH P β φ (t - u)) atTop
          (𝓝 (P.p * L * Real.exp (-P.a * L) + β * L)) := by
        have hid : (fun t : ℝ ↦ nicholsonH P β φ (t - u)) = fun t ↦
            P.p * φ (t - (u - (P.r₁ - P.r₂))) *
              Real.exp (-P.a * φ (t - (u - (P.r₁ - P.r₂)))) + β * φ (t - (u - P.r₁)) := by
          ext t; simp [nicholsonH_apply]; ring_nf
        rw [hid]
        exact (((tendsto_const_nhds.mul h1).mul
          (Real.continuous_exp.continuousAt.tendsto.comp
            (tendsto_const_nhds.mul h1))).add (tendsto_const_nhds.mul h2))
      exact tendsto_const_nhds.mul hH_L
    have hlim_int := tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ greenKernel P.c (P.δ + β) P.r₁ u * ((P.δ + β) * P.Uₑ))
      (Eventually.of_forall hmeas_t)
      (Eventually.of_forall fun t ↦ Eventually.of_forall (hbd_t t))
      (hG_int.mul_const _) hpt_t
    have hrew : ∀ t : ℝ, φ t =
        ∫ u : ℝ, greenKernel P.c (P.δ + β) P.r₁ u * nicholsonH P β φ (t - u) := fun t ↦ by
      rw [hφ_fixed t, nicholsonPerron_apply, perronOp_apply]
      simpa only [sub_sub_cancel] using integral_sub_left_eq_self
        (fun u : ℝ ↦ greenKernel P.c (P.δ + β) P.r₁ u * nicholsonH P β φ (t - u)) volume t
    have heq_L : L = (P.δ + β)⁻¹ * (P.p * L * Real.exp (-P.a * L) + β * L) := by
      have ht_int : Tendsto (fun t : ℝ ↦ ∫ u : ℝ,
          greenKernel P.c (P.δ + β) P.r₁ u * nicholsonH P β φ (t - u)) atTop (𝓝 L) :=
        ht_L.congr hrew
      have heval : ∫ u : ℝ, greenKernel P.c (P.δ + β) P.r₁ u *
          (P.p * L * Real.exp (-P.a * L) + β * L) =
          (P.δ + β)⁻¹ * (P.p * L * Real.exp (-P.a * L) + β * L) := by
        rw [integral_mul_const, hG_mass, mul_comm]
      rw [heval] at hlim_int
      exact tendsto_nhds_unique ht_int hlim_int
    have hδL : P.δ * L = P.p * L * Real.exp (-P.a * L) := by
      have hmul := congrArg (fun x ↦ (P.δ + β) * x) heq_L
      rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at hmul
      linarith
    have hexp_eq : Real.exp (P.a * L) = P.p / P.δ := by
      have h1 : P.δ = P.p * Real.exp (-P.a * L) := by
        have : L * P.δ = L * (P.p * Real.exp (-P.a * L)) := by linarith
        exact mul_left_cancel₀ hL_pos.ne' this
      have h2 : P.δ * Real.exp (P.a * L) = P.p := by
        calc P.δ * Real.exp (P.a * L) = (P.p * Real.exp (-P.a * L)) * Real.exp (P.a * L) := by
              rw [← h1]
          _ = P.p * (Real.exp (-(P.a * L)) * Real.exp (P.a * L)) := by
              rw [neg_mul]; ring
          _ = P.p := by rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
      exact (eq_div_iff P.hδ.ne').mpr (by linarith)
    have hL_Ue : L = P.Uₑ := by
      have hlog := congrArg Real.log hexp_eq
      rw [Real.log_exp] at hlog
      rw [Params.Uₑ_def, ← hlog]
      field_simp [P.ha.ne']
    rwa [hL_Ue] at ht_L
  exact ⟨φ, ⟨hφ_bc2, hφ_wave, hφ_mono, hφ_bd, hφ_bot, hφ_top⟩, hφ_sandwich⟩

/-- Theorem 3.5 (`main.tex:237–241`, kernel-hypothesis form in `GammaProfile P`): given an
upper solution `φ_hi` and lower solution `φ_lo` in `GammaProfile P` with `0 ≤ φ_lo ≤ φ_hi`,
there exists a monotone `BC²` traveling wave `IsTravelingWave P φ` between `φ_lo` and `φ_hi`.
-/
theorem theorem_3_5_of_kernel (P : Params) {β : ℝ} (hβ : 0 ≤ β)
    (hG_pos : ∀ u : ℝ, 0 ≤ greenKernel P.c (P.δ + β) P.r₁ u)
    (hG_int : Integrable (greenKernel P.c (P.δ + β) P.r₁) volume)
    (hG_mass : ∫ u : ℝ, greenKernel P.c (P.δ + β) P.r₁ u = (P.δ + β)⁻¹)
    (hne : ∀ ξ : ℝ, greenDenom P.c (P.δ + β) P.r₁ (ξ : ℂ) ≠ 0)
    (hdecG : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenKernel P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecDD : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenDiffDeriv P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecRD : ∃ σ > 0, ∃ K : ℝ,
      ∀ u : ℝ, |greenRemDeriv P.c (P.δ + β) P.r₁ u| ≤ K * Real.exp (-σ * |u|))
    {φ_lo φ_hi : ℝ → ℝ}
    (h_hi : IsWaveUpperSolution P φ_hi) (h_lo : IsWaveLowerSolution P φ_lo)
    (hΓ_hi : φ_hi ∈ GammaProfile P) (hΓ_lo : φ_lo ∈ GammaProfile P)
    (hle : ∀ t : ℝ, 0 ≤ φ_lo t ∧ φ_lo t ≤ φ_hi t) :
    ∃ φ : ℝ → ℝ, IsTravelingWave P φ ∧ ∀ t : ℝ, φ_lo t ≤ φ t ∧ φ t ≤ φ_hi t := by
  rw [mem_gammaProfile_iff] at hΓ_hi hΓ_lo
  have h_pos_lo : ∃ t₀ : ℝ, 0 < φ_lo t₀ :=
    (hΓ_lo.2.2.2.2.eventually (Ioi_mem_nhds P.Uₑ_pos)).exists
  have h_lo_q : IsWaveQuasiLowerSolution P φ_lo := IsLowerSolution.toQuasi h_lo
  have h_hi_q : IsWaveQuasiUpperSolution P φ_hi := IsUpperSolution.toQuasi h_hi
  exact theorem_3_5_of_quasi_of_kernel P hβ hG_pos hG_int hG_mass hne hdecG hdecDD hdecRD
    h_lo_q h_hi_q hΓ_lo.2.1 h_pos_lo hΓ_hi.2.2.2.1
    fun t ↦ ⟨(hle t).1, (hle t).2, (hΓ_hi.2.2.1 t).2⟩

/-- Generalized small-delay Theorem 3.5 for quasi-lower/quasi-upper pairs. -/
theorem theorem_3_5_quasi (p δ a c : ℝ) (hp : 0 < p) (hδ : 0 < δ) (ha : 0 < a)
    (hgt : 1 < p / δ) (hle : p / δ ≤ Real.exp 1) (hc : 0 < c) :
    ∃ R₀ > 0, ∀ (τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂), c * τ₁ < R₀ →
      let P : Params :=
        { p := p, δ := δ, a := a, c := c, τ₁ := τ₁, τ₂ := τ₂, hp := hp, hδ := hδ, ha := ha,
          hc := hc, hτ₁ := hτ₁, hτ₂ := hτ₂, h_ratio_gt := hgt, h_ratio_le := hle }
      ∀ φ_lo φ_hi : ℝ → ℝ,
        IsWaveQuasiLowerSolution P φ_lo → IsWaveQuasiUpperSolution P φ_hi →
        Monotone φ_lo → (∃ t₀ : ℝ, 0 < φ_lo t₀) → Tendsto φ_hi atBot (𝓝 0) →
        (∀ t : ℝ, 0 ≤ φ_lo t ∧ φ_lo t ≤ φ_hi t ∧ φ_hi t ≤ P.Uₑ) →
        ∃ φ : ℝ → ℝ, IsTravelingWave P φ ∧ ∀ t : ℝ, φ_lo t ≤ φ t ∧ φ t ≤ φ_hi t := by
  obtain ⟨R₀, hR₀, hreg⟩ := perron_small_delay_regime c (δ + δ) hc (by linarith)
  refine ⟨R₀, hR₀, fun τ₁ τ₂ hτ₁ hτ₂ hr₁_lt ↦ ?_⟩
  intro P φ_lo φ_hi hlo hhi hmono_lo hpos_lo hbot_hi hsw
  have hr₁_mem : P.r₁ ∈ Ico 0 R₀ := ⟨P.r₁_pos.le, by simpa [Params.r₁_def] using hr₁_lt⟩
  rcases hreg P.r₁ hr₁_mem with
    ⟨hG_pos, _, hG_int, hG_mass, hne, ⟨σG, hσG, KG, _, hdecG⟩,
      ⟨σD, hσD, KD, _, hdecDD⟩, ⟨σR, hσR, KR, _, hdecRD⟩⟩
  exact theorem_3_5_of_quasi_of_kernel P P.hδ.le (fun u ↦ (hG_pos u).le) hG_int hG_mass hne
    ⟨σG, hσG, KG, hdecG⟩ ⟨σD, hσD, KD, hdecDD⟩ ⟨σR, hσR, KR, hdecRD⟩
    hlo hhi hmono_lo hpos_lo hbot_hi hsw

/-- Theorem 3.5 (`main.tex:237–241`, small-delay regime): assuming `(H1)` and `(H2)` (satisfied
by the Nicholson model with `β = δ`), for sufficiently small `r₁ = c * τ₁ > 0` any upper and
lower solution pair in `GammaProfile P` with `0 ≤ φ_lo ≤ φ_hi` yields a monotone traveling wave
solution `IsTravelingWave P φ` of Eq. `(Wave1)` sandwiched between `φ_lo` and `φ_hi`. -/
theorem theorem_3_5 (p δ a c : ℝ) (hp : 0 < p) (hδ : 0 < δ) (ha : 0 < a) (hgt : 1 < p / δ)
    (hle : p / δ ≤ Real.exp 1) (hc : 0 < c) :
    ∃ R₀ > 0, ∀ (τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂), c * τ₁ < R₀ →
      let P : Params :=
        { p := p, δ := δ, a := a, c := c, τ₁ := τ₁, τ₂ := τ₂, hp := hp, hδ := hδ, ha := ha,
          hc := hc, hτ₁ := hτ₁, hτ₂ := hτ₂, h_ratio_gt := hgt, h_ratio_le := hle }
      ∀ φ_lo φ_hi : ℝ → ℝ,
        IsWaveUpperSolution P φ_hi → IsWaveLowerSolution P φ_lo →
        φ_hi ∈ GammaProfile P → φ_lo ∈ GammaProfile P →
        (∀ t : ℝ, 0 ≤ φ_lo t ∧ φ_lo t ≤ φ_hi t) →
        ∃ φ : ℝ → ℝ, IsTravelingWave P φ ∧ ∀ t : ℝ, φ_lo t ≤ φ t ∧ φ t ≤ φ_hi t := by
  obtain ⟨R₀, hR₀, hquasi⟩ := theorem_3_5_quasi p δ a c hp hδ ha hgt hle hc
  refine ⟨R₀, hR₀, fun τ₁ τ₂ hτ₁ hτ₂ hr₁_lt ↦ ?_⟩
  intro P φ_lo φ_hi hhi hlo hΓ_hi hΓ_lo hle_s
  rw [mem_gammaProfile_iff] at hΓ_hi hΓ_lo
  have hpos_lo : ∃ t₀ : ℝ, 0 < φ_lo t₀ :=
    (hΓ_lo.2.2.2.2.eventually (Ioi_mem_nhds P.Uₑ_pos)).exists
  exact hquasi τ₁ τ₂ hτ₁ hτ₂ hr₁_lt φ_lo φ_hi (IsLowerSolution.toQuasi hlo)
    (IsUpperSolution.toQuasi hhi) hΓ_lo.2.1 hpos_lo hΓ_hi.2.2.2.1
    fun t ↦ ⟨(hle_s t).1, (hle_s t).2, (hΓ_hi.2.2.1 t).2⟩

end

end Papers.arxiv_2304_04847
