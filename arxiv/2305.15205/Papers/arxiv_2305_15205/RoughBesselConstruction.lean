module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuliya Mishura, Anton Yurchenko-Tytarenko,
   "Parameter estimation in rough Bessel model", arXiv:2305.15205,
   https://arxiv.org/abs/2305.15205v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Papers.arxiv_2305_15205.FractionalBrownianHolder

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Construction of the Rough Bessel Process, Local Time, and Finiteness Bounds

This module formalizes the pathwise construction and fundamental properties of the rough Bessel
process `X^H` driven by a fractional Brownian motion `B^H` (`arXiv:2305.15205v1`, Section 2 and
Appendix A):

1. **Regularized pre-limit SDE**: defines `roughBesselDrift a ε x = a / (max x 0 + ε)`, proves
   equivalence with `a / (x * 𝟙_{(0, ∞)}(x) + ε)` and global Lipschitzness with constant
   `a / ε ^ 2`, and constructs the unique pathwise solution `roughBesselPreLimit` via
   `ProbabilityTheory.pathwiseFlow`.
2. **Comparison principle**: establishes pathwise monotonicity `X^H_{ε₂}(t) ≤ X^H_{ε₁}(t)` for
   `0 < ε₁ < ε₂`.
3. **Appendix A finiteness bounds**: proves the uniform bound for `ε = 1`, the uniform bound for
   all `ε ∈ (0, 1]` on Hölder sample paths, and pathwise and almost-sure upper boundedness of
   `(X^H_{1/(n+1)}(t))_{n ∈ ℕ}` for `t ≥ 0`.
4. **Limit process `X^H`, local time `L^H`, and remainder `R^H`**: defines `roughBessel` as the
   pointwise `liminf` (equal to the monotone limit as `ε → 0⁺`), proves nonnegativity
   `0 ≤ X^H(t)`, Fatou's lemma `∫₀ᵗ (X^H(s))⁻¹ ds ≤ L^H(t)`, almost-everywhere strict positivity
   `0 < X^H(s)` on `(0, t]` and `[0, ∞)`, interval integrability of `1 / X^H`, and the
   decomposition `X^H(t) = x₀ + a ∫₀ᵗ (X^H(s))⁻¹ ds + σ B^H(t) + a R^H(t)`.

## Main declarations

* `roughBesselDrift`, `roughBesselDrift_eq_indicator`, `lipschitzWith_roughBesselDrift`:
  regularized pre-limit drift and its global Lipschitz bound.
* `roughBesselPreLimit`, `continuous_roughBesselPreLimit`, `roughBesselPreLimit_zero`,
  `roughBesselPreLimit_eq_integral`, `eqOn_roughBesselPreLimit_of_solves`,
  `roughBesselPreLimit_antitone_eps`: pre-limit solution, integral equation, uniqueness, and
  comparison in `ε`.
* `abs_roughBesselPreLimit_one_le`, `ae_sSup_abs_roughBesselPreLimit_one_le`,
  `abs_roughBesselPreLimit_lt`, `ae_abs_roughBesselPreLimit_lt`,
  `bddAbove_range_roughBesselPreLimit`, `ae_bddAbove_range_roughBesselPreLimit`: uniform
  pre-limit bounds and finiteness of the monotone limit.
* `roughBessel`, `roughBessel_zero`, `tendsto_roughBesselPreLimit_atTop`,
  `tendsto_roughBesselPreLimit_nhdsGT`, `ae_tendsto_roughBesselPreLimit_nhdsGT`,
  `roughBesselLocalTime`, `tendsto_integral_inv_preLimit_roughBesselLocalTime`,
  `roughBessel_eq_add_localTime`, `roughBessel_nonneg`, `lintegral_inv_roughBessel_le_localTime`,
  `ae_roughBessel_pos`, `ae_roughBessel_nonneg_and_ae_pos`, `intervalIntegrable_inv_roughBessel`,
  `roughBesselRemainder`, `roughBessel_eq_integral_add_remainder`: rough Bessel process, local time,
  positivity, Fatou bound, and integral decomposition.

## Source correspondence

* `main.tex` (`arXiv:2305.15205v1`):
  * `\label{sec: theory}`, `\label{eq: pre-limit process}`: `roughBesselDrift`,
    `roughBesselDrift_eq_indicator`, `lipschitzWith_roughBesselDrift`, `roughBesselPreLimit`,
    `continuous_roughBesselPreLimit`, `roughBesselPreLimit_zero`,
    `roughBesselPreLimit_eq_integral`, `eqOn_roughBesselPreLimit_of_solves`.
  * `\label{eq: comparison}`: `roughBesselPreLimit_antitone_eps`.
  * `\label{eq: limit process}`: `roughBessel`, `roughBessel_zero`,
    `tendsto_roughBesselPreLimit_atTop`, `tendsto_roughBesselPreLimit_nhdsGT`,
    `ae_tendsto_roughBesselPreLimit_nhdsGT`.
  * `\label{rem: properties of RBP}`: `roughBessel_nonneg`,
    `lintegral_inv_roughBessel_le_localTime`, `ae_roughBessel_pos`,
    `ae_roughBessel_nonneg_and_ae_pos`, `intervalIntegrable_inv_roughBessel`.
  * `\label{eq: L}`, `\label{eq: equation for X}`:
    `roughBesselLocalTime`, `tendsto_integral_inv_preLimit_roughBesselLocalTime`,
    `roughBessel_eq_add_localTime`, `roughBesselRemainder`,
    `roughBessel_eq_integral_add_remainder`.
  * `\label{app: properties of X}`, `\label{th: appendix theorem}`:
    `abs_roughBesselPreLimit_one_le`, `ae_sSup_abs_roughBesselPreLimit_one_le`,
    `abs_roughBesselPreLimit_lt`, `ae_abs_roughBesselPreLimit_lt`,
    `bddAbove_range_roughBesselPreLimit`, `ae_bddAbove_range_roughBesselPreLimit`,
    `ae_tendsto_roughBesselPreLimit_nhdsGT`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_15205

/-! ### Section 1: Regularized pre-limit SDE -/

/-- Regularized drift `x ↦ a / (max x 0 + ε)` of the pre-limit rough Bessel equation. -/
def roughBesselDrift (a eps x : ℝ) : ℝ := a / (max x 0 + eps)

/-- Definitional unfolding of `roughBesselDrift`. -/
theorem roughBesselDrift_def (a eps x : ℝ) :
    roughBesselDrift a eps x = a / (max x 0 + eps) := by
  rfl

/-- Equivalence between `roughBesselDrift a eps x` and `a / (x * 𝟙_{(0, ∞)}(x) + ε)`. -/
theorem roughBesselDrift_eq_indicator (a eps x : ℝ) :
    roughBesselDrift a eps x = a / (x * Set.indicator (Set.Ioi 0) 1 x + eps) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [roughBesselDrift_def, max_eq_right hx, Set.indicator_of_notMem (not_lt.mpr hx), mul_zero]
  · rw [roughBesselDrift_def, max_eq_left hx.le, Set.indicator_of_mem hx, Pi.one_apply, mul_one]

/-- For `0 ≤ a` and `0 < ε`, `roughBesselDrift a ε` is globally Lipschitz with constant
`a / ε ^ 2`. -/
theorem lipschitzWith_roughBesselDrift {a eps : ℝ} (ha : 0 ≤ a) (heps : 0 < eps) :
    LipschitzWith ⟨a / eps ^ 2, by positivity⟩ (roughBesselDrift a eps) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hdx : eps ≤ max x 0 + eps := le_add_of_nonneg_left (le_max_right x 0)
  have hdy : eps ≤ max y 0 + eps := le_add_of_nonneg_left (le_max_right y 0)
  have hdx_pos : 0 < max x 0 + eps := heps.trans_le hdx
  have hdy_pos : 0 < max y 0 + eps := heps.trans_le hdy
  have hprod_ge : eps ^ 2 ≤ (max x 0 + eps) * (max y 0 + eps) := by nlinarith [sq_nonneg eps]
  have hmax : |max y 0 - max x 0| ≤ |x - y| := by
    rw [abs_sub_comm]
    rcases le_or_gt x 0 with hx | hx <;> rcases le_or_gt y 0 with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy.le, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx.le, max_eq_right hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx.le, max_eq_left hy.le]
  rw [Real.dist_eq, Real.dist_eq, roughBesselDrift_def, roughBesselDrift_def,
    div_sub_div _ _ hdx_pos.ne' hdy_pos.ne', abs_div,
    abs_of_pos (mul_pos hdx_pos hdy_pos), div_le_iff₀ (mul_pos hdx_pos hdy_pos)]
  have hnum : |a * (max y 0 + eps) - (max x 0 + eps) * a| = a * |max y 0 - max x 0| := by
    rw [show a * (max y 0 + eps) - (max x 0 + eps) * a = a * (max y 0 - max x 0) by ring,
      abs_mul, abs_of_nonneg ha]
  rw [hnum]
  calc a * |max y 0 - max x 0|
      ≤ a * |x - y| := mul_le_mul_of_nonneg_left hmax ha
    _ = (a / eps ^ 2) * |x - y| * eps ^ 2 := by field_simp [heps.ne']
    _ ≤ (a / eps ^ 2) * |x - y| * ((max x 0 + eps) * (max y 0 + eps)) :=
        mul_le_mul_of_nonneg_left hprod_ge (by positivity)

/-- Pathwise solution `X^H_ε(t)` of the regularized pre-limit rough Bessel SDE starting at `x₀`
with drift `a`, volatility `σ`, driving process `B`, and regularization `ε > 0`. -/
def roughBesselPreLimit {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (eps t : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.pathwiseFlow (roughBesselDrift a eps)
    (fun s ↦ sigma * (B s.toNNReal ω - B 0 ω)) x0 t

/-- Definitional unfolding of `roughBesselPreLimit`. -/
theorem roughBesselPreLimit_def {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (eps t : ℝ)
    (ω : Ω) : roughBesselPreLimit x0 a sigma B eps t ω =
      ProbabilityTheory.pathwiseFlow (roughBesselDrift a eps)
        (fun s ↦ sigma * (B s.toNNReal ω - B 0 ω)) x0 t := by
  rfl

/-- Sample-path continuity of `t ↦ roughBesselPreLimit x0 a sigma B eps t ω` when
`B (·.toNNReal) ω` is continuous. -/
theorem continuous_roughBesselPreLimit {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (eps : ℝ)
    {ω : Ω} (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) :
    Continuous (fun t : ℝ ↦ roughBesselPreLimit x0 a sigma B eps t ω) :=
  ProbabilityTheory.continuous_pathwiseFlow _ (continuous_const.mul (hB.sub continuous_const)) x0

/-- Initial condition `roughBesselPreLimit x0 a sigma B eps 0 ω = x0`. -/
@[simp]
theorem roughBesselPreLimit_zero {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (eps : ℝ) (ω : Ω) :
    roughBesselPreLimit x0 a sigma B eps 0 ω = x0 :=
  ProbabilityTheory.pathwiseFlow_zero _ _ x0

private lemma roughBesselPreLimit_sub_eq_integral {Ω : Type*} (x0 a sigma eps : ℝ)
    (ha : 0 ≤ a) (heps : 0 < eps) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (s t : ℝ) :
    roughBesselPreLimit x0 a sigma B eps t ω - roughBesselPreLimit x0 a sigma B eps s ω =
      (∫ r in s..t, roughBesselDrift a eps (roughBesselPreLimit x0 a sigma B eps r ω)) +
        sigma * (B t.toNNReal ω - B s.toNNReal ω) := by
  have hw : Continuous (fun r : ℝ ↦ sigma * (B r.toNNReal ω - B 0 ω)) :=
    continuous_const.mul (hB.sub continuous_const)
  conv_lhs => rw [roughBesselPreLimit_def, roughBesselPreLimit_def]
  rw [ProbabilityTheory.pathwiseFlow_sub_eq_integral (lipschitzWith_roughBesselDrift ha heps)
    hw x0 s t]
  congr 1; ring

/-- Integral equation satisfied by `roughBesselPreLimit` when `B 0 ω = 0`. -/
theorem roughBesselPreLimit_eq_integral {Ω : Type*} {x0 a sigma eps : ℝ}
    (ha : 0 ≤ a) (heps : 0 < eps) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) (t : ℝ) :
    roughBesselPreLimit x0 a sigma B eps t ω =
      x0 + (∫ s in (0 : ℝ)..t,
        roughBesselDrift a eps (roughBesselPreLimit x0 a sigma B eps s ω)) +
        sigma * B t.toNNReal ω := by
  have hsub := roughBesselPreLimit_sub_eq_integral x0 a sigma eps ha heps hB 0 t
  simp only [roughBesselPreLimit_zero, Real.toNNReal_zero, hB0, sub_zero] at hsub
  linarith

/-- Pathwise uniqueness on `[0, T]` for continuous solutions of the pre-limit rough Bessel integral
equation. -/
theorem eqOn_roughBesselPreLimit_of_solves {Ω : Type*} {x0 a sigma eps T : ℝ}
    (ha : 0 ≤ a) (heps : 0 < eps) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) {γ : ℝ → ℝ}
    (hγ : ProbabilityTheory.SolvesAdditiveIntegralEqOn T (roughBesselDrift a eps)
      (fun s ↦ sigma * B s.toNNReal ω) x0 γ) :
    Set.EqOn γ (fun t ↦ roughBesselPreLimit x0 a sigma B eps t ω) (Set.Icc 0 T) := by
  have hw_eq : (fun s : ℝ ↦ sigma * (B s.toNNReal ω - B 0 ω)) =
      (fun s : ℝ ↦ sigma * B s.toNNReal ω) := by ext s; simp [hB0]
  intro t ht; dsimp only; rw [roughBesselPreLimit_def, hw_eq]
  exact ProbabilityTheory.eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn
    (lipschitzWith_roughBesselDrift ha heps) (continuous_const.mul hB) hγ ht

/-! ### Section 2: Pathwise comparison principle in `ε` -/

private lemma exists_csSup_last_le {f : ℝ → ℝ} (hf : Continuous f) {t c : ℝ}
    (ht : 0 ≤ t) (h0 : f 0 ≤ c) (hct : c < f t) :
    ∃ t0 ∈ Ico 0 t, f t0 = c ∧ ∀ s ∈ Ioc t0 t, c < f s := by
  let S : Set ℝ := {s ∈ Icc 0 t | f s ≤ c}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hf continuous_const)
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t0 : ℝ := sSup S
  have ht0S : t0 ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, h0⟩ hS_bdd
  have ht0_lt : t0 < t := lt_of_le_of_ne ht0S.1.2 fun h_eq ↦ by
    have hle := ht0S.2; rw [h_eq] at hle; linarith
  have hgt : ∀ s ∈ Ioc t0 t, c < f s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht0S.1.1.trans hs.1.le, hs.2⟩, hle⟩) hs.1
  have ht0_eq : f t0 = c := by
    refine le_antisymm ht0S.2 ?_
    let seq : ℕ → ℝ := fun n ↦ t0 + (t - t0) / ((n : ℝ) + 2)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Ioc t0 t := fun n ↦ by
      have hpos : 0 < (t - t0) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht0_lt) (by positivity)
      have hle : (t - t0) / ((n : ℝ) + 2) ≤ t - t0 :=
        div_le_self (sub_nonneg.mpr ht0_lt.le) (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hseq_lim : Tendsto seq atTop (𝓝 t0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (t - t0) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hf.continuousAt.tendsto.comp hseq_lim)
      (Eventually.of_forall fun n ↦ (hgt (seq n) (hseq_mem n)).le)
  exact ⟨t0, ⟨ht0S.1.1, ht0_lt⟩, ht0_eq, hgt⟩

/-- Pathwise comparison principle (`eq: comparison`): for `0 < a` and `0 < ε₁ < ε₂`,
`X^H_{ε₂}(t) ≤ X^H_{ε₁}(t)` for every `t ≥ 0` on continuous driving paths. -/
theorem roughBesselPreLimit_antitone_eps {Ω : Type*} {x0 a sigma eps1 eps2 : ℝ}
    (ha : 0 < a) (heps1 : 0 < eps1) (heps12 : eps1 < eps2)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω))
    {t : ℝ} (ht : 0 ≤ t) :
    roughBesselPreLimit x0 a sigma B eps2 t ω ≤ roughBesselPreLimit x0 a sigma B eps1 t ω := by
  by_contra hlt; push Not at hlt
  let X1 : ℝ → ℝ := fun s ↦ roughBesselPreLimit x0 a sigma B eps1 s ω
  let X2 : ℝ → ℝ := fun s ↦ roughBesselPreLimit x0 a sigma B eps2 s ω
  have hX1_cont : Continuous X1 := continuous_roughBesselPreLimit x0 a sigma B eps1 hB
  have hX2_cont : Continuous X2 := continuous_roughBesselPreLimit x0 a sigma B eps2 hB
  obtain ⟨t0, ht0_mem, ht0_sub, hgt_sub⟩ := exists_csSup_last_le (hX2_cont.sub hX1_cont) ht
    (by simp [X1, X2]) (sub_pos.mpr hlt)
  simp only [Pi.sub_apply] at ht0_sub hgt_sub
  have ht0_eq : X1 t0 = X2 t0 := by linarith
  have hdrift_lt : ∀ s ∈ Ioc t0 t,
      roughBesselDrift a eps2 (X2 s) < roughBesselDrift a eps1 (X1 s) := fun s hs ↦ by
    have hmax_le : max (X1 s) 0 ≤ max (X2 s) 0 := max_le_max_right 0 (by linarith [hgt_sub s hs])
    have hden_pos : 0 < max (X1 s) 0 + eps1 := add_pos_of_nonneg_of_pos (le_max_right _ _) heps1
    exact div_lt_div_of_pos_left ha hden_pos (by linarith)
  have hint_lt :
      (∫ s in t0..t, roughBesselDrift a eps2 (X2 s)) <
        ∫ s in t0..t, roughBesselDrift a eps1 (X1 s) := by
    have hc2 : ContinuousOn (fun s ↦ roughBesselDrift a eps2 (X2 s)) (Icc t0 t) :=
      ((lipschitzWith_roughBesselDrift ha.le (heps1.trans heps12)).continuous.comp
        hX2_cont).continuousOn
    have hc1 : ContinuousOn (fun s ↦ roughBesselDrift a eps1 (X1 s)) (Icc t0 t) :=
      ((lipschitzWith_roughBesselDrift ha.le heps1).continuous.comp hX1_cont).continuousOn
    have hmid_mem : (t0 + t) / 2 ∈ Ioc t0 t := ⟨by linarith [ht0_mem.2], by linarith [ht0_mem.2]⟩
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht0_mem.2
      hc2 hc1 (fun s hs ↦ (hdrift_lt s hs).le)
      ⟨(t0 + t) / 2, Ioc_subset_Icc_self hmid_mem, hdrift_lt _ hmid_mem⟩
  have hsub2 := roughBesselPreLimit_sub_eq_integral x0 a sigma eps2 ha.le
    (heps1.trans heps12) hB t0 t
  have hsub1 := roughBesselPreLimit_sub_eq_integral x0 a sigma eps1 ha.le heps1 hB t0 t
  change X2 t - X2 t0 = _ at hsub2; change X1 t - X1 t0 = _ at hsub1
  linarith

private lemma roughBesselPreLimit_antitone_eps_le {Ω : Type*} {x0 a sigma eps1 eps2 : ℝ}
    (ha : 0 < a) (heps1 : 0 < eps1) (heps12 : eps1 ≤ eps2)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω))
    {t : ℝ} (ht : 0 ≤ t) :
    roughBesselPreLimit x0 a sigma B eps2 t ω ≤ roughBesselPreLimit x0 a sigma B eps1 t ω := by
  rcases heps12.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact roughBesselPreLimit_antitone_eps ha heps1 hlt hB ht

/-! ### Section 3: Appendix A uniform bounds and finiteness -/

private lemma abs_add₃_le (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| := by
  simpa only [Real.norm_eq_abs] using (norm_add₃_le : ‖x + y + z‖ ≤ _)

private lemma exists_osc_bound_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} :
    ∃ M ≥ 0, ∀ s ∈ Icc 0 T, |f s| ≤ M ∧ ∀ r ∈ Icc 0 T, |f s - f r| ≤ 2 * M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s hs ↦ ?_⟩
  have hs_le : |f s| ≤ max M 0 := (hM s hs).trans (le_max_left _ _)
  refine ⟨hs_le, fun r hr ↦ ?_⟩
  have hr_le : |f r| ≤ max M 0 := (hM r hr).trans (le_max_left _ _)
  have htri := abs_sub_le (f s) 0 (f r); rw [sub_zero, zero_sub, abs_neg] at htri; linarith

/-- Uniform bound on `[0, T]` for the `ε = 1` pre-limit process (`prop: appendix prop X1`). -/
theorem abs_roughBesselPreLimit_one_le {Ω : Type*} {x0 a sigma T lam Lam : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0)
    (hB_bound : ∀ s ∈ Icc 0 T, |B s.toNNReal ω| ≤ Lam * T ^ lam)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |roughBesselPreLimit x0 a sigma B 1 t ω| ≤ (x0 + a * T) + sigma * T ^ lam * Lam := by
  have hint_le : |∫ s in (0 : ℝ)..t,
      roughBesselDrift a 1 (roughBesselPreLimit x0 a sigma B 1 s ω)| ≤ a * T := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := a) (a := 0) (b := t)
      (f := fun s ↦ roughBesselDrift a 1 (roughBesselPreLimit x0 a sigma B 1 s ω)) fun s _ ↦ by
        rw [Real.norm_eq_abs, roughBesselDrift_def, abs_div, abs_of_pos ha,
          abs_of_pos (add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one)]
        exact div_le_self ha.le (le_add_of_nonneg_left (le_max_right _ _))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ht.2 ha.le)
  have hB_le : |sigma * B t.toNNReal ω| ≤ sigma * T ^ lam * Lam := by
    rw [abs_mul, abs_of_nonneg hsigma]
    calc sigma * |B t.toNNReal ω| ≤ sigma * (Lam * T ^ lam) :=
          mul_le_mul_of_nonneg_left (hB_bound t ht) hsigma
      _ = sigma * T ^ lam * Lam := by ring
  rw [roughBesselPreLimit_eq_integral ha.le zero_lt_one hB hB0 t]
  have htri := abs_add₃_le x0
    (∫ s in (0 : ℝ)..t, roughBesselDrift a 1 (roughBesselPreLimit x0 a sigma B 1 s ω))
    (sigma * B t.toNNReal ω)
  rw [abs_of_pos hx0] at htri; linarith

/-- Almost-sure uniform bound on `[0, T]` for the `ε = 1` pre-limit process driven by a fractional
Brownian motion (`prop: appendix prop X1`). -/
theorem ae_sSup_abs_roughBesselPreLimit_one_le {Ω : Type*} [MeasurableSpace Ω]
    {H x0 a sigma T lam : ℝ} (hH : 0 < H) (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma)
    (hT : 0 < T) (hlam₀ : 0 < lam) (hlamH : lam < H)
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : ProbabilityTheory.IsFractionalBrownianMotion H B P) :
    ∀ᵐ ω ∂P, sSup ((fun t : ℝ ↦ |roughBesselPreLimit x0 a sigma B 1 t ω|) '' Icc 0 T) ≤
      (x0 + a * T) + sigma * T ^ lam * fbmHolderConst B T lam ω := by
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH,
    ae_holder_bound_of_isFractionalBrownianMotion hB hH hT hlam₀ hlamH] with
    ω hω_cont hω_zero hω_hold
  have hB_cont : Continuous (fun s : ℝ ↦ B s.toNNReal ω) :=
    hω_cont.comp continuous_real_toNNReal
  have hB_bound : ∀ s ∈ Icc 0 T, |B s.toNNReal ω| ≤ fbmHolderConst B T lam ω * T ^ lam := by
    intro s hs
    have h1 := hω_hold s hs 0 ⟨le_rfl, hT.le⟩
    rw [Real.toNNReal_zero, hω_zero, sub_zero, sub_zero, abs_of_nonneg hs.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1 hs.2 hlam₀.le)
      (fbmHolderConst_nonneg B hT.le hlam₀ ω))
  refine csSup_le ⟨|roughBesselPreLimit x0 a sigma B 1 0 ω|, 0, ⟨le_rfl, hT.le⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact abs_roughBesselPreLimit_one_le hx0 ha hsigma hB_cont hω_zero hB_bound ht

private lemma abs_integral_roughBesselDrift_le {x0 a eps s0 t T : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (heps : 0 < eps) (hs0 : 0 ≤ s0) (hst : s0 ≤ t) (htT : t ≤ T)
    {X : ℝ → ℝ} (hlow : ∀ s ∈ Ioc s0 t, x0 / 2 ≤ X s) :
    |∫ s in s0..t, roughBesselDrift a eps (X s)| ≤ a * T * max (2 / x0) 1 := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / x0 * a)
    (a := s0) (b := t) (f := fun s ↦ roughBesselDrift a eps (X s)) fun s hs ↦ by
      rw [uIoc_of_le hst] at hs
      have hden : x0 / 2 ≤ max (X s) 0 + eps := by linarith [hlow s hs, le_max_left (X s) 0]
      rw [Real.norm_eq_abs, roughBesselDrift_def, abs_div, abs_of_pos ha,
        abs_of_pos (by linarith)]
      calc a / (max (X s) 0 + eps)
          ≤ a / (x0 / 2) := div_le_div_of_nonneg_left ha.le (by positivity) hden
        _ = 2 / x0 * a := by field_simp [hx0.ne']
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at h1
  have haT : 0 ≤ a * T := mul_nonneg ha.le (hs0.trans (hst.trans htT))
  calc |∫ s in s0..t, roughBesselDrift a eps (X s)|
      ≤ (2 / x0 * a) * (t - s0) := h1
    _ ≤ (2 / x0 * a) * T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = a * T * (2 / x0) := by ring
    _ ≤ a * T * max (2 / x0) 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) haT

private lemma abs_roughBesselPreLimit_lt_of_osc {Ω : Type*} {x0 a sigma T osc eps : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) (hT : 0 < T) (hosc : 0 ≤ osc)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0)
    (hB_osc : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, |B s₁.toNNReal ω - B s₂.toNNReal ω| ≤ osc)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |roughBesselPreLimit x0 a sigma B eps t ω| <
      x0 + a * T * max (2 / x0) 1 + sigma * osc := by
  let X : ℝ → ℝ := fun s ↦ roughBesselPreLimit x0 a sigma B eps s ω
  have hX_cont : Continuous X := continuous_roughBesselPreLimit x0 a sigma B eps hB
  have haT_pos : 0 < a * T * max (2 / x0) 1 := by
    have : (1 : ℝ) ≤ max (2 / x0) 1 := le_max_right _ _; positivity
  have hso : 0 ≤ sigma * osc := mul_nonneg hsigma hosc
  have hB0_bound : |sigma * B t.toNNReal ω| ≤ sigma * osc := by
    rw [abs_mul, abs_of_nonneg hsigma]
    have hbt := hB_osc t ht 0 ⟨le_rfl, hT.le⟩
    simp only [Real.toNNReal_zero, hB0, sub_zero] at hbt
    exact mul_le_mul_of_nonneg_left hbt hsigma
  by_cases hall : ∀ s ∈ Icc 0 t, x0 / 2 ≤ X s
  · have hint_le : |∫ s in (0 : ℝ)..t, roughBesselDrift a eps (X s)| <
        a * T * max (2 / x0) 1 := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := a / (x0 / 2 + eps))
        (a := 0) (b := t) (f := fun s ↦ roughBesselDrift a eps (X s)) fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs
          have hden : x0 / 2 + eps ≤ max (X s) 0 + eps := by
            linarith [hall s ⟨hs.1.le, hs.2⟩, le_max_left (X s) 0]
          rw [Real.norm_eq_abs, roughBesselDrift_def, abs_div, abs_of_pos ha,
            abs_of_pos (by linarith [le_max_right (X s) 0])]
          exact div_le_div_of_nonneg_left ha.le (by positivity) hden
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
      have h2 : a / (x0 / 2 + eps) < 2 / x0 * a := by
        rw [div_lt_iff₀ (by positivity)]
        have : 2 / x0 * a * (x0 / 2 + eps) = a + 2 / x0 * a * eps := by field_simp [hx0.ne']
        linarith [show 0 < 2 / x0 * a * eps by positivity]
      calc |∫ s in (0 : ℝ)..t, roughBesselDrift a eps (X s)|
          ≤ a / (x0 / 2 + eps) * t := h1
        _ ≤ a / (x0 / 2 + eps) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ < (2 / x0 * a) * T := mul_lt_mul_of_pos_right h2 hT
        _ = a * T * (2 / x0) := by ring
        _ ≤ a * T * max (2 / x0) 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    rw [roughBesselPreLimit_eq_integral ha.le heps0 hB hB0 t]
    have htri := abs_add₃_le x0 (∫ s in (0 : ℝ)..t, roughBesselDrift a eps (X s))
      (sigma * B t.toNNReal ω)
    rw [abs_of_pos hx0] at htri; linarith
  · push Not at hall
    rcases le_total (X t) 0 with ht_nonpos | ht_nonneg
    · have hcomp := roughBesselPreLimit_antitone_eps_le (x0 := x0) (sigma := sigma) (B := B)
        (ω := ω) ha heps0 heps1 hB ht.1
      let X1 : ℝ → ℝ := fun s ↦ roughBesselPreLimit x0 a sigma B 1 s ω
      have hint1 :=
        roughBesselPreLimit_eq_integral (x0 := x0) (sigma := sigma) ha.le zero_lt_one hB hB0 t
      change X1 t = _ at hint1
      have hdrift1_nn : 0 ≤ ∫ s in (0 : ℝ)..t, roughBesselDrift a 1 (X1 s) :=
        intervalIntegral.integral_nonneg ht.1 fun s _ ↦
          div_nonneg ha.le (by linarith [le_max_right (X1 s) 0])
      have hneg_B : -sigma * osc ≤ sigma * B t.toNNReal ω := by linarith [(abs_le.mp hB0_bound).1]
      have hXt_abs : |roughBesselPreLimit x0 a sigma B eps t ω| = -X t := abs_of_nonpos ht_nonpos
      linarith
    · rcases lt_or_ge (X t) (x0 / 2) with ht_mid | ht_high
      · rw [abs_of_nonneg (show 0 ≤ roughBesselPreLimit x0 a sigma B eps t ω from ht_nonneg)]
        dsimp only [X] at ht_mid; linarith
      · rcases ht_high.eq_or_lt with ht_eq | ht_gt
        · rw [abs_of_nonneg (show 0 ≤ roughBesselPreLimit x0 a sigma B eps t ω from ht_nonneg)]
          change X t < _; rw [← ht_eq]; linarith
        · obtain ⟨s_ex, hs_ex_mem, hs_ex_lt⟩ := hall
          obtain ⟨u0, hu0_mem, hu0_eq, hu0_gt⟩ := exists_csSup_last_le
            (hX_cont.comp (continuous_const.add continuous_id)) (sub_nonneg.mpr hs_ex_mem.2)
            (by simpa using hs_ex_lt.le) (by simpa using ht_gt)
          let tau2 : ℝ := s_ex + u0
          have htau2_lt : tau2 < t := by linarith [hu0_mem.2]
          have hint_le := abs_integral_roughBesselDrift_le hx0 ha heps0
            (by linarith [hs_ex_mem.1, hu0_mem.1]) htau2_lt.le ht.2 (X := X) fun s hs ↦ by
              have := hu0_gt (s - s_ex) ⟨by linarith [hs.1], by linarith [hs.2]⟩
              simpa [tau2] using this.le
          have hB_le : |sigma * (B t.toNNReal ω - B tau2.toNNReal ω)| ≤ sigma * osc := by
            rw [abs_mul, abs_of_nonneg hsigma]
            exact mul_le_mul_of_nonneg_left
              (hB_osc t ht tau2 ⟨by linarith [hs_ex_mem.1, hu0_mem.1], htau2_lt.le.trans ht.2⟩)
              hsigma
          have hsub := roughBesselPreLimit_sub_eq_integral x0 a sigma eps ha.le heps0 hB tau2 t
          change X t - X tau2 = (∫ s in tau2..t, roughBesselDrift a eps (X s)) +
            sigma * (B t.toNNReal ω - B tau2.toNNReal ω) at hsub
          have htau2_val : X tau2 = x0 / 2 := hu0_eq
          have h1 := le_abs_self (∫ s in tau2..t, roughBesselDrift a eps (X s))
          have h2 := le_abs_self (sigma * (B t.toNNReal ω - B tau2.toNNReal ω))
          rw [abs_of_nonneg (show 0 ≤ roughBesselPreLimit x0 a sigma B eps t ω from ht_nonneg)]
          change X t < _
          linarith [half_pos hx0]

/-- Uniform strict bound on `[0, T]` for all pre-limit processes with `ε ∈ (0, 1]` on Hölder sample
paths (`prop: finiteness of pre-limit`, `eq: finiteness`). -/
theorem abs_roughBesselPreLimit_lt {Ω : Type*} {x0 a sigma T lam Lam eps : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) (hT : 0 < T) (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) (heps0 : 0 < eps) (heps1 : eps ≤ 1) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0)
    (hB_holder : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T,
      |B s₁.toNNReal ω - B s₂.toNNReal ω| ≤ Lam * |s₁ - s₂| ^ lam)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |roughBesselPreLimit x0 a sigma B eps t ω| <
      x0 + a * T * max (2 / x0) 1 + sigma * T ^ lam * Lam := by
  have hosc : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T,
      |B s₁.toNNReal ω - B s₂.toNNReal ω| ≤ Lam * T ^ lam := by
    intro s₁ hs₁ s₂ hs₂
    have hdiff_le : |s₁ - s₂| ≤ T :=
      abs_le.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
    calc |B s₁.toNNReal ω - B s₂.toNNReal ω| ≤ Lam * |s₁ - s₂| ^ lam := hB_holder s₁ hs₁ s₂ hs₂
      _ ≤ Lam * T ^ lam :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdiff_le hlam.le) hLam
  have hlt := abs_roughBesselPreLimit_lt_of_osc hx0 ha hsigma hT
    (mul_nonneg hLam (Real.rpow_nonneg hT.le lam)) heps0 heps1 hB hB0 hosc ht
  linarith [show sigma * (Lam * T ^ lam) = sigma * T ^ lam * Lam by ring]

/-- Almost-sure uniform strict bound on `[0, T]` for all pre-limit processes with `ε ∈ (0, 1]`
driven by a fractional Brownian motion (`prop: finiteness of pre-limit`, `eq: finiteness`). -/
theorem ae_abs_roughBesselPreLimit_lt {Ω : Type*} [MeasurableSpace Ω]
    {H x0 a sigma T lam eps : ℝ} (hH : 0 < H) (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma)
    (hT : 0 < T) (hlam₀ : 0 < lam) (hlamH : lam < H) (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : ProbabilityTheory.IsFractionalBrownianMotion H B P)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂P, |roughBesselPreLimit x0 a sigma B eps t ω| <
      x0 + a * T * max (2 / x0) 1 + sigma * T ^ lam * fbmHolderConst B T lam ω := by
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH,
    ae_holder_bound_of_isFractionalBrownianMotion hB hH hT hlam₀ hlamH] with
    ω hω_cont hω_zero hω_hold
  exact abs_roughBesselPreLimit_lt hx0 ha hsigma hT hlam₀
    (fbmHolderConst_nonneg B hT.le hlam₀ ω) heps0 heps1
    (hω_cont.comp continuous_real_toNNReal) hω_zero hω_hold ht

/-- Deterministic pathwise finiteness (`th: appendix theorem`): for any continuous driving path
starting at `0`, the sequence `n ↦ roughBesselPreLimit x0 a sigma B (1 / (n + 1)) t ω` is bounded
above for every `t ≥ 0`. -/
theorem bddAbove_range_roughBesselPreLimit {Ω : Type*} {x0 a sigma t : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) (ht : 0 ≤ t) :
    BddAbove (Set.range fun n : ℕ ↦ roughBesselPreLimit x0 a sigma B (1 / ((n : ℝ) + 1)) t ω) := by
  let T : ℝ := t + 1
  have hT : 0 < T := by positivity
  obtain ⟨M0, hM0, hosc⟩ := exists_osc_bound_of_continuous hB (T := T)
  refine ⟨x0 + a * T * max (2 / x0) 1 + sigma * (2 * M0), ?_⟩
  rintro _ ⟨n, rfl⟩
  have heps1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hlt := abs_roughBesselPreLimit_lt_of_osc hx0 ha hsigma hT (by positivity) (by positivity)
    heps1 hB hB0 (fun s₁ hs₁ s₂ hs₂ ↦ (hosc s₁ hs₁).2 s₂ hs₂) ⟨ht, by linarith⟩
  exact (le_abs_self _).trans hlt.le

/-- Almost-sure finiteness (`th: appendix theorem`, `eq: appendix finiteness of X`) for a
fractional Brownian motion driver with Hurst parameter `H > 0`. -/
theorem ae_bddAbove_range_roughBesselPreLimit {Ω : Type*} [MeasurableSpace Ω]
    {H x0 a sigma : ℝ} (hH : 0 < H) (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma)
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : ProbabilityTheory.IsFractionalBrownianMotion H B P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → BddAbove
      (Set.range fun n : ℕ ↦ roughBesselPreLimit x0 a sigma B (1 / ((n : ℝ) + 1)) t ω) := by
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH] with ω hω_cont hω_zero t ht
  exact bddAbove_range_roughBesselPreLimit hx0 ha hsigma
    (hω_cont.comp continuous_real_toNNReal) hω_zero ht

/-! ### Section 4: Limit rough Bessel process, local time, and Fatou decomposition -/

/-- The **rough Bessel process** `X^H(t) = lim_{ε ↓ 0} X^H_ε(t)` (`eq: limit process`), defined
pathwise as the `liminf` along `ε_n = 1 / (n + 1)`. -/
def roughBessel {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ roughBesselPreLimit x0 a sigma B (1 / ((n : ℝ) + 1)) t ω) Filter.atTop

/-- Definitional unfolding of `roughBessel`. -/
theorem roughBessel_def {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    roughBessel x0 a sigma B t ω =
      Filter.liminf (fun n : ℕ ↦ roughBesselPreLimit x0 a sigma B (1 / ((n : ℝ) + 1)) t ω)
        Filter.atTop := by
  rfl

/-- Initial condition `roughBessel x0 a sigma B 0 ω = x0`. -/
@[simp]
theorem roughBessel_zero {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    roughBessel x0 a sigma B 0 ω = x0 := by
  rw [roughBessel_def]
  simp_rw [roughBesselPreLimit_zero]
  exact tendsto_const_nhds.liminf_eq

private lemma tendsto_one_div_add_one :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_one_div_add_one_nhdsGT :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_one
    (Eventually.of_forall fun n ↦ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))

private lemma monotone_roughBesselPreLimit_nat {Ω : Type*} {x0 a sigma t : ℝ} (ha : 0 < a)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (ht : 0 ≤ t) :
    Monotone (fun n : ℕ ↦ roughBesselPreLimit x0 a sigma B (1 / ((n : ℝ) + 1)) t ω) := fun _ _ h ↦
  roughBesselPreLimit_antitone_eps_le ha (by positivity) (by gcongr) hB ht

/-- Monotone convergence of `roughBesselPreLimit` along `ε_n = 1 / (n + 1)` to `roughBessel`. -/
theorem tendsto_roughBesselPreLimit_atTop {Ω : Type*} {x0 a sigma t : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ roughBesselPreLimit x0 a sigma B (1 / ((n : ℝ) + 1)) t ω)
      Filter.atTop (𝓝 (roughBessel x0 a sigma B t ω)) := by
  have htend := tendsto_atTop_ciSup (monotone_roughBesselPreLimit_nat ha hB ht)
    (bddAbove_range_roughBesselPreLimit hx0 ha hsigma hB hB0 ht)
  rwa [show roughBessel x0 a sigma B t ω =
      ⨆ n : ℕ, roughBesselPreLimit x0 a sigma B (1 / ((n : ℝ) + 1)) t ω from htend.liminf_eq]

private lemma roughBesselPreLimit_le_roughBessel {Ω : Type*} {x0 a sigma eps t : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) (heps : 0 < eps) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) (ht : 0 ≤ t) :
    roughBesselPreLimit x0 a sigma B eps t ω ≤ roughBessel x0 a sigma B t ω := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt heps
  have h1 := roughBesselPreLimit_antitone_eps_le (x0 := x0) (sigma := sigma) (B := B) (ω := ω)
    ha (by positivity) hn.le hB ht
  have h2 := ge_of_tendsto (tendsto_roughBesselPreLimit_atTop hx0 ha hsigma hB hB0 ht)
    (eventually_atTop.mpr ⟨n, fun m hm ↦
      monotone_roughBesselPreLimit_nat (x0 := x0) (sigma := sigma) ha hB ht hm⟩)
  exact h1.trans h2

/-- Convergence of `roughBesselPreLimit x0 a sigma B eps t ω` to `roughBessel x0 a sigma B t ω` as
`ε → 0⁺` (`eq: limit process`). -/
theorem tendsto_roughBesselPreLimit_nhdsGT {Ω : Type*} {x0 a sigma t : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) (ht : 0 ≤ t) :
    Tendsto (fun eps : ℝ ↦ roughBesselPreLimit x0 a sigma B eps t ω)
      (𝓝[>] 0) (𝓝 (roughBessel x0 a sigma B t ω)) := by
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨N, hN⟩ :=
      ((tendsto_order.1 (tendsto_roughBesselPreLimit_atTop hx0 ha hsigma hB hB0 ht)).1 y hy).exists
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))] with eps heps
    exact hN.trans_le (roughBesselPreLimit_antitone_eps ha heps.1 heps.2 hB ht)
  · filter_upwards [self_mem_nhdsWithin] with eps heps
    exact (roughBesselPreLimit_le_roughBessel hx0 ha hsigma heps hB hB0 ht).trans_lt hz

/-- Almost-sure convergence of `roughBesselPreLimit x0 a sigma B eps t ω` to
`roughBessel x0 a sigma B t ω` as `ε → 0⁺` for all `t ≥ 0` when `B` is a fractional Brownian motion
(`th: appendix theorem`, `eq: limit process`). -/
theorem ae_tendsto_roughBesselPreLimit_nhdsGT {Ω : Type*} [MeasurableSpace Ω]
    {H x0 a sigma : ℝ} (hH : 0 < H) (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma)
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : ProbabilityTheory.IsFractionalBrownianMotion H B P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun eps : ℝ ↦ roughBesselPreLimit x0 a sigma B eps t ω)
        (𝓝[>] 0) (𝓝 (roughBessel x0 a sigma B t ω)) := by
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH] with ω hω_cont hω_zero t ht
  exact tendsto_roughBesselPreLimit_nhdsGT hx0 ha hsigma
    (hω_cont.comp continuous_real_toNNReal) hω_zero ht

/-- Scaled singular drift integral `L^H(t) = (X^H(t) - x₀ - σ B^H(t)) / a` (`eq: L`). -/
def roughBesselLocalTime {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  (roughBessel x0 a sigma B t ω - x0 - sigma * B t.toNNReal ω) / a

/-- Definitional unfolding of `roughBesselLocalTime`. -/
theorem roughBesselLocalTime_def {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    roughBesselLocalTime x0 a sigma B t ω =
      (roughBessel x0 a sigma B t ω - x0 - sigma * B t.toNNReal ω) / a := by
  rfl

/-- Convergence of the regularized pre-limit drift integrals to `roughBesselLocalTime` as `ε → 0⁺`
(`eq: L`). -/
theorem tendsto_integral_inv_preLimit_roughBesselLocalTime {Ω : Type*} {x0 a sigma t : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) (ht : 0 ≤ t) :
    Tendsto (fun eps : ℝ ↦ ∫ s in (0 : ℝ)..t,
        1 / (max (roughBesselPreLimit x0 a sigma B eps s ω) 0 + eps))
      (𝓝[>] 0) (𝓝 (roughBesselLocalTime x0 a sigma B t ω)) := by
  have hev : (fun eps : ℝ ↦ ∫ s in (0 : ℝ)..t,
      1 / (max (roughBesselPreLimit x0 a sigma B eps s ω) 0 + eps)) =ᶠ[𝓝[>] 0]
      (fun eps : ℝ ↦
        (roughBesselPreLimit x0 a sigma B eps t ω - x0 - sigma * B t.toNNReal ω) / a) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have hint := roughBesselPreLimit_eq_integral (x0 := x0) (sigma := sigma) ha.le heps hB hB0 t
    have hmul : (∫ s in (0 : ℝ)..t,
        roughBesselDrift a eps (roughBesselPreLimit x0 a sigma B eps s ω)) =
        a * ∫ s in (0 : ℝ)..t,
          1 / (max (roughBesselPreLimit x0 a sigma B eps s ω) 0 + eps) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [roughBesselDrift_def]; ring
    rw [hmul] at hint; field_simp [ha.ne']; linarith
  refine Tendsto.congr' hev.symm ?_
  have hcont : Continuous (fun y : ℝ ↦ (y - x0 - sigma * B t.toNNReal ω) / a) := by fun_prop
  exact (hcont.continuousAt.tendsto).comp
    (tendsto_roughBesselPreLimit_nhdsGT hx0 ha hsigma hB hB0 ht)

/-- Decomposition `X^H(t) = x₀ + a L^H(t) + σ B^H(t)` (`eq: equation for X with L`). -/
theorem roughBessel_eq_add_localTime {Ω : Type*} (x0 : ℝ) {a : ℝ} (ha : a ≠ 0) (sigma : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : roughBessel x0 a sigma B t ω =
      x0 + a * roughBesselLocalTime x0 a sigma B t ω + sigma * B t.toNNReal ω := by
  rw [roughBesselLocalTime_def]; field_simp [ha]; ring

/-- Nonnegativity `0 ≤ X^H(t)` for every `t ≥ 0` on continuous driving paths starting at `0`
(`rem: properties of RBP`, item 2). -/
theorem roughBessel_nonneg {Ω : Type*} {x0 a sigma t : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) (ht : 0 ≤ t) :
    0 ≤ roughBessel x0 a sigma B t ω := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hle := roughBesselPreLimit_le_roughBessel (x0 := x0) (sigma := sigma) (B := B) (ω := ω)
      hx0 ha hsigma zero_lt_one hB hB0 le_rfl
    rw [roughBesselPreLimit_zero] at hle; exact hx0.le.trans hle
  · by_contra hneg; push Not at hneg
    set delta : ℝ := -roughBessel x0 a sigma B t ω
    have hdelta : 0 < delta := neg_pos.mpr hneg
    obtain ⟨eta, heta_pos, heta⟩ : ∃ eta > 0, ∀ s ∈ Icc 0 t, |t - s| ≤ eta →
        sigma * |B t.toNNReal ω - B s.toNNReal ω| ≤ delta / 2 := by
      rcases hsigma.eq_or_lt with rfl | hs_pos
      · exact ⟨1, zero_lt_one, fun _ _ _ ↦ by simp; linarith⟩
      · obtain ⟨eta, heta_pos, hcont⟩ := Metric.continuousAt_iff.mp hB.continuousAt
          ((delta / 2) / sigma) (div_pos (half_pos hdelta) hs_pos)
        refine ⟨eta / 2, half_pos heta_pos, fun s _ hdist ↦ ?_⟩
        rw [abs_sub_comm] at hdist ⊢
        exact ((mul_lt_mul_of_pos_left (hcont ((Real.dist_eq s t ▸ hdist).trans_lt
          (half_lt_self heta_pos))) hs_pos).trans_eq (mul_div_cancel₀ _ hs_pos.ne')).le
    obtain ⟨M0, hM0, hosc⟩ := exists_osc_bound_of_continuous hB (T := t)
    let r : ℝ := min eta t
    have hr_pos : 0 < r := lt_min heta_pos ht_pos
    let eps : ℝ := a * r / (delta + 2 * sigma * M0 + 1)
    have heps : 0 < eps := div_pos (mul_pos ha hr_pos) (by positivity)
    let X : ℝ → ℝ := fun s ↦ roughBesselPreLimit x0 a sigma B eps s ω
    have hX_cont : Continuous X := continuous_roughBesselPreLimit x0 a sigma B eps hB
    have hXt_le : X t ≤ -delta :=
      (roughBesselPreLimit_le_roughBessel hx0 ha hsigma heps hB hB0 ht_pos.le).trans (by linarith)
    have hX0_neg : -X 0 ≤ 0 := by simp only [X, roughBesselPreLimit_zero, neg_nonpos]; exact hx0.le
    obtain ⟨s0, hs0_mem, hs0_neg_eq, hneg_sub⟩ := exists_csSup_last_le (c := 0) hX_cont.neg
      ht_pos.le hX0_neg (by simp only [Pi.neg_apply]; linarith)
    have hs0_eq : X s0 = 0 := by have : -X s0 = 0 := hs0_neg_eq; linarith
    have hint_eq : (∫ s in s0..t, roughBesselDrift a eps (X s)) = (a / eps) * (t - s0) := by
      have hcongr : EqOn (fun s ↦ roughBesselDrift a eps (X s)) (fun _ ↦ a / eps) (uIcc s0 t) := by
        intro s hs; rw [uIcc_of_le hs0_mem.2.le] at hs
        have hle0 : X s ≤ 0 := by
          rcases hs.1.eq_or_lt with rfl | hgt
          · exact hs0_eq.le
          · have : 0 < -X s := hneg_sub s ⟨hgt, hs.2⟩; linarith
        dsimp only; rw [roughBesselDrift_def, max_eq_right hle0, zero_add]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
        mul_comm]
    have hsub := roughBesselPreLimit_sub_eq_integral x0 a sigma eps ha.le heps hB s0 t
    change X t - X s0 = _ at hsub; rw [hs0_eq, sub_zero, hint_eq] at hsub
    rcases le_or_gt (t - s0) r with hsmall | hlarge
    · have hdist : |t - s0| ≤ eta :=
        (abs_of_nonneg (sub_nonneg.mpr hs0_mem.2.le)).trans_le (hsmall.trans (min_le_left _ _))
      have hB_small := heta s0 ⟨hs0_mem.1, hs0_mem.2.le⟩ hdist
      have hB_ge : -(delta / 2) ≤ sigma * (B t.toNNReal ω - B s0.toNNReal ω) :=
        (abs_le.mp (show |sigma * (B t.toNNReal ω - B s0.toNNReal ω)| ≤ delta / 2 by
          rwa [abs_mul, abs_of_nonneg hsigma])).1
      have hdrift_nn : 0 ≤ (a / eps) * (t - s0) :=
        mul_nonneg (div_nonneg ha.le heps.le) (sub_nonneg.mpr hs0_mem.2.le)
      linarith
    · have hdrift_gt : delta + 2 * sigma * M0 + 1 < (a / eps) * (t - s0) := by
        have h1 : (a / eps) * r = delta + 2 * sigma * M0 + 1 := by
          dsimp only [eps]; field_simp [ha.ne', hr_pos.ne']
        nlinarith [show 0 < a / eps by positivity]
      have hB_bound : |sigma * (B t.toNNReal ω - B s0.toNNReal ω)| ≤ 2 * sigma * M0 := by
        rw [abs_mul, abs_of_nonneg hsigma]
        calc sigma * |B t.toNNReal ω - B s0.toNNReal ω| ≤ sigma * (2 * M0) :=
              mul_le_mul_of_nonneg_left ((hosc t ⟨ht_pos.le, le_rfl⟩).2 s0
                ⟨hs0_mem.1, hs0_mem.2.le⟩) hsigma
          _ = 2 * sigma * M0 := by ring
      have hB_ge : -(2 * sigma * M0) ≤ sigma * (B t.toNNReal ω - B s0.toNNReal ω) :=
        (abs_le.mp hB_bound).1
      linarith

private def preLimitInvIntegrand {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (eps s : ℝ)
    (ω : Ω) : ℝ := 1 / (max (roughBesselPreLimit x0 a sigma B eps s ω) 0 + eps)

private lemma continuous_preLimitInvIntegrand {Ω : Type*} {x0 a sigma eps : ℝ} (heps : 0 < eps)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) :
    Continuous (fun s : ℝ ↦ preLimitInvIntegrand x0 a sigma B eps s ω) :=
  continuous_const.div
    (((continuous_roughBesselPreLimit x0 a sigma B eps hB).max continuous_const).add
      continuous_const) fun s ↦ by
    linarith [le_max_right (roughBesselPreLimit x0 a sigma B eps s ω) 0]

private lemma tendsto_preLimitDen_atTop {Ω : Type*} {x0 a sigma s : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun r : ℝ ↦ B r.toNNReal ω)) (hB0 : B 0 ω = 0) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ ↦
      max (roughBesselPreLimit x0 a sigma B (1 / ((n : ℝ) + 1)) s ω) 0 + 1 / ((n : ℝ) + 1))
      Filter.atTop (𝓝 (roughBessel x0 a sigma B s ω)) := by
  simpa [max_eq_left (roughBessel_nonneg hx0 ha hsigma hB hB0 hs)] using
    ((tendsto_roughBesselPreLimit_atTop hx0 ha hsigma hB hB0 hs).max
      (tendsto_const_nhds (x := (0 : ℝ)))).add tendsto_one_div_add_one

private lemma lintegral_preLimit_inv_liminf_le {Ω : Type*} {x0 a sigma t : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) (ht : 0 ≤ t) :
    ∫⁻ s in Set.Ioc 0 t, Filter.liminf (fun n : ℕ ↦
      ENNReal.ofReal (preLimitInvIntegrand x0 a sigma B (1 / ((n : ℝ) + 1)) s ω)) Filter.atTop ≤
      ENNReal.ofReal (roughBesselLocalTime x0 a sigma B t ω) := by
  let f : ℕ → ℝ → ℝ≥0∞ :=
    fun n s ↦ ENNReal.ofReal (preLimitInvIntegrand x0 a sigma B (1 / ((n : ℝ) + 1)) s ω)
  have h2 : ∫⁻ s in Set.Ioc 0 t, Filter.liminf (fun n ↦ f n s) Filter.atTop ≤
      Filter.liminf (fun n ↦ ∫⁻ s in Set.Ioc 0 t, f n s) Filter.atTop :=
    lintegral_liminf_le fun n ↦
      ENNReal.measurable_ofReal.comp (continuous_preLimitInvIntegrand (by positivity) hB).measurable
  have hlint_eq : ∀ n : ℕ, ∫⁻ s in Set.Ioc 0 t, f n s = ENNReal.ofReal (∫ s in (0 : ℝ)..t,
      preLimitInvIntegrand x0 a sigma B (1 / ((n : ℝ) + 1)) s ω) := fun n ↦ by
    have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)]
        (fun s ↦ preLimitInvIntegrand x0 a sigma B (1 / ((n : ℝ) + 1)) s ω) :=
      Eventually.of_forall fun s ↦ div_nonneg zero_le_one
        (add_pos_of_nonneg_of_pos (le_max_right _ _) (by positivity)).le
    rw [intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal
      (continuous_preLimitInvIntegrand (by positivity) hB).integrableOn_Ioc hg_nn]
  have htend_lim : Tendsto (fun n : ℕ ↦ ∫⁻ s in Set.Ioc 0 t, f n s) Filter.atTop
      (𝓝 (ENNReal.ofReal (roughBesselLocalTime x0 a sigma B t ω))) := by
    simp_rw [hlint_eq]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto).comp
      ((tendsto_integral_inv_preLimit_roughBesselLocalTime hx0 ha hsigma hB hB0 ht).comp
        tendsto_one_div_add_one_nhdsGT)
  exact h2.trans htend_lim.liminf_eq.le

/-- Fatou's lemma bound `∫⁻ s in (0, t], (X^H(s))⁻¹ ≤ L^H(t)` (`eq: equation for X`). -/
theorem lintegral_inv_roughBessel_le_localTime {Ω : Type*} {x0 a sigma t : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) (ht : 0 ≤ t) :
    ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (1 / roughBessel x0 a sigma B s ω) ≤
      ENNReal.ofReal (roughBesselLocalTime x0 a sigma B t ω) := by
  refine (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_).trans
    (lintegral_preLimit_inv_liminf_le hx0 ha hsigma hB hB0 ht)
  rcases (roughBessel_nonneg hx0 ha hsigma hB hB0 hs.1.le).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, ENNReal.ofReal_zero]; exact bot_le
  · have htend_inv : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (preLimitInvIntegrand x0 a sigma B (1 / ((n : ℝ) + 1)) s ω)) atTop
        (𝓝 (ENNReal.ofReal (1 / roughBessel x0 a sigma B s ω))) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto).comp
        (tendsto_const_nhds.div (tendsto_preLimitDen_atTop hx0 ha hsigma hB hB0 hs.1.le) hpos.ne')
    exact htend_inv.liminf_eq.ge

/-- Almost-everywhere strict positivity `0 < X^H(s)` on `(0, t]` (`rem: properties of RBP`,
item 2). -/
theorem ae_roughBessel_pos {Ω : Type*} {x0 a sigma t : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) (ht : 0 ≤ t) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), 0 < roughBessel x0 a sigma B s ω := by
  let f : ℕ → ℝ → ℝ≥0∞ :=
    fun n s ↦ ENNReal.ofReal (preLimitInvIntegrand x0 a sigma B (1 / ((n : ℝ) + 1)) s ω)
  have hmeas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    ENNReal.measurable_ofReal.comp (continuous_preLimitInvIntegrand (by positivity) hB).measurable
  have hfin : ∫⁻ s in Set.Ioc 0 t, Filter.liminf (fun n ↦ f n s) Filter.atTop ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (lintegral_preLimit_inv_liminf_le hx0 ha hsigma hB hB0 ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_lt_top (Measurable.liminf hmeas) hfin]
    with s hs hs_lt
  refine lt_of_le_of_ne (roughBessel_nonneg hx0 ha hsigma hB hB0 hs.1.le) fun hzero ↦ hs_lt.ne ?_
  have htend_den : Tendsto (fun n : ℕ ↦
      max (roughBesselPreLimit x0 a sigma B (1 / ((n : ℝ) + 1)) s ω) 0 +
        1 / ((n : ℝ) + 1)) Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hzero ▸ tendsto_preLimitDen_atTop hx0 ha hsigma hB hB0 hs.1.le)
      (Eventually.of_forall fun n ↦ add_pos_of_nonneg_of_pos (le_max_right _ _) (by positivity))
  have htend_inv : Tendsto (fun n : ℕ ↦
      preLimitInvIntegrand x0 a sigma B (1 / ((n : ℝ) + 1)) s ω) Filter.atTop Filter.atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (max (roughBesselPreLimit x0 a sigma B
        (1 / ((n : ℝ) + 1)) s ω) 0 + 1 / ((n : ℝ) + 1))⁻¹) Filter.atTop Filter.atTop :=
      tendsto_inv_nhdsGT_zero.comp htend_den
    simpa only [preLimitInvIntegrand, one_div] using h1
  exact (ENNReal.tendsto_ofReal_atTop.comp htend_inv).liminf_eq

/-- Almost-sure nonnegativity on `[0, ∞)` and Lebesgue-a.e. strict positivity on `[0, ∞)` of
`roughBessel` driven by a fractional Brownian motion (`rem: properties of RBP`, item 2). -/
theorem ae_roughBessel_nonneg_and_ae_pos {Ω : Type*} [MeasurableSpace Ω]
    {H x0 a sigma : ℝ} (hH : 0 < H) (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma)
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : ProbabilityTheory.IsFractionalBrownianMotion H B P) :
    ∀ᵐ ω ∂P, (∀ t : ℝ, 0 ≤ t → 0 ≤ roughBessel x0 a sigma B t ω) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ici 0)), 0 < roughBessel x0 a sigma B t ω := by
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH] with ω hω_cont hω_zero
  have hB_cont : Continuous (fun s : ℝ ↦ B s.toNNReal ω) :=
    hω_cont.comp continuous_real_toNNReal
  refine ⟨fun t ht ↦ roughBessel_nonneg hx0 ha hsigma hB_cont hω_zero ht, ?_⟩
  let S : Set ℝ := {t : ℝ | ¬ 0 < roughBessel x0 a sigma B t ω}
  have hsub : S ∩ Set.Ici 0 ⊆ ({0} : Set ℝ) ∪ ⋃ n : ℕ, (S ∩ Set.Ioc 0 ((n + 1 : ℕ) : ℝ)) := by
    intro t ⟨htS, ht0⟩
    rcases ht0.eq_or_lt with rfl | ht_pos
    · exact Or.inl rfl
    · obtain ⟨n, hn⟩ := exists_nat_gt t
      exact Or.inr (Set.mem_iUnion.mpr ⟨n, htS, ht_pos, hn.le.trans (by push_cast; linarith)⟩)
  have hnull_union : volume (⋃ n : ℕ, (S ∩ Set.Ioc 0 ((n + 1 : ℕ) : ℝ))) = 0 := by
    refine measure_iUnion_null fun n ↦ ?_
    rw [← Measure.restrict_apply' measurableSet_Ioc]
    exact ae_iff.mp (ae_roughBessel_pos hx0 ha hsigma hB_cont hω_zero (by positivity))
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ici]
  exact measure_mono_null hsub (measure_union_null Real.volume_singleton hnull_union)

/-- Interval integrability of `s ↦ 1 / roughBessel x0 a sigma B s ω` on `[0, t]`. -/
theorem intervalIntegrable_inv_roughBessel {Ω : Type*} {x0 a sigma t : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ 1 / roughBessel x0 a sigma B s ω) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hmeas_X : Measurable (fun s : ℝ ↦ roughBessel x0 a sigma B s ω) := Measurable.liminf fun n ↦
    (continuous_roughBesselPreLimit x0 a sigma B (1 / ((n : ℝ) + 1)) hB).measurable
  refine ⟨(measurable_const.div hmeas_X).aestronglyMeasurable, ?_⟩
  have hcongr : ∫⁻ s in Set.Ioc 0 t, ‖1 / roughBessel x0 a sigma B s ω‖ₑ =
      ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (1 / roughBessel x0 a sigma B s ω) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (one_div_nonneg.mpr (roughBessel_nonneg hx0 ha hsigma hB hB0 hs.1.le))]
  rw [HasFiniteIntegral, hcongr]
  exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_inv_roughBessel_le_localTime hx0 ha hsigma hB hB0 ht))

/-- Remainder process `R^H(t) = L^H(t) - ∫₀ᵗ (X^H(s))⁻¹ ds` (`eq: equation for X`). -/
def roughBesselRemainder {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  roughBesselLocalTime x0 a sigma B t ω - ∫ s in (0 : ℝ)..t, (roughBessel x0 a sigma B s ω)⁻¹

/-- Definitional unfolding of `roughBesselRemainder`. -/
theorem roughBesselRemainder_def {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    roughBesselRemainder x0 a sigma B t ω =
      roughBesselLocalTime x0 a sigma B t ω -
        ∫ s in (0 : ℝ)..t, (roughBessel x0 a sigma B s ω)⁻¹ := by
  rfl

/-- Integral decomposition `X^H(t) = x₀ + a ∫₀ᵗ (X^H(s))⁻¹ ds + σ B^H(t) + a R^H(t)`
(`eq: equation for X`). -/
theorem roughBessel_eq_integral_add_remainder {Ω : Type*} (x0 : ℝ) {a : ℝ} (ha : a ≠ 0)
    (sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : roughBessel x0 a sigma B t ω =
      x0 + a * (∫ s in (0 : ℝ)..t, (roughBessel x0 a sigma B s ω)⁻¹) +
        sigma * B t.toNNReal ω + a * roughBesselRemainder x0 a sigma B t ω := by
  rw [roughBessel_eq_add_localTime x0 ha sigma B t ω, roughBesselRemainder_def]; ring

end Papers.arxiv_2305_15205
