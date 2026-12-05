module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: L. Angelani and R. Garra,
"G-fractional diffusion on bounded domains in $\mathbb{R}^d$", arXiv:2301.12501 (v1),
https://arxiv.org/abs/2301.12501 (Fractal Fract. 2023, 7, 235). Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2301_12501/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Admissible Scale Functions and Modal Mittag-Leffler Propagators

Develops admissible deterministic time-scale functions $g : \mathbb{R} \to \mathbb{R}$ ($g(0) = 0$,
continuous on $[0, \infty)$, differentiable on $(0, \infty)$ with $g'(t) > 0$), concrete scale
witnesses (classical Caputo $g(t) = t$, power-law $g(t) = t^\beta$, Erdélyi–Kober $g(t) = t^2$, and
the bounded Dodson relaxation scale $g(t) = (1 - e^{-\beta t}) / \beta$), and the polymorphic
Hilbert-basis Mittag-Leffler modal propagator $P_{\alpha, D}(s)$ for $g$-fractional diffusion
(`arXiv:2301.12501v1`).

## Main declarations

* `Papers.arxiv_2301_12501.IsAdmissibleScale`, `Papers.arxiv_2301_12501.dodsonScale`:
  admissible deterministic time-scale functions, monotonicity and positivity properties, power-law
  witnesses $t$, $t^2$, $(\max(t, 0))^\beta$, and the bounded Dodson relaxation scale
  $(1 - e^{-\beta t}) / \beta$.
* `Papers.arxiv_2301_12501.modalGFractionalPropagator`: polymorphic Mittag-Leffler modal
  propagator on any real Hilbert space and Hilbert basis, with unconditional orthogonal series
  expansion, diagonal eigenmode action, self-adjointness, sharp operator-norm bounds, and
  equivalence-reindexing invariance.

## Source correspondence

* Section 2 (`Angelani_Garra.tex`, lines 94–141):
  `IsAdmissibleScale`, `isAdmissibleScale_id`, `modalGFractionalPropagator`,
  `hasSum_modalGFractionalPropagator`, `modalGFractionalPropagator_apply_eq_tsum`,
  `inner_basis_modalGFractionalPropagator`, `modalGFractionalPropagator_basis`,
  `modalGFractionalPropagator_zero_scale`, `inner_modalGFractionalPropagator_left`,
  `norm_modalGFractionalPropagator_apply_le`, `norm_modalGFractionalPropagator_eq`,
  `modalGFractionalPropagator_reindex`.
* Section 4 (`Angelani_Garra.tex`, lines 301–305): `isAdmissibleScale_sq`,
  `isAdmissibleScale_max_rpow`.
* Section 5 (`Angelani_Garra.tex`, lines 336–351): `dodsonScale`,
  `hasDerivAt_dodsonScale`, `dodsonScale_lt_inv`, `tendsto_dodsonScale_atTop`,
  `isAdmissibleScale_dodsonScale`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12501

noncomputable section

open Filter Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Section 1: Admissible Deterministic Scale Functions and Concrete Witnesses -/

section AdmissibleScale

/-- Admissible deterministic time-scale function $g : \mathbb{R} \to \mathbb{R}$ for $g$-fractional
diffusion: $g(0) = 0$, $g$ is continuous on $[0, \infty)$, differentiable on $(0, \infty)$, and has
strictly positive derivative $g'(t) > 0$ for all $t > 0$. -/
@[expose] def IsAdmissibleScale (g : ℝ → ℝ) : Prop :=
  g 0 = 0 ∧ ContinuousOn g (Ici 0) ∧ DifferentiableOn ℝ g (Ioi 0) ∧ ∀ t > 0, 0 < deriv g t

@[simp, grind =]
theorem isAdmissibleScale_iff {g : ℝ → ℝ} :
    IsAdmissibleScale g ↔
      g 0 = 0 ∧ ContinuousOn g (Ici 0) ∧ DifferentiableOn ℝ g (Ioi 0) ∧
        ∀ t > 0, 0 < deriv g t :=
  Iff.rfl

/-- An admissible scale function vanishes at $t = 0$. -/
theorem IsAdmissibleScale.zero {g : ℝ → ℝ} (hg : IsAdmissibleScale g) : g 0 = 0 :=
  hg.1

/-- An admissible scale function is strictly increasing on $[0, \infty)$. -/
theorem IsAdmissibleScale.strictMonoOn_Ici {g : ℝ → ℝ} (hg : IsAdmissibleScale g) :
    StrictMonoOn g (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hg.2.1 ?_
  rw [interior_Ici]
  exact fun t ht ↦ hg.2.2.2 t ht

/-- An admissible scale function is strictly positive on $(0, \infty)$. -/
theorem IsAdmissibleScale.pos_of_pos {g : ℝ → ℝ} (hg : IsAdmissibleScale g) {t : ℝ} (ht : 0 < t) :
    0 < g t := by
  rw [← hg.zero]
  exact hg.strictMonoOn_Ici (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht

/-- An admissible scale function is nonnegative on $[0, \infty)$. -/
theorem IsAdmissibleScale.nonneg_of_nonneg {g : ℝ → ℝ} (hg : IsAdmissibleScale g) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ g t := by
  rw [← hg.zero]
  exact hg.strictMonoOn_Ici.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

/-- An admissible scale function is continuous on $[0, b]$ for every $b \ge 0$. -/
theorem IsAdmissibleScale.continuousOn_Icc {g : ℝ → ℝ} (hg : IsAdmissibleScale g) {b : ℝ}
    (hb : 0 ≤ b) : ContinuousOn g (Icc 0 b) := by
  have h0 : 0 ∈ Icc 0 b := ⟨le_rfl, hb⟩
  exact hg.2.1.mono fun _ hx ↦ h0.1.trans hx.1

/-- An admissible scale function is differentiable on $(a, b)$ whenever $a \ge 0$. -/
theorem IsAdmissibleScale.differentiableOn_Ioo {g : ℝ → ℝ} (hg : IsAdmissibleScale g) {a b : ℝ}
    (ha : 0 ≤ a) : DifferentiableOn ℝ g (Ioo a b) :=
  hg.2.2.1.mono fun _ hx ↦ lt_of_le_of_lt ha hx.1

/-- An admissible scale function has derivative `deriv g t` at every $t > 0$. -/
theorem IsAdmissibleScale.hasDerivAt {g : ℝ → ℝ} (hg : IsAdmissibleScale g) {t : ℝ}
    (ht : 0 < t) : HasDerivAt g (deriv g t) t :=
  (hg.2.2.1.differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt

/-- Classical Caputo scale witness: the identity function $g(t) = t$ is an admissible scale. -/
theorem isAdmissibleScale_id : IsAdmissibleScale id :=
  ⟨rfl, continuousOn_id, differentiableOn_id, fun _ _ ↦ by simp⟩

/-- Power-law scale witness: $g(t) = (\max(t, 0))^\beta$ is an admissible scale for every
$\beta > 0$. -/
theorem isAdmissibleScale_max_rpow {β : ℝ} (hβ : 0 < β) :
    IsAdmissibleScale (fun t : ℝ ↦ (max t 0) ^ β) := by
  refine ⟨by simp [Real.zero_rpow hβ.ne'], ?_, ?_, fun t ht ↦ ?_⟩
  · exact ContinuousOn.rpow_const (continuous_id.max continuous_const).continuousOn
      fun _ _ ↦ Or.inr hβ.le
  · refine DifferentiableOn.congr (f := fun t : ℝ ↦ t ^ β)
      (fun t ht ↦ (Real.differentiableAt_rpow_const_of_ne β
        (mem_Ioi.mp ht).ne').differentiableWithinAt)
      fun t ht ↦ congrArg (· ^ β) (max_eq_left (mem_Ioi.mp ht).le)
  · have hd : HasDerivAt (fun s : ℝ ↦ (max s 0) ^ β) (β * t ^ (β - 1)) t := by
      refine (Real.hasDerivAt_rpow_const (p := β) (Or.inl ht.ne')).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact congrArg (· ^ β) (max_eq_left (mem_Ioi.mp hs).le)
    rw [hd.deriv]
    exact mul_pos hβ (Real.rpow_pos_of_pos ht _)

/-- Erdélyi–Kober quadratic scale witness: $g(t) = t^2$ is an admissible scale. -/
theorem isAdmissibleScale_sq : IsAdmissibleScale (fun t : ℝ ↦ t ^ 2) := by
  refine ⟨by norm_num, (continuous_pow 2).continuousOn, (differentiable_pow 2).differentiableOn,
    fun t ht ↦ ?_⟩
  rw [(hasDerivAt_pow 2 t).deriv]
  positivity

/-- The Dodson relaxation time-scale function $g(t) = (1 - e^{-\beta t}) / \beta$. -/
@[expose] def dodsonScale (β t : ℝ) : ℝ :=
  (1 - Real.exp (-β * t)) / β

/-- Definitional unfolding of `Papers.arxiv_2301_12501.dodsonScale`. -/
lemma dodsonScale_def (β t : ℝ) :
    dodsonScale β t = (1 - Real.exp (-β * t)) / β := rfl

@[simp, grind =]
theorem dodsonScale_zero (β : ℝ) : dodsonScale β 0 = 0 := by
  simp [dodsonScale]

/-- Exact derivative of `Papers.arxiv_2301_12501.dodsonScale` for $\beta \ne 0$:
$\frac{d}{dt}\frac{1 - e^{-\beta t}}{\beta} = e^{-\beta t}$. -/
theorem hasDerivAt_dodsonScale {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    HasDerivAt (dodsonScale β) (Real.exp (-β * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -β * s) (-β) t := by
    simpa using (hasDerivAt_id t).const_mul (-β)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-β * s)) (Real.exp (-β * t) * (-β)) t :=
    (Real.hasDerivAt_exp (-β * t)).comp t hlin
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-β * s)) (0 - Real.exp (-β * t) * (-β)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hexp
  refine (hsub.div_const β).congr_deriv ?_
  field_simp [hβ]
  ring

@[simp]
theorem deriv_dodsonScale {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    deriv (dodsonScale β) t = Real.exp (-β * t) :=
  (hasDerivAt_dodsonScale hβ t).deriv

/-- Difference identity for the Dodson scale:
$g(t) - g(\tau) = (e^{-\beta \tau} - e^{-\beta t}) / \beta$. -/
theorem dodsonScale_sub (β t τ : ℝ) :
    dodsonScale β t - dodsonScale β τ = (Real.exp (-β * τ) - Real.exp (-β * t)) / β := by
  rw [dodsonScale_def, dodsonScale_def]
  ring

/-- Strict asymptotic upper bound $g(t) < \beta^{-1}$ for the Dodson scale when $\beta > 0$. -/
theorem dodsonScale_lt_inv {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    dodsonScale β t < β⁻¹ := by
  rw [dodsonScale_def, ← one_div]
  exact div_lt_div_of_pos_right (by linarith [Real.exp_pos (-β * t)]) hβ

/-- Asymptotic saturation $\lim_{t \to \infty} g(t) = \beta^{-1}$ for the Dodson scale when
$\beta > 0$. -/
theorem tendsto_dodsonScale_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (dodsonScale β) atTop (𝓝 β⁻¹) := by
  have hneg : Tendsto (fun t : ℝ ↦ -β * t) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hβ)).congr fun t ↦ by
      dsimp only [Function.comp_apply, id]
      ring
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-β * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  rw [show β⁻¹ = (1 - 0) / β by ring]
  exact ((tendsto_const_nhds.sub hexp).div_const β).congr fun t ↦ (dodsonScale_def β t).symm

/-- For every $\beta > 0$, the Dodson scale $g(t) = (1 - e^{-\beta t}) / \beta$ is an admissible
scale function. -/
theorem isAdmissibleScale_dodsonScale {β : ℝ} (hβ : 0 < β) :
    IsAdmissibleScale (dodsonScale β) := by
  have hdiff : Differentiable ℝ (dodsonScale β) :=
    fun t ↦ (hasDerivAt_dodsonScale hβ.ne' t).differentiableAt
  refine ⟨dodsonScale_zero β, hdiff.continuous.continuousOn, hdiff.differentiableOn, fun t _ ↦ ?_⟩
  rw [deriv_dodsonScale hβ.ne' t]
  exact Real.exp_pos _

end AdmissibleScale

/-! ### Section 2: Polymorphic Hilbert-Basis Mittag-Leffler Propagator -/

section ModalGFractionalPropagator

private def modalGFractionalFactor {ι : Type*} (κ : ι → ℝ) (α D s : ℝ) (i : ι) : ℝ :=
  if 0 < α ∧ α ≤ 1 ∧ 0 ≤ D ∧ 0 ≤ s ∧ 0 ≤ κ i then
    Real.mittagLefflerOne α (-(κ i * D * s ^ α))
  else
    0

private lemma modalGFractionalFactor_of_nonneg {ι : Type*} {κ : ι → ℝ} {α D s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hs : 0 ≤ s) {i : ι} (hκ : 0 ≤ κ i) :
    modalGFractionalFactor κ α D s i = Real.mittagLefflerOne α (-(κ i * D * s ^ α)) := by
  dsimp only [modalGFractionalFactor]
  exact ite_eq_left ⟨hα0, hα1, hD, hs, hκ⟩

private lemma modalGFractionalFactor_nonneg {ι : Type*} (κ : ι → ℝ) (α D s : ℝ) (i : ι) :
    0 ≤ modalGFractionalFactor κ α D s i := by
  dsimp only [modalGFractionalFactor]
  split_ifs with h
  · rw [Real.mittagLefflerOne_def]
    exact (Real.mittagLeffler_neg_pos h.1 h.2.1 h.2.1
      (mul_nonneg (mul_nonneg h.2.2.2.2 h.2.2.1) (Real.rpow_nonneg h.2.2.2.1 α))).le
  · exact le_rfl

private lemma abs_modalGFractionalFactor_le_one {ι : Type*} (κ : ι → ℝ) (α D s : ℝ) (i : ι) :
    |modalGFractionalFactor κ α D s i| ≤ 1 := by
  rw [abs_of_nonneg (modalGFractionalFactor_nonneg κ α D s i)]
  dsimp only [modalGFractionalFactor]
  split_ifs with h
  · rw [Real.mittagLefflerOne_def]
    have hle := Real.mittagLeffler_neg_le_inv_Gamma h.1 h.2.1 h.2.1
      (mul_nonneg (mul_nonneg h.2.2.2.2 h.2.2.1) (Real.rpow_nonneg h.2.2.2.1 α))
    rwa [Real.Gamma_one, inv_one] at hle
  · exact zero_le_one

private lemma abs_modalGFractionalFactor_le_of_le {ι : Type*} {κ : ι → ℝ} {α D s κ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hs : 0 ≤ s) (hκ₀ : 0 ≤ κ₀)
    (hle : ∀ i, κ₀ ≤ κ i) (i : ι) :
    |modalGFractionalFactor κ α D s i| ≤ Real.mittagLefflerOne α (-(κ₀ * D * s ^ α)) := by
  have hκi : 0 ≤ κ i := hκ₀.trans (hle i)
  rw [modalGFractionalFactor_of_nonneg hα0 hα1 hD hs hκi, Real.mittagLefflerOne_def,
    Real.mittagLefflerOne_def]
  have hξ₀ : 0 ≤ κ₀ * D * s ^ α := mul_nonneg (mul_nonneg hκ₀ hD) (Real.rpow_nonneg hs α)
  have hξi : 0 ≤ κ i * D * s ^ α := mul_nonneg (mul_nonneg hκi hD) (Real.rpow_nonneg hs α)
  rw [abs_of_pos (Real.mittagLeffler_neg_pos hα0 hα1 hα1 hξi)]
  exact Real.antitoneOn_mittagLeffler_neg hα0 hα1 hα1 (mem_Ici.mpr hξ₀) (mem_Ici.mpr hξi)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle i) hD) (Real.rpow_nonneg hs α))

private lemma memℓp_modalGFractionalFactor_mul {ι : Type*} (κ : ι → ℝ) (α D s : ℝ)
    (c : lp (fun _ : ι ↦ ℝ) 2) :
    Memℓp (fun i : ι ↦ modalGFractionalFactor κ α D s i * c i) 2 := by
  refine c.prop.mono' fun i ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_modalGFractionalFactor_le_one κ α D s i)

private lemma norm_modalGFractionalFactor_mul_le_one {ι : Type*} (κ : ι → ℝ) (α D s : ℝ)
    (c : lp (fun _ : ι ↦ ℝ) 2) :
    ‖(⟨fun i ↦ modalGFractionalFactor κ α D s i * c i,
        memℓp_modalGFractionalFactor_mul κ α D s c⟩ : lp (fun _ : ι ↦ ℝ) 2)‖ ≤ 1 * ‖c‖ := by
  rw [one_mul]
  refine lp.norm_mono two_ne_zero fun i ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_modalGFractionalFactor_le_one κ α D s i)

private def modalGFractionalCoordCLM {ι : Type*} (κ : ι → ℝ) (α D s : ℝ) :
    lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨fun i ↦ modalGFractionalFactor κ α D s i * c i,
        memℓp_modalGFractionalFactor_mul κ α D s c⟩
      map_add' := fun c d ↦ lp.ext (funext fun i ↦
        mul_add (modalGFractionalFactor κ α D s i) (c i) (d i))
      map_smul' := fun r c ↦ lp.ext (funext fun i ↦
        mul_left_comm (modalGFractionalFactor κ α D s i) r (c i)) }
    1
    (norm_modalGFractionalFactor_mul_le_one κ α D s)

private lemma modalGFractionalCoordCLM_apply_apply {ι : Type*} (κ : ι → ℝ) (α D s : ℝ)
    (c : lp (fun _ : ι ↦ ℝ) 2) (i : ι) :
    modalGFractionalCoordCLM κ α D s c i = modalGFractionalFactor κ α D s i * c i :=
  rfl

/-- **Modal Mittag-Leffler propagator** $P_{\alpha, D}(s) : H \to_L H$ associated with a Hilbert
basis $(e_i)_{i \in \iota}$ of a real Hilbert space $H$ and modal eigenvalues $(\kappa_i)_{i \in
\iota}$. For $\alpha \in (0, 1]$, $D \ge 0$, $s \ge 0$, and $\kappa_i \ge 0$,
$P_{\alpha, D}(s) f = \sum_{i \in \iota} E_\alpha(-\kappa_i D s^\alpha) \langle e_i, f \rangle e_i$
(with modal multipliers set to zero outside that parameter domain so the bounded linear operator is
globally well-defined). -/
def modalGFractionalPropagator {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ι ℝ H) (κ : ι → ℝ) (α D s : ℝ) : H →L[ℝ] H :=
  basis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((modalGFractionalCoordCLM κ α D s).comp
      basis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma modalGFractionalPropagator_eq_repr_symm {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ι ℝ H) (κ : ι → ℝ) (α D s : ℝ) (f : H) :
    modalGFractionalPropagator basis κ α D s f =
      basis.repr.symm (modalGFractionalCoordCLM κ α D s (basis.repr f)) :=
  rfl

/-- Unconditional orthogonal series convergence
$P_{\alpha, D}(s) f = \sum_{i \in \iota} E_\alpha(-\kappa_i D s^\alpha) \langle e_i, f \rangle e_i$
for $0 < \alpha \le 1$, $D \ge 0$, $s \ge 0$, and nonnegative modal eigenvalues $\kappa_i \ge 0$. -/
theorem hasSum_modalGFractionalPropagator {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ι ℝ H) {κ : ι → ℝ} {α D s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hs : 0 ≤ s) (hκ : ∀ i, 0 ≤ κ i) (f : H) :
    HasSum (fun i : ι ↦ Real.mittagLefflerOne α (-(κ i * D * s ^ α)) • ⟪basis i, f⟫_ℝ • basis i)
      (modalGFractionalPropagator basis κ α D s f) := by
  rw [modalGFractionalPropagator_eq_repr_symm]
  refine (basis.hasSum_repr_symm (modalGFractionalCoordCLM κ α D s (basis.repr f))).congr_fun
    fun i ↦ ?_
  rw [modalGFractionalCoordCLM_apply_apply, modalGFractionalFactor_of_nonneg hα0 hα1 hD hs (hκ i),
    basis.repr_apply_apply, mul_smul]

/-- Explicit orthogonal series representation
$P_{\alpha, D}(s) f = \sum_{i \in \iota} E_\alpha(-\kappa_i D s^\alpha) \langle e_i, f \rangle e_i$
for $0 < \alpha \le 1$, $D \ge 0$, $s \ge 0$, and $\kappa_i \ge 0$. -/
theorem modalGFractionalPropagator_apply_eq_tsum {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ι ℝ H) {κ : ι → ℝ} {α D s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hs : 0 ≤ s) (hκ : ∀ i, 0 ≤ κ i) (f : H) :
    modalGFractionalPropagator basis κ α D s f =
      ∑' i : ι, Real.mittagLefflerOne α (-(κ i * D * s ^ α)) • ⟪basis i, f⟫_ℝ • basis i :=
  (hasSum_modalGFractionalPropagator basis hα0 hα1 hD hs hκ f).tsum_eq.symm

@[simp]
theorem inner_basis_modalGFractionalPropagator {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ι ℝ H) {κ : ι → ℝ} {α D s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hs : 0 ≤ s) (hκ : ∀ i, 0 ≤ κ i)
    (f : H) (i : ι) :
    ⟪basis i, modalGFractionalPropagator basis κ α D s f⟫_ℝ =
      Real.mittagLefflerOne α (-(κ i * D * s ^ α)) * ⟪basis i, f⟫_ℝ := by
  rw [← basis.repr_apply_apply, modalGFractionalPropagator_eq_repr_symm,
    LinearIsometryEquiv.apply_symm_apply, modalGFractionalCoordCLM_apply_apply,
    modalGFractionalFactor_of_nonneg hα0 hα1 hD hs (hκ i), basis.repr_apply_apply]

/-- General modal projection identity of `modalGFractionalPropagator` without parameter-domain
assumptions. -/
theorem inner_basis_modalGFractionalPropagator_eq {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ι ℝ H) (κ : ι → ℝ) (α D s : ℝ)
    (f : H) (i : ι) :
    ⟪basis i, modalGFractionalPropagator basis κ α D s f⟫_ℝ =
      (if 0 < α ∧ α ≤ 1 ∧ 0 ≤ D ∧ 0 ≤ s ∧ 0 ≤ κ i then
        Real.mittagLefflerOne α (-(κ i * D * s ^ α)) else 0) * ⟪basis i, f⟫_ℝ := by
  rw [← basis.repr_apply_apply, modalGFractionalPropagator_eq_repr_symm,
    LinearIsometryEquiv.apply_symm_apply, modalGFractionalCoordCLM_apply_apply,
    basis.repr_apply_apply]
  rfl

@[simp]
theorem modalGFractionalPropagator_basis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ι ℝ H) {κ : ι → ℝ} {α D s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hs : 0 ≤ s) (hκ : ∀ i, 0 ≤ κ i) (i : ι) :
    modalGFractionalPropagator basis κ α D s (basis i) =
      Real.mittagLefflerOne α (-(κ i * D * s ^ α)) • basis i := by
  classical
  apply basis.repr.injective
  ext j
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basis.repr_apply_apply,
    inner_basis_modalGFractionalPropagator basis hα0 hα1 hD hs hκ, basis.repr_self]
  by_cases hji : j = i
  · subst hji
    simp [basis.orthonormal.1 j]
  · have horth : ⟪basis j, basis i⟫_ℝ = 0 := basis.orthonormal.2 hji
    simp [horth, hji]

@[simp]
theorem modalGFractionalPropagator_zero_scale {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ι ℝ H) {κ : ι → ℝ} {α D : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hκ : ∀ i, 0 ≤ κ i) :
    modalGFractionalPropagator basis κ α D 0 = ContinuousLinearMap.id ℝ H := by
  ext f
  apply basis.repr.injective
  ext i
  rw [ContinuousLinearMap.id_apply, basis.repr_apply_apply,
    inner_basis_modalGFractionalPropagator basis hα0 hα1 hD le_rfl hκ, basis.repr_apply_apply,
    Real.zero_rpow hα0.ne', mul_zero, neg_zero, Real.mittagLefflerOne_zero, one_mul]

/-- Self-adjointness $\langle P_{\alpha, D}(s) f, h \rangle = \langle f, P_{\alpha, D}(s) h \rangle$
of `Papers.arxiv_2301_12501.modalGFractionalPropagator` on a real Hilbert space. -/
theorem inner_modalGFractionalPropagator_left {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ι ℝ H) (κ : ι → ℝ) (α D s : ℝ) (f h : H) :
    ⟪modalGFractionalPropagator basis κ α D s f, h⟫_ℝ =
      ⟪f, modalGFractionalPropagator basis κ α D s h⟫_ℝ := by
  rw [← basis.tsum_inner_mul_inner, ← basis.tsum_inner_mul_inner f]
  refine tsum_congr fun i ↦ ?_
  have hL : ⟪modalGFractionalPropagator basis κ α D s f, basis i⟫_ℝ =
      modalGFractionalFactor κ α D s i * ⟪f, basis i⟫_ℝ := by
    rw [real_inner_comm, ← basis.repr_apply_apply, modalGFractionalPropagator_eq_repr_symm,
      LinearIsometryEquiv.apply_symm_apply, modalGFractionalCoordCLM_apply_apply,
      basis.repr_apply_apply, real_inner_comm]
  have hR : ⟪basis i, modalGFractionalPropagator basis κ α D s h⟫_ℝ =
      modalGFractionalFactor κ α D s i * ⟪basis i, h⟫_ℝ := by
    rw [← basis.repr_apply_apply, modalGFractionalPropagator_eq_repr_symm,
      LinearIsometryEquiv.apply_symm_apply, modalGFractionalCoordCLM_apply_apply,
      basis.repr_apply_apply]
  rw [hL, hR]
  ring

/-- Spectral-gap Mittag-Leffler decay bound: if $\kappa_i \ge \kappa_0 \ge 0$ for all $i \in \iota$,
then $\|P_{\alpha, D}(s) f\| \le E_\alpha(-\kappa_0 D s^\alpha) \|f\|$. -/
theorem norm_modalGFractionalPropagator_apply_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ι ℝ H) {κ : ι → ℝ} {α D s κ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hs : 0 ≤ s) (hκ₀ : 0 ≤ κ₀)
    (hle : ∀ i, κ₀ ≤ κ i) (f : H) :
    ‖modalGFractionalPropagator basis κ α D s f‖ ≤
      Real.mittagLefflerOne α (-(κ₀ * D * s ^ α)) * ‖f‖ := by
  have hpos : 0 < Real.mittagLefflerOne α (-(κ₀ * D * s ^ α)) := by
    rw [Real.mittagLefflerOne_def]
    exact Real.mittagLeffler_neg_pos hα0 hα1 hα1
      (mul_nonneg (mul_nonneg hκ₀ hD) (Real.rpow_nonneg hs α))
  rw [modalGFractionalPropagator_eq_repr_symm, LinearIsometryEquiv.norm_map, ← basis.repr.norm_map]
  calc ‖modalGFractionalCoordCLM κ α D s (basis.repr f)‖
      ≤ ‖Real.mittagLefflerOne α (-(κ₀ * D * s ^ α)) • basis.repr f‖ :=
        lp.norm_mono two_ne_zero fun i ↦ by
          simp only [modalGFractionalCoordCLM_apply_apply, lp.coeFn_smul, Pi.smul_apply,
            smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_pos hpos]
          exact mul_le_mul_of_nonneg_right
            (abs_modalGFractionalFactor_le_of_le hα0 hα1 hD hs hκ₀ hle i) (abs_nonneg _)
    _ = Real.mittagLefflerOne α (-(κ₀ * D * s ^ α)) * ‖basis.repr f‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]

/-- Exact operator norm $\|P_{\alpha, D}(s)\| = E_\alpha(-\kappa_{i_0} D s^\alpha)$ whenever $i_0$
minimizes $(\kappa_i)_{i \in \iota}$ with $\kappa_{i_0} \ge 0$. -/
theorem norm_modalGFractionalPropagator_eq {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ι ℝ H) {κ : ι → ℝ} {α D s : ℝ} {i₀ : ι}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hs : 0 ≤ s) (hκ₀ : 0 ≤ κ i₀)
    (hle : ∀ i, κ i₀ ≤ κ i) :
    ‖modalGFractionalPropagator basis κ α D s‖ =
      Real.mittagLefflerOne α (-(κ i₀ * D * s ^ α)) := by
  have hpos : 0 < Real.mittagLefflerOne α (-(κ i₀ * D * s ^ α)) := by
    rw [Real.mittagLefflerOne_def]
    exact Real.mittagLeffler_neg_pos hα0 hα1 hα1
      (mul_nonneg (mul_nonneg hκ₀ hD) (Real.rpow_nonneg hs α))
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ hpos.le
      (norm_modalGFractionalPropagator_apply_le basis hα0 hα1 hD hs hκ₀ hle)) ?_
  have hκ : ∀ i, 0 ≤ κ i := fun i ↦ hκ₀.trans (hle i)
  calc Real.mittagLefflerOne α (-(κ i₀ * D * s ^ α))
      = ‖modalGFractionalPropagator basis κ α D s (basis i₀)‖ := by
          rw [modalGFractionalPropagator_basis basis hα0 hα1 hD hs hκ i₀, norm_smul,
            Real.norm_eq_abs, abs_of_pos hpos, basis.orthonormal.1 i₀, mul_one]
    _ ≤ ‖modalGFractionalPropagator basis κ α D s‖ * ‖basis i₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖modalGFractionalPropagator basis κ α D s‖ := by rw [basis.orthonormal.1 i₀, mul_one]

/-- Equivalence-reindexing invariance of `Papers.arxiv_2301_12501.modalGFractionalPropagator`: if
two Hilbert bases are related by $B' j = B (e j)$ along a bijection $e : \iota' \simeq \iota$, then
their modal propagators are identical. -/
theorem modalGFractionalPropagator_reindex {ι ι' H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ι ℝ H) (basis' : HilbertBasis ι' ℝ H)
    (e : ι' ≃ ι) (hbasis : ∀ j, basis' j = basis (e j)) (κ : ι → ℝ) (α D s : ℝ) :
    modalGFractionalPropagator basis' (κ ∘ e) α D s =
      modalGFractionalPropagator basis κ α D s := by
  classical
  refine HilbertBasis.ext_inner_apply basis' basis' fun i j ↦ ?_
  have hL : ⟪basis' i, modalGFractionalPropagator basis' (κ ∘ e) α D s (basis' j)⟫_ℝ =
      if i = j then modalGFractionalFactor (κ ∘ e) α D s i else 0 := by
    rw [← basis'.repr_apply_apply, modalGFractionalPropagator_eq_repr_symm,
      LinearIsometryEquiv.apply_symm_apply, modalGFractionalCoordCLM_apply_apply,
      basis'.repr_apply_apply, (orthonormal_iff_ite.mp basis'.orthonormal) i j, mul_ite, mul_one,
      mul_zero]
  have hR : ⟪basis' i, modalGFractionalPropagator basis κ α D s (basis' j)⟫_ℝ =
      if e i = e j then modalGFractionalFactor κ α D s (e i) else 0 := by
    rw [hbasis i, hbasis j, ← basis.repr_apply_apply, modalGFractionalPropagator_eq_repr_symm,
      LinearIsometryEquiv.apply_symm_apply, modalGFractionalCoordCLM_apply_apply,
      basis.repr_apply_apply, (orthonormal_iff_ite.mp basis.orthonormal) (e i) (e j), mul_ite,
      mul_one, mul_zero]
  rw [hL, hR]
  exact if_congr e.injective.eq_iff.symm rfl rfl

end ModalGFractionalPropagator

end

end Papers.arxiv_2301_12501
