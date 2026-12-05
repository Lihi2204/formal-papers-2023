module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Noah
   Palmer, "Inverse problem for the nonlinear long wave runup on a plane sloping beach",
   arXiv:2304.04975 (v1), https://arxiv.org/abs/2304.04975v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2304_04975.CylindricalWavePoisson

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Signed-Time Poisson Shoreline Formula and Abel Representation

This module formalizes the signed-time shoreline Poisson formula (`\label{shoreline eq}`, lines
253–290) from Section 3 of Rybkin, Pelinovsky, and Palmer (`arXiv:2304.04975v1`):

1. **Signed-time Poisson shoreline operator** (`poissonShorelineFormula`):
   $$\mathrm{poissonShorelineFormula}(\varphi_0, \psi_0, \tau) = \frac{d}{d\tau}\left(
   \mathrm{sgn}(\tau) \left[ \int_0^{|\tau|} \frac{s\psi_0(s)}{\sqrt{\tau^2 - s^2}}\,ds
   - \tau \int_0^{|\tau|} \frac{s\varphi_0(s)}{\sqrt{\tau^2 - s^2}}\,ds \right] \right),$$
   evaluating to $\psi_0(0)$ at $\tau = 0$, simplifying on $\tau > 0$ and $\tau < 0$, and
   expanding for $\tau \in (0, X)$ in terms of the Abel transform pair $(\mathcal{A},
   \mathcal{A}^{-1})$.
2. **Signed-time shoreline Poisson theorem** (`shoreline_poisson_formula`): for any $C^2$
   solution $(\varphi, \psi)$ of `IsLinearCGSystem` on an open neighborhood
   $U \supseteq [0, R] \times [-R, R]$ with initial data $(\varphi_0, \psi_0)$ on $[0, R]$,
   $\psi(0, \tau) = \mathrm{poissonShorelineFormula}(\varphi_0, \psi_0, \tau)$ for all
   $\tau \in (-R, R)$ (proved for $\tau > 0$ via `cylindricalWave_poisson_at_origin`, for
   $\tau < 0$ via time-reversal symmetry, and at $\tau = 0$ by direct evaluation).
3. **Boundary continuity extension** (`isLinearCGSystem_nonneg_of_pos`): extends
   `IsLinearCGSystem` from $(0, R) \times (-R, R)$ to $[0, R] \times [-R, R]$ by continuity.

All declarations reside in `namespace Papers.arxiv_2304_04975` and use standard Lean axioms.

## Main declarations

* `poissonShorelineFormula`, `poissonShorelineFormula_def`, `poissonShorelineFormula_apply`:
  signed-time Poisson shoreline operator and definitional API lemmas.
* `poissonShorelineFormula_pos`, `poissonShorelineFormula_neg`, `poissonShorelineFormula_zero`,
  `poissonShorelineFormula_eq_abel`: signed evaluations and Abel transform expansion.
* `shoreline_poisson_formula_pos`, `shoreline_poisson_formula_neg`,
  `shoreline_poisson_formula_zero`, `shoreline_poisson_formula`,
  `shoreline_poisson_formula_abel`: shoreline Poisson formulas on $(0, R)$, $(-R, 0)$, $\{0\}$,
  and $(-R, R)$, plus the Abel transform form on $(0, R)$.
* `isLinearCGSystem_nonneg_of_pos`: continuity extension of `IsLinearCGSystem` to
  $[0, R] \times [-R, R]$.

## Source correspondence

* `RybkinetalAML2023.tex` (`arXiv:2304.04975v1`, Section 3):
  * `\label{shoreline eq}` (lines 253–290): `poissonShorelineFormula`,
    `poissonShorelineFormula_pos`, `poissonShorelineFormula_neg`,
    `poissonShorelineFormula_zero`, `poissonShorelineFormula_eq_abel`,
    `shoreline_poisson_formula_pos`, `shoreline_poisson_formula_neg`,
    `shoreline_poisson_formula_zero`, `shoreline_poisson_formula`,
    `shoreline_poisson_formula_abel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04975

open MeasureTheory Filter Set
open scoped ContDiff Topology

/-! ### Signed-Time Poisson Shoreline Operator -/

section PoissonOperator

/-- Signed-time Poisson shoreline formula at $\sigma = 0$ (`\label{shoreline eq}`, lines
253–258):
$$\frac{d}{d\tau}\left(\mathrm{sgn}(\tau)\left[
\int_0^{|\tau|} \frac{s\psi_0(s)}{\sqrt{\tau^2 - s^2}}\,ds -
\tau \int_0^{|\tau|} \frac{s\varphi_0(s)}{\sqrt{\tau^2 - s^2}}\,ds\right]\right).$$ -/
@[expose] noncomputable def poissonShorelineFormula (φ₀ ψ₀ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  deriv (fun t ↦
    Real.sign t * (abelWeightedMoment ψ₀ |t| - t * abelWeightedMoment φ₀ |t|)) τ

/-- Definitional unfolding of `poissonShorelineFormula`. -/
theorem poissonShorelineFormula_def (φ₀ ψ₀ : ℝ → ℝ) :
    poissonShorelineFormula φ₀ ψ₀ = fun τ ↦ deriv (fun t ↦
      Real.sign t * (abelWeightedMoment ψ₀ |t| - t * abelWeightedMoment φ₀ |t|)) τ :=
  rfl

/-- Pointwise definitional unfolding of `poissonShorelineFormula`. -/
theorem poissonShorelineFormula_apply (φ₀ ψ₀ : ℝ → ℝ) (τ : ℝ) :
    poissonShorelineFormula φ₀ ψ₀ τ = deriv (fun t ↦
      Real.sign t * (abelWeightedMoment ψ₀ |t| - t * abelWeightedMoment φ₀ |t|)) τ :=
  rfl

/-- For $\tau > 0$, `poissonShorelineFormula φ₀ ψ₀ τ` simplifies to
$\frac{d}{d\tau}\bigl(\mathrm{abelWeightedMoment}\ \psi_0\ \tau -
\tau\,\mathrm{abelWeightedMoment}\ \varphi_0\ \tau\bigr)$. -/
theorem poissonShorelineFormula_pos {φ₀ ψ₀ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) :
    poissonShorelineFormula φ₀ ψ₀ τ =
      deriv (fun t ↦ abelWeightedMoment ψ₀ t - t * abelWeightedMoment φ₀ t) τ := by
  have hev : (fun t ↦
      Real.sign t * (abelWeightedMoment ψ₀ |t| - t * abelWeightedMoment φ₀ |t|)) =ᶠ[𝓝 τ]
      fun t ↦ abelWeightedMoment ψ₀ t - t * abelWeightedMoment φ₀ t := by
    filter_upwards [Ioi_mem_nhds hτ] with t ht
    rw [Real.sign_of_pos ht, one_mul, abs_of_pos ht]
  rw [poissonShorelineFormula_apply, hev.deriv_eq]

/-- For $\tau < 0$, `poissonShorelineFormula φ₀ ψ₀ τ` simplifies to
$\frac{d}{ds}\bigl(\mathrm{abelWeightedMoment}\ \psi_0\ s +
s\,\mathrm{abelWeightedMoment}\ \varphi_0\ s\bigr)\big|_{s = -\tau}$. -/
theorem poissonShorelineFormula_neg {φ₀ ψ₀ : ℝ → ℝ} {τ : ℝ} (hτ : τ < 0) :
    poissonShorelineFormula φ₀ ψ₀ τ =
      deriv (fun s ↦ abelWeightedMoment ψ₀ s + s * abelWeightedMoment φ₀ s) (-τ) := by
  let G : ℝ → ℝ := fun s ↦ abelWeightedMoment ψ₀ s + s * abelWeightedMoment φ₀ s
  have hev : (fun t ↦
      Real.sign t * (abelWeightedMoment ψ₀ |t| - t * abelWeightedMoment φ₀ |t|)) =ᶠ[𝓝 τ]
      fun t ↦ -G (-t) := by
    filter_upwards [Iio_mem_nhds hτ] with t ht
    rw [Real.sign_of_neg ht, abs_of_neg ht]
    dsimp only [G]
    ring
  rw [poissonShorelineFormula_apply, hev.deriv_eq]
  have hneg : deriv (fun t ↦ -G (-t)) τ = -deriv (fun t ↦ G (-t)) τ :=
    deriv.neg (f := fun t ↦ G (-t)) (x := τ)
  rw [hneg, deriv_comp_neg, neg_neg]

private lemma mul_sin_mem_Icc_of_le {r R θ : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R)
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) : r * Real.sin θ ∈ Icc 0 R :=
  ⟨mul_nonneg hr0 (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩),
    by nlinarith [Real.sin_le_one θ]⟩

private lemma continuousAt_integral_sin_abs_zero {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Icc 0 R)) :
    ContinuousAt
      (fun t ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * f (|t| * Real.sin θ)) 0 := by
  let clampR : ℝ → ℝ := fun x ↦ max 0 (min R x)
  have hclamp_cont : Continuous clampR :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x, clampR x ∈ Icc 0 R := fun x ↦
    ⟨le_max_left _ _, max_le hR.le (min_le_left _ _)⟩
  have hfbar : Continuous (fun x ↦ f (clampR x)) := hf.comp_continuous hclamp_cont hclamp_mem
  have hker : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.2 * f (clampR (|p.1| * Real.sin p.2))) :=
    (Real.continuous_sin.comp continuous_snd).mul (hfbar.comp
      ((continuous_abs.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)))
  have hc : Continuous (fun t ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ * f (clampR (|t| * Real.sin θ))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hker 0 (Real.pi / 2)
  refine hc.continuousAt.congr ?_
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hR) hR] with t ht
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le (by positivity)] at hθ
  have hmem := mul_sin_mem_Icc_of_le (abs_nonneg t) (abs_le.mpr ht) hθ
  dsimp only [clampR]
  rw [min_eq_right hmem.2, max_eq_right hmem.1]

private lemma hasDerivAt_id_mul_of_continuousAt_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun t ↦ t * f t) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine hf.continuousWithinAt.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
  field_simp [ht0]

private lemma real_sign_mul_abs (t : ℝ) : Real.sign t * |t| = t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, abs_of_neg ht]; ring
  · simp
  · rw [Real.sign_of_pos ht, abs_of_pos ht, one_mul]

/-- At $\tau = 0$, the signed-time Poisson shoreline formula evaluates to $\psi_0(0)$ whenever
$\varphi_0$ and $\psi_0$ are continuous on $[0, R]$ ($R > 0$). -/
theorem poissonShorelineFormula_zero {φ₀ ψ₀ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hφ₀ : ContinuousOn φ₀ (Icc 0 R)) (hψ₀ : ContinuousOn ψ₀ (Icc 0 R)) :
    poissonShorelineFormula φ₀ ψ₀ 0 = ψ₀ 0 := by
  let Iψ : ℝ → ℝ := fun t ↦
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * ψ₀ (|t| * Real.sin θ)
  let Iφ : ℝ → ℝ := fun t ↦
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * φ₀ (|t| * Real.sin θ)
  have hIψ_cont : ContinuousAt Iψ 0 := continuousAt_integral_sin_abs_zero hR hψ₀
  have hIφ_cont : ContinuousAt Iφ 0 := continuousAt_integral_sin_abs_zero hR hφ₀
  have hdψ : HasDerivAt (fun t ↦ t * Iψ t) (Iψ 0) 0 :=
    hasDerivAt_id_mul_of_continuousAt_zero hIψ_cont
  have hdφ : HasDerivAt (fun t ↦ t * (t * Iφ t)) (0 * Iφ 0) 0 :=
    hasDerivAt_id_mul_of_continuousAt_zero (continuousAt_id.mul hIφ_cont)
  have hIψ_zero : Iψ 0 = ψ₀ 0 := by
    have hsin : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ = 1 := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ ↦ -Real.cos θ)
        (fun θ _ ↦ by convert (Real.hasDerivAt_cos θ).neg using 1; ring)
        (Real.continuous_sin.intervalIntegrable 0 (Real.pi / 2))
    dsimp only [Iψ]
    simp only [abs_zero, zero_mul]
    rw [intervalIntegral.integral_mul_const, hsin, one_mul]
  have heq : (fun t ↦
      Real.sign t * (abelWeightedMoment ψ₀ |t| - t * abelWeightedMoment φ₀ |t|)) =
      fun t ↦ t * Iψ t - t * (t * Iφ t) := by
    funext t
    rw [abelWeightedMoment_eq_integral_sin (abs_nonneg t),
      abelWeightedMoment_eq_integral_sin (abs_nonneg t)]
    calc Real.sign t * (|t| * Iψ t - t * (|t| * Iφ t))
        = (Real.sign t * |t|) * Iψ t - t * ((Real.sign t * |t|) * Iφ t) := by ring
      _ = t * Iψ t - t * (t * Iφ t) := by rw [real_sign_mul_abs]
  have hd_diff : HasDerivAt (fun t ↦ t * Iψ t - t * (t * Iφ t)) (Iψ 0 - 0 * Iφ 0) 0 :=
    hdψ.sub hdφ
  rw [poissonShorelineFormula_apply, heq, hd_diff.deriv, hIψ_zero, zero_mul, sub_zero]

/-- For $\tau \in (0, X)$ and $C^1$ initial hodograph profiles $(\varphi_0, \psi_0)$ on $[0, X]$,
the Poisson shoreline formula expands in terms of the Abel transform pair as
$\frac{\pi}{2}[(\mathcal{A}^{-1}\psi_0)(\tau) - \tau(\mathcal{A}^{-1}\varphi_0)(\tau)] -
\mathcal{A}(s \mapsto s\varphi_0(s))(\tau)$. -/
theorem poissonShorelineFormula_eq_abel {φ₀ ψ₀ : ℝ → ℝ} {τ X : ℝ}
    (hτ0 : 0 < τ) (hτX : τ < X)
    (hφ₀ : ContDiffOn ℝ 1 φ₀ (Icc 0 X)) (hψ₀ : ContDiffOn ℝ 1 ψ₀ (Icc 0 X)) :
    poissonShorelineFormula φ₀ ψ₀ τ =
      (Real.pi / 2) * (abelInvTransform ψ₀ τ - τ * abelInvTransform φ₀ τ) -
        abelTransform (fun s ↦ s * φ₀ s) τ := by
  rw [poissonShorelineFormula_pos hτ0]
  have hdψ := hasDerivAt_abelWeightedMoment hτ0 hτX hψ₀
  have hdφ := hasDerivAt_abelWeightedMoment hτ0 hτX hφ₀
  have hprod : HasDerivAt (fun t ↦ t * abelWeightedMoment φ₀ t)
      (1 * abelWeightedMoment φ₀ τ + τ * (φ₀ 0 + τ * abelTransform (deriv φ₀) τ)) τ :=
    (hasDerivAt_id τ).mul hdφ
  have hsub_eq : (fun t ↦ abelWeightedMoment ψ₀ t - t * abelWeightedMoment φ₀ t) =
      abelWeightedMoment ψ₀ - fun t ↦ t * abelWeightedMoment φ₀ t := rfl
  rw [hsub_eq, (hdψ.sub hprod).deriv, abelInvTransform_eq_of_contDiff hτ0 hτX hψ₀,
    abelInvTransform_eq_of_contDiff hτ0 hτX hφ₀, ← abelWeightedMoment_eq_abelTransform]
  field_simp [Real.pi_ne_zero]
  ring

end PoissonOperator

/-! ### Continuity Extension and Time-Reversal Symmetry -/

section ContinuityAndTimeReversal

/-- Continuity extension of `IsLinearCGSystem` from the open rectangle $(0, R) \times (-R, R)$
to the closed rectangle $[0, R] \times [-R, R]$ (including the shoreline $\sigma = 0$ and the
boundary $\tau = \pm R$) for $C^2$ potentials on an open neighborhood $U$. -/
theorem isLinearCGSystem_nonneg_of_pos {φ ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {R : ℝ}
    (hR : 0 < R) (hU_sub : Icc 0 R ×ˢ Icc (-R) R ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hsys : IsLinearCGSystem φ ψ (Ioo 0 R ×ˢ Ioo (-R) R)) :
    IsLinearCGSystem φ ψ (Icc 0 R ×ˢ Icc (-R) R) := by
  let s : Set (ℝ × ℝ) := Ioo 0 R ×ˢ Ioo (-R) R
  let t : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc (-R) R
  have hst : s ⊆ t := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hts : t ⊆ closure s := by
    rw [closure_prod_eq, closure_Ioo hR.ne, closure_Ioo (by linarith)]
  have hφ1 : ∀ p ∈ t, ContDiffAt ℝ 1 (Function.uncurry φ) p := fun p hp ↦
    (hφ p (hU_sub hp)).of_le one_le_two
  have hψ1 : ∀ p ∈ t, ContDiffAt ℝ 1 (Function.uncurry ψ) p := fun p hp ↦
    (hψ p (hU_sub hp)).of_le one_le_two
  have hφ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) t := fun p hp ↦
    (hφ1 p hp).continuousAt.continuousWithinAt
  have heq1 : EqOn (fun p : ℝ × ℝ ↦ curriedPartialX ψ p.1 p.2)
      (fun p : ℝ × ℝ ↦ -p.1 * curriedPartialY φ p.1 p.2) t :=
    Set.EqOn.of_subset_closure (fun p hp ↦ (hsys p hp).1)
      (continuousOn_curriedPartialX_of_contDiffAt hψ1)
      (continuous_fst.neg.continuousOn.mul (continuousOn_curriedPartialY_of_contDiffAt hφ1))
      hst hts
  have heq2 : EqOn (fun p : ℝ × ℝ ↦ curriedPartialY ψ p.1 p.2)
      (fun p : ℝ × ℝ ↦ -p.1 * curriedPartialX φ p.1 p.2 - 2 * φ p.1 p.2) t :=
    Set.EqOn.of_subset_closure (fun p hp ↦ (hsys p hp).2)
      (continuousOn_curriedPartialY_of_contDiffAt hψ1)
      ((continuous_fst.neg.continuousOn.mul (continuousOn_curriedPartialX_of_contDiffAt hφ1)).sub
        (continuousOn_const.mul hφ_cont))
      hst hts
  exact fun p hp ↦ ⟨heq1 hp, heq2 hp⟩

private def timeRevPhi (φ : ℝ → ℝ → ℝ) (σ s : ℝ) : ℝ := -φ σ (-s)

private def timeRevPsi (ψ : ℝ → ℝ → ℝ) (σ s : ℝ) : ℝ := ψ σ (-s)

private lemma contDiffAt_timeRevPhi {φ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : (p.1, -p.2) ∈ U) (hφ : ∀ q ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) q) :
    ContDiffAt ℝ 2 (Function.uncurry (timeRevPhi φ)) p := by
  change ContDiffAt ℝ 2
    (fun q : ℝ × ℝ ↦ -(Function.uncurry φ ∘ fun q : ℝ × ℝ ↦ (q.1, -q.2)) q) p
  exact ((hφ (p.1, -p.2) hp).comp p (contDiffAt_fst.prodMk contDiffAt_snd.neg)).neg

private lemma contDiffAt_timeRevPsi {ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : (p.1, -p.2) ∈ U) (hψ : ∀ q ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) q) :
    ContDiffAt ℝ 2 (Function.uncurry (timeRevPsi ψ)) p := by
  change ContDiffAt ℝ 2 (Function.uncurry ψ ∘ fun q : ℝ × ℝ ↦ (q.1, -q.2)) p
  exact (hψ (p.1, -p.2) hp).comp p (contDiffAt_fst.prodMk contDiffAt_snd.neg)

private lemma isLinearCGSystem_timeRev {φ ψ : ℝ → ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hVU : ∀ ⦃p : ℝ × ℝ⦄, p ∈ V → (p.1, -p.2) ∈ U)
    (hsys : IsLinearCGSystem φ ψ U) :
    IsLinearCGSystem (timeRevPhi φ) (timeRevPsi ψ) V := by
  rintro ⟨σ, s⟩ hp
  obtain ⟨h1, h2⟩ := hsys (σ, -s) (hVU hp)
  have hx_phi : curriedPartialX (timeRevPhi φ) σ s = -curriedPartialX φ σ (-s) := by
    rw [curriedPartialX_apply]
    exact deriv.neg (f := fun σ' ↦ φ σ' (-s)) (x := σ)
  have hy_phi : curriedPartialY (timeRevPhi φ) σ s = curriedPartialY φ σ (-s) := by
    rw [curriedPartialY_apply]
    have h := deriv.neg (f := fun s' ↦ φ σ (-s')) (x := s)
    rw [show (fun s' ↦ timeRevPhi φ σ s') = -(fun s' ↦ φ σ (-s')) from rfl, h,
      deriv_comp_neg, neg_neg, curriedPartialY_apply]
  have hx_psi : curriedPartialX (timeRevPsi ψ) σ s = curriedPartialX ψ σ (-s) := rfl
  have hy_psi : curriedPartialY (timeRevPsi ψ) σ s = -curriedPartialY ψ σ (-s) := by
    rw [curriedPartialY_apply]
    exact (deriv_comp_neg (f := fun s' ↦ ψ σ s') (x := s)).trans
      (congrArg Neg.neg (curriedPartialY_apply ψ σ (-s)).symm)
  rw [hx_psi, hy_phi, hy_psi, hx_phi, h1, h2]
  dsimp only [timeRevPhi]
  constructor <;> ring

private lemma abelWeightedMoment_neg (f : ℝ → ℝ) (s : ℝ) :
    abelWeightedMoment (-f) s = -abelWeightedMoment f s := by
  rw [abelWeightedMoment_def, abelWeightedMoment_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [Pi.neg_apply]
  ring

end ContinuityAndTimeReversal

/-! ### Signed-Time Shoreline Poisson Formula -/

section ShorelinePoissonFormula

private lemma abelWeightedMoment_curriedPartialY_zero {φ ψ : ℝ → ℝ → ℝ} {φ₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {τ R : ℝ}
    (hτ0 : 0 < τ) (hτR : τ < R) (hsub0 : Icc 0 R ×ˢ {0} ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hsys : IsLinearCGSystem φ ψ (Icc 0 R ×ˢ {0}))
    (hφ_ic : ∀ s ∈ Icc 0 R, φ s 0 = φ₀ s) :
    abelWeightedMoment (fun s ↦ curriedPartialY ψ s 0) τ =
      -deriv (fun t ↦ t * abelWeightedMoment φ₀ t) τ := by
  have hR : 0 < R := hτ0.trans hτR
  have hφ₀_c1 : ContDiffOn ℝ 1 φ₀ (Icc 0 R) := contDiffOn_slice_zero hsub0 hφ hφ_ic
  have hd_prod : HasDerivAt (fun t ↦ t * abelWeightedMoment φ₀ t)
      (1 * abelWeightedMoment φ₀ τ + τ * (φ₀ 0 + τ * abelTransform (deriv φ₀) τ)) τ :=
    (hasDerivAt_id τ).mul (hasDerivAt_abelWeightedMoment hτ0 hτR hφ₀_c1)
  rw [hd_prod.deriv, abelWeightedMoment_eq_integral_sin hτ0.le,
    abelWeightedMoment_eq_integral_sin hτ0.le, abelTransform_eq_integral_sin hτ0,
    intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  set g : ℝ → ℝ := derivWithin φ₀ (Icc 0 R)
  have hg_cont : ContinuousOn g (Icc 0 R) :=
    hφ₀_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl
  have h_inner_eq :
      ∫ θ in Ioo 0 (Real.pi / 2), Real.sin θ * curriedPartialY ψ (τ * Real.sin θ) 0 =
        ∫ θ in Ioo 0 (Real.pi / 2),
          ((-τ * Real.sin θ ^ 2) * g (τ * Real.sin θ) -
            2 * Real.sin θ * φ₀ (τ * Real.sin θ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hs0 : 0 < Real.sin θ :=
      Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
    have hmem_Ioo : τ * Real.sin θ ∈ Ioo 0 R :=
      ⟨mul_pos hτ0 hs0, by nlinarith [Real.sin_le_one θ]⟩
    have hmem_Icc : τ * Real.sin θ ∈ Icc 0 R := ⟨hmem_Ioo.1.le, hmem_Ioo.2.le⟩
    have h_lin := (hsys (τ * Real.sin θ, 0) ⟨hmem_Icc, rfl⟩).2
    have h_dx : curriedPartialX φ (τ * Real.sin θ) 0 = g (τ * Real.sin θ) := by
      have hev_φ : (fun s ↦ φ s 0) =ᶠ[𝓝 (τ * Real.sin θ)] φ₀ :=
        Filter.eventually_of_mem (Icc_mem_nhds hmem_Ioo.1 hmem_Ioo.2) hφ_ic
      rw [curriedPartialX_apply, hev_φ.deriv_eq,
        ← derivWithin_of_mem_nhds (Icc_mem_nhds hmem_Ioo.1 hmem_Ioo.2)]
    rw [h_lin, h_dx, hφ_ic _ hmem_Icc]; ring
  have h_rhs_eq :
      ∫ θ in Ioo 0 (Real.pi / 2), g (τ * Real.sin θ) =
        ∫ θ in Ioo 0 (Real.pi / 2), deriv φ₀ (τ * Real.sin θ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hs0 : 0 < Real.sin θ :=
      Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
    have hmem_Ioo : τ * Real.sin θ ∈ Ioo 0 R :=
      ⟨mul_pos hτ0 hs0, by nlinarith [Real.sin_le_one θ]⟩
    dsimp [g]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hmem_Ioo.1 hmem_Ioo.2)]
  rw [h_inner_eq, ← h_rhs_eq]
  have hmap : MapsTo (fun θ ↦ τ * Real.sin θ) (Icc 0 (Real.pi / 2)) (Icc 0 R) :=
    fun θ hθ ↦ mul_sin_mem_Icc_of_le hτ0.le hτR.le hθ
  have hcomp : ContinuousOn (fun θ ↦ τ * Real.sin θ) (Icc 0 (Real.pi / 2)) :=
    ((continuous_const (y := τ)).mul Real.continuous_sin).continuousOn
  have hiA : IntegrableOn (fun θ ↦ (-τ * Real.sin θ ^ 2) * g (τ * Real.sin θ))
      (Ioo 0 (Real.pi / 2)) :=
    ((((continuous_const (y := -τ)).mul (Real.continuous_sin.pow 2)).continuousOn.mul
      (hg_cont.comp hcomp hmap))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hiB : IntegrableOn (fun θ ↦ 2 * Real.sin θ * φ₀ (τ * Real.sin θ))
      (Ioo 0 (Real.pi / 2)) :=
    ((((continuous_const (y := 2)).mul Real.continuous_sin).continuousOn.mul
      (hφ₀_c1.continuousOn.comp hcomp hmap))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_sub hiA hiB]
  have h_a1 :
      ∫ θ in Ioo 0 (Real.pi / 2), (-τ * Real.sin θ ^ 2) * g (τ * Real.sin θ) =
        -τ * ∫ θ in Ioo 0 (Real.pi / 2), Real.sin θ ^ 2 * g (τ * Real.sin θ) := by
    simp_rw [mul_assoc, integral_const_mul]
  have h_a2 :
      ∫ θ in Ioo 0 (Real.pi / 2), 2 * Real.sin θ * φ₀ (τ * Real.sin θ) =
        2 * ∫ θ in Ioo 0 (Real.pi / 2), Real.sin θ * φ₀ (τ * Real.sin θ) := by
    simp_rw [mul_assoc, integral_const_mul]
  have h_ibp :
      -τ * ∫ θ in Ioo 0 (Real.pi / 2), Real.sin θ ^ 2 * g (τ * Real.sin θ) =
        -φ₀ 0 - τ * (∫ θ in Ioo 0 (Real.pi / 2), g (τ * Real.sin θ)) +
          ∫ θ in Ioo 0 (Real.pi / 2), Real.sin θ * φ₀ (τ * Real.sin θ) := by
    have hv : ∀ θ ∈ uIcc 0 (Real.pi / 2),
        HasDerivWithinAt (fun θ ↦ φ₀ (τ * Real.sin θ))
          (τ * Real.cos θ * g (τ * Real.sin θ)) (uIcc 0 (Real.pi / 2)) θ := by
      intro θ hθ; rw [uIcc_of_le (by positivity)] at hθ ⊢
      have hfw : HasDerivWithinAt φ₀ (g (τ * Real.sin θ)) (Icc 0 R) (τ * Real.sin θ) :=
        (hφ₀_c1.differentiableOn one_ne_zero _
          (mul_sin_mem_Icc_of_le hτ0.le hτR.le hθ)).hasDerivWithinAt
      exact (hfw.comp θ (((Real.hasDerivAt_sin θ).const_mul τ).hasDerivWithinAt)
        (fun _ hφ ↦ mul_sin_mem_Icc_of_le hτ0.le hτR.le hφ)).congr_deriv (by ring)
    have hv' : IntervalIntegrable (fun θ ↦ τ * Real.cos θ * g (τ * Real.sin θ))
        volume 0 (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by positivity)]
      exact (continuous_const.mul Real.continuous_cos).continuousOn.mul (hg_cont.comp hcomp hmap)
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt) hv
      (Real.continuous_sin.neg.intervalIntegrable _ _) hv'
    simp only [Real.cos_pi_div_two, zero_mul, Real.cos_zero, one_mul, Real.sin_zero, mul_zero,
      zero_sub, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at hparts
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hparts
    have hsplit :
        ∫ θ in Ioo 0 (Real.pi / 2), Real.cos θ * (τ * Real.cos θ * g (τ * Real.sin θ)) =
          τ * ((∫ θ in Ioo 0 (Real.pi / 2), g (τ * Real.sin θ)) -
            ∫ θ in Ioo 0 (Real.pi / 2), Real.sin θ ^ 2 * g (τ * Real.sin θ)) := by
      have hi_g : IntegrableOn (fun θ ↦ g (τ * Real.sin θ)) (Ioo 0 (Real.pi / 2)) :=
        (hg_cont.comp hcomp hmap).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hi_s2 : IntegrableOn (fun θ ↦ Real.sin θ ^ 2 * g (τ * Real.sin θ))
          (Ioo 0 (Real.pi / 2)) :=
        ((Real.continuous_sin.pow 2).continuousOn.mul
          (hg_cont.comp hcomp hmap)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [← integral_sub hi_g hi_s2, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 :=
        eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq θ)
      calc Real.cos θ * (τ * Real.cos θ * g (τ * Real.sin θ))
          = τ * (Real.cos θ ^ 2 * g (τ * Real.sin θ)) := by ring
        _ = τ * (g (τ * Real.sin θ) - Real.sin θ ^ 2 * g (τ * Real.sin θ)) := by rw [hcos2]; ring
    linarith
  rw [h_a1, h_a2, h_ibp]; ring

private lemma shoreline_poisson_formula_pos_on_box {φ ψ : ℝ → ℝ → ℝ} {φ₀ ψ₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {τ R : ℝ}
    (hU : IsOpen U) (hτ0 : 0 < τ) (hτR : τ < R) (hU_sub : Icc 0 R ×ˢ Icc 0 R ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hsys : IsLinearCGSystem φ ψ (Icc 0 R ×ˢ Icc 0 R))
    (hφ_ic : ∀ s ∈ Icc 0 R, φ s 0 = φ₀ s)
    (hψ_ic : ∀ s ∈ Icc 0 R, ψ s 0 = ψ₀ s) :
    ψ 0 τ = poissonShorelineFormula φ₀ ψ₀ τ := by
  have hR : 0 < R := hτ0.trans hτR
  have hwave : IsCylindricalWaveSolution ψ (Ioo 0 τ ×ˢ Ioo 0 τ) :=
    cg_wave_equation (isOpen_Ioo.prod isOpen_Ioo) (fun _ hp ↦ hp.1.1)
      (fun p hp ↦ hφ p (hU_sub ⟨⟨hp.1.1.le, hp.1.2.le.trans hτR.le⟩,
        ⟨hp.2.1.le, hp.2.2.le.trans hτR.le⟩⟩))
      (fun p hp ↦ hsys p ⟨⟨hp.1.1.le, hp.1.2.le.trans hτR.le⟩,
        ⟨hp.2.1.le, hp.2.2.le.trans hτR.le⟩⟩)
  have hpois := cylindricalWave_poisson_at_origin hU hτ0 hτR hU_sub hψ hwave
  have hsub0 : Icc 0 R ×ˢ {0} ⊆ U := by
    rintro ⟨s, _⟩ ⟨hs, rfl⟩; exact hU_sub ⟨hs, ⟨le_rfl, hR.le⟩⟩
  have hφ₀_c1 : ContDiffOn ℝ 1 φ₀ (Icc 0 R) := contDiffOn_slice_zero hsub0 hφ hφ_ic
  have hψ₀_c1 : ContDiffOn ℝ 1 ψ₀ (Icc 0 R) := contDiffOn_slice_zero hsub0 hψ hψ_ic
  have h_mom_ψ : deriv (fun t ↦ abelWeightedMoment (fun s ↦ ψ s 0) t) τ =
      deriv (abelWeightedMoment ψ₀) τ := by
    have hev : abelWeightedMoment (fun s ↦ ψ s 0) =ᶠ[𝓝 τ] abelWeightedMoment ψ₀ := by
      filter_upwards [Ioo_mem_nhds hτ0 hτR] with t ht
      rw [abelWeightedMoment_eq_integral_sin ht.1.le, abelWeightedMoment_eq_integral_sin ht.1.le]
      congr 1
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le (by positivity)] at hθ
      rw [hψ_ic _ (mul_sin_mem_Icc_of_le ht.1.le ht.2.le hθ)]
    exact hev.deriv_eq
  have h_mom_ψτ := abelWeightedMoment_curriedPartialY_zero hτ0 hτR hsub0 hφ
    (fun p hp ↦ hsys p ⟨hp.1, by
      have hp2 : p.2 = 0 := hp.2
      rw [hp2]
      exact ⟨le_rfl, hR.le⟩⟩)
    hφ_ic
  rw [poissonShorelineFormula_pos hτ0]
  have hd_sub : HasDerivAt (fun t ↦ abelWeightedMoment ψ₀ t - t * abelWeightedMoment φ₀ t)
      (deriv (abelWeightedMoment ψ₀) τ - deriv (fun t ↦ t * abelWeightedMoment φ₀ t) τ) τ := by
    have hdψ := (hasDerivAt_abelWeightedMoment hτ0 hτR hψ₀_c1).differentiableAt
    have hdφ :=
      ((hasDerivAt_id τ).mul (hasDerivAt_abelWeightedMoment hτ0 hτR hφ₀_c1)).differentiableAt
    exact hdψ.hasDerivAt.sub hdφ.hasDerivAt
  rw [hd_sub.deriv, hpois, h_mom_ψ, h_mom_ψτ]; ring

/-- Positive-time shoreline Poisson formula (`\label{shoreline eq}`, lines 253–258): for $\tau \in
(0, R)$ and a $C^2$ solution $(\varphi, \psi)$ of `IsLinearCGSystem` on an open neighborhood
$U \supseteq [0, R] \times [0, R]$, $\psi(0, \tau) = \mathrm{poissonShorelineFormula}(\varphi_0,
\psi_0, \tau)$. -/
theorem shoreline_poisson_formula_pos {φ ψ : ℝ → ℝ → ℝ} {φ₀ ψ₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {τ R : ℝ}
    (hU : IsOpen U) (hτ0 : 0 < τ) (hτR : τ < R) (hU_sub : Icc 0 R ×ˢ Icc 0 R ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hsys : IsLinearCGSystem φ ψ U)
    (hφ_ic : ∀ s ∈ Icc 0 R, φ s 0 = φ₀ s)
    (hψ_ic : ∀ s ∈ Icc 0 R, ψ s 0 = ψ₀ s) :
    ψ 0 τ = poissonShorelineFormula φ₀ ψ₀ τ :=
  shoreline_poisson_formula_pos_on_box hU hτ0 hτR hU_sub hφ hψ
    (fun p hp ↦ hsys p (hU_sub hp)) hφ_ic hψ_ic

/-- Negative-time shoreline Poisson formula (`\label{shoreline eq}`, lines 253–258): for
$\tau \in (-R, 0)$ and a $C^2$ solution $(\varphi, \psi)$ of `IsLinearCGSystem` on an open
neighborhood $U \supseteq [0, R] \times [-R, 0]$, $\psi(0, \tau) =
\mathrm{poissonShorelineFormula}(\varphi_0, \psi_0, \tau)$, proved via time-reversal symmetry
$(\varphi_{\mathrm{rev}}(\sigma, s), \psi_{\mathrm{rev}}(\sigma, s)) = (-\varphi(\sigma, -s),
\psi(\sigma, -s))$. -/
theorem shoreline_poisson_formula_neg {φ ψ : ℝ → ℝ → ℝ} {φ₀ ψ₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {τ R : ℝ}
    (hU : IsOpen U) (hRτ : -R < τ) (hτ0 : τ < 0) (hU_sub : Icc 0 R ×ˢ Icc (-R) 0 ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hsys : IsLinearCGSystem φ ψ U)
    (hφ_ic : ∀ s ∈ Icc 0 R, φ s 0 = φ₀ s)
    (hψ_ic : ∀ s ∈ Icc 0 R, ψ s 0 = ψ₀ s) :
    ψ 0 τ = poissonShorelineFormula φ₀ ψ₀ τ := by
  let V : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (p.1, -p.2)) ⁻¹' U
  have hV_open : IsOpen V := hU.preimage (continuous_fst.prodMk continuous_snd.neg)
  have hV_sub : Icc 0 R ×ˢ Icc 0 R ⊆ V := by
    rintro ⟨σ, s⟩ ⟨hσ, hs⟩
    exact hU_sub ⟨hσ, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  have hrev_ic_phi : ∀ s ∈ Icc 0 R, timeRevPhi φ s 0 = (-φ₀) s := fun s hs ↦ by
    simp only [timeRevPhi, neg_zero, Pi.neg_apply, hφ_ic s hs]
  have hrev_ic_psi : ∀ s ∈ Icc 0 R, timeRevPsi ψ s 0 = ψ₀ s := fun s hs ↦ by
    simp only [timeRevPsi, neg_zero, hψ_ic s hs]
  have hsys_rev : IsLinearCGSystem (timeRevPhi φ) (timeRevPsi ψ) (Icc 0 R ×ˢ Icc 0 R) :=
    isLinearCGSystem_timeRev (U := U) (V := Icc 0 R ×ˢ Icc 0 R)
      (fun p hp ↦ hU_sub ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩) hsys
  have hpos := shoreline_poisson_formula_pos_on_box hV_open (neg_pos.mpr hτ0) (by linarith) hV_sub
    (fun p hp ↦ contDiffAt_timeRevPhi hp hφ) (fun p hp ↦ contDiffAt_timeRevPsi hp hψ)
    hsys_rev hrev_ic_phi hrev_ic_psi
  have hpsi_eq : timeRevPsi ψ 0 (-τ) = ψ 0 τ := by simp only [timeRevPsi, neg_neg]
  rw [hpsi_eq, poissonShorelineFormula_pos (neg_pos.mpr hτ0)] at hpos
  rw [hpos, poissonShorelineFormula_neg hτ0]
  congr 1; funext s; rw [abelWeightedMoment_neg]; ring

/-- Initial-time shoreline Poisson formula (`\label{shoreline eq}` at $\tau = 0$):
$\psi(0, 0) = \mathrm{poissonShorelineFormula}(\varphi_0, \psi_0, 0) = \psi_0(0)$. -/
theorem shoreline_poisson_formula_zero {φ ψ : ℝ → ℝ → ℝ} {φ₀ ψ₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {R : ℝ}
    (hR : 0 < R) (hU_sub : Icc 0 R ×ˢ {0} ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hφ_ic : ∀ s ∈ Icc 0 R, φ s 0 = φ₀ s)
    (hψ_ic : ∀ s ∈ Icc 0 R, ψ s 0 = ψ₀ s) :
    ψ 0 0 = poissonShorelineFormula φ₀ ψ₀ 0 := by
  have hφ₀_c1 : ContDiffOn ℝ 1 φ₀ (Icc 0 R) := contDiffOn_slice_zero hU_sub hφ hφ_ic
  have hψ₀_c1 : ContDiffOn ℝ 1 ψ₀ (Icc 0 R) := contDiffOn_slice_zero hU_sub hψ hψ_ic
  rw [poissonShorelineFormula_zero hR hφ₀_c1.continuousOn hψ₀_c1.continuousOn,
    hψ_ic 0 ⟨le_rfl, hR.le⟩]

/-- Signed-time shoreline Poisson formula (`\label{shoreline eq}`, lines 253–258): if
$(\varphi, \psi)$ is a $C^2$ solution of `IsLinearCGSystem` on an open neighborhood
$U \supseteq [0, R] \times [-R, R]$ with initial data $\varphi(s, 0) = \varphi_0(s)$ and
$\psi(s, 0) = \psi_0(s)$ on $[0, R]$, then for every signed time $\tau \in (-R, R)$,
$$\psi(0, \tau) = \frac{d}{d\tau}\left(\mathrm{sgn}(\tau)\left[
\int_0^{|\tau|} \frac{s\psi_0(s)}{\sqrt{\tau^2 - s^2}}\,ds -
\tau \int_0^{|\tau|} \frac{s\varphi_0(s)}{\sqrt{\tau^2 - s^2}}\,ds\right]\right) =
\mathrm{poissonShorelineFormula}\ \varphi_0\ \psi_0\ \tau.$$ -/
theorem shoreline_poisson_formula {φ ψ : ℝ → ℝ → ℝ} {φ₀ ψ₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {τ R : ℝ}
    (hU : IsOpen U) (hR : 0 < R) (hτ : τ ∈ Ioo (-R) R) (hU_sub : Icc 0 R ×ˢ Icc (-R) R ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hsys : IsLinearCGSystem φ ψ U)
    (hφ_ic : ∀ s ∈ Icc 0 R, φ s 0 = φ₀ s)
    (hψ_ic : ∀ s ∈ Icc 0 R, ψ s 0 = ψ₀ s) :
    ψ 0 τ = poissonShorelineFormula φ₀ ψ₀ τ := by
  rcases lt_trichotomy τ 0 with hτ_neg | rfl | hτ_pos
  · exact shoreline_poisson_formula_neg hU hτ.1 hτ_neg
      ((Set.prod_mono Subset.rfl (Icc_subset_Icc_right hR.le)).trans hU_sub)
      hφ hψ hsys hφ_ic hψ_ic
  · refine shoreline_poisson_formula_zero hR ?_ hφ hψ hφ_ic hψ_ic
    rintro ⟨s, _⟩ ⟨hs, rfl⟩
    exact hU_sub ⟨hs, ⟨neg_nonpos.mpr hR.le, hR.le⟩⟩
  · exact shoreline_poisson_formula_pos hU hτ_pos hτ.2
      ((Set.prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr hR.le))).trans hU_sub)
      hφ hψ hsys hφ_ic hψ_ic

/-- Abel transform form of the shoreline Poisson formula (`\label{shoreline eq}`, lines 289–290):
for $\tau \in (0, R)$,
$$\psi(0, \tau) = \frac{\pi}{2}\bigl[(\mathcal{A}^{-1}\psi_0)(\tau) -
\tau(\mathcal{A}^{-1}\varphi_0)(\tau)\bigr] - \mathcal{A}(s \mapsto s\varphi_0(s))(\tau).$$ -/
theorem shoreline_poisson_formula_abel {φ ψ : ℝ → ℝ → ℝ} {φ₀ ψ₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {τ R : ℝ}
    (hU : IsOpen U) (hτ0 : 0 < τ) (hτR : τ < R) (hU_sub : Icc 0 R ×ˢ Icc 0 R ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hsys : IsLinearCGSystem φ ψ U)
    (hφ_ic : ∀ s ∈ Icc 0 R, φ s 0 = φ₀ s)
    (hψ_ic : ∀ s ∈ Icc 0 R, ψ s 0 = ψ₀ s) :
    ψ 0 τ =
      (Real.pi / 2) * (abelInvTransform ψ₀ τ - τ * abelInvTransform φ₀ τ) -
        abelTransform (fun s ↦ s * φ₀ s) τ := by
  have hR : 0 < R := hτ0.trans hτR
  have hsub0 : Icc 0 R ×ˢ {0} ⊆ U := by
    rintro ⟨s, _⟩ ⟨hs, rfl⟩; exact hU_sub ⟨hs, ⟨le_rfl, hR.le⟩⟩
  rw [shoreline_poisson_formula_pos hU hτ0 hτR hU_sub hφ hψ hsys hφ_ic hψ_ic,
    poissonShorelineFormula_eq_abel hτ0 hτR
      (contDiffOn_slice_zero hsub0 hφ hφ_ic) (contDiffOn_slice_zero hsub0 hψ hψ_ic)]

end ShorelinePoissonFormula

end Papers.arxiv_2304_04975
