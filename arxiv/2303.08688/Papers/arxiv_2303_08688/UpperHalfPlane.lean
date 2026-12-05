module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Abkar, "Polyanalytic Besov spaces and
   approximation by dilatations", arXiv:2303.08688, https://arxiv.org/abs/2303.08688. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2303_08688.Polyanalytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Polyanalytic Besov Spaces in the Upper Half-Plane

This module formalizes Section 3 of Ali Abkar, *Polyanalytic Besov spaces and approximation by
dilatations* (`arXiv:2303.08688`, `main.tex`, lines 270–380):

- `tendsto_integral_dilatation_uhp_general`: general weighted $L^p$ dilatation convergence on
  $\mathbb{C}^+$ for continuous functions under the upper half-plane weight condition and local
  integrability of the weight.
- `theorem_3_1_dilatation_dirichletUHP`: norm convergence of dilatations $f_r \to f$ in the
  weighted polyanalytic Dirichlet space $\mathcal{D}^p_{q,w}(\mathbb{C}^+)$ (Theorem 3.1).
- `corollary_3_2_dilatation_bergmanUHP`: norm convergence of dilatations $f_r \to f$ in the
  weighted polyanalytic Bergman space $\mathcal{A}^p_{q,w}(\mathbb{C}^+)$ (Corollary 3.2).
- `theorem_3_3_dilatation_besovUHP`: norm convergence of dilatations $f_r \to f$ in the
  weighted polyanalytic Besov space $\mathcal{B}^p_{q,w}(\mathbb{C}^+)$ for $p \ge 2$
  (Theorem 3.3).
- Example 3.4(a), (b), (c): verification of the weight conditions and integrability properties
  for $e^{-\beta |z|^n}$, $e^{-\beta |\mathrm{Re}(z)|^n}$, and $e^{|z|}$, together with formal
  counterexamples and the sharp repair for the derivative and monotonicity of
  $r \mapsto r^2 e^{|z|/r}$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_08688

open Complex Filter MeasureTheory Metric Topology
open scoped Pointwise

/-! ### Compact exhaustions and scaling helpers on the upper half-plane -/

private def uhpCompact (a R : ℝ) : Set ℂ :=
  {z : ℂ | a ≤ z.im ∧ ‖z‖ ≤ R}

private theorem isCompact_uhpCompact (a R : ℝ) : IsCompact (uhpCompact a R) := by
  have hEq : uhpCompact a R = closedBall (0 : ℂ) R ∩ {z : ℂ | a ≤ z.im} := by
    ext z
    simp [uhpCompact, and_comm]
  rw [hEq]
  exact (isCompact_closedBall (0 : ℂ) R).inter_right
    (isClosed_le continuous_const Complex.continuous_im)

private theorem measurableSet_uhpCompact (a R : ℝ) : MeasurableSet (uhpCompact a R) :=
  (isCompact_uhpCompact a R).measurableSet

private theorem uhpCompact_subset_uhp {a R : ℝ} (ha : 0 < a) :
    uhpCompact a R ⊆ upperHalfPlane := fun _ hz =>
  mem_upperHalfPlane_iff.mpr (lt_of_lt_of_le ha hz.1)

private theorem div_real_mem_uhp {z : ℂ} (hz : z ∈ upperHalfPlane) {r : ℝ} (hr : 0 < r) :
    z / (r : ℂ) ∈ upperHalfPlane := by
  rw [mem_upperHalfPlane_iff] at hz ⊢
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  simpa using mul_pos hz (inv_pos.mpr hr)

private theorem mul_real_mem_uhp {z : ℂ} (hz : z ∈ upperHalfPlane) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * z ∈ upperHalfPlane := by
  rw [mem_upperHalfPlane_iff] at hz ⊢
  simpa [Complex.mul_im] using mul_pos hr hz

private theorem quasiMeasurePreserving_smul_complex {r : ℝ} (hr : r ≠ 0) :
    QuasiMeasurePreserving (fun z : ℂ => r • z) volume volume := by
  refine ⟨(measurable_id.const_smul r).aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul volume hr]
  exact Measure.AbsolutelyContinuous.rfl.smul_left _

private theorem continuousOn_uhpFactor {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ContinuousOn (uhpFactor α β) upperHalfPlane := by
  have hfn : uhpFactor α β = fun z : ℂ => z.im ^ α * Real.exp (-β * ‖z‖ ^ 2) :=
    funext fun z => uhpFactor_def α β z
  rw [hfn]
  have h1 : Continuous (fun z : ℂ => z.im ^ α) :=
    Complex.continuous_im.rpow_const fun _ => Or.inr hα
  have h2 : Continuous (fun z : ℂ => Real.exp (-β * ‖z‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  exact (h1.mul h2).continuousOn

private theorem aestronglyMeasurable_uhp_scaled {p α β : ℝ} (hp : 0 < p) (hα : 0 ≤ α) (s : ℕ)
    {g : ℂ → ℂ} (hg : ContinuousOn g upperHalfPlane) {w : ℂ → ℝ}
    (hw_locInt : LocallyIntegrableOn w upperHalfPlane volume) {r : ℝ} (hr : 0 < r) :
    AEStronglyMeasurable
      (fun z : ℂ => ‖(r : ℂ) ^ s * g ((r : ℂ) * z)‖ ^ p * w z * uhpFactor α β z)
      (volume.restrict upperHalfPlane) := by
  have hg_scaled : ContinuousOn (fun z : ℂ => ‖(r : ℂ) ^ s * g ((r : ℂ) * z)‖ ^ p)
      upperHalfPlane := by
    have hcomp : ContinuousOn (fun z : ℂ => (r : ℂ) ^ s * g ((r : ℂ) * z)) upperHalfPlane :=
      continuousOn_const.mul
        (hg.comp (continuousOn_const.mul continuousOn_id) fun _ hz => mul_real_mem_uhp hz hr)
    exact hcomp.norm.rpow_const fun _ _ => Or.inr hp.le
  have h1 : AEStronglyMeasurable (fun z : ℂ => ‖(r : ℂ) ^ s * g ((r : ℂ) * z)‖ ^ p)
      (volume.restrict upperHalfPlane) :=
    hg_scaled.aestronglyMeasurable measurableSet_upperHalfPlane
  have h2 : AEStronglyMeasurable w (volume.restrict upperHalfPlane) :=
    hw_locInt.aestronglyMeasurable
  have h3 : AEStronglyMeasurable (uhpFactor α β) (volume.restrict upperHalfPlane) :=
    (continuousOn_uhpFactor hα β).aestronglyMeasurable measurableSet_upperHalfPlane
  exact (h1.mul h2).mul h3

private theorem aestronglyMeasurable_uhp_comp_smul {f : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : AEStronglyMeasurable f (volume.restrict upperHalfPlane)) :
    AEStronglyMeasurable (fun ζ : ℂ => f (r • ζ)) (volume.restrict upperHalfPlane) := by
  have hind : AEStronglyMeasurable (upperHalfPlane.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_upperHalfPlane).mpr hf
  have hcomp : AEStronglyMeasurable (fun ζ : ℂ => upperHalfPlane.indicator f (r • ζ)) volume :=
    hind.comp_quasiMeasurePreserving (quasiMeasurePreserving_smul_complex hr.ne')
  have hEq : (fun ζ : ℂ => upperHalfPlane.indicator f (r • ζ)) =
      upperHalfPlane.indicator (fun ζ : ℂ => f (r • ζ)) := by
    ext ζ
    by_cases hζ : ζ ∈ upperHalfPlane
    · have hmem : r • ζ ∈ upperHalfPlane := by
        simpa [Complex.real_smul] using mul_real_mem_uhp hζ hr
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hζ]
    · have hnot : r • ζ ∉ upperHalfPlane := by
        intro hmem
        apply hζ
        have hdiv := div_real_mem_uhp hmem hr
        have hinv : (r • ζ) / (r : ℂ) = ζ := by
          rw [Complex.real_smul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
        rwa [hinv] at hdiv
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hζ]
  rw [hEq] at hcomp
  exact hcomp.restrict.congr (ae_restrict_of_forall_mem measurableSet_upperHalfPlane
    fun ζ hζ => Set.indicator_of_mem hζ _)

/-- Pointwise change-of-variable identity and domination for the dilated integrand on
$\mathbb{C}^+$. -/
private theorem uhp_scaled_eq_and_bound {p α β C : ℝ} {k s : ℕ} (hβ : 0 ≤ β)
    {g : ℂ → ℂ} {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ upperHalfPlane, 0 ≤ w z)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hwC : ∀ z ∈ upperHalfPlane, r ^ k * w (z / (r : ℂ)) ≤ C * w z) :
    let S : ℂ → ℝ := fun z => ‖(r : ℂ) ^ s * g ((r : ℂ) * z)‖ ^ p * w z * uhpFactor α β z
    let H : ℂ → ℝ := fun ζ =>
      r ^ ((s : ℝ) * p - α) * ‖g ζ‖ ^ p * w (ζ / (r : ℂ)) *
        (ζ.im ^ α * Real.exp (-β * ‖ζ / (r : ℂ)‖ ^ 2))
    (∀ z ∈ upperHalfPlane, S z = H (r • z)) ∧
    (∀ ζ ∈ upperHalfPlane, H ζ = S (r⁻¹ • ζ)) ∧
    (∀ ζ ∈ upperHalfPlane, 0 ≤ H ζ) ∧
    (∀ ζ ∈ upperHalfPlane,
      H ζ ≤ (C * r ^ ((s : ℝ) * p - α) / r ^ k) * (‖g ζ‖ ^ p * w ζ * uhpFactor α β ζ)) := by
  intro S H
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hSH : ∀ z ∈ upperHalfPlane, S z = H (r • z) := fun z hz => by
    have hzim : 0 < z.im := mem_upperHalfPlane_iff.mp hz
    have hdiv : (r • z) / (r : ℂ) = z := by
      rw [Complex.real_smul, mul_div_cancel_left₀ _ hrC]
    have him : (r • z).im = r * z.im := by
      simp [Complex.real_smul, Complex.mul_im]
    have hnorm : ‖(r : ℂ) ^ s * g ((r : ℂ) * z)‖ ^ p =
        r ^ ((s : ℝ) * p) * ‖g (r • z)‖ ^ p := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Real.mul_rpow (pow_nonneg hr0.le s) (norm_nonneg _),
        ← Real.rpow_natCast r s, ← Real.rpow_mul hr0.le, Complex.real_smul]
    have hrpow_im : (r * z.im) ^ α = r ^ α * z.im ^ α :=
      Real.mul_rpow hr0.le hzim.le
    have hrpow_combine : r ^ ((s : ℝ) * p - α) * r ^ α = r ^ ((s : ℝ) * p) := by
      rw [← Real.rpow_add hr0, sub_add_cancel]
    simp only [S, H, hdiv, him, hnorm, hrpow_im, uhpFactor_def]
    calc r ^ ((s : ℝ) * p) * ‖g (r • z)‖ ^ p * w z * (z.im ^ α * Real.exp (-β * ‖z‖ ^ 2))
        = (r ^ ((s : ℝ) * p - α) * r ^ α) * ‖g (r • z)‖ ^ p * w z *
            (z.im ^ α * Real.exp (-β * ‖z‖ ^ 2)) := by rw [hrpow_combine]
      _ = r ^ ((s : ℝ) * p - α) * ‖g (r • z)‖ ^ p * w z *
            (r ^ α * z.im ^ α * Real.exp (-β * ‖z‖ ^ 2)) := by ring
  refine ⟨hSH, fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · have hmem : r⁻¹ • ζ ∈ upperHalfPlane := by
      have hdiv := div_real_mem_uhp hζ hr0
      rwa [div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul] at hdiv
    have hmul : r • (r⁻¹ • ζ) = ζ := smul_inv_smul₀ hr0.ne' ζ
    rw [hSH (r⁻¹ • ζ) hmem, hmul]
  · have hdiv_mem : ζ / (r : ℂ) ∈ upperHalfPlane := div_real_mem_uhp hζ hr0
    have hζim : 0 < ζ.im := mem_upperHalfPlane_iff.mp hζ
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg (norm_nonneg _) _))
        (hw_nonneg _ hdiv_mem))
      (mul_nonneg (Real.rpow_nonneg hζim.le _) (Real.exp_nonneg _))
  · have hdiv_mem : ζ / (r : ℂ) ∈ upperHalfPlane := div_real_mem_uhp hζ hr0
    have hζim : 0 < ζ.im := mem_upperHalfPlane_iff.mp hζ
    have hw_le : w (ζ / (r : ℂ)) ≤ C * w ζ / r ^ k := by
      rw [le_div_iff₀ (pow_pos hr0 k), mul_comm]
      exact hwC ζ hζ
    have hnorm_div : ‖ζ‖ ≤ ‖ζ / (r : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, le_div_iff₀ hr0]
      exact mul_le_of_le_one_right (norm_nonneg _) hr1.le
    have hexp_le : Real.exp (-β * ‖ζ / (r : ℂ)‖ ^ 2) ≤ Real.exp (-β * ‖ζ‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hsq : ‖ζ‖ ^ 2 ≤ ‖ζ / (r : ℂ)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_div 2
      nlinarith
    have hfac_nonneg : 0 ≤ r ^ ((s : ℝ) * p - α) * ‖g ζ‖ ^ p :=
      mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hw_nonneg' : 0 ≤ w (ζ / (r : ℂ)) := hw_nonneg _ hdiv_mem
    have h1 : H ζ ≤ r ^ ((s : ℝ) * p - α) * ‖g ζ‖ ^ p * (C * w ζ / r ^ k) *
        (ζ.im ^ α * Real.exp (-β * ‖ζ‖ ^ 2)) := by
      dsimp only [H]
      have hA : r ^ ((s : ℝ) * p - α) * ‖g ζ‖ ^ p * w (ζ / (r : ℂ)) ≤
          r ^ ((s : ℝ) * p - α) * ‖g ζ‖ ^ p * (C * w ζ / r ^ k) :=
        mul_le_mul_of_nonneg_left hw_le hfac_nonneg
      have hB : ζ.im ^ α * Real.exp (-β * ‖ζ / (r : ℂ)‖ ^ 2) ≤
          ζ.im ^ α * Real.exp (-β * ‖ζ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hζim.le _)
      exact mul_le_mul hA hB
        (mul_nonneg (Real.rpow_nonneg hζim.le _) (Real.exp_nonneg _))
        (mul_nonneg hfac_nonneg (hw_nonneg'.trans hw_le))
    calc H ζ ≤ r ^ ((s : ℝ) * p - α) * ‖g ζ‖ ^ p * (C * w ζ / r ^ k) *
            (ζ.im ^ α * Real.exp (-β * ‖ζ‖ ^ 2)) := h1
      _ = (C * r ^ ((s : ℝ) * p - α) / r ^ k) * (‖g ζ‖ ^ p * w ζ * uhpFactor α β ζ) := by
            rw [uhpFactor_def]; ring

private theorem integrableOn_dilatation_uhp_parts {p α β C : ℝ} {k s : ℕ} (hp : 0 < p)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {g : ℂ → ℂ} (hg : ContinuousOn g upperHalfPlane) {w : ℂ → ℝ}
    (hw_nonneg : ∀ z ∈ upperHalfPlane, 0 ≤ w z)
    (hw_locInt : LocallyIntegrableOn w upperHalfPlane volume)
    (hg_int : IntegrableOn (fun z => ‖g z‖ ^ p * w z * uhpFactor α β z) upperHalfPlane volume)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hwC : ∀ z ∈ upperHalfPlane, r ^ k * w (z / (r : ℂ)) ≤ C * w z) :
    IntegrableOn
      (fun z : ℂ => ‖(r : ℂ) ^ s * g ((r : ℂ) * z)‖ ^ p * w z * uhpFactor α β z)
      upperHalfPlane volume ∧
    IntegrableOn
      (fun z : ℂ => ‖(r : ℂ) ^ s * g ((r : ℂ) * z) - g z‖ ^ p * w z * uhpFactor α β z)
      upperHalfPlane volume := by
  let S : ℂ → ℝ := fun z => ‖(r : ℂ) ^ s * g ((r : ℂ) * z)‖ ^ p * w z * uhpFactor α β z
  let H : ℂ → ℝ := fun ζ =>
    r ^ ((s : ℝ) * p - α) * ‖g ζ‖ ^ p * w (ζ / (r : ℂ)) *
      (ζ.im ^ α * Real.exp (-β * ‖ζ / (r : ℂ)‖ ^ 2))
  let F : ℂ → ℝ := fun z => ‖g z‖ ^ p * w z * uhpFactor α β z
  obtain ⟨hSH, hHS, hH_nonneg, hH_le⟩ :=
    uhp_scaled_eq_and_bound (p := p) (α := α) (s := s) (g := g) hβ hw_nonneg hr0 hr1 hwC
  have hS_meas : AEStronglyMeasurable S (volume.restrict upperHalfPlane) :=
    aestronglyMeasurable_uhp_scaled hp hα s hg hw_locInt hr0
  have hH_meas : AEStronglyMeasurable H (volume.restrict upperHalfPlane) := by
    have hcomp := aestronglyMeasurable_uhp_comp_smul (inv_pos.mpr hr0) hS_meas
    exact hcomp.congr (ae_restrict_of_forall_mem measurableSet_upperHalfPlane
      fun ζ hζ => (hHS ζ hζ).symm)
  have hH_int : IntegrableOn H upperHalfPlane volume := by
    refine (hg_int.const_mul (C * r ^ ((s : ℝ) * p - α) / r ^ k)).mono' hH_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with ζ hζ
    rw [Real.norm_of_nonneg (hH_nonneg ζ hζ)]
    exact hH_le ζ hζ
  have hS_int : IntegrableOn S upperHalfPlane volume := by
    rw [← integrable_indicator_iff measurableSet_upperHalfPlane] at hH_int ⊢
    have hcomp := hH_int.comp_smul hr0.ne'
    refine hcomp.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z ∈ upperHalfPlane
    · have hmem : r • z ∈ upperHalfPlane := by
        simpa [Complex.real_smul] using mul_real_mem_uhp hz hr0
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hz]
      exact (hSH z hz).symm
    · have hnot : r • z ∉ upperHalfPlane := by
        intro hmem
        apply hz
        have hdiv := div_real_mem_uhp hmem hr0
        have hinv : (r • z) / (r : ℂ) = z := by
          rw [Complex.real_smul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne')]
        rwa [hinv] at hdiv
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hz]
  refine ⟨hS_int, ?_⟩
  have hG_meas : AEStronglyMeasurable
      (fun z : ℂ => ‖(r : ℂ) ^ s * g ((r : ℂ) * z) - g z‖ ^ p * w z * uhpFactor α β z)
      (volume.restrict upperHalfPlane) := by
    have hdiff_cont : ContinuousOn (fun z : ℂ => ‖(r : ℂ) ^ s * g ((r : ℂ) * z) - g z‖ ^ p)
        upperHalfPlane := by
      have hcomp : ContinuousOn (fun z : ℂ => (r : ℂ) ^ s * g ((r : ℂ) * z) - g z)
          upperHalfPlane :=
        (continuousOn_const.mul
          (hg.comp (continuousOn_const.mul continuousOn_id)
            fun _ hz => mul_real_mem_uhp hz hr0)).sub hg
      exact hcomp.norm.rpow_const fun _ _ => Or.inr hp.le
    exact ((hdiff_cont.aestronglyMeasurable measurableSet_upperHalfPlane).mul
      hw_locInt.aestronglyMeasurable).mul
      ((continuousOn_uhpFactor hα β).aestronglyMeasurable measurableSet_upperHalfPlane)
  refine ((hS_int.add hg_int).const_mul (2 ^ p)).mono' hG_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with z hz
  have hwz : 0 ≤ w z := hw_nonneg z hz
  have huz : 0 ≤ uhpFactor α β z := uhpFactor_nonneg hz
  have hgnn : 0 ≤ ‖(r : ℂ) ^ s * g ((r : ℂ) * z) - g z‖ ^ p * w z * uhpFactor α β z :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hwz) huz
  rw [Real.norm_of_nonneg hgnn]
  have htri := norm_sub_rpow_le hp ((r : ℂ) ^ s * g ((r : ℂ) * z)) (g z)
  have hmul := mul_le_mul_of_nonneg_right htri (mul_nonneg hwz huz)
  calc ‖(r : ℂ) ^ s * g ((r : ℂ) * z) - g z‖ ^ p * w z * uhpFactor α β z
      = ‖(r : ℂ) ^ s * g ((r : ℂ) * z) - g z‖ ^ p * (w z * uhpFactor α β z) := by ring
    _ ≤ 2 ^ p * (‖(r : ℂ) ^ s * g ((r : ℂ) * z)‖ ^ p + ‖g z‖ ^ p) *
          (w z * uhpFactor α β z) := hmul
    _ = 2 ^ p * (S z + F z) := by dsimp only [S, F]; ring

/-! ### General dilatation convergence on the upper half-plane -/

/-- General weighted $L^p$ dilatation convergence on the upper half-plane $\mathbb{C}^+$ for
continuous functions, under the upper half-plane weight condition and local integrability of
the weight. Taking `s = 1` covers Dirichlet and Besov spaces; taking `s = 0` covers Bergman
spaces. -/
theorem tendsto_integral_dilatation_uhp_general {p α β : ℝ} (hp : 0 < p) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (s : ℕ) {g : ℂ → ℂ} (hg : ContinuousOn g upperHalfPlane)
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ upperHalfPlane, 0 ≤ w z)
    (hw_locInt : LocallyIntegrableOn w upperHalfPlane volume)
    (hw_cond : SatisfiesUHPWeightCond w)
    (hg_int : IntegrableOn (fun z => ‖g z‖ ^ p * w z * uhpFactor α β z) upperHalfPlane volume) :
    Tendsto
      (fun r : ℝ => ∫ z in upperHalfPlane,
        ‖(r : ℂ) ^ s * g ((r : ℂ) * z) - g z‖ ^ p * w z * uhpFactor α β z)
      (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, k, r₀, hC, hr₀_pos, hr₀_lt1, hwC⟩ := satisfiesUHPWeightCond_iff.mp hw_cond
  let F : ℂ → ℝ := fun z => ‖g z‖ ^ p * w z * uhpFactor α β z
  let G : ℝ → ℂ → ℝ := fun r z =>
    ‖(r : ℂ) ^ s * g ((r : ℂ) * z) - g z‖ ^ p * w z * uhpFactor α β z
  have hF_nonneg : ∀ z ∈ upperHalfPlane, 0 ≤ F z := fun z hz =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw_nonneg z hz))
      (uhpFactor_nonneg hz)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (4 * 2 ^ p * (2 * C + 1))
  have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hδ_pos : 0 < δ := by positivity
  -- Step 1: Compact exhaustion via dominated convergence to control the tail integral.
  let U : ℕ → Set ℂ := fun n =>
    upperHalfPlane \ uhpCompact (1 / (n + 1 : ℝ)) (n + 1 : ℝ)
  have hU_meas : ∀ n : ℕ, MeasurableSet (U n) := fun n =>
    measurableSet_upperHalfPlane.diff (measurableSet_uhpCompact _ _)
  have htail_tendsto :
      Tendsto (fun n : ℕ => ∫ z in upperHalfPlane, (U n).indicator F z) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in upperHalfPlane, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence F
      (fun n => hg_int.aestronglyMeasurable.indicator (hU_meas n))
      hg_int
      (fun n => ?_)
      ?_
    · filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with z hz
      by_cases hzu : z ∈ U n
      · rw [Set.indicator_of_mem hzu, Real.norm_of_nonneg (hF_nonneg z hz)]
      · rw [Set.indicator_of_notMem hzu, norm_zero]
        exact hF_nonneg z hz
    · filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with z hz
      have hzim : 0 < z.im := mem_upperHalfPlane_iff.mp hz
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hzim
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt ‖z‖
      refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn => ?_
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      have hmemK : z ∈ uhpCompact (1 / (n + 1 : ℝ)) (n + 1 : ℝ) := by
        refine ⟨?_, ?_⟩
        · have hstep : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N₁ + 1 : ℝ) := by
            gcongr
          exact hstep.trans hN₁.le
        · have hstep : (N₂ : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (hn2.trans (Nat.le_succ n))
          exact hN₂.le.trans hstep
      have hnotU : z ∉ U n := fun h => h.2 hmemK
      exact Set.indicator_of_notMem hnotU _
  obtain ⟨N, hN⟩ := (htail_tendsto.eventually (gt_mem_nhds hδ_pos)).exists
  set a₀ : ℝ := 1 / (N + 1 : ℝ)
  set R₀ : ℝ := (N + 1 : ℝ)
  have ha₀_pos : 0 < a₀ := by positivity
  have hR₀_pos : 0 < R₀ := by positivity
  have htail_lt : ∫ z in upperHalfPlane \ uhpCompact a₀ R₀, F z < δ := by
    have hEq : ∫ z in upperHalfPlane, (U N).indicator F z =
        ∫ z in upperHalfPlane \ uhpCompact a₀ R₀, F z := by
      rw [setIntegral_indicator (hU_meas N),
        Set.inter_eq_right.mpr Set.sdiff_subset]
    rwa [hEq] at hN
  -- Step 2: Compact core K and enlarged compact set K' for uniform continuity.
  set K : Set ℂ := uhpCompact a₀ (2 * R₀)
  set K' : Set ℂ := uhpCompact (a₀ / 2) (2 * R₀)
  have hK_compact : IsCompact K := isCompact_uhpCompact a₀ (2 * R₀)
  have hK'_compact : IsCompact K' := isCompact_uhpCompact (a₀ / 2) (2 * R₀)
  have hK_sub : K ⊆ upperHalfPlane := uhpCompact_subset_uhp ha₀_pos
  have hK'_sub : K' ⊆ upperHalfPlane := uhpCompact_subset_uhp (half_pos ha₀_pos)
  have hK_sub_K' : K ⊆ K' := fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have hK_meas : MeasurableSet K := measurableSet_uhpCompact a₀ (2 * R₀)
  -- Integrability of w * uhpFactor α β on compact K.
  have hwK_int : IntegrableOn w K volume :=
    (locallyIntegrableOn_iff isOpen_upperHalfPlane.isLocallyClosed).mp hw_locInt
      K hK_sub hK_compact
  obtain ⟨M_u, hM_u⟩ := hK_compact.exists_bound_of_continuousOn
    ((continuousOn_uhpFactor hα β).mono hK_sub)
  have hwu_int : IntegrableOn (fun z : ℂ => w z * uhpFactor α β z) K volume := by
    have hmul := hwK_int.bdd_mul
      (((continuousOn_uhpFactor hα β).mono hK_sub).aestronglyMeasurable hK_meas)
      (ae_restrict_of_forall_mem hK_meas fun z hz => hM_u z hz)
    exact hmul.congr (ae_restrict_of_forall_mem hK_meas fun z _ => mul_comm _ _)
  set I_K : ℝ := ∫ z in K, w z * uhpFactor α β z
  have hIK_nonneg : 0 ≤ I_K :=
    setIntegral_nonneg hK_meas fun z hz =>
      mul_nonneg (hw_nonneg z (hK_sub hz)) (uhpFactor_nonneg (hK_sub hz))
  set η : ℝ := (ε / (4 * (I_K + 1))) ^ (1 / p)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos (by positivity) (1 / p)
  have hη_pow : η ^ p = ε / (4 * (I_K + 1)) := by
    dsimp only [η]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  -- Uniform bound and uniform continuity of g on K'.
  obtain ⟨M_g', hM_g'⟩ := hK'_compact.exists_bound_of_continuousOn (hg.mono hK'_sub)
  set M_g : ℝ := max M_g' 0
  have hMg_bound : ∀ z ∈ K', ‖g z‖ ≤ M_g := fun z hz => (hM_g' z hz).trans (le_max_left _ _)
  have hg_uc : UniformContinuousOn g K' :=
    hK'_compact.uniformContinuousOn_of_continuous (hg.mono hK'_sub)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (η / 2) (half_pos hη_pos)
  -- Step 3: Left-neighborhood of 1 where all estimates hold simultaneously.
  have hpref_tendsto :
      Tendsto (fun r : ℝ => (r ^ 2)⁻¹ * (C * r ^ ((s : ℝ) * p - α) / r ^ k))
        (𝓝[<] 1) (𝓝 C) := by
    have hcont :
        ContinuousAt (fun r : ℝ => (r ^ 2)⁻¹ * (C * r ^ ((s : ℝ) * p - α) / r ^ k)) 1 := by
      refine ContinuousAt.mul ?_ ?_
      · exact ((continuousAt_id.pow 2).inv₀ (by norm_num))
      · refine ContinuousAt.div ?_ (continuousAt_id.pow k) (by norm_num)
        exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hpow_tendsto : Tendsto (fun r : ℝ => |r ^ s - 1| * (M_g + 1)) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ => |r ^ s - 1| * (M_g + 1)) 1 :=
      (((continuousAt_id.pow s).sub continuousAt_const).abs).mul continuousAt_const
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_lt1 : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  have hev_r0 : ∀ᶠ r : ℝ in 𝓝[<] 1, r₀ ≤ r :=
    eventually_nhdsWithin_of_eventually_nhds (Ici_mem_nhds hr₀_lt1)
  have hev_half : ∀ᶠ r : ℝ in 𝓝[<] 1, (1 / 2 : ℝ) ≤ r :=
    eventually_nhdsWithin_of_eventually_nhds (Ici_mem_nhds (by norm_num))
  have hev_rho : ∀ᶠ r : ℝ in 𝓝[<] 1, 1 - ρ / (2 * R₀ + 1) < r :=
    eventually_nhdsWithin_of_eventually_nhds
      (Ioi_mem_nhds (by linarith [div_pos hρ_pos (show (0 : ℝ) < 2 * R₀ + 1 by positivity)]))
  have hev_pref : ∀ᶠ r : ℝ in 𝓝[<] 1,
      (r ^ 2)⁻¹ * (C * r ^ ((s : ℝ) * p - α) / r ^ k) < 2 * C :=
    hpref_tendsto.eventually (gt_mem_nhds (by linarith))
  have hev_pow : ∀ᶠ r : ℝ in 𝓝[<] 1, |r ^ s - 1| * (M_g + 1) < η / 2 :=
    hpow_tendsto.eventually (gt_mem_nhds (half_pos hη_pos))
  filter_upwards [hev_lt1, hev_r0, hev_half, hev_rho, hev_pref, hev_pow] with
    r hr1 hr0_le hhalf hrho hpref hpow
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr0_le
  have hwCr : ∀ z ∈ upperHalfPlane, r ^ k * w (z / (r : ℂ)) ≤ C * w z := hwC r hr0_le hr1
  obtain ⟨hS_int, hG_int⟩ :=
    integrableOn_dilatation_uhp_parts (s := s) hp hα hβ hg hw_nonneg hw_locInt hg_int
      hr_pos hr1 hwCr
  have hG_nonneg : ∀ z ∈ upperHalfPlane, 0 ≤ G r z := fun z hz =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw_nonneg z hz))
      (uhpFactor_nonneg hz)
  -- Rewrite the distance to 0 as the nonnegative integral.
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg measurableSet_upperHalfPlane hG_nonneg)]
  -- Split the integral over upperHalfPlane into K and upperHalfPlane \ K.
  have hsplit : ∫ z in upperHalfPlane, G r z =
      (∫ z in K, G r z) + ∫ z in upperHalfPlane \ K, G r z := by
    calc ∫ z in upperHalfPlane, G r z
        = ∫ z in K ∪ (upperHalfPlane \ K), G r z := by rw [Set.union_sdiff_cancel hK_sub]
      _ = (∫ z in K, G r z) + ∫ z in upperHalfPlane \ K, G r z :=
          setIntegral_union disjoint_sdiff_self_right
            (measurableSet_upperHalfPlane.diff hK_meas)
            (hG_int.mono_set hK_sub) (hG_int.mono_set Set.sdiff_subset)
  rw [hsplit]
  -- Estimate on compact K.
  have hK_est : ∫ z in K, G r z < ε / 2 := by
    have hpt : ∀ z ∈ K, G r z ≤ η ^ p * (w z * uhpFactor α β z) := fun z hz => by
      have hrz_mem : (r : ℂ) * z ∈ K' := by
        refine ⟨?_, ?_⟩
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          calc a₀ / 2 = (1 / 2) * a₀ := by ring
            _ ≤ r * z.im := mul_le_mul hhalf hz.1 ha₀_pos.le hr_pos.le
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          calc r * ‖z‖ ≤ 1 * (2 * R₀) := mul_le_mul hr1.le hz.2 (norm_nonneg z) zero_le_one
            _ = 2 * R₀ := one_mul _
      have hdist : dist ((r : ℂ) * z) z < ρ := by
        rw [dist_eq_norm]
        have hsub : (r : ℂ) * z - z = (((r - 1 : ℝ) : ℂ)) * z := by push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        have h1mr : -(r - 1) < ρ / (2 * R₀ + 1) := by linarith
        have hle1 : (-(r - 1)) * ‖z‖ ≤ (-(r - 1)) * (2 * R₀) :=
          mul_le_mul_of_nonneg_left hz.2 (by linarith)
        have hle2 : (-(r - 1)) * (2 * R₀) < (ρ / (2 * R₀ + 1)) * (2 * R₀ + 1) := by
          have hpos : 0 < ρ / (2 * R₀ + 1) := div_pos hρ_pos (by positivity)
          calc (-(r - 1)) * (2 * R₀)
              ≤ (-(r - 1)) * (2 * R₀ + 1) := by nlinarith
            _ < (ρ / (2 * R₀ + 1)) * (2 * R₀ + 1) :=
                mul_lt_mul_of_pos_right h1mr (by positivity)
        rw [div_mul_cancel₀ _ (by positivity)] at hle2
        exact hle1.trans_lt hle2
      have hdg : ‖g ((r : ℂ) * z) - g z‖ < η / 2 := by
        simpa [dist_eq_norm] using hρ ((r : ℂ) * z) hrz_mem z (hK_sub_K' hz) hdist
      have hnorm_le : ‖(r : ℂ) ^ s * g ((r : ℂ) * z) - g z‖ ≤ η := by
        have hdecomp : (r : ℂ) ^ s * g ((r : ℂ) * z) - g z =
            (r : ℂ) ^ s * (g ((r : ℂ) * z) - g z) + ((r : ℂ) ^ s - 1) * g z := by ring
        rw [hdecomp]
        have h1 : ‖(r : ℂ) ^ s * (g ((r : ℂ) * z) - g z)‖ ≤ ‖g ((r : ℂ) * z) - g z‖ := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr_pos.le hr1.le)
        have h2 : ‖((r : ℂ) ^ s - 1) * g z‖ ≤ |r ^ s - 1| * (M_g + 1) := by
          rw [norm_mul]
          have hcast : ((r : ℂ) ^ s - 1) = ((r ^ s - 1 : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, Complex.norm_real, Real.norm_eq_abs]
          have hgz : ‖g z‖ ≤ M_g + 1 := (hMg_bound z (hK_sub_K' hz)).trans (by linarith)
          exact mul_le_mul_of_nonneg_left hgz (abs_nonneg _)
        exact (norm_add_le _ _).trans (by linarith)
      have hpow_le : ‖(r : ℂ) ^ s * g ((r : ℂ) * z) - g z‖ ^ p ≤ η ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp.le
      calc G r z = ‖(r : ℂ) ^ s * g ((r : ℂ) * z) - g z‖ ^ p * (w z * uhpFactor α β z) := by
            dsimp only [G]; ring
        _ ≤ η ^ p * (w z * uhpFactor α β z) :=
            mul_le_mul_of_nonneg_right hpow_le
              (mul_nonneg (hw_nonneg z (hK_sub hz)) (uhpFactor_nonneg (hK_sub hz)))
    have hint_le : ∫ z in K, G r z ≤ ∫ z in K, η ^ p * (w z * uhpFactor α β z) :=
      setIntegral_mono_on (hG_int.mono_set hK_sub) (hwu_int.const_mul (η ^ p)) hK_meas hpt
    rw [integral_const_mul] at hint_le
    calc ∫ z in K, G r z ≤ η ^ p * I_K := hint_le
      _ ≤ η ^ p * (I_K + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hη_pos.le p)
      _ = ε / 4 := by rw [hη_pow]; field_simp
      _ < ε / 2 := by linarith
  -- Estimate on upperHalfPlane \ K.
  have htail_est : ∫ z in upperHalfPlane \ K, G r z < ε / 2 := by
    let S : ℂ → ℝ := fun z => ‖(r : ℂ) ^ s * g ((r : ℂ) * z)‖ ^ p * w z * uhpFactor α β z
    let H : ℂ → ℝ := fun ζ =>
      r ^ ((s : ℝ) * p - α) * ‖g ζ‖ ^ p * w (ζ / (r : ℂ)) *
        (ζ.im ^ α * Real.exp (-β * ‖ζ / (r : ℂ)‖ ^ 2))
    obtain ⟨hSH, hHS, hH_nonneg, hH_le⟩ :=
      uhp_scaled_eq_and_bound (p := p) (α := α) (s := s) (g := g) hβ hw_nonneg hr_pos hr1 hwCr
    have hG_le : ∫ z in upperHalfPlane \ K, G r z ≤
        2 ^ p * ((∫ z in upperHalfPlane \ K, S z) + ∫ z in upperHalfPlane \ K, F z) := by
      have hmono : ∫ z in upperHalfPlane \ K, G r z ≤
          ∫ z in upperHalfPlane \ K, 2 ^ p * (S z + F z) := by
        refine setIntegral_mono_on (hG_int.mono_set Set.sdiff_subset)
          (((hS_int.mono_set Set.sdiff_subset).add
            (hg_int.mono_set Set.sdiff_subset)).const_mul _)
          (measurableSet_upperHalfPlane.diff hK_meas) fun z hz => ?_
        have htri := norm_sub_rpow_le hp ((r : ℂ) ^ s * g ((r : ℂ) * z)) (g z)
        have hmul := mul_le_mul_of_nonneg_right htri
          (mul_nonneg (hw_nonneg z hz.1) (uhpFactor_nonneg (α := α) (β := β) hz.1))
        calc G r z = ‖(r : ℂ) ^ s * g ((r : ℂ) * z) - g z‖ ^ p * (w z * uhpFactor α β z) := by
              dsimp only [G]; ring
          _ ≤ 2 ^ p * (‖(r : ℂ) ^ s * g ((r : ℂ) * z)‖ ^ p + ‖g z‖ ^ p) *
                (w z * uhpFactor α β z) := hmul
          _ = 2 ^ p * (S z + F z) := by dsimp only [S, F]; ring
      rw [integral_const_mul,
        integral_add (hS_int.mono_set Set.sdiff_subset)
          (hg_int.mono_set Set.sdiff_subset)] at hmono
      exact hmono
    -- Inclusion r • (upperHalfPlane \ K) ⊆ upperHalfPlane \ uhpCompact a₀ R₀.
    have hsmul_sub : r • (upperHalfPlane \ K) ⊆ upperHalfPlane \ uhpCompact a₀ R₀ := by
      rintro ζ ⟨z, ⟨hz_uhp, hz_notK⟩, rfl⟩
      refine ⟨by simpa [Complex.real_smul] using mul_real_mem_uhp hz_uhp hr_pos, fun hmem => ?_⟩
      apply hz_notK
      refine ⟨?_, ?_⟩
      · have hzim : 0 < z.im := mem_upperHalfPlane_iff.mp hz_uhp
        have h1 : a₀ ≤ r * z.im := by
          simpa [Complex.real_smul, Complex.mul_im] using hmem.1
        nlinarith
      · have h2 : r * ‖z‖ ≤ R₀ := by
          simpa [Complex.real_smul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr_pos.le] using hmem.2
        nlinarith
    -- Change of variables for the scaled tail integral.
    have hS_tail : ∫ z in upperHalfPlane \ K, S z ≤ 2 * C * δ := by
      have hS_eq : ∫ z in upperHalfPlane \ K, S z =
          (r ^ 2)⁻¹ * ∫ ζ in r • (upperHalfPlane \ K), H ζ := by
        have hcongr : ∫ z in upperHalfPlane \ K, S z =
            ∫ z in upperHalfPlane \ K, H (r • z) :=
          setIntegral_congr_fun (measurableSet_upperHalfPlane.diff hK_meas) fun z hz => hSH z hz.1
        rw [hcongr, Measure.setIntegral_comp_smul_of_pos volume H (upperHalfPlane \ K) hr_pos,
          Complex.finrank_real_complex, smul_eq_mul]
      have hH_meas : AEStronglyMeasurable H (volume.restrict upperHalfPlane) := by
        have hcomp := aestronglyMeasurable_uhp_comp_smul (inv_pos.mpr hr_pos)
          hS_int.aestronglyMeasurable
        exact hcomp.congr (ae_restrict_of_forall_mem measurableSet_upperHalfPlane
          fun ζ hζ => (hHS ζ hζ).symm)
      have hH_int : IntegrableOn H upperHalfPlane volume := by
        refine (hg_int.const_mul (C * r ^ ((s : ℝ) * p - α) / r ^ k)).mono' hH_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with ζ hζ
        rw [Real.norm_of_nonneg (hH_nonneg ζ hζ)]
        exact hH_le ζ hζ
      have hsmul_sub_uhp : r • (upperHalfPlane \ K) ⊆ upperHalfPlane :=
        hsmul_sub.trans Set.sdiff_subset
      have hsmul_meas : MeasurableSet (r • (upperHalfPlane \ K)) := by
        have hEq : r • (upperHalfPlane \ K) =
            (Homeomorph.smul (Units.mk0 r hr_pos.ne')).symm ⁻¹' (upperHalfPlane \ K) := by
          ext ζ
          rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne']
          rfl
        rw [hEq]
        exact (Homeomorph.smul (Units.mk0 r hr_pos.ne')).symm.measurable
          (measurableSet_upperHalfPlane.diff hK_meas)
      have hH_le_F : ∫ ζ in r • (upperHalfPlane \ K), H ζ ≤
          (C * r ^ ((s : ℝ) * p - α) / r ^ k) * ∫ ζ in r • (upperHalfPlane \ K), F ζ := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hH_int.mono_set hsmul_sub_uhp)
          ((hg_int.mono_set hsmul_sub_uhp).const_mul _) hsmul_meas fun ζ hζ =>
            hH_le ζ (hsmul_sub_uhp hζ)
      have hF_mono : ∫ ζ in r • (upperHalfPlane \ K), F ζ ≤
          ∫ ζ in upperHalfPlane \ uhpCompact a₀ R₀, F ζ :=
        setIntegral_mono_set (hg_int.mono_set Set.sdiff_subset)
          (ae_restrict_of_forall_mem
            (measurableSet_upperHalfPlane.diff (measurableSet_uhpCompact _ _))
            fun ζ hζ => hF_nonneg ζ hζ.1)
          (Filter.Eventually.of_forall hsmul_sub)
      have hc_nn : 0 ≤ C * r ^ ((s : ℝ) * p - α) / r ^ k := by positivity
      calc ∫ z in upperHalfPlane \ K, S z
          = (r ^ 2)⁻¹ * ∫ ζ in r • (upperHalfPlane \ K), H ζ := hS_eq
        _ ≤ (r ^ 2)⁻¹ * ((C * r ^ ((s : ℝ) * p - α) / r ^ k) *
              ∫ ζ in r • (upperHalfPlane \ K), F ζ) :=
            mul_le_mul_of_nonneg_left hH_le_F (inv_nonneg.mpr (sq_nonneg r))
        _ = ((r ^ 2)⁻¹ * (C * r ^ ((s : ℝ) * p - α) / r ^ k)) *
              ∫ ζ in r • (upperHalfPlane \ K), F ζ := by ring
        _ ≤ ((r ^ 2)⁻¹ * (C * r ^ ((s : ℝ) * p - α) / r ^ k)) *
              ∫ ζ in upperHalfPlane \ uhpCompact a₀ R₀, F ζ :=
            mul_le_mul_of_nonneg_left hF_mono (mul_nonneg (inv_nonneg.mpr (sq_nonneg r)) hc_nn)
        _ ≤ (2 * C) * δ :=
            mul_le_mul hpref.le htail_lt.le
              (setIntegral_nonneg
                (measurableSet_upperHalfPlane.diff (measurableSet_uhpCompact _ _))
                fun ζ hζ => hF_nonneg ζ hζ.1)
              (by linarith)
    have hF_diffK : ∫ z in upperHalfPlane \ K, F z ≤ δ := by
      have hsub : upperHalfPlane \ K ⊆ upperHalfPlane \ uhpCompact a₀ R₀ :=
        Set.sdiff_subset_sdiff_right fun z hz => ⟨hz.1, by linarith [hz.2]⟩
      have hmono := setIntegral_mono_set (hg_int.mono_set Set.sdiff_subset)
        (ae_restrict_of_forall_mem
          (measurableSet_upperHalfPlane.diff (measurableSet_uhpCompact _ _))
          fun ζ hζ => hF_nonneg ζ hζ.1)
        (Filter.Eventually.of_forall hsub)
      exact hmono.trans htail_lt.le
    calc ∫ z in upperHalfPlane \ K, G r z
        ≤ 2 ^ p * ((∫ z in upperHalfPlane \ K, S z) + ∫ z in upperHalfPlane \ K, F z) := hG_le
      _ ≤ 2 ^ p * (2 * C * δ + δ) :=
          mul_le_mul_of_nonneg_left (add_le_add hS_tail hF_diffK) h2p_pos.le
      _ = 2 ^ p * (2 * C + 1) * δ := by ring
      _ = ε / 4 := by
          dsimp only [δ]
          field_simp
      _ < ε / 2 := by linarith
  linarith

/-! ### Approximation by dilatations in $\mathcal{D}^p_{q,w}(\mathbb{C}^+)$,
$\mathcal{A}^p_{q,w}(\mathbb{C}^+)$, and $\mathcal{B}^p_{q,w}(\mathbb{C}^+)$ -/

/-- For every $f \in \mathcal{D}^p_{q,w}(\mathbb{C}^+)$ ($0 < p < \infty$, $\alpha, \beta \ge 0$)
with a nonnegative locally integrable weight $w$ satisfying the upper half-plane weight condition,
the dilatations $f_r$ converge to $f$ in the $\mathcal{D}^p_{q,w}(\mathbb{C}^+)$ quasi-norm as
$r \to 1^-$. -/
theorem theorem_3_1_dilatation_dirichletUHP {p α β : ℝ} {q : ℕ} {w : ℂ → ℝ} {f : ℂ → ℂ}
    (hp : 0 < p) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hw_nonneg : ∀ z ∈ upperHalfPlane, 0 ≤ w z)
    (hw_locInt : LocallyIntegrableOn w upperHalfPlane volume)
    (hw_cond : SatisfiesUHPWeightCond w)
    (hf : MemPolyDirichletUHP p α β q w f) :
    Tendsto (fun r : ℝ => polyDirichletUHPNorm p α β w (dilatation r f - f)) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨hf_poly, hf_int⟩ := memPolyDirichletUHP_iff.mp hf
  obtain ⟨C, k, r₀, hC, hr₀_pos, hr₀_lt1, hwC⟩ := satisfiesUHPWeightCond_iff.mp hw_cond
  have hdelZ_cont : ContinuousOn (delZ f) upperHalfPlane :=
    hf_poly.continuousOn_delZ isOpen_upperHalfPlane
  have hdelBar_cont : ContinuousOn (delBar f) upperHalfPlane :=
    hf_poly.continuousOn_delBar isOpen_upperHalfPlane
  -- Extract individual integrability of the ∂_z and ∂_{z̄} terms.
  have hZ_int : IntegrableOn (fun z => ‖delZ f z‖ ^ p * w z * uhpFactor α β z)
      upperHalfPlane volume := by
    have hmeas : AEStronglyMeasurable (fun z => ‖delZ f z‖ ^ p * w z * uhpFactor α β z)
        (volume.restrict upperHalfPlane) :=
      (((hdelZ_cont.norm.rpow_const fun _ _ => Or.inr hp.le).aestronglyMeasurable
        measurableSet_upperHalfPlane).mul hw_locInt.aestronglyMeasurable).mul
        ((continuousOn_uhpFactor hα β).aestronglyMeasurable measurableSet_upperHalfPlane)
    refine hf_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with z hz
    have hwz := hw_nonneg z hz
    have huz := uhpFactor_nonneg (α := α) (β := β) hz
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hwz) huz)]
    have hle : ‖delZ f z‖ ^ p ≤ ‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p :=
      le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) p)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hwz) huz
  have hBar_int : IntegrableOn (fun z => ‖delBar f z‖ ^ p * w z * uhpFactor α β z)
      upperHalfPlane volume := by
    have hmeas : AEStronglyMeasurable (fun z => ‖delBar f z‖ ^ p * w z * uhpFactor α β z)
        (volume.restrict upperHalfPlane) :=
      (((hdelBar_cont.norm.rpow_const fun _ _ => Or.inr hp.le).aestronglyMeasurable
        measurableSet_upperHalfPlane).mul hw_locInt.aestronglyMeasurable).mul
        ((continuousOn_uhpFactor hα β).aestronglyMeasurable measurableSet_upperHalfPlane)
    refine hf_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with z hz
    have hwz := hw_nonneg z hz
    have huz := uhpFactor_nonneg (α := α) (β := β) hz
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hwz) huz)]
    have hle : ‖delBar f z‖ ^ p ≤ ‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p :=
      le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) p)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hwz) huz
  -- Apply the general dilatation convergence lemma with s = 1 to both Wirtinger derivatives.
  have hZ_tend := tendsto_integral_dilatation_uhp_general hp hα hβ 1 hdelZ_cont hw_nonneg
    hw_locInt hw_cond hZ_int
  have hBar_tend := tendsto_integral_dilatation_uhp_general hp hα hβ 1 hdelBar_cont hw_nonneg
    hw_locInt hw_cond hBar_int
  -- Point-evaluation term at i converges to 0 by continuity of f at i ∈ C^+.
  have hI_mem : Complex.I ∈ upperHalfPlane := by
    simp [mem_upperHalfPlane_iff]
  have hI_tend : Tendsto (fun r : ℝ => ‖(dilatation r f - f) Complex.I‖ ^ p) (𝓝[<] 1) (𝓝 0) := by
    have hcontI : ContinuousAt f Complex.I :=
      hf_poly.continuousOn.continuousAt (isOpen_upperHalfPlane.mem_nhds hI_mem)
    have hmul_tend : Tendsto (fun r : ℝ => (r : ℂ) * Complex.I) (𝓝[<] 1) (𝓝 Complex.I) := by
      have hcont : ContinuousAt (fun r : ℝ => (r : ℂ) * Complex.I) 1 :=
        (Complex.continuous_ofReal.continuousAt).mul continuousAt_const
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hf_tend : Tendsto (fun r : ℝ => f ((r : ℂ) * Complex.I) - f Complex.I)
        (𝓝[<] 1) (𝓝 0) := by
      simpa using (hcontI.tendsto.comp hmul_tend).sub (tendsto_const_nhds (x := f Complex.I))
    have hnorm_tend : Tendsto (fun r : ℝ => ‖f ((r : ℂ) * Complex.I) - f Complex.I‖)
        (𝓝[<] 1) (𝓝 0) := by
      simpa using hf_tend.norm
    have hrpow := hnorm_tend.rpow_const (p := p) (Or.inr hp.le)
    rw [Real.zero_rpow hp.ne'] at hrpow
    exact hrpow.congr fun r => by simp [dilatation_apply]
  -- Combine point evaluation and both integral terms.
  have hsum_tend :
      Tendsto
        (fun r : ℝ =>
          ‖(dilatation r f - f) Complex.I‖ ^ p +
            ((∫ z in upperHalfPlane,
                ‖(r : ℂ) ^ 1 * delZ f ((r : ℂ) * z) - delZ f z‖ ^ p * w z * uhpFactor α β z) +
              ∫ z in upperHalfPlane,
                ‖(r : ℂ) ^ 1 * delBar f ((r : ℂ) * z) - delBar f z‖ ^ p * w z * uhpFactor α β z))
        (𝓝[<] 1) (𝓝 0) := by
    simpa using hI_tend.add (hZ_tend.add hBar_tend)
  have hev_eq :
      (fun r : ℝ =>
        ‖(dilatation r f - f) Complex.I‖ ^ p +
          ((∫ z in upperHalfPlane,
              ‖(r : ℂ) ^ 1 * delZ f ((r : ℂ) * z) - delZ f z‖ ^ p * w z * uhpFactor α β z) +
            ∫ z in upperHalfPlane,
              ‖(r : ℂ) ^ 1 * delBar f ((r : ℂ) * z) - delBar f z‖ ^ p * w z * uhpFactor α β z))
        =ᶠ[𝓝[<] 1]
      (fun r : ℝ =>
        ‖(dilatation r f - f) Complex.I‖ ^ p +
          ∫ z in upperHalfPlane,
            (‖delZ (dilatation r f - f) z‖ ^ p + ‖delBar (dilatation r f - f) z‖ ^ p) *
              w z * uhpFactor α β z) := by
    have hev_lt1 : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
    have hev_r0 : ∀ᶠ r : ℝ in 𝓝[<] 1, r₀ ≤ r :=
      eventually_nhdsWithin_of_eventually_nhds (Ici_mem_nhds hr₀_lt1)
    filter_upwards [hev_lt1, hev_r0] with r hr1 hr0_le
    have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr0_le
    have hwCr := hwC r hr0_le hr1
    have hZ_sub_int :=
      (integrableOn_dilatation_uhp_parts (s := 1) hp hα hβ hdelZ_cont hw_nonneg hw_locInt
        hZ_int hr_pos hr1 hwCr).2
    have hBar_sub_int :=
      (integrableOn_dilatation_uhp_parts (s := 1) hp hα hβ hdelBar_cont hw_nonneg hw_locInt
        hBar_int hr_pos hr1 hwCr).2
    congr 1
    rw [← integral_add hZ_sub_int hBar_sub_int]
    refine setIntegral_congr_fun measurableSet_upperHalfPlane fun z hz => ?_
    have hdf : DifferentiableAt ℝ f z := hf_poly.differentiableAt_real isOpen_upperHalfPlane hz
    have hdfr : DifferentiableAt ℝ (dilatation r f) z :=
      (hf_poly.dilatation_uhp hr_pos).differentiableAt_real isOpen_upperHalfPlane hz
    rw [delZ_sub hdfr hdf, delBar_sub hdfr hdf, delZ_dilatation, delBar_dilatation]
    simp only [pow_one]
    ring
  have hinner_tend := hsum_tend.congr' hev_eq
  have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp
  have hfinal := hinner_tend.rpow_const (p := 1 / p) (Or.inr hinv_pos.le)
  rw [Real.zero_rpow hinv_pos.ne'] at hfinal
  exact hfinal.congr fun r => (polyDirichletUHPNorm_def p α β w (dilatation r f - f)).symm

/-- For every $f \in \mathcal{A}^p_{q,w}(\mathbb{C}^+)$ ($0 < p < \infty$, $\alpha, \beta \ge 0$)
with a nonnegative locally integrable weight $w$ satisfying the upper half-plane weight condition,
the dilatations $f_r$ converge to $f$ in the $\mathcal{A}^p_{q,w}(\mathbb{C}^+)$ quasi-norm as
$r \to 1^-$. -/
theorem corollary_3_2_dilatation_bergmanUHP {p α β : ℝ} {q : ℕ} {w : ℂ → ℝ} {f : ℂ → ℂ}
    (hp : 0 < p) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hw_nonneg : ∀ z ∈ upperHalfPlane, 0 ≤ w z)
    (hw_locInt : LocallyIntegrableOn w upperHalfPlane volume)
    (hw_cond : SatisfiesUHPWeightCond w)
    (hf : MemPolyBergmanUHP p α β q w f) :
    Tendsto (fun r : ℝ => polyBergmanUHPNorm p α β w (dilatation r f - f)) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨hf_poly, hf_int⟩ := memPolyBergmanUHP_iff.mp hf
  have hmain := tendsto_integral_dilatation_uhp_general hp hα hβ 0 hf_poly.continuousOn
    hw_nonneg hw_locInt hw_cond hf_int
  have hinner :
      Tendsto
        (fun r : ℝ => ∫ z in upperHalfPlane,
          ‖(dilatation r f - f) z‖ ^ p * w z * uhpFactor α β z)
        (𝓝[<] 1) (𝓝 0) :=
    hmain.congr fun r => by simp [dilatation_apply]
  have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp
  have hfinal := hinner.rpow_const (p := 1 / p) (Or.inr hinv_pos.le)
  rw [Real.zero_rpow hinv_pos.ne'] at hfinal
  exact hfinal.congr fun r => (polyBergmanUHPNorm_def p α β w (dilatation r f - f)).symm

/-- For every $f \in \mathcal{B}^p_{q,w}(\mathbb{C}^+)$ ($2 \le p < \infty$, $\alpha, \beta \ge 0$)
with a nonnegative locally integrable weight $w$ satisfying the upper half-plane weight condition,
the dilatations $f_r$ converge to $f$ in the $\mathcal{B}^p_{q,w}(\mathbb{C}^+)$ norm as
$r \to 1^-$. -/
theorem theorem_3_3_dilatation_besovUHP {p α β : ℝ} {q : ℕ} {w : ℂ → ℝ} {f : ℂ → ℂ}
    (hp : 2 ≤ p) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hw_nonneg : ∀ z ∈ upperHalfPlane, 0 ≤ w z)
    (hw_locInt : LocallyIntegrableOn w upperHalfPlane volume)
    (hw_cond : SatisfiesUHPWeightCond w)
    (hf : MemPolyBesovUHP p α β q w f) :
    Tendsto (fun r : ℝ => polyBesovUHPNorm p α β w (dilatation r f - f)) (𝓝[<] 1) (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have hα' : 0 ≤ α + p - 2 := by linarith
  have hf_dir : MemPolyDirichletUHP p (α + p - 2) β q w f :=
    memPolyDirichletUHP_iff.mpr (memPolyBesovUHP_iff.mp hf)
  have ht := theorem_3_1_dilatation_dirichletUHP hp_pos hα' hβ hw_nonneg hw_locInt hw_cond hf_dir
  exact ht.congr fun r => by rw [polyDirichletUHPNorm_def, polyBesovUHPNorm_def]

/-! ### Examples of admissible weights and sharp repair of the exponential-weight calculation -/

private theorem exp_neg_mul_norm_div_le {β r : ℝ} {n : ℕ} (hβ : 0 < β) (hn : 1 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ) :
    Real.exp (-β * ‖z / (r : ℂ)‖ ^ n) ≤ Real.exp (-β * ‖z‖ ^ n) := by
  have hrn_lt1 : r ^ n < 1 := pow_lt_one₀ hr0.le hr1 (Nat.one_le_iff_ne_zero.mp hn)
  apply Real.exp_le_exp.mpr
  have hpow : ‖z‖ ^ n ≤ ‖z / (r : ℂ)‖ ^ n := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_pow,
      le_div_iff₀ (pow_pos hr0 n)]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) n) hrn_lt1.le
  nlinarith

private theorem exp_neg_mul_re_div_le {β r : ℝ} {n : ℕ} (hβ : 0 < β) (hn : 1 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ) :
    Real.exp (-β * |(z / (r : ℂ)).re| ^ n) ≤ Real.exp (-β * |z.re| ^ n) := by
  have hrn_lt1 : r ^ n < 1 := pow_lt_one₀ hr0.le hr1 (Nat.one_le_iff_ne_zero.mp hn)
  apply Real.exp_le_exp.mpr
  have hre : (z / (r : ℂ)).re = z.re / r := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hpow : |z.re| ^ n ≤ |(z / (r : ℂ)).re| ^ n := by
    rw [hre, abs_div, abs_of_pos hr0, div_pow, le_div_iff₀ (pow_pos hr0 n)]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) n) hrn_lt1.le
  nlinarith

/-- The radial exponential weight $w(z) = e^{-\beta |z|^n}$ ($\beta > 0$, $n \ge 1$) satisfies
the unit-disk weight condition with $C = 1$ and $k = 0$. -/
theorem example_3_4_a_disk_cond {β : ℝ} {n : ℕ} (hβ : 0 < β) (hn : 1 ≤ n) :
    SatisfiesDiskWeightCond (fun z : ℂ => Real.exp (-β * ‖z‖ ^ n)) := by
  rw [satisfiesDiskWeightCond_iff]
  refine ⟨1, 0, 1 / 2, one_pos, by norm_num, by norm_num, fun r hr0 hr1 z _ => ?_⟩
  simpa using exp_neg_mul_norm_div_le hβ hn (by linarith) hr1 z

/-- The radial exponential weight $w(z) = e^{-\beta |z|^n}$ ($\beta > 0$, $n \ge 1$) satisfies
the upper half-plane weight condition with $C = 1$ and $k = 0$. -/
theorem example_3_4_a_uhp_cond {β : ℝ} {n : ℕ} (hβ : 0 < β) (hn : 1 ≤ n) :
    SatisfiesUHPWeightCond (fun z : ℂ => Real.exp (-β * ‖z‖ ^ n)) := by
  rw [satisfiesUHPWeightCond_iff]
  refine ⟨1, 0, 1 / 2, one_pos, by norm_num, by norm_num, fun r hr0 hr1 z _ => ?_⟩
  simpa using exp_neg_mul_norm_div_le hβ hn (by linarith) hr1 z

/-- The radial exponential weight $w(z) = e^{-\beta |z|^n}$ is integrable on the unit disk. -/
theorem example_3_4_a_integrableOn_disk (β : ℝ) (n : ℕ) :
    IntegrableOn (fun z : ℂ => Real.exp (-β * ‖z‖ ^ n)) unitDisk volume := by
  have hcont : Continuous (fun z : ℂ => Real.exp (-β * ‖z‖ ^ n)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow n))
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    (by rw [unitDisk_def]; exact Metric.ball_subset_closedBall)

/-- The radial exponential weight $w(z) = e^{-\beta |z|^n}$ is locally integrable on the upper
half-plane. -/
theorem example_3_4_a_locallyIntegrableOn_uhp (β : ℝ) (n : ℕ) :
    LocallyIntegrableOn (fun z : ℂ => Real.exp (-β * ‖z‖ ^ n)) upperHalfPlane volume := by
  have hcont : Continuous (fun z : ℂ => Real.exp (-β * ‖z‖ ^ n)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow n))
  exact hcont.continuousOn.locallyIntegrableOn measurableSet_upperHalfPlane

/-- The non-radial weight $w(z) = e^{-\beta |\mathrm{Re}(z)|^n}$ ($\beta > 0$, $n \ge 1$)
satisfies the unit-disk weight condition with $C = 1$ and $k = 0$. -/
theorem example_3_4_b_disk_cond {β : ℝ} {n : ℕ} (hβ : 0 < β) (hn : 1 ≤ n) :
    SatisfiesDiskWeightCond (fun z : ℂ => Real.exp (-β * |z.re| ^ n)) := by
  rw [satisfiesDiskWeightCond_iff]
  refine ⟨1, 0, 1 / 2, one_pos, by norm_num, by norm_num, fun r hr0 hr1 z _ => ?_⟩
  simpa using exp_neg_mul_re_div_le hβ hn (by linarith) hr1 z

/-- The non-radial weight $w(z) = e^{-\beta |\mathrm{Re}(z)|^n}$ ($\beta > 0$, $n \ge 1$)
satisfies the upper half-plane weight condition with $C = 1$ and $k = 0$. -/
theorem example_3_4_b_uhp_cond {β : ℝ} {n : ℕ} (hβ : 0 < β) (hn : 1 ≤ n) :
    SatisfiesUHPWeightCond (fun z : ℂ => Real.exp (-β * |z.re| ^ n)) := by
  rw [satisfiesUHPWeightCond_iff]
  refine ⟨1, 0, 1 / 2, one_pos, by norm_num, by norm_num, fun r hr0 hr1 z _ => ?_⟩
  simpa using exp_neg_mul_re_div_le hβ hn (by linarith) hr1 z

/-- The non-radial weight $w(z) = e^{-\beta |\mathrm{Re}(z)|^n}$ is integrable on the unit
disk. -/
theorem example_3_4_b_integrableOn_disk (β : ℝ) (n : ℕ) :
    IntegrableOn (fun z : ℂ => Real.exp (-β * |z.re| ^ n)) unitDisk volume := by
  have hcont : Continuous (fun z : ℂ => Real.exp (-β * |z.re| ^ n)) :=
    Real.continuous_exp.comp (continuous_const.mul ((Complex.continuous_re.abs).pow n))
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    (by rw [unitDisk_def]; exact Metric.ball_subset_closedBall)

/-- The non-radial weight $w(z) = e^{-\beta |\mathrm{Re}(z)|^n}$ is locally integrable on the
upper half-plane. -/
theorem example_3_4_b_locallyIntegrableOn_uhp (β : ℝ) (n : ℕ) :
    LocallyIntegrableOn (fun z : ℂ => Real.exp (-β * |z.re| ^ n)) upperHalfPlane volume := by
  have hcont : Continuous (fun z : ℂ => Real.exp (-β * |z.re| ^ n)) :=
    Real.continuous_exp.comp (continuous_const.mul ((Complex.continuous_re.abs).pow n))
  exact hcont.continuousOn.locallyIntegrableOn measurableSet_upperHalfPlane

/-- Derivative of $r \mapsto e^{|z|/r}$ for $r \ne 0$:
$\frac{d}{dr} e^{|z|/r} = -\frac{|z|}{r^2} e^{|z|/r}$. -/
theorem example_3_4_c_hasDerivAt_w (z : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => Real.exp (‖z‖ / r))
      (-(‖z‖ / r ^ 2) * Real.exp (‖z‖ / r)) r := by
  have hinv : HasDerivAt (fun t : ℝ => ‖z‖ / t) (-(‖z‖ / r ^ 2)) r := by
    have h1 := (hasDerivAt_inv hr).const_mul ‖z‖
    convert h1 using 1
    · ext t; rw [div_eq_mul_inv]
    · ring
  have hexp := hinv.exp
  convert hexp using 1
  ring

/-- For $z \ne 0$ and $r > 0$, $\frac{d}{dr} e^{|z|/r} < 0$. -/
theorem example_3_4_c_deriv_w_neg {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) :
    deriv (fun t : ℝ => Real.exp (‖z‖ / t)) r < 0 := by
  rw [(example_3_4_c_hasDerivAt_w z hr.ne').deriv]
  have hpos : 0 < (‖z‖ / r ^ 2) * Real.exp (‖z‖ / r) :=
    mul_pos (div_pos (norm_pos_iff.mpr hz) (sq_pos_of_pos hr)) (Real.exp_pos _)
  linarith

/-- Derivative of $r \mapsto r e^{|z|/r}$ for $r \ne 0$:
$\frac{d}{dr} [r e^{|z|/r}] = (1 - |z|/r) e^{|z|/r}$. -/
theorem example_3_4_c_hasDerivAt_r_mul_w (z : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => r * Real.exp (‖z‖ / r))
      ((1 - ‖z‖ / r) * Real.exp (‖z‖ / r)) r := by
  have h := (hasDerivAt_id' r).mul (example_3_4_c_hasDerivAt_w z hr)
  convert h using 1
  field_simp [hr]
  ring

/-- For $|z| < r$ and $r > 0$, $\frac{d}{dr} [r e^{|z|/r}] > 0$. -/
theorem example_3_4_c_deriv_r_mul_w_pos {z : ℂ} {r : ℝ} (hr : 0 < r) (hzr : ‖z‖ < r) :
    0 < deriv (fun t : ℝ => t * Real.exp (‖z‖ / t)) r := by
  rw [(example_3_4_c_hasDerivAt_r_mul_w z hr.ne').deriv]
  have h1 : 0 < 1 - ‖z‖ / r := by
    rw [sub_pos, div_lt_one hr]
    exact hzr
  exact mul_pos h1 (Real.exp_pos _)

/-- The weight $w(z) = e^{|z|}$ satisfies the unit-disk weight condition with $C = 1$ and
$k = 1$. -/
theorem example_3_4_c_disk_cond :
    SatisfiesDiskWeightCond (fun z : ℂ => Real.exp ‖z‖) := by
  rw [satisfiesDiskWeightCond_iff]
  refine ⟨1, 1, 1 / 2, one_pos, by norm_num, by norm_num, fun r hr0 hr1 z hzr => ?_⟩
  have hr_pos : 0 < r := by linarith
  simp only [pow_one, one_mul]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  let φ : ℝ → ℝ := fun t => t * Real.exp (‖z‖ / t)
  have hcont : ContinuousOn φ (Set.Icc r 1) := by
    refine continuousOn_id.mul (Real.continuous_exp.comp_continuousOn ?_)
    exact continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le hr_pos ht.1).ne'
  have hmono : StrictMonoOn φ (Set.Icc r 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc r 1) hcont fun t ht => ?_
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := lt_trans hr_pos ht.1
    exact example_3_4_c_deriv_r_mul_w_pos ht_pos (lt_trans hzr ht.1)
  have hle := (hmono (Set.left_mem_Icc.mpr hr1.le) (Set.right_mem_Icc.mpr hr1.le) hr1).le
  simpa [φ] using hle

/-- The weight $w(z) = e^{|z|}$ is integrable on the unit disk. -/
theorem example_3_4_c_integrableOn_disk :
    IntegrableOn (fun z : ℂ => Real.exp ‖z‖) unitDisk volume := by
  have hcont : Continuous (fun z : ℂ => Real.exp ‖z‖) := Real.continuous_exp.comp continuous_norm
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    (by rw [unitDisk_def]; exact Metric.ball_subset_closedBall)

/-- Corrected derivative of $r \mapsto r^2 e^{|z|/r}$ for $r \ne 0$:
$\frac{d}{dr} [r^2 e^{|z|/r}] = (2r - |z|) e^{|z|/r}$. -/
theorem example_3_4_c_hasDerivAt_r_sq_mul_w (z : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => r ^ 2 * Real.exp (‖z‖ / r))
      ((2 * r - ‖z‖) * Real.exp (‖z‖ / r)) r := by
  have h := (hasDerivAt_pow 2 r).mul (example_3_4_c_hasDerivAt_w z hr)
  convert h using 1
  field_simp [hr]
  ring

/-- Sharp repair of the monotonicity claim: for $z \in \mathbb{D}$ (so $|z| < 1$),
$r \mapsto r^2 e^{|z|/r}$ is strictly increasing on $(1/2, \infty)$. -/
theorem example_3_4_c_r_sq_strictMonoOn_disk {z : ℂ} (hz : z ∈ unitDisk) :
    StrictMonoOn (fun r : ℝ => r ^ 2 * Real.exp (‖z‖ / r)) (Set.Ioi (1 / 2)) := by
  have hz1 : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
  have hcont : ContinuousOn (fun r : ℝ => r ^ 2 * Real.exp (‖z‖ / r)) (Set.Ioi (1 / 2)) := by
    refine (continuousOn_id.pow 2).mul (Real.continuous_exp.comp_continuousOn ?_)
    exact continuousOn_const.div continuousOn_id fun t ht => by
      have : (1 / 2 : ℝ) < t := ht
      linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioi (1 / 2)) hcont fun t ht => ?_
  rw [isOpen_Ioi.interior_eq] at ht
  have ht_half : (1 / 2 : ℝ) < t := ht
  have ht_ne : t ≠ 0 := by linarith
  rw [(example_3_4_c_hasDerivAt_r_sq_mul_w z ht_ne).deriv]
  exact mul_pos (by linarith) (Real.exp_pos _)

/-- Counterexample refuting the printed derivative formula $(2r - 1) e^{|z|/r}$:
at $z = 0$ and $r = 1$, the true derivative is $2$ while the printed formula yields $1$. -/
theorem example_3_4_c_printed_deriv_counterexample :
    deriv (fun r : ℝ => r ^ 2 * Real.exp (‖(0 : ℂ)‖ / r)) 1 ≠
      (2 * (1 : ℝ) - 1) * Real.exp (‖(0 : ℂ)‖ / 1) := by
  rw [(example_3_4_c_hasDerivAt_r_sq_mul_w 0 one_ne_zero).deriv]
  norm_num

/-- Counterexample showing that $r \mapsto r^2 e^{|z|/r}$ fails to be increasing on
$(1/2, \infty)$ for general $z \in \mathbb{C}^+$: at $z = 2i \in \mathbb{C}^+$, the value at
$r = 2/3$ strictly exceeds the value at $r = 1$. -/
theorem example_3_4_c_uhp_not_mono_counterexample :
    (2 : ℂ) * Complex.I ∈ upperHalfPlane ∧
      ¬ MonotoneOn (fun r : ℝ => r ^ 2 * Real.exp (‖(2 : ℂ) * Complex.I‖ / r))
        (Set.Ioi (1 / 2)) := by
  refine ⟨?_, ?_⟩
  · simp [mem_upperHalfPlane_iff]
  · intro hmono
    have hnorm : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
    have hle := hmono (a := (2 / 3 : ℝ)) (b := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simp only [hnorm] at hle
    have hdiv : (2 : ℝ) / (2 / 3 : ℝ) = 3 := by norm_num
    rw [hdiv, div_one, one_pow, one_mul] at hle
    have hexp3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [hexp3] at hle
    have he1_le : (2 / 3 : ℝ) ^ 2 * Real.exp 1 ≤ 1 := by
      have hpos : 0 < Real.exp 2 := Real.exp_pos 2
      nlinarith
    have he1_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    norm_num at he1_le
    linarith

end Papers.arxiv_2303_08688
