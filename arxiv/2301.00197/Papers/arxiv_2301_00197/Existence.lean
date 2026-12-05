module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Bolbot, Dimitrios Mitsotakis,
   Athanasios E. Tzavaras, "Dispersive shocks in diffusive-dispersive approximations of
   elasticity and quantum-hydrodynamics", arXiv:2301.00197, https://arxiv.org/abs/2301.00197.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DampedOscillation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2301_00197.Preliminaries

import PaperLib.Analysis.ODE.BistableTravelingWave.Separatrix
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Existence, Uniqueness, and Tail Dichotomy of Elasticity Traveling Waves
Section 2.3 (`Theorem 1`) of Bolbot–Mitsotakis–Tzavaras (`arXiv:2301.00197`): linearizations,
invariant domain `𝒟`, existence/uniqueness up to shifts of 2-shock and 1-shock traveling waves
for `\eqref{EDD}` (`ε, δ > 0`), monotone vs. oscillatory tail dichotomy, and the `σ(u) = √u`
witness.
## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2301_00197

/-! ### 1. Linearization, Saddle Eigenvalues, and Node-Spiral Dichotomy -/

section Linearization

/-- Left equilibrium linearization parameter `α_- = σ'(uₗ) - s² = -φ'(uₗ)`. -/
def saddleAlphaLeft (σ : ℝ → ℝ) (uₗ s : ℝ) : ℝ := deriv σ uₗ - s ^ 2
theorem saddleAlphaLeft_def (σ : ℝ → ℝ) (uₗ s : ℝ) :
    saddleAlphaLeft σ uₗ s = deriv σ uₗ - s ^ 2 := rfl
@[simp, grind =] theorem saddleAlphaLeft_apply (σ : ℝ → ℝ) (uₗ s : ℝ) :
    saddleAlphaLeft σ uₗ s = deriv σ uₗ - s ^ 2 := rfl

/-- Right equilibrium linearization parameter `α_+ = σ'(uᵣ) - s² = -φ'(uᵣ)`. -/
def saddleAlphaRight (σ : ℝ → ℝ) (uᵣ s : ℝ) : ℝ := deriv σ uᵣ - s ^ 2
theorem saddleAlphaRight_def (σ : ℝ → ℝ) (uᵣ s : ℝ) :
    saddleAlphaRight σ uᵣ s = deriv σ uᵣ - s ^ 2 := rfl
@[simp, grind =] theorem saddleAlphaRight_apply (σ : ℝ → ℝ) (uᵣ s : ℝ) :
    saddleAlphaRight σ uᵣ s = deriv σ uᵣ - s ^ 2 := rfl

theorem saddleAlphaLeft_eq_neg_deriv_twForce {σ : ℝ → ℝ} {uₗ s : ℝ}
    (hσ : DifferentiableAt ℝ σ uₗ) : saddleAlphaLeft σ uₗ s = -deriv (twForce σ uₗ s) uₗ := by
  rw [saddleAlphaLeft_apply, deriv_twForce hσ]; ring

theorem saddleAlphaRight_eq_neg_deriv_twForce {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ}
    (hσ : DifferentiableAt ℝ σ uᵣ) : saddleAlphaRight σ uᵣ s = -deriv (twForce σ uₗ s) uᵣ := by
  rw [saddleAlphaRight_apply, deriv_twForce hσ]; ring

theorem HasLaxTwoShockCond.saddleAlphaLeft_pos {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ}
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) : 0 < saddleAlphaLeft σ uₗ s := by
  rw [saddleAlphaLeft_apply]; linarith [hL.sq_lt_deriv_left]

theorem HasLaxTwoShockCond.saddleAlphaRight_neg {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ}
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) : saddleAlphaRight σ uᵣ s < 0 := by
  rw [saddleAlphaRight_apply]; linarith [hL.deriv_right_lt_sq]

/-- Positive saddle eigenvalue `λ_+ = (-c + √(c² + 4 α_-)) / 2` of `λ² + c λ - α_- = 0`. -/
def saddleEigenvaluePlus (αₗ c : ℝ) : ℝ := (-c + Real.sqrt (c ^ 2 + 4 * αₗ)) / 2
theorem saddleEigenvaluePlus_def (αₗ c : ℝ) :
    saddleEigenvaluePlus αₗ c = (-c + Real.sqrt (c ^ 2 + 4 * αₗ)) / 2 := rfl
@[simp, grind =] theorem saddleEigenvaluePlus_apply (αₗ c : ℝ) :
    saddleEigenvaluePlus αₗ c = (-c + Real.sqrt (c ^ 2 + 4 * αₗ)) / 2 := rfl

/-- Negative saddle eigenvalue `λ_- = (-c - √(c² + 4 α_-)) / 2` of `λ² + c λ - α_- = 0`. -/
def saddleEigenvalueMinus (αₗ c : ℝ) : ℝ := (-c - Real.sqrt (c ^ 2 + 4 * αₗ)) / 2
theorem saddleEigenvalueMinus_def (αₗ c : ℝ) :
    saddleEigenvalueMinus αₗ c = (-c - Real.sqrt (c ^ 2 + 4 * αₗ)) / 2 := rfl
@[simp, grind =] theorem saddleEigenvalueMinus_apply (αₗ c : ℝ) :
    saddleEigenvalueMinus αₗ c = (-c - Real.sqrt (c ^ 2 + 4 * αₗ)) / 2 := rfl

theorem saddleEigenvaluePlus_eq_dampedRoot1 (αₗ c : ℝ) :
    saddleEigenvaluePlus αₗ c = ODE.dampedRoot1 c (-αₗ) := by
  simp only [saddleEigenvaluePlus_apply, ODE.dampedRoot1_apply, mul_neg, sub_neg_eq_add]

theorem saddleEigenvalueMinus_eq_dampedRoot2 (αₗ c : ℝ) :
    saddleEigenvalueMinus αₗ c = ODE.dampedRoot2 c (-αₗ) := by
  simp only [saddleEigenvalueMinus_apply, ODE.dampedRoot2_apply, mul_neg, sub_neg_eq_add]

theorem saddleEigenvalue_char_poly {αₗ c : ℝ} (hdisc : 0 ≤ c ^ 2 + 4 * αₗ) :
    saddleEigenvaluePlus αₗ c ^ 2 + c * saddleEigenvaluePlus αₗ c - αₗ = 0 ∧
      saddleEigenvalueMinus αₗ c ^ 2 + c * saddleEigenvalueMinus αₗ c - αₗ = 0 := by
  rw [saddleEigenvaluePlus_eq_dampedRoot1, saddleEigenvalueMinus_eq_dampedRoot2]
  exact ⟨by linarith [ODE.dampedRoot1_char_poly (c := c) (α := -αₗ) (by linarith)],
    by linarith [ODE.dampedRoot2_char_poly (c := c) (α := -αₗ) (by linarith)]⟩

theorem saddleEigenvaluePlus_pos {αₗ : ℝ} (hα : 0 < αₗ) (c : ℝ) :
    0 < saddleEigenvaluePlus αₗ c :=
  (saddleEigenvaluePlus_eq_dampedRoot1 αₗ c).symm ▸ ODE.dampedRoot1_pos_of_neg c (neg_neg_of_pos hα)

theorem saddleEigenvalueMinus_neg {αₗ : ℝ} (hα : 0 < αₗ) (c : ℝ) :
    saddleEigenvalueMinus αₗ c < 0 :=
  (saddleEigenvalueMinus_eq_dampedRoot2 αₗ c).symm ▸
    ODE.dampedRoot2_neg_of_neg c (neg_neg_of_pos hα)

theorem saddleEigenvaluePlus_strictAnti {αₗ : ℝ} (hα : 0 < αₗ) :
    StrictAnti (saddleEigenvaluePlus αₗ) := fun c₁ c₂ hc ↦ by
  rw [saddleEigenvaluePlus_eq_dampedRoot1, saddleEigenvaluePlus_eq_dampedRoot1]
  exact ODE.strictAnti_dampedRoot1_of_neg (neg_neg_of_pos hα) hc

/-- Unstable slope bound `0 < g(c) < √α_-` for `0 < c` and `0 < α_-`. -/
theorem saddleEigenvaluePlus_lt_sqrt {αₗ c : ℝ} (hα : 0 < αₗ) (hc : 0 < c) :
    0 < saddleEigenvaluePlus αₗ c ∧ saddleEigenvaluePlus αₗ c < Real.sqrt αₗ := by
  refine ⟨saddleEigenvaluePlus_pos hα c, (saddleEigenvaluePlus_strictAnti hα hc).trans_eq ?_⟩
  rw [saddleEigenvaluePlus_apply, zero_pow two_ne_zero, zero_add, neg_zero, zero_add,
    show 4 * αₗ = 2 ^ 2 * αₗ by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

theorem saddleEigenvalue_eigenvectors {αₗ c : ℝ} (hdisc : 0 ≤ c ^ 2 + 4 * αₗ) :
    (saddleEigenvaluePlus αₗ c, αₗ * 1 - c * saddleEigenvaluePlus αₗ c) =
      saddleEigenvaluePlus αₗ c • (1, saddleEigenvaluePlus αₗ c) ∧
      (saddleEigenvalueMinus αₗ c, αₗ * 1 - c * saddleEigenvalueMinus αₗ c) =
        saddleEigenvalueMinus αₗ c • (1, saddleEigenvalueMinus αₗ c) := by
  obtain ⟨hp, hm⟩ := saddleEigenvalue_char_poly hdisc
  exact ⟨Prod.ext (by simp) (by simp only [Prod.smul_snd, smul_eq_mul]; linarith),
    Prod.ext (by simp) (by simp only [Prod.smul_snd, smul_eq_mul]; linarith)⟩

/-- Stable node eigenvalues at `(uᵣ, 0)` when `α_+ < 0`, `0 < c`, and `c² > 4 |α_+|`. -/
theorem node_eigenvalues_at_right {αᵣ c : ℝ} (hc : 0 < c) (hα : αᵣ < 0)
    (hnode : 4 * |αᵣ| < c ^ 2) :
    ODE.dampedRoot2 c (-αᵣ) < ODE.dampedRoot1 c (-αᵣ) ∧ ODE.dampedRoot1 c (-αᵣ) < 0 ∧
      ODE.dampedRoot1 c (-αᵣ) ^ 2 + c * ODE.dampedRoot1 c (-αᵣ) - αᵣ = 0 ∧
      ODE.dampedRoot2 c (-αᵣ) ^ 2 + c * ODE.dampedRoot2 c (-αᵣ) - αᵣ = 0 := by
  rw [abs_of_neg hα] at hnode
  exact ⟨ODE.dampedRoot2_lt_dampedRoot1_of_gt hnode, ODE.dampedRoot1_neg_of_pos hc (neg_pos.mpr hα),
    by linarith [ODE.dampedRoot1_char_poly (c := c) (α := -αᵣ) hnode.le],
    by linarith [ODE.dampedRoot2_char_poly (c := c) (α := -αᵣ) hnode.le]⟩

/-- Attracting spiral eigenvalues at `(uᵣ, 0)` when `α_+ < 0`, `0 < c`, and `c² < 4 |α_+|`. -/
theorem spiral_eigenvalues_at_right {αᵣ c : ℝ} (hc : 0 < c) (hα : αᵣ < 0)
    (hspiral : c ^ 2 < 4 * |αᵣ|) :
    ODE.dampedComplexRootPlus c (-αᵣ) = ⟨-c / 2, Real.sqrt |c ^ 2 + 4 * αᵣ| / 2⟩ ∧
      ODE.dampedComplexRootMinus c (-αᵣ) = ⟨-c / 2, -(Real.sqrt |c ^ 2 + 4 * αᵣ| / 2)⟩ ∧
      (ODE.dampedComplexRootPlus c (-αᵣ)).re < 0 ∧
      (ODE.dampedComplexRootMinus c (-αᵣ)).re < 0 ∧
      0 < (ODE.dampedComplexRootPlus c (-αᵣ)).im ∧
      (ODE.dampedComplexRootMinus c (-αᵣ)).im < 0 ∧
      ODE.dampedComplexRootPlus c (-αᵣ) ^ 2 +
        (c : ℂ) * ODE.dampedComplexRootPlus c (-αᵣ) - (αᵣ : ℂ) = 0 ∧
      ODE.dampedComplexRootMinus c (-αᵣ) ^ 2 +
        (c : ℂ) * ODE.dampedComplexRootMinus c (-αᵣ) - (αᵣ : ℂ) = 0 := by
  rw [abs_of_neg hα] at hspiral
  have hp_cp := ODE.dampedComplexRootPlus_char_poly (c := c) (α := -αᵣ) hspiral.le
  have hm_cp := ODE.dampedComplexRootMinus_char_poly (c := c) (α := -αᵣ) hspiral.le
  push_cast at hp_cp hm_cp
  have hsq : 4 * -αᵣ - c ^ 2 = |c ^ 2 + 4 * αᵣ| := by
    rw [abs_of_neg (by linarith : c ^ 2 + 4 * αᵣ < 0)]; ring
  exact ⟨Complex.ext (ODE.dampedComplexRootPlus_re c (-αᵣ))
      (by rw [ODE.dampedComplexRootPlus_im, hsq]),
    Complex.ext (ODE.dampedComplexRootMinus_re c (-αᵣ))
      (by rw [ODE.dampedComplexRootMinus_im, hsq]),
    by rw [ODE.dampedComplexRootPlus_re]; linarith,
    by rw [ODE.dampedComplexRootMinus_re]; linarith,
    ODE.dampedComplexRootPlus_im_pos hspiral, ODE.dampedComplexRootMinus_im_neg hspiral,
    by linear_combination hp_cp, by linear_combination hm_cp⟩

end Linearization

/-! ### 2. Potential Monotonicity and the Positively Invariant Domain -/

section InvariantDomain

/-- Positively invariant domain `𝒟 = {(u, w) | u ∈ [uₗ, u_s] ∧ w² ≤ 2 (Φ(uₗ) - Φ(u))}`. -/
def invariantDomain (σ : ℝ → ℝ) (uₗ uᵣ u_s s : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc uₗ u_s ∧ p.2 ^ 2 ≤ 2 * (twPotential σ uₗ uᵣ s uₗ - twPotential σ uₗ uᵣ s p.1)}
theorem invariantDomain_def (σ : ℝ → ℝ) (uₗ uᵣ u_s s : ℝ) :
    invariantDomain σ uₗ uᵣ u_s s = {p | p.1 ∈ Set.Icc uₗ u_s ∧
      p.2 ^ 2 ≤ 2 * (twPotential σ uₗ uᵣ s uₗ - twPotential σ uₗ uᵣ s p.1)} := rfl
@[simp, grind =] theorem mem_invariantDomain_iff {σ : ℝ → ℝ} {uₗ uᵣ u_s s : ℝ} {p : ℝ × ℝ} :
    p ∈ invariantDomain σ uₗ uᵣ u_s s ↔ p.1 ∈ Set.Icc uₗ u_s ∧
      p.2 ^ 2 ≤ 2 * (twPotential σ uₗ uᵣ s uₗ - twPotential σ uₗ uᵣ s p.1) := Iff.rfl

theorem mem_invariantDomain_neg_snd {σ : ℝ → ℝ} {uₗ uᵣ u_s s : ℝ} {p : ℝ × ℝ} :
    (p.1, -p.2) ∈ invariantDomain σ uₗ uᵣ u_s s ↔ p ∈ invariantDomain σ uₗ uᵣ u_s s := by
  simp [mem_invariantDomain_iff]

/-- Open interior `{(u, w) | u ∈ (uₗ, u_s) ∧ w² < 2 (Φ(uₗ) - Φ(u))}` of `𝒟`. -/
def invariantDomainInterior (σ : ℝ → ℝ) (uₗ uᵣ u_s s : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioo uₗ u_s ∧ p.2 ^ 2 < 2 * (twPotential σ uₗ uᵣ s uₗ - twPotential σ uₗ uᵣ s p.1)}
theorem invariantDomainInterior_def (σ : ℝ → ℝ) (uₗ uᵣ u_s s : ℝ) :
    invariantDomainInterior σ uₗ uᵣ u_s s = {p | p.1 ∈ Set.Ioo uₗ u_s ∧
      p.2 ^ 2 < 2 * (twPotential σ uₗ uᵣ s uₗ - twPotential σ uₗ uᵣ s p.1)} := rfl
@[simp, grind =] theorem mem_invariantDomainInterior_iff
    {σ : ℝ → ℝ} {uₗ uᵣ u_s s : ℝ} {p : ℝ × ℝ} :
    p ∈ invariantDomainInterior σ uₗ uᵣ u_s s ↔ p.1 ∈ Set.Ioo uₗ u_s ∧
      p.2 ^ 2 < 2 * (twPotential σ uₗ uᵣ s uₗ - twPotential σ uₗ uᵣ s p.1) := Iff.rfl

theorem invariantDomainInterior_subset_invariantDomain (σ : ℝ → ℝ) (uₗ uᵣ u_s s : ℝ) :
    invariantDomainInterior σ uₗ uᵣ u_s s ⊆ invariantDomain σ uₗ uᵣ u_s s :=
  fun _ hp ↦ ⟨Ioo_subset_Icc_self hp.1, hp.2.le⟩

theorem mem_invariantDomainInterior_iff_twEnergy_lt {σ : ℝ → ℝ} {uₗ uᵣ u_s s : ℝ} {p : ℝ × ℝ} :
    p ∈ invariantDomainInterior σ uₗ uᵣ u_s s ↔
      p.1 ∈ Set.Ioo uₗ u_s ∧ twEnergy σ uₗ uᵣ s p.1 p.2 < twPotential σ uₗ uᵣ s uₗ := by
  simp only [mem_invariantDomainInterior_iff, twEnergy_apply]; constructor <;>
    exact fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩

theorem mem_invariantDomain_iff_twEnergy_le {σ : ℝ → ℝ} {uₗ uᵣ u_s s : ℝ} {p : ℝ × ℝ} :
    p ∈ invariantDomain σ uₗ uᵣ u_s s ↔
      p.1 ∈ Set.Icc uₗ u_s ∧ twEnergy σ uₗ uᵣ s p.1 p.2 ≤ twPotential σ uₗ uᵣ s uₗ := by
  simp only [mem_invariantDomain_iff, twEnergy_apply]; constructor <;>
    exact fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩

private lemma exists_Ioo_subset_open_of_Icc {U : Set ℝ} {a b : ℝ}
    (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U) (hab : a ≤ b) :
    ∃ δ > 0, Set.Ioo (a - δ) (b + δ) ⊆ U := by
  obtain ⟨δ, hδ, hth⟩ := isCompact_Icc.exists_thickening_subset_open hU hsub
  refine ⟨δ, hδ, fun x hx ↦ hth (Metric.mem_thickening_iff.mpr ?_)⟩
  rcases lt_or_ge x a with hxa | hax
  · exact ⟨a, left_mem_Icc.mpr hab,
      by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxa)]; linarith [hx.1]⟩
  · exact (le_or_gt x b).elim
      (fun hxb ↦ ⟨x, ⟨hax, hxb⟩, by simpa using hδ⟩)
      (fun hbx ↦ ⟨b, right_mem_Icc.mpr hab,
        by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hbx)]; linarith [hx.2]⟩)

private lemma continuousOn_energyDiff {σ : ℝ → ℝ} {uₗ uᵣ u_s s : ℝ}
    (huᵣ : uᵣ ∈ Set.Icc uₗ u_s) (hσ : ContinuousOn σ (Set.Icc uₗ u_s)) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      2 * (twPotential σ uₗ uᵣ s uₗ - twPotential σ uₗ uᵣ s p.1) - p.2 ^ 2)
      (Set.Icc uₗ u_s ×ˢ univ) :=
  (continuousOn_const.mul (continuousOn_const.sub ((continuous_twPotential_of_continuousOn
    (convex_Icc uₗ u_s) huᵣ hσ).comp (continuous_fst.continuousOn (s := Set.Icc uₗ u_s ×ˢ univ))
    fun _ hp ↦ hp.1))).sub (continuous_snd.pow 2).continuousOn

theorem isOpen_invariantDomainInterior {σ : ℝ → ℝ} {uₗ uᵣ u_s s : ℝ}
    (huᵣ : uᵣ ∈ Set.Icc uₗ u_s) (hσ : ContinuousOn σ (Set.Icc uₗ u_s)) :
    IsOpen (invariantDomainInterior σ uₗ uᵣ u_s s) := by
  have hg := (continuousOn_energyDiff (s := s) huᵣ hσ).mono
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  rw [isOpen_iff_mem_nhds]; intro p hp; have hmem : p ∈ Set.Ioo uₗ u_s ×ˢ univ := ⟨hp.1, trivial⟩
  filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hmem,
    ((hg p hmem).continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)).eventually
      (Ioi_mem_nhds (sub_pos.mpr hp.2))] with q hq1 hq2 using ⟨hq1.1, sub_pos.mp hq2⟩

theorem isClosed_invariantDomain {σ : ℝ → ℝ} {uₗ uᵣ u_s s : ℝ}
    (huᵣ : uᵣ ∈ Set.Icc uₗ u_s) (hσ : ContinuousOn σ (Set.Icc uₗ u_s)) :
    IsClosed (invariantDomain σ uₗ uᵣ u_s s) := by
  have heq : invariantDomain σ uₗ uᵣ u_s s = (Set.Icc uₗ u_s ×ˢ univ) ∩
      (fun p : ℝ × ℝ ↦ 2 * (twPotential σ uₗ uᵣ s uₗ - twPotential σ uₗ uᵣ s p.1) - p.2 ^ 2) ⁻¹'
        Set.Ici 0 := by ext p; simp [mem_invariantDomain_iff, sub_nonneg]
  rw [heq]; exact (continuousOn_energyDiff huᵣ hσ).preimage_isClosed_of_isClosed
    (isClosed_Icc.prod isClosed_univ) isClosed_Ici

theorem isCompact_invariantDomain {σ : ℝ → ℝ} {uₗ uᵣ u_s s : ℝ}
    (huᵣ : uᵣ ∈ Set.Icc uₗ u_s) (hσ : ContinuousOn σ (Set.Icc uₗ u_s)) :
    IsCompact (invariantDomain σ uₗ uᵣ u_s s) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_twPotential_of_continuousOn (convex_Icc uₗ u_s) huᵣ hσ :
      ContinuousOn (twPotential σ uₗ uᵣ s) (Set.Icc uₗ u_s))
  let M : ℝ := max 0 (2 * (twPotential σ uₗ uᵣ s uₗ + B)); let R : ℝ := Real.sqrt M
  have hsub : invariantDomain σ uₗ uᵣ u_s s ⊆ Set.Icc uₗ u_s ×ˢ Set.Icc (-R) R := fun p hp ↦ by
    have hbd := abs_le.mp (by simpa [Real.norm_eq_abs] using hB p.1 hp.1)
    have hsq : p.2 ^ 2 ≤ R ^ 2 := (by linarith [hp.2, hbd.1] :
      p.2 ^ 2 ≤ 2 * (twPotential σ uₗ uᵣ s uₗ + B)).trans
      ((le_max_right 0 _).trans_eq (Real.sq_sqrt (le_max_left 0 _)).symm)
    exact ⟨hp.1, abs_le.mp (by nlinarith [sq_abs p.2, abs_nonneg p.2, Real.sqrt_nonneg M])⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_invariantDomain huᵣ hσ) hsub

/-- Under `(H_{sE})`, `Φ` is strictly decreasing on `[uₗ, uᵣ]`. -/
theorem twPotential_strictAntiOn_left {σ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Set.Icc uₗ u_s ⊆ U) (hσ : ContinuousOn σ U)
    (hlu : uₗ < uᵣ) (hur : uᵣ < u_s) (hsE : HasStrictWendroffE σ uₗ uᵣ s) :
    StrictAntiOn (twPotential σ uₗ uᵣ s) (Set.Icc uₗ uᵣ) := by
  have hσ_icc := hσ.mono hU_sub; have hur_mem : uᵣ ∈ Set.Icc uₗ u_s := ⟨hlu.le, hur.le⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc uₗ uᵣ)
    ((continuous_twPotential_of_continuousOn (convex_Icc uₗ u_s) hur_mem hσ_icc).mono
      (Icc_subset_Icc_right hur.le)) fun u hu ↦ ?_
  rw [interior_Icc] at hu; have hu_icc : u ∈ Set.Icc uₗ u_s := ⟨hu.1.le, hu.2.le.trans hur.le⟩
  rw [(hasDerivAt_twPotential_of_continuousOn (uₗ := uₗ) (s := s) hU_open (hU_sub hu_icc) hσ
    (hσ_icc.mono (uIcc_subset_Icc hu_icc hur_mem))).deriv]
  exact hsE.twForce_neg_of_mem_Ioo hu

/-- Under `(H_{oE})` and Rankine-Hugoniot, `Φ` is strictly increasing on `[uᵣ, u_s]`. -/
theorem twPotential_strictMonoOn_right {σ : ℝ → ℝ} {U : Set ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Set.Icc uₗ u_s ⊆ U) (hσ : ContinuousOn σ U)
    (hlu : uₗ < uᵣ) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) :
    StrictMonoOn (twPotential σ uₗ uᵣ s) (Set.Icc uᵣ u_s) := by
  have hσ_icc := hσ.mono hU_sub; have hur_mem : uᵣ ∈ Set.Icc uₗ u_s := ⟨hlu.le, hoE.1.le⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc uᵣ u_s)
    ((continuous_twPotential_of_continuousOn (convex_Icc uₗ u_s) hur_mem hσ_icc).mono
      (Icc_subset_Icc_left hlu.le)) fun u hu ↦ ?_
  rw [interior_Icc] at hu; have hu_icc : u ∈ Set.Icc uₗ u_s := ⟨hlu.le.trans hu.1.le, hu.2.le⟩
  rw [(hasDerivAt_twPotential_of_continuousOn (uₗ := uₗ) (s := s) hU_open (hU_sub hu_icc) hσ
    (hσ_icc.mono (uIcc_subset_Icc hu_icc hur_mem))).deriv]
  exact hoE.twForce_pos_of_mem_Ioo hrh hu

theorem twPotential_left_pos {σ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Set.Icc uₗ u_s ⊆ U) (hσ : ContinuousOn σ U)
    (hlu : uₗ < uᵣ) (hur : uᵣ < u_s) (hsE : HasStrictWendroffE σ uₗ uᵣ s) :
    0 < twPotential σ uₗ uᵣ s uₗ := by
  rw [← twPotential_right σ uₗ uᵣ s]
  exact twPotential_strictAntiOn_left hU_open hU_sub hσ hlu hur hsE
    (left_mem_Icc.mpr hlu.le) (right_mem_Icc.mpr hlu.le) hlu

theorem twPotential_bounds_of_mem_Ioo {σ : ℝ → ℝ} {U : Set ℝ} {uₗ vₗ uᵣ vᵣ u_s s u : ℝ}
    (hU_open : IsOpen U) (hU_sub : Set.Icc uₗ u_s ⊆ U) (hσ : ContinuousOn σ U)
    (hlu : uₗ < uᵣ) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hu : u ∈ Set.Ioo uₗ u_s) :
    0 ≤ twPotential σ uₗ uᵣ s u ∧ twPotential σ uₗ uᵣ s u < twPotential σ uₗ uᵣ s uₗ := by
  have hanti := twPotential_strictAntiOn_left hU_open hU_sub hσ hlu hoE.1 hsE
  have hmono := twPotential_strictMonoOn_right hU_open hU_sub hσ hlu hrh hoE
  rcases le_or_gt u uᵣ with hle | hgt
  · exact ⟨by rw [← twPotential_right σ uₗ uᵣ s]
              exact hanti.antitoneOn ⟨hu.1.le, hle⟩ (right_mem_Icc.mpr hlu.le) hle,
      hanti (left_mem_Icc.mpr hlu.le) ⟨hu.1.le, hle⟩ hu.1⟩
  · exact ⟨by rw [← twPotential_right σ uₗ uᵣ s]
              exact (hmono (left_mem_Icc.mpr hoE.1.le) ⟨hgt.le, hu.2.le⟩ hgt).le,
      by rw [← hoE.2.1]; exact hmono ⟨hgt.le, hu.2.le⟩ (right_mem_Icc.mpr hoE.1.le) hu.2⟩

theorem twForce_eq_zero_iff_of_mem_Ioo {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s u : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hu : u ∈ Set.Ioo uₗ u_s) :
    twForce σ uₗ s u = 0 ↔ u = uᵣ :=
  ⟨fun hz ↦ (lt_trichotomy u uᵣ).elim (fun h ↦ absurd hz (hsE.twForce_neg_of_mem_Ioo
    ⟨hu.1, h⟩).ne) (·.elim id fun h ↦ absurd hz (hoE.twForce_pos_of_mem_Ioo hrh ⟨h, hu.2⟩).ne'),
    fun h ↦ h ▸ twForce_right_of_rh hrh⟩

/-- Asymptotic parabolic boundary formula at `uₗ`:
`2 * (Φ(uₗ) - Φ(u)) / (u - uₗ)² → α_-` as `u → uₗ` (`u ≠ uₗ`). -/
theorem twPotential_boundary_slope_tendsto {σ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Set.Icc uₗ u_s ⊆ U) (hσ : ContDiffOn ℝ 1 σ U)
    (hlu : uₗ < uᵣ) (hur : uᵣ < u_s) :
    Tendsto (fun u ↦ 2 * (twPotential σ uₗ uᵣ s uₗ - twPotential σ uₗ uᵣ s u) / (u - uₗ) ^ 2)
      (𝓝[≠] uₗ) (𝓝 (saddleAlphaLeft σ uₗ s)) := by
  obtain ⟨δ, _, hIoo⟩ := exists_Ioo_subset_open_of_Icc hU_open hU_sub (hlu.le.trans hur.le)
  let N : Set ℝ := Set.Ioo (uₗ - δ) (u_s + δ)
  have hσN : ContinuousOn σ N := hσ.continuousOn.mono hIoo
  have huₗ_N : uₗ ∈ N := ⟨by linarith, by linarith [hlu, hur]⟩
  have huᵣ_N : uᵣ ∈ N := ⟨by linarith [hlu], by linarith [hur]⟩
  have hΦ_cont : ContinuousOn (twPotential σ uₗ uᵣ s) N :=
    continuous_twPotential_of_continuousOn (convex_Ioo (uₗ - δ) (u_s + δ)) huᵣ_N hσN
  have hσ_diff : DifferentiableAt ℝ σ uₗ := (hσ.differentiableOn one_ne_zero _
    (hU_sub (left_mem_Icc.mpr (hlu.le.trans hur.le)))).differentiableAt
    (hU_open.mem_nhds (hU_sub (left_mem_Icc.mpr (hlu.le.trans hur.le))))
  have h1 : Tendsto (fun u ↦ 2 * (twPotential σ uₗ uᵣ s uₗ - twPotential σ uₗ uᵣ s u))
      (𝓝[≠] uₗ) (𝓝 0) := by
    have ht := ((tendsto_const_nhds (x := twPotential σ uₗ uᵣ s uₗ)).sub
      ((hΦ_cont uₗ huₗ_N).continuousAt (isOpen_Ioo.mem_nhds huₗ_N)).tendsto).const_mul 2
    rw [sub_self, mul_zero] at ht; exact ht.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun u ↦ (u - uₗ) ^ 2) (𝓝[≠] uₗ) (𝓝 0) := by
    have ht : Tendsto (fun u ↦ (u - uₗ) ^ 2) (𝓝 uₗ) (𝓝 ((uₗ - uₗ) ^ 2)) :=
      ((continuous_id.sub continuous_const).pow 2).tendsto uₗ
    rw [sub_self, zero_pow two_ne_zero] at ht; exact ht.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun z ↦ twForce σ uₗ s z / (z - uₗ)) (𝓝[≠] uₗ)
      (𝓝 (-saddleAlphaLeft σ uₗ s)) :=
    (hasDerivAt_iff_tendsto_slope.mp (by rw [saddleAlphaLeft_apply]; exact
      (hasDerivAt_twForce (uₗ := uₗ) (s := s) hσ_diff.hasDerivAt).congr_deriv (by ring))).congr'
      (Eventually.mono self_mem_nhdsWithin fun z _ ↦ by simp [slope_def_field, twForce_left])
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x ↦ -2 * twForce σ uₗ s x)
    (Eventually.mono (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds huₗ_N)) fun x hx ↦
      ((hasDerivAt_const x _).sub (hasDerivAt_twPotential_of_continuousOn (uₗ := uₗ) (uᵣ := uᵣ)
        (s := s) isOpen_Ioo hx hσN (hσN.mono ((convex_Ioo _ _).ordConnected.uIcc_subset hx
        huᵣ_N))) |>.const_mul 2).congr_deriv (by ring))
    (Eventually.of_forall fun x ↦ (((hasDerivAt_id x).sub_const uₗ).pow 2).congr_deriv (by simp))
    (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx))
    h1 h2 ((by simpa using hslope.neg :
      Tendsto (fun x ↦ -(twForce σ uₗ s x / (x - uₗ))) (𝓝[≠] uₗ)
        (𝓝 (saddleAlphaLeft σ uₗ s))).congr fun x ↦ by
      rw [← neg_div, show -2 * twForce σ uₗ s x = 2 * (-twForce σ uₗ s x) by ring,
        mul_div_mul_left _ _ two_ne_zero])

/-- Quadratic bounds for `2 (Φ(u_s) - Φ(u))` on `[uᵣ, u_s]` (`0 < twForce σ uₗ s u_s`, L655/659;
`erratum_outer_barrier_endpoint_disproof` in `Errata.lean`; `Theorem 1` needs no `hu_s`). -/
theorem invariantDomain_boundary_sq_bounds {σ : ℝ → ℝ} {U : Set ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Set.Icc uₗ u_s ⊆ U) (hσ : ContDiffOn ℝ 1 σ U)
    (hlu : uₗ < uᵣ) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hu_s : 0 < twForce σ uₗ s u_s) :
    ∃ α A : ℝ, 0 < α ∧ α < A ∧ ∀ u ∈ Set.Icc uᵣ u_s,
      α * (u_s - u) * (u + u_s - 2 * uᵣ) ≤
        2 * (twPotential σ uₗ uᵣ s u_s - twPotential σ uₗ uᵣ s u) ∧
        2 * (twPotential σ uₗ uᵣ s u_s - twPotential σ uₗ uᵣ s u) ≤
          A * (u_s - u) * (u + u_s - 2 * uᵣ) := by
  have hur : uᵣ < u_s := hoE.1; have hur_mem : uᵣ ∈ Set.Icc uₗ u_s := ⟨hlu.le, hur.le⟩
  have hσ_diff : DifferentiableAt ℝ σ uᵣ := (hσ.differentiableOn one_ne_zero _
    (hU_sub hur_mem)).differentiableAt (hU_open.mem_nhds (hU_sub hur_mem))
  let q : ℝ → ℝ := fun z ↦ if z = uᵣ then s ^ 2 - deriv σ uᵣ else twForce σ uₗ s z / (z - uᵣ)
  have hq_cont : ContinuousOn q (Set.Icc uᵣ u_s) := by
    have hlim : Tendsto (fun z ↦ twForce σ uₗ s z / (z - uᵣ)) (𝓝[≠] uᵣ) (𝓝 (s ^ 2 - deriv σ uᵣ)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_twForce (uₗ := uₗ) (s := s)
        hσ_diff.hasDerivAt)).congr' (Eventually.mono self_mem_nhdsWithin fun z _ ↦ by
        simp [slope_def_field, twForce_right_of_rh hrh])
    intro z hz; rcases eq_or_ne z uᵣ with rfl | hzne
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
      exact ⟨δ, hδ, fun y _ hy ↦ (eq_or_ne y z).elim (fun heq ↦ by simpa [heq] using hε)
        fun hyne ↦ by simpa [q, hyne] using hball hyne hy⟩
    · refine ((continuousOn_twForce (uₗ := uₗ) (s := s)
          (hσ.continuousOn.mono ((Icc_subset_Icc_left hlu.le).trans hU_sub)) z hz).div
        (continuousWithinAt_id.sub continuousWithinAt_const)
        (sub_ne_zero.mpr hzne)).congr_of_eventuallyEq
        (Eventually.mono (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzne)) fun y hy ↦ by simp [q, hy])
        (by simp [q, hzne])
  have hq_pos : ∀ z ∈ Set.Icc uᵣ u_s, 0 < q z := fun z hz ↦ (eq_or_lt_of_le hz.1).elim
    (fun heq ↦ by simp only [q, ← heq, ↓reduceIte]; linarith [hL.deriv_right_lt_sq])
    (fun hgt ↦ by
      simp only [q, hgt.ne', ite_false]; exact (eq_or_lt_of_le hz.2).elim
        (fun h ↦ div_pos (h ▸ hu_s) (sub_pos.mpr hgt))
        (fun hlt ↦ div_pos (hoE.twForce_pos_of_mem_Ioo hrh ⟨hgt, hlt⟩) (sub_pos.mpr hgt)))
  obtain ⟨zmin, hzmin, hzmin_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨uᵣ, left_mem_Icc.mpr hur.le⟩ hq_cont
  obtain ⟨zmax, hzmax, hzmax_ge⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨uᵣ, left_mem_Icc.mpr hur.le⟩ hq_cont
  let α : ℝ := q zmin; let A : ℝ := q zmax + 1
  have hmin_le_max : q zmin ≤ q zmax := hzmin_le hzmax
  refine ⟨α, A, hq_pos zmin hzmin, by dsimp [α, A]; linarith, fun u hu ↦ ?_⟩
  have hσ_sub := hσ.continuousOn.mono hU_sub
  have hu_icc : u ∈ Set.Icc uₗ u_s := ⟨hlu.le.trans hu.1, hu.2⟩
  have hus_icc : u_s ∈ Set.Icc uₗ u_s := right_mem_Icc.mpr (hlu.le.trans hur.le)
  have hint_tw := (continuousOn_twForce (uₗ := uₗ) (s := s)
    (hσ_sub.mono (uIcc_subset_Icc hu_icc hus_icc))).intervalIntegrable (μ := volume)
  have h_tw_bounds : ∀ z ∈ Set.Icc u u_s,
      α * (z - uᵣ) ≤ twForce σ uₗ s z ∧ twForce σ uₗ s z ≤ A * (z - uᵣ) := fun z hz ↦ by
    have hz_rs : z ∈ Set.Icc uᵣ u_s := ⟨hu.1.trans hz.1, hz.2⟩
    rcases eq_or_lt_of_le hz_rs.1 with rfl | hgt
    · simp [twForce_right_of_rh hrh]
    · exact ⟨(le_div_iff₀ (sub_pos.mpr hgt)).mp (by simpa [q, hgt.ne'] using hzmin_le hz_rs),
        (div_le_iff₀ (sub_pos.mpr hgt)).mp (by
          simpa [q, hgt.ne', A] using (hzmax_ge hz_rs).trans (le_add_of_nonneg_right zero_le_one))⟩
  have hint_lin : ∀ C : ℝ, IntervalIntegrable (fun z ↦ C * (z - uᵣ)) volume u u_s := fun C ↦
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable u u_s
  have hquad : ∀ C : ℝ, 2 * (∫ z in u..u_s, C * (z - uᵣ)) = C * (u_s - u) * (u + u_s - 2 * uᵣ) :=
    fun C ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦
        ((((hasDerivAt_id z).sub_const uᵣ).pow 2).const_mul C |>.div_const 2).congr_deriv
          (by simp; ring) :
        ∀ z ∈ uIcc u u_s, HasDerivAt (fun x ↦ C * (x - uᵣ) ^ 2 / 2) (C * (z - uᵣ)) z) (hint_lin C)]
      dsimp; ring
  rw [twPotential_sub_eq_of_continuousOn (uₗ := uₗ) (uᵣ := uᵣ) (s := s)
    (hσ_sub.mono (uIcc_subset_Icc hur_mem hu_icc)) (hσ_sub.mono (uIcc_subset_Icc hu_icc hus_icc))]
  exact ⟨by
      linarith [intervalIntegral.integral_mono_on hu.2 (hint_lin α) hint_tw
        fun z hz ↦ (h_tw_bounds z hz).1, hquad α],
    by
      linarith [intervalIntegral.integral_mono_on hu.2 hint_tw (hint_lin A)
        fun z hz ↦ (h_tw_bounds z hz).2, hquad A]⟩

private lemma exit_time_mem_Ioo {f : ℝ → ℝ} {a b τ₀ τ : ℝ} (hcont : Continuous f)
    (hinit : f τ₀ ∈ Set.Ioo a b) (hle : τ₀ ≤ τ) (hnot : f τ ∉ Set.Ioo a b) :
    ∃ τstar > τ₀, (∀ t ∈ Set.Icc τ₀ τstar, f t ∈ Set.Icc a b) ∧ (f τstar = a ∨ f τstar = b) := by
  let S : Set ℝ := Set.Ici τ₀ ∩ f ⁻¹' (Set.Iic a ∪ Set.Ici b); let τstar := sInf S
  have hmem : τstar ∈ S := (isClosed_Ici.inter
    ((isClosed_Iic.union isClosed_Ici).preimage hcont)).csInf_mem
      ⟨τ, hle, (le_or_gt (f τ) a).imp id (fun h1 ↦ not_lt.mp fun h2 ↦ hnot ⟨h1, h2⟩)⟩
      ⟨τ₀, fun _ hx ↦ hx.1⟩
  have hgt : τ₀ < τstar := lt_of_le_of_ne hmem.1 fun h ↦ by
    rw [← h] at hmem; rcases hmem.2 with h1 | h2
    · change f τ₀ ≤ a at h1; linarith [hinit.1]
    · change b ≤ f τ₀ at h2; linarith [hinit.2]
  have hIco : ∀ t ∈ Set.Ico τ₀ τstar, f t ∈ Set.Ioo a b := fun t ht ↦ by
    by_contra hbad; exact (not_le_of_gt ht.2) (csInf_le ⟨τ₀, fun _ hx ↦ hx.1⟩ ⟨ht.1,
      (le_or_gt (f t) a).imp id (fun h1 ↦ not_lt.mp fun h2 ↦ hbad ⟨h1, h2⟩)⟩)
  have hIcc : ∀ t ∈ Set.Icc τ₀ τstar, f t ∈ Set.Icc a b := fun t ht ↦ (eq_or_lt_of_le ht.2).elim
    (fun h ↦ h ▸ by
      have hne : (𝓝[Set.Ico τ₀ τstar] τstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hgt]; infer_instance
      exact isClosed_Icc.mem_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun r hr ↦ Ioo_subset_Icc_self (hIco r hr)))
    fun hlt ↦ Ioo_subset_Icc_self (hIco t ⟨ht.1, hlt⟩)
  exact ⟨τstar, hgt, hIcc, hmem.2.imp (fun h1 ↦ le_antisymm h1 (hIcc τstar ⟨hgt.le, le_rfl⟩).1)
    (fun h2 ↦ le_antisymm (hIcc τstar ⟨hgt.le, le_rfl⟩).2 h2)⟩

private lemma twEnergy_sub_eq_of_solOn_Icc {σ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s s c : ℝ}
    {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hU_open : IsOpen U) (hU_sub : Set.Icc uₗ u_s ⊆ U)
    (hσ : ContinuousOn σ U) (huᵣ : uᵣ ∈ Set.Icc uₗ u_s)
    (hsol : ODE.IsDampedSecondOrderSolutionOn (twForce σ uₗ s) c u (Set.Icc a b))
    (hu_mem : ∀ t ∈ Set.Icc a b, u t ∈ Set.Icc uₗ u_s) :
    twEnergy σ uₗ uᵣ s (u b) (deriv u b) - twEnergy σ uₗ uᵣ s (u a) (deriv u a) =
      -c * ∫ t in a..b, (deriv u t) ^ 2 := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun r ↦ twEnergy σ uₗ uᵣ s (u r) (deriv u r))
      (-c * (deriv u t) ^ 2) t := fun t ht ↦ by
    have htab : t ∈ Set.Icc a b := uIcc_of_le hab ▸ ht
    have hkin : HasDerivAt (fun r ↦ (deriv u r) ^ 2 / 2)
        (deriv u t * (-c * deriv u t - twForce σ uₗ s (u t))) t :=
      (((hsol t htab).2.pow 2).div_const 2).congr_deriv (by ring)
    have hpot := (hasDerivAt_twPotential_of_continuousOn (uₗ := uₗ) (uᵣ := uᵣ) (s := s) hU_open
      (hU_sub (hu_mem t htab)) hσ ((hσ.mono hU_sub).mono (uIcc_subset_Icc (hu_mem t htab)
      huᵣ))).comp t (hsol t htab).1
    change HasDerivAt (fun r ↦ (deriv u r) ^ 2 / 2 + twPotential σ uₗ uᵣ s (u r))
      (-c * deriv u t ^ 2) t
    exact (hkin.add hpot).congr_deriv (by ring)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuousOn_const.mul (ContinuousOn.pow
    (fun t ht ↦ (hsol t (uIcc_of_le hab ▸ ht)).2.continuousAt.continuousWithinAt)
    2)).intervalIntegrable, intervalIntegral.integral_const_mul]

/-- Forward positive invariance of `invariantDomainInterior` (and `invariantDomain`) along any
solution `u` of `u'' + c u' + φ(u) = 0` (`c ≥ 0`). -/
theorem invariantDomain_forward_invariant {σ : ℝ → ℝ} {U : Set ℝ} {uₗ vₗ uᵣ vᵣ u_s s c : ℝ}
    {u : ℝ → ℝ} {τ₀ : ℝ} (hU_open : IsOpen U) (hU_sub : Set.Icc uₗ u_s ⊆ U)
    (hσ : ContinuousOn σ U) (hlu : uₗ < uᵣ) (_hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hc : 0 ≤ c)
    (hsol : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u)
    (hinit : (u τ₀, deriv u τ₀) ∈ invariantDomainInterior σ uₗ uᵣ u_s s) :
    ∀ τ ≥ τ₀, (u τ, deriv u τ) ∈ invariantDomainInterior σ uₗ uᵣ u_s s ∧
      (u τ, deriv u τ) ∈ invariantDomain σ uₗ uᵣ u_s s := by
  have hur : uᵣ ∈ Set.Icc uₗ u_s := ⟨hlu.le, hoE.1.le⟩
  have hmem_Ioo : ∀ τ ≥ τ₀, u τ ∈ Set.Ioo uₗ u_s := fun τ hτ ↦ by
    by_contra hnot
    obtain ⟨τstar, hgt, hIcc, hbd⟩ := exit_time_mem_Ioo hsol.continuous hinit.1 hτ hnot
    have hsub := twEnergy_sub_eq_of_solOn_Icc hgt.le hU_open hU_sub hσ hur
      (hsol.on (Set.Icc τ₀ τstar)) hIcc
    have hint_nn : 0 ≤ ∫ t in τ₀..τstar, (deriv u t) ^ 2 :=
      intervalIntegral.integral_nonneg hgt.le fun _ _ ↦ sq_nonneg _
    have hΦ_star : twPotential σ uₗ uᵣ s (u τstar) = twPotential σ uₗ uᵣ s uₗ :=
      hbd.elim (· ▸ rfl) (· ▸ hoE.2.1)
    have hE_ge : twPotential σ uₗ uᵣ s uₗ ≤ twEnergy σ uₗ uᵣ s (u τstar) (deriv u τstar) := by
      rw [twEnergy_apply, hΦ_star]; linarith [sq_nonneg (deriv u τstar)]
    nlinarith [(mem_invariantDomainInterior_iff_twEnergy_lt.mp hinit).2]
  intro τ hτ
  have hsub := twEnergy_sub_eq_of_solOn_Icc hτ hU_open hU_sub hσ hur (hsol.on (Set.Icc τ₀ τ))
    (fun t ht ↦ Ioo_subset_Icc_self (hmem_Ioo t ht.1))
  have hint_nn : 0 ≤ ∫ t in τ₀..τ, (deriv u t) ^ 2 :=
    intervalIntegral.integral_nonneg hτ fun _ _ ↦ sq_nonneg _
  have hin : (u τ, deriv u τ) ∈ invariantDomainInterior σ uₗ uᵣ u_s s :=
    mem_invariantDomainInterior_iff_twEnergy_lt.mpr
      ⟨hmem_Ioo τ hτ, by nlinarith [(mem_invariantDomainInterior_iff_twEnergy_lt.mp hinit).2]⟩
  exact ⟨hin, invariantDomainInterior_subset_invariantDomain σ uₗ uᵣ u_s s hin⟩

end InvariantDomain

/-! ### 3. Construction, Global Confinement, LaSalle Convergence, and Uniqueness -/

section HeteroclinicODE

private lemma exists_seq_unit_mvt_deriv_zero {u : ℝ → ℝ} {L : ℝ} {a : ℕ → ℝ} {F : Filter ℝ}
    (hu : Differentiable ℝ u) (ha : Tendsto a atTop F)
    (ha1 : Tendsto (fun n ↦ a n + 1) atTop F) (hlim : Tendsto u F (𝓝 L)) :
    ∃ ξ : ℕ → ℝ, (∀ n, a n ≤ ξ n ∧ ξ n ≤ a n + 1) ∧
      Tendsto (fun n ↦ deriv u (ξ n)) atTop (𝓝 0) := by
  choose ξ hξ_mem hξ_d using fun n ↦ exists_deriv_eq_slope u (by linarith : a n < a n + 1)
    hu.continuous.continuousOn hu.differentiableOn
  exact ⟨ξ, fun n ↦ ⟨(hξ_mem n).1.le, (hξ_mem n).2.le⟩,
    by simpa [show ∀ n, a n + 1 - a n = 1 by intro; ring] using
      ((hlim.comp ha1).sub (hlim.comp ha)).congr fun n ↦ by simpa using (hξ_d n).symm⟩

private lemma eq_const_of_isDampedSecondOrderSolution {σ : ℝ → ℝ} {U : Set ℝ} {uₗ s c a : ℝ}
    {u : ℝ → ℝ} (hU_open : IsOpen U) (hσ : ContDiffOn ℝ 1 σ U) (ha : a ∈ U)
    (hfa : twForce σ uₗ s a = 0) (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u)
    {τ₀ : ℝ} (h0 : u τ₀ = a) (h1 : deriv u τ₀ = 0) : ∀ τ : ℝ, u τ = a := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, -c * p.2 - twForce σ uₗ s p.1)
  have hσ_p : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ σ p.1) (a, (0 : ℝ)) :=
    ContDiffAt.comp (a, (0 : ℝ)) (hσ.contDiffAt (hU_open.mem_nhds ha)) contDiffAt_fst
  obtain ⟨K, t, ht_mem, hF_lip⟩ := (contDiffAt_snd.prodMk ((contDiffAt_const.mul contDiffAt_snd).sub
    (((hσ_p.sub contDiffAt_const).sub
      (contDiffAt_const.mul (contDiffAt_fst.sub contDiffAt_const))).neg)) :
    ContDiffAt ℝ 1 F (a, 0)).exists_lipschitzOnWith
  let B : Set ℝ := {τ : ℝ | u τ = a ∧ deriv u τ = 0}
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]; intro τ₁ hτ₁
    have hγ_t : ∀ᶠ τ in 𝓝 τ₁, (u τ, deriv u τ) ∈ t :=
      (hu.continuous.prodMk hu.continuous_deriv).continuousAt.eventually
        (by simpa [hτ₁.1, hτ₁.2] using ht_mem)
    exact (ODE_solution_unique_of_eventually (v := fun _ ↦ F) (s := fun _ ↦ t)
      (Eventually.of_forall fun _ ↦ hF_lip)
      (hγ_t.mono fun τ hτ ↦ ⟨by simpa [F] using
        ((hu.hasDerivAt τ).hasFDerivAt.prodMk (hu.hasDerivAt_deriv τ).hasFDerivAt).hasDerivAt,
        hτ⟩)
      (Eventually.of_forall fun τ ↦ ⟨by
        have hF0 : F (a, 0) = 0 := by simp [F, hfa]
        rw [hF0]; exact hasDerivAt_const τ (a, (0 : ℝ)), mem_of_mem_nhds ht_mem⟩)
      (Prod.ext hτ₁.1 hτ₁.2)).mono fun τ hτ ↦ ⟨congrArg Prod.fst hτ, congrArg Prod.snd hτ⟩
  exact fun τ ↦ ((isClopen_iff.mp ⟨(isClosed_eq hu.continuous continuous_const).inter
    (isClosed_eq hu.continuous_deriv continuous_const), hB_open⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨τ₀, h0, h1⟩) ▸ Set.mem_univ τ).1

private lemma rescaledForce_properties {σ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Set.Icc uₗ u_s ⊆ U) (hσ : ContDiffOn ℝ 1 σ U)
    (hlu : uₗ < uᵣ) (hur : uᵣ < u_s) (hL : HasLaxTwoShockCond σ uₗ uᵣ s) :
    let L : ℝ := u_s - uₗ
    let f₀ : ℝ → ℝ := fun y ↦ twForce σ uₗ s (uₗ + L * y) / L
    let f : ℝ → ℝ := ODE.compactBistableExt f₀
    0 < L ∧ ContDiffOn ℝ 1 f₀ (Set.Icc 0 1) ∧ ContDiff ℝ 1 f ∧
      (∃ K : ℝ≥0, LipschitzWith K f) ∧ f 0 = 0 ∧ deriv f 0 < 0 := by
  intro L f₀ f; have hL_pos : 0 < L := sub_pos.mpr (hlu.trans hur)
  have hf₀_cd : ContDiffOn ℝ 1 f₀ (Set.Icc 0 1) := (((by rw [twForce_def]; exact
    ((hσ.sub contDiffOn_const).sub
      (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))).neg :
      ContDiffOn ℝ 1 (twForce σ uₗ s) U).comp
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn) fun y hy ↦ hU_sub
        ⟨by dsimp; nlinarith [hy.1, hL_pos.le],
          by dsimp [L]; nlinarith [hy.2, hL_pos.le]⟩).div_const L)
  have hσ_diff : DifferentiableAt ℝ σ uₗ := (hσ.differentiableOn one_ne_zero _
    (hU_sub (left_mem_Icc.mpr (hlu.le.trans hur.le)))).differentiableAt
    (hU_open.mem_nhds (hU_sub (left_mem_Icc.mpr (hlu.le.trans hur.le))))
  have hf₀_deriv : HasDerivAt f₀ (deriv (twForce σ uₗ s) uₗ) 0 := by
    have htw := (hasDerivAt_twForce (uₗ := uₗ) (s := s) hσ_diff.hasDerivAt).comp_of_eq 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul L).const_add uₗ :
        HasDerivAt (fun y : ℝ ↦ uₗ + L * y) L 0) (by ring)
    rw [← deriv_twForce hσ_diff] at htw
    exact (htw.div_const L).congr_deriv (by field_simp [hL_pos.ne'])
  refine ⟨hL_pos, hf₀_cd, ODE.contDiff_compactBistableExt hf₀_cd,
    ODE.exists_lipschitzWith_compactBistableExt hf₀_cd,
    by simp [f, f₀, ODE.compactBistableExt_eq_of_mem_Icc f₀ (left_mem_Icc.mpr zero_le_one),
      twForce_left], ?_⟩
  dsimp [f]; rw [ODE.deriv_compactBistableExt_of_mem_Icc hf₀_cd (left_mem_Icc.mpr zero_le_one),
    hf₀_deriv.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))]
  exact hL.deriv_twForce_left_neg

private lemma sol_from_rescaled {σ : ℝ → ℝ} {uₗ u_s s c : ℝ} (hL : uₗ < u_s) {y : ℝ → ℝ}
    (hf : ODE.IsDampedSecondOrderSolution
      (ODE.compactBistableExt fun z ↦ twForce σ uₗ s (uₗ + (u_s - uₗ) * z) / (u_s - uₗ)) c y)
    (hy_mem : ∀ τ, y τ ∈ Set.Icc (0 : ℝ) 1) :
    ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c (fun τ ↦ uₗ + (u_s - uₗ) * y τ) := by
  let L := u_s - uₗ; have hL_pos : 0 < L := sub_pos.mpr hL
  have hdu : deriv (fun τ ↦ uₗ + L * y τ) = fun τ ↦ L * deriv y τ := funext fun τ ↦
    ((((hf.hasDerivAt τ).const_mul L).const_add uₗ).congr_deriv (by ring)).deriv
  intro τ; refine ⟨by rw [hdu]; exact
    (((hf.hasDerivAt τ).const_mul L).const_add uₗ).congr_deriv (by ring), ?_⟩
  rw [hdu]; refine ((hf.hasDerivAt_deriv τ).const_mul L).congr_deriv ?_
  rw [ODE.compactBistableExt_eq_of_mem_Icc _ (hy_mem τ), mul_sub, ← mul_assoc,
    mul_div_cancel₀ _ hL_pos.ne']; ring

private lemma sol_to_rescaled {σ : ℝ → ℝ} {uₗ u_s s c : ℝ} (hL : uₗ < u_s) {u : ℝ → ℝ}
    (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u)
    (hu_mem : ∀ τ, u τ ∈ Set.Icc uₗ u_s) :
    ODE.IsDampedSecondOrderSolution
      (ODE.compactBistableExt fun z ↦ twForce σ uₗ s (uₗ + (u_s - uₗ) * z) / (u_s - uₗ))
      c (fun τ ↦ (u τ - uₗ) / (u_s - uₗ)) := by
  let L := u_s - uₗ; have hL_pos : 0 < L := sub_pos.mpr hL
  let y : ℝ → ℝ := fun τ ↦ (u τ - uₗ) / L
  have hdy : deriv y = fun τ ↦ deriv u τ / L := funext fun τ ↦
    (((hu.hasDerivAt τ).sub_const uₗ).div_const L).deriv
  intro τ; refine ⟨by rw [hdy]; exact ((hu.hasDerivAt τ).sub_const uₗ).div_const L, ?_⟩
  rw [hdy]; have hy_mem : y τ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr (hu_mem τ).1)
    hL_pos.le, (div_le_one hL_pos).mpr (by dsimp [L]; linarith [(hu_mem τ).2])⟩
  have hext : ODE.compactBistableExt (fun z ↦ twForce σ uₗ s (uₗ + L * z) / L) (y τ) =
      twForce σ uₗ s (u τ) / L := by
    rw [ODE.compactBistableExt_eq_of_mem_Icc _ hy_mem,
      show uₗ + L * y τ = u τ by dsimp [y]; field_simp [hL_pos.ne']; ring]
  exact ((hu.hasDerivAt_deriv τ).div_const L).congr_deriv (by rw [hext]; ring)

private lemma tendsto_deriv_zero_of_tendsto_of_energy {σ : ℝ → ℝ} {S : Set ℝ} {uₗ uᵣ s c : ℝ}
    {u : ℝ → ℝ} (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (huₗ : uₗ ∈ S) (huᵣ : uᵣ ∈ S)
    (hσ : ContinuousOn σ S) (hc : 0 ≤ c)
    (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u)
    (huS : ∀ τ, u τ ∈ S) (hbot : Tendsto u atBot (𝓝 uₗ)) (htop : Tendsto u atTop (𝓝 uᵣ)) :
    Tendsto (deriv u) atBot (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0) ∧
      Tendsto (fun τ ↦ twEnergy σ uₗ uᵣ s (u τ) (deriv u τ)) atBot
        (𝓝 (twPotential σ uₗ uᵣ s uₗ)) ∧
      Tendsto (fun τ ↦ twEnergy σ uₗ uᵣ s (u τ) (deriv u τ)) atTop (𝓝 0) := by
  let E : ℝ → ℝ := fun τ ↦ twEnergy σ uₗ uᵣ s (u τ) (deriv u τ)
  have hE_anti := twEnergy_antitone_of_nonneg_of_continuousOn hS_open hS_conv huᵣ hσ hc hu huS
  have hΦ_cont := continuous_twPotential_of_continuousOn (uₗ := uₗ) (s := s) hS_conv huᵣ hσ
  have ha1_bot : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1) + 1) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
  obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_seq_unit_mvt_deriv_zero hu.differentiable
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    ha1_bot hbot
  have hξ_bot := tendsto_atBot_mono (fun n ↦ (hξ_mem n).2) ha1_bot
  have hE_ξ : Tendsto (fun n ↦ E (ξ n)) atTop (𝓝 (twPotential σ uₗ uᵣ s uₗ)) := by
    simpa [E, twEnergy_apply] using ((hξ_d.pow 2).div_const 2).add
      (((hΦ_cont uₗ huₗ).continuousAt (hS_open.mem_nhds huₗ)).tendsto.comp (hbot.comp hξ_bot))
  have hE_bot : Tendsto E atBot (𝓝 (twPotential σ uₗ uᵣ s uₗ)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hE_ξ ε hε)
    refine eventually_atBot.mpr ⟨ξ N, fun τ hτ ↦ ?_⟩
    have hle2 := ge_of_tendsto hE_ξ ((hξ_bot.eventually (Iic_mem_atBot τ)).mono fun _ hn ↦
      hE_anti hn)
    have hdN := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hdN ⊢
    constructor <;> linarith [hE_anti hτ]
  obtain ⟨ζ, hζ_mem, hζ_d⟩ := exists_seq_unit_mvt_deriv_zero hu.differentiable
    tendsto_natCast_atTop_atTop
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))) htop
  have hζ_top := tendsto_atTop_mono (fun n ↦ (hζ_mem n).1) tendsto_natCast_atTop_atTop
  have hE_ζ : Tendsto (fun n ↦ E (ζ n)) atTop (𝓝 0) := by
    simpa [E, twEnergy_apply, twPotential_right σ uₗ uᵣ s] using ((hζ_d.pow 2).div_const 2).add
      (((hΦ_cont uᵣ huᵣ).continuousAt (hS_open.mem_nhds huᵣ)).tendsto.comp (htop.comp hζ_top))
  have hE_top : Tendsto E atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hE_ζ ε hε)
    refine eventually_atTop.mpr ⟨ζ N, fun τ hτ ↦ ?_⟩
    have h0 := le_of_tendsto hE_ζ ((hζ_top.eventually (Ici_mem_atTop τ)).mono fun n hn ↦ hE_anti hn)
    have h0N := le_of_tendsto hE_ζ
      ((hζ_top.eventually (Ici_mem_atTop (ζ N))).mono fun n hn ↦ hE_anti hn)
    have hdN := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg h0N] at hdN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith [hE_anti hτ]
  have hsq : ∀ τ, Real.sqrt (2 * (E τ - twPotential σ uₗ uᵣ s (u τ))) = |deriv u τ| := fun τ ↦ by
    rw [show 2 * (E τ - twPotential σ uₗ uᵣ s (u τ)) = (deriv u τ) ^ 2 by
      simp [E, twEnergy_apply]; ring, Real.sqrt_sq_eq_abs]
  refine ⟨?_, ?_, hE_bot, hE_top⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using (((hE_bot.sub (((hΦ_cont uₗ huₗ).continuousAt
      (hS_open.mem_nhds huₗ)).tendsto.comp hbot)).const_mul 2).sqrt).congr hsq
  · have hΦ_top : Tendsto (fun τ ↦ twPotential σ uₗ uᵣ s (u τ)) atTop (𝓝 0) := by
      have h1 := ((hΦ_cont uᵣ huᵣ).continuousAt (hS_open.mem_nhds huᵣ)).tendsto
      rw [twPotential_right σ uₗ uᵣ s] at h1; exact h1.comp htop
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using (((hE_top.sub hΦ_top).const_mul 2).sqrt).congr hsq

private lemma tendsto_deriv_deriv_zero {σ : ℝ → ℝ} {S : Set ℝ} {uₗ vₗ uᵣ vᵣ s c : ℝ}
    {u : ℝ → ℝ} (hS_open : IsOpen S) (huₗ : uₗ ∈ S) (huᵣ : uᵣ ∈ S) (hσ : ContinuousOn σ S)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u)
    (hbot : Tendsto u atBot (𝓝 uₗ)) (htop : Tendsto u atTop (𝓝 uᵣ))
    (hd_bot : Tendsto (deriv u) atBot (𝓝 0)) (hd_top : Tendsto (deriv u) atTop (𝓝 0)) :
    Tendsto (deriv (deriv u)) atBot (𝓝 0) ∧ Tendsto (deriv (deriv u)) atTop (𝓝 0) := by
  have hφ_cont := continuousOn_twForce (uₗ := uₗ) (s := s) hσ
  have hφ_bot := (by simpa [twForce_left] using ((hφ_cont uₗ huₗ).continuousAt
    (hS_open.mem_nhds huₗ)).tendsto : Tendsto (twForce σ uₗ s) (𝓝 uₗ) (𝓝 0)).comp hbot
  have hφ_top := (by simpa [twForce_right_of_rh hrh] using ((hφ_cont uᵣ huᵣ).continuousAt
    (hS_open.mem_nhds huᵣ)).tendsto : Tendsto (twForce σ uₗ s) (𝓝 uᵣ) (𝓝 0)).comp htop
  rw [show deriv (deriv u) = fun τ ↦ -c * deriv u τ - twForce σ uₗ s (u τ) from
    funext hu.deriv_deriv_eq]
  exact ⟨by simpa using ((tendsto_const_nhds (x := -c)).mul hd_bot).sub hφ_bot,
    by simpa using ((tendsto_const_nhds (x := -c)).mul hd_top).sub hφ_top⟩

/-- Any global solution of `u'' + c u' + φ(u) = 0` (`c > 0`) staying in an open convex `C¹`-domain
`S ⊇ [uₗ, u_s]` with `u(-∞) = uₗ` and `u(+∞) = uᵣ` remains strictly in `(uₗ, u_s)` and inside
`invariantDomainInterior` for all `τ`. -/
theorem range_mem_Ioo_of_isDampedSecondOrderSolution {σ : ℝ → ℝ} {S : Set ℝ}
    {uₗ vₗ uᵣ vᵣ u_s s c : ℝ} {u : ℝ → ℝ}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hS_sub : Set.Icc uₗ u_s ⊆ S)
    (hσ : ContDiffOn ℝ 1 σ S) (hlu : uₗ < uᵣ) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hc : 0 < c)
    (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u) (huS : ∀ τ, u τ ∈ S)
    (hbot : Tendsto u atBot (𝓝 uₗ)) (htop : Tendsto u atTop (𝓝 uᵣ)) :
    (∀ τ, u τ ∈ Set.Ioo uₗ u_s) ∧
      (∀ τ, twEnergy σ uₗ uᵣ s (u τ) (deriv u τ) < twPotential σ uₗ uᵣ s uₗ) ∧
      (∀ τ, (u τ, deriv u τ) ∈ invariantDomainInterior σ uₗ uᵣ u_s s) ∧
      Tendsto (deriv u) atBot (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0) ∧
      Tendsto (deriv (deriv u)) atBot (𝓝 0) ∧ Tendsto (deriv (deriv u)) atTop (𝓝 0) := by
  have hlu_s := hlu.trans hoE.1; have huₗ_mem : uₗ ∈ S := hS_sub (left_mem_Icc.mpr hlu_s.le)
  have huᵣ_mem : uᵣ ∈ S := hS_sub ⟨hlu.le, hoE.1.le⟩
  obtain ⟨hd_bot, hd_top, hE_bot, _⟩ := tendsto_deriv_zero_of_tendsto_of_energy hS_open hS_conv
    huₗ_mem huᵣ_mem hσ.continuousOn hc.le hu huS hbot htop
  obtain ⟨hdd_bot, hdd_top⟩ := tendsto_deriv_deriv_zero hS_open huₗ_mem huᵣ_mem hσ.continuousOn
    hrh hu hbot htop hd_bot hd_top
  let E : ℝ → ℝ := fun τ ↦ twEnergy σ uₗ uᵣ s (u τ) (deriv u τ)
  have hE_anti :=
    twEnergy_antitone_of_nonneg_of_continuousOn hS_open hS_conv huᵣ_mem hσ.continuousOn hc.le hu huS
  have hE_le : ∀ τ, E τ ≤ twPotential σ uₗ uᵣ s uₗ := fun τ ↦
    ge_of_tendsto hE_bot (eventually_le_atBot τ |>.mono fun t ht ↦ hE_anti ht)
  have hE_lt : ∀ τ, E τ < twPotential σ uₗ uᵣ s uₗ := fun τ ↦
    lt_of_le_of_ne (hE_le τ) fun heq ↦ by
      have hdu_zero : ∀ t < τ, deriv u t = 0 := fun t ht ↦ by
        have hsub :=
          twEnergy_sub_eq_of_continuousOn hS_open hS_conv huᵣ_mem hσ.continuousOn hu huS t τ
        change E τ - E t = _ at hsub
        rw [le_antisymm (hE_le t) (heq ▸ hE_anti ht.le), heq, sub_self] at hsub
        have hint0 : ∫ r in t..τ, (deriv u r) ^ 2 = 0 :=
          (mul_eq_zero.mp hsub.symm).resolve_left (neg_ne_zero.mpr hc.ne')
        by_contra hne
        have hint_pos : 0 < ∫ r in t..τ, (deriv u r) ^ 2 :=
          intervalIntegral.integral_pos ht (hu.continuous_deriv.continuousOn.pow 2)
            (fun _ _ ↦ sq_nonneg _) ⟨t, left_mem_Icc.mpr ht.le, sq_pos_of_ne_zero hne⟩
        linarith
      have hconst_pair : ∀ a b, a < b → b ≤ τ → u a = u b := fun a b hab hb ↦ by
        by_contra hne
        obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope u hab hu.continuous.continuousOn
          hu.differentiable.differentiableOn
        rw [hdu_zero ξ (hξ.2.trans_le hb)] at hs
        exact hne (sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right
          (sub_ne_zero.mpr hab.ne'))).symm
      have hu_left : u (τ - 1) = uₗ := tendsto_nhds_unique (tendsto_const_nhds.congr'
        (eventually_le_atBot (τ - 2) |>.mono fun t ht ↦
          (hconst_pair t (τ - 1) (by linarith) (by linarith)).symm)) hbot
      have hall := eq_const_of_isDampedSecondOrderSolution hS_open hσ huₗ_mem (twForce_left σ uₗ s)
        hu hu_left (hdu_zero (τ - 1) (by linarith))
      linarith [tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hall t).symm) htop]
  have hmem_Ioo : ∀ τ, u τ ∈ Set.Ioo uₗ u_s := fun τ ↦ by
    obtain ⟨T, hT⟩ := (htop.eventually (Ioo_mem_nhds hlu hoE.1)).exists; by_contra hnot
    rcases le_or_gt (u τ) uₗ with h1 | h1
    · obtain ⟨τ₁, _, hτ₁⟩ := intermediate_value_uIcc hu.continuous.continuousOn
        ⟨min_le_iff.mpr (Or.inl h1), le_max_iff.mpr (Or.inr hT.1.le)⟩
      have hE1 := hE_lt τ₁; dsimp [E] at hE1; rw [twEnergy_apply, hτ₁] at hE1
      linarith [sq_nonneg (deriv u τ₁)]
    · obtain ⟨τ₁, _, hτ₁⟩ := intermediate_value_uIcc hu.continuous.continuousOn
        ⟨min_le_iff.mpr (Or.inr hT.2.le), le_max_iff.mpr (Or.inl (not_lt.mp fun hlt ↦
          hnot ⟨h1, hlt⟩))⟩
      have hE1 := hE_lt τ₁; dsimp [E] at hE1; rw [twEnergy_apply, hτ₁, hoE.2.1] at hE1
      linarith [sq_nonneg (deriv u τ₁)]
  exact ⟨hmem_Ioo, hE_lt, fun τ ↦ mem_invariantDomainInterior_iff_twEnergy_lt.mpr
    ⟨hmem_Ioo τ, hE_lt τ⟩, hd_bot, hd_top, hdd_bot, hdd_top⟩

private lemma isUnstableSaddleBranch_of_ode_in_Ioo {σ : ℝ → ℝ} {uₗ uᵣ u_s s c : ℝ}
    {u : ℝ → ℝ} (hlu : uₗ < uᵣ) (hur : uᵣ < u_s) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hc : 0 < c) (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u)
    (hu_mem : ∀ τ, u τ ∈ Set.Ioo uₗ u_s)
    (hbot : Tendsto u atBot (𝓝 uₗ)) (hdu_bot : Tendsto (deriv u) atBot (𝓝 0)) :
    ODE.IsUnstableSaddleBranch
      (ODE.compactBistableExt fun z ↦ twForce σ uₗ s (uₗ + (u_s - uₗ) * z) / (u_s - uₗ))
      c (fun τ ↦ (u τ - uₗ) / (u_s - uₗ)) := by
  let L : ℝ := u_s - uₗ; have hL_pos : 0 < L := sub_pos.mpr (hlu.trans hur)
  let y : ℝ → ℝ := fun τ ↦ (u τ - uₗ) / L
  have hdy : deriv y = fun τ ↦ deriv u τ / L := funext fun τ ↦
    (((hu.hasDerivAt τ).sub_const uₗ).div_const L).deriv
  obtain ⟨τ₁, hτ₁_le⟩ := eventually_atBot.mp (hbot.eventually (Iio_mem_nhds hlu))
  let g : ℝ → ℝ := fun τ ↦ Real.exp (c * τ) * deriv u τ
  have hg_strict : StrictMonoOn g (Set.Iic τ₁) := strictMonoOn_of_deriv_pos (convex_Iic τ₁)
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul hu.continuous_deriv).continuousOn fun τ hτ ↦ by
    have hd : HasDerivAt g (Real.exp (c * τ) * (-twForce σ uₗ s (u τ))) τ :=
      (((by simpa [mul_comm] using ((hasDerivAt_id τ).const_mul c).exp :
        HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * τ)) τ)).mul
        (hu.hasDerivAt_deriv τ)).congr_deriv (by ring)
    rw [hd.deriv]; exact mul_pos (Real.exp_pos _)
      (neg_pos.mpr (hsE.twForce_neg_of_mem_Ioo ⟨(hu_mem τ).1, hτ₁_le τ (interior_subset hτ)⟩))
  have hg_lim : Tendsto g atBot (𝓝 0) := by
    simpa [g] using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)).mul hdu_bot
  refine ⟨sol_to_rescaled (hlu.trans hur) hu (fun τ ↦ Ioo_subset_Icc_self (hu_mem τ)),
    by simpa [y] using (hbot.sub (tendsto_const_nhds (x := uₗ))).div_const L,
    by rw [hdy]; simpa using hdu_bot.div_const L, τ₁,
    fun τ hτ ↦ ⟨div_pos (sub_pos.mpr (hu_mem τ).1) hL_pos, ?_⟩⟩
  have hpos_g : 0 < g τ := by
    by_contra hle
    linarith [hg_strict (by simp [Set.mem_Iic]; linarith) hτ (by linarith : τ - 1 < τ),
      le_of_tendsto hg_lim (eventually_le_atBot (τ - 1) |>.mono fun t ht ↦ hg_strict.monotoneOn
        (by simp [Set.mem_Iic]; linarith) (by simp [Set.mem_Iic]; linarith) ht), not_lt.mp hle]
  rw [hdy]; exact div_pos (pos_of_mul_pos_right hpos_g (Real.exp_pos _).le) hL_pos

private lemma rescaled_branch_mem_Ioo {σ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s s c : ℝ}
    {y : ℝ → ℝ} (hU_open : IsOpen U) (hU_sub : Set.Icc uₗ u_s ⊆ U) (hσ : ContDiffOn ℝ 1 σ U)
    (hlu : uₗ < uᵣ) (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hc : 0 < c)
    (hf₀_cd : ContDiffOn ℝ 1 (fun z ↦ twForce σ uₗ s (uₗ + (u_s - uₗ) * z) / (u_s - uₗ))
      (Set.Icc 0 1))
    (hy_branch : ODE.IsUnstableSaddleBranch
      (ODE.compactBistableExt fun z ↦ twForce σ uₗ s (uₗ + (u_s - uₗ) * z) / (u_s - uₗ)) c y) :
    let L := u_s - uₗ; let u := fun τ ↦ uₗ + L * y τ
    (∀ τ, y τ ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ τ, twEnergy σ uₗ uᵣ s (u τ) (deriv u τ) < twPotential σ uₗ uᵣ s uₗ) := by
  intro L u; have hL_pos : 0 < L := sub_pos.mpr (hlu.trans hoE.1)
  let f₀ : ℝ → ℝ := fun z ↦ twForce σ uₗ s (uₗ + L * z) / L
  let f : ℝ → ℝ := ODE.compactBistableExt f₀
  have hf_cont : Continuous f := (ODE.contDiff_compactBistableExt hf₀_cd).continuous
  have hE_neg := ODE.dampedMechanicalEnergy_lt_zero_of_isUnstableSaddleBranch hf_cont hc hy_branch
  have hd_pot : ∀ z ∈ Set.Icc (0 : ℝ) 1, ODE.dampedPotential f z =
      (twPotential σ uₗ uᵣ s (uₗ + L * z) - twPotential σ uₗ uᵣ s uₗ) / L ^ 2 := fun z hz ↦ by
    have hder : ∀ r ∈ uIcc (0 : ℝ) z, HasDerivAt (fun x ↦
        (twPotential σ uₗ uᵣ s (uₗ + L * x) - twPotential σ uₗ uᵣ s uₗ) / L ^ 2) (f r) r :=
      fun r hr ↦ by
        rw [uIcc_of_le hz.1] at hr; have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hz.2⟩
        have hu_icc : uₗ + L * r ∈ Set.Icc uₗ u_s :=
          ⟨by nlinarith [hr_icc.1], by dsimp [L]; nlinarith [hr_icc.2]⟩
        have hpot := hasDerivAt_twPotential_of_continuousOn (uₗ := uₗ) (uᵣ := uᵣ) (s := s) hU_open
          (hU_sub hu_icc) hσ.continuousOn
          ((hσ.continuousOn.mono hU_sub).mono (uIcc_subset_Icc hu_icc ⟨hlu.le, hoE.1.le⟩))
        refine (((hpot.comp r (by simpa using ((hasDerivAt_id r).const_mul L).const_add uₗ :
          HasDerivAt (fun x ↦ uₗ + L * x) L r)).sub_const _).div_const (L ^ 2)).congr_deriv ?_
        dsimp [f]; rw [ODE.compactBistableExt_eq_of_mem_Icc f₀ hr_icc]
        dsimp [f₀]; field_simp [hL_pos.ne']
    rw [ODE.dampedPotential_def]; dsimp only
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hf_cont.intervalIntegrable 0 z)]; simp
  obtain ⟨τ₀, hτ₀⟩ := hy_branch.exists_pos_tail
  obtain ⟨τ₁, hτ₁⟩ :=
    eventually_atBot.mp (hy_branch.tendsto_atBot.eventually (Iio_mem_nhds zero_lt_one))
  let τs := min τ₀ τ₁
  have hy_tail : ∀ τ ≤ τs, y τ ∈ Set.Ioo (0 : ℝ) 1 := fun τ hτ ↦
    ⟨(hτ₀ τ (hτ.trans (min_le_left _ _))).1, hτ₁ τ (hτ.trans (min_le_right _ _))⟩
  have hy_all : ∀ τ, y τ ∈ Set.Ioo (0 : ℝ) 1 := fun τ ↦ (le_or_gt τ τs).elim (hy_tail τ)
    fun hgt ↦ by
      by_contra hnot
      obtain ⟨τstar, _, _, hbd⟩ :=
        exit_time_mem_Ioo hy_branch.sol.continuous (hy_tail τs le_rfl) hgt.le hnot
      have hpot0 : ODE.dampedPotential f (y τstar) = 0 := hbd.elim (· ▸ ODE.dampedPotential_zero f)
        fun h ↦ by rw [h, hd_pot 1 (right_mem_Icc.mpr zero_le_one),
          show uₗ + L * 1 = u_s by dsimp [L]; ring, hoE.2.1, sub_self, zero_div]
      exact (by rw [ODE.dampedMechanicalEnergy_def, hpot0, add_zero]; positivity :
        0 ≤ ODE.dampedMechanicalEnergy f (y τstar) (deriv y τstar)).not_gt (hE_neg τstar)
  refine ⟨hy_all, fun τ ↦ ?_⟩
  have hdu : deriv u τ = L * deriv y τ := (by simpa [u] using
    ((hy_branch.sol.hasDerivAt τ).const_mul L).const_add uₗ :
      HasDerivAt u (L * deriv y τ) τ).deriv
  have heq : twEnergy σ uₗ uᵣ s (u τ) (deriv u τ) - twPotential σ uₗ uᵣ s uₗ =
      L ^ 2 * ODE.dampedMechanicalEnergy f (y τ) (deriv y τ) := by
    rw [twEnergy_apply, hdu, ODE.dampedMechanicalEnergy_def,
      hd_pot (y τ) (Ioo_subset_Icc_self (hy_all τ))]
    dsimp [u]; field_simp [hL_pos.ne']; ring
  nlinarith [hE_neg τ, sq_pos_of_pos hL_pos]

/-- **Existence and uniqueness up to horizontal shifts for the traveling-wave ODE**
`u'' + c u' + φ(u) = 0` (`c > 0`) connecting `uₗ` at `-∞` to `uᵣ` at `+∞` inside `(uₗ, u_s)`. -/
theorem exists_unique_heteroclinic_ode_twoShock {σ : ℝ → ℝ} {U : Set ℝ} {uₗ vₗ uᵣ vᵣ u_s s c : ℝ}
    (hU_open : IsOpen U) (hU_sub : Set.Icc uₗ u_s ⊆ U) (hσ : ContDiffOn ℝ 1 σ U)
    (hlu : uₗ < uᵣ) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hc : 0 < c) :
    ∃ u : ℝ → ℝ, ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u ∧
      (∀ τ, u τ ∈ Set.Ioo uₗ u_s) ∧ Tendsto u atBot (𝓝 uₗ) ∧ Tendsto u atTop (𝓝 uᵣ) ∧
      Tendsto (deriv u) atBot (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0) ∧
      Tendsto (deriv (deriv u)) atBot (𝓝 0) ∧ Tendsto (deriv (deriv u)) atTop (𝓝 0) ∧
      ∀ w : ℝ → ℝ, ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c w →
        (∀ τ, w τ ∈ Set.Icc uₗ u_s) → Tendsto w atBot (𝓝 uₗ) → Tendsto w atTop (𝓝 uᵣ) →
        ∃! τ₀ : ℝ, ∀ τ, w τ = u (τ + τ₀) := by
  have hur : uᵣ < u_s := hoE.1; have hlu_s : uₗ < u_s := hlu.trans hur
  obtain ⟨δ, _, hIoo⟩ := exists_Ioo_subset_open_of_Icc hU_open hU_sub hlu_s.le
  let S : Set ℝ := Set.Ioo (uₗ - δ) (u_s + δ); have hσS : ContDiffOn ℝ 1 σ S := hσ.mono hIoo
  have hS_sub : Set.Icc uₗ u_s ⊆ S := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let L : ℝ := u_s - uₗ
  obtain ⟨hL_pos, hf₀_cd, hf_cd, ⟨K, hf_lip⟩, hf0, hfd0⟩ :=
    rescaledForce_properties hU_open hU_sub hσ hlu hur hL
  obtain ⟨y, hy_branch⟩ := ODE.exists_isUnstableSaddleBranch_of_deriv_neg hf_cd hf_lip hf0 hfd0 c
  let u : ℝ → ℝ := fun τ ↦ uₗ + L * y τ
  have hu_bot : Tendsto u atBot (𝓝 uₗ) := by
    simpa [u] using
      tendsto_const_nhds.add ((tendsto_const_nhds (x := L)).mul hy_branch.tendsto_atBot)
  have hdu_bot : Tendsto (deriv u) atBot (𝓝 0) := by
    rw [show deriv u = fun τ ↦ L * deriv y τ from funext fun τ ↦
      (by simpa [u] using ((hy_branch.sol.hasDerivAt τ).const_mul L).const_add uₗ :
        HasDerivAt u (L * deriv y τ) τ).deriv]
    simpa using (tendsto_const_nhds (x := L)).mul hy_branch.tendsto_deriv_atBot
  obtain ⟨hy_all_Ioo, hE_all_lt⟩ := rescaled_branch_mem_Ioo hU_open hU_sub hσ hlu hoE hc hf₀_cd
    hy_branch
  have hu_all_Ioo : ∀ τ, u τ ∈ Set.Ioo uₗ u_s := fun τ ↦
    ⟨by dsimp [u]; nlinarith [(hy_all_Ioo τ).1], by dsimp [u, L]; nlinarith [(hy_all_Ioo τ).2]⟩
  have hu_sol : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u :=
    sol_from_rescaled hlu_s hy_branch.sol (fun τ ↦ Ioo_subset_Icc_self (hy_all_Ioo τ))
  let π : ℝ → ℝ := fun z ↦ (Set.projIcc uₗ u_s hlu_s.le z : ℝ)
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, -c * p.2 - twForce σ uₗ s (π p.1))
  let V : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2 / 2 + twPotential σ uₗ uᵣ s (π p.1)
  let W : ℝ × ℝ → ℝ := fun p ↦ c * p.2 ^ 2; let x : ℝ → ℝ × ℝ := fun τ ↦ (u τ, deriv u τ)
  have hπ_cont : Continuous π := continuous_subtype_val.comp continuous_projIcc
  have hπ_mem : ∀ z, π z ∈ Set.Icc uₗ u_s := fun z ↦ (Set.projIcc uₗ u_s hlu_s.le z).2
  have hπ_id : ∀ z ∈ Set.Ioo uₗ u_s, π z = z := fun _ hz ↦ by
    simp [π, Set.projIcc_of_mem hlu_s.le (Ioo_subset_Icc_self hz)]
  have hπ_Ioo : ∀ z, twPotential σ uₗ uᵣ s (π z) < twPotential σ uₗ uᵣ s uₗ →
      z ∈ Set.Ioo uₗ u_s := fun z hz ↦ by
    by_contra hnot; rcases le_or_gt z uₗ with h1 | h1
    · rw [show π z = uₗ by simp [π, Set.projIcc_of_le_left hlu_s.le h1]] at hz; exact lt_irrefl _ hz
    · rw [show π z = u_s by simp [π, Set.projIcc_of_right_le hlu_s.le
        (not_lt.mp fun hlt ↦ hnot ⟨h1, hlt⟩)], hoE.2.1] at hz; exact lt_irrefl _ hz
  have hV_eq : ∀ τ, V (x τ) = twEnergy σ uₗ uᵣ s (u τ) (deriv u τ) := fun τ ↦ by
    simp [V, x, hπ_id _ (hu_all_Ioo τ), twEnergy_apply]
  have hV0_lt : V (x 0) < twPotential σ uₗ uᵣ s uₗ := by rw [hV_eq 0]; exact hE_all_lt 0
  have hbdd : Bornology.IsBounded {p : ℝ × ℝ | V p ≤ V (x 0)} :=
    (isCompact_invariantDomain (s := s) ⟨hlu.le, hur.le⟩
      (hσ.continuousOn.mono hU_sub)).isBounded.subset fun p (hp : V p ≤ V (x 0)) ↦ by
        dsimp [V] at hp hV0_lt; have hp_Ioo := hπ_Ioo p.1 (by linarith [sq_nonneg p.2, hV0_lt])
        rw [mem_invariantDomain_iff_twEnergy_le, twEnergy_apply]
        rw [hπ_id p.1 hp_Ioo] at hp; exact ⟨Ioo_subset_Icc_self hp_Ioo, by linarith [hV0_lt]⟩
  have hinv : ∀ z : ℝ → ℝ × ℝ, (∀ t ≥ 0, HasDerivAt z (F (z t)) t) →
      (∀ t ≥ 0, z t ∈ {p : ℝ × ℝ | V p ≤ V (x 0) ∧ W p = 0}) → ∀ t ≥ 0, z t = (uᵣ, 0) := by
    intro z hz_d hz_in t ht
    have hz2 : ∀ r ≥ 0, (z r).2 = 0 := fun r hr ↦
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (hz_in r hr).2).resolve_left hc.ne')
    have hz_Ioo : ∀ r ≥ 0, (z r).1 ∈ Set.Ioo uₗ u_s := fun r hr ↦ hπ_Ioo (z r).1 (by
      have hle := (hz_in r hr).1; dsimp [V] at hle hV0_lt; linarith [sq_nonneg (z r).2, hV0_lt])
    have hz1_pos : ∀ r > 0, (z r).1 = uᵣ := fun r hr ↦ by
      have hF0 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
        (hz_d r hr.le)).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.mono (Ioi_mem_nhds hr) fun q hq ↦ hz2 q hq.le))
      exact (twForce_eq_zero_iff_of_mem_Ioo hrh hsE hoE (hz_Ioo r hr.le)).mp
        (by dsimp [F] at hF0; rw [hz2 r hr.le, hπ_id _ (hz_Ioo r hr.le)] at hF0; linarith)
    refine Prod.ext ((eq_or_lt_of_le ht).elim (fun h0 ↦ h0 ▸ tendsto_nhds_unique
      ((continuous_fst.continuousAt.comp (hz_d 0 le_rfl).continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun q hq ↦ (hz1_pos q hq).symm)))
      (hz1_pos t)) (hz2 t ht)
  have hlim_pair := ODE.tendsto_of_lasalle_of_isBounded (V := V) (W := W) (x := x)
    (continuous_snd.prodMk ((continuous_const.mul continuous_snd).sub ((continuousOn_twForce
      (uₗ := uₗ) (s := s) (hσ.continuousOn.mono hU_sub)).comp_continuous
      (hπ_cont.comp continuous_fst) fun p ↦ hπ_mem p.1)))
    (fun τ _ ↦ by simpa [x, F, hπ_id _ (hu_all_Ioo τ)] using
      ((hu_sol.hasDerivAt τ).hasFDerivAt.prodMk (hu_sol.hasDerivAt_deriv τ).hasFDerivAt).hasDerivAt)
    (((continuous_snd.pow 2).div_const 2).add ((continuous_twPotential_of_continuousOn
      (convex_Icc uₗ u_s) ⟨hlu.le, hur.le⟩ (hσ.continuousOn.mono hU_sub)).comp_continuous
      (hπ_cont.comp continuous_fst) fun p ↦ hπ_mem p.1))
    hbdd (continuous_const.mul (continuous_snd.pow 2))
    (fun p ↦ mul_nonneg hc.le (sq_nonneg p.2)) (fun τ _ ↦ by
      rw [show (V ∘ x) = fun t ↦ twEnergy σ uₗ uᵣ s (u t) (deriv u t) from funext hV_eq]
      simpa [W, x, Function.comp_def] using (hasDerivAt_twEnergy_along_sol_of_continuousOn
        (uᵣ := uᵣ) isOpen_Ioo (hS_sub (Ioo_subset_Icc_self (hu_all_Ioo τ))) hσS.continuousOn
        (hσS.continuousOn.mono ((convex_Ioo _ _).ordConnected.uIcc_subset
          (hS_sub (Ioo_subset_Icc_self (hu_all_Ioo τ))) (hS_sub ⟨hlu.le, hur.le⟩)))
        hu_sol).hasDerivWithinAt) (fun _ _ ↦ le_rfl) hinv
  have hu_top : Tendsto u atTop (𝓝 uᵣ) := by
    simpa [x, Function.comp_def] using (continuous_fst.tendsto (uᵣ, (0 : ℝ))).comp hlim_pair
  have hdu_top : Tendsto (deriv u) atTop (𝓝 0) := by
    simpa [x, Function.comp_def] using (continuous_snd.tendsto (uᵣ, (0 : ℝ))).comp hlim_pair
  obtain ⟨hddu_bot, hddu_top⟩ := tendsto_deriv_deriv_zero isOpen_Ioo
    (hS_sub (left_mem_Icc.mpr hlu_s.le)) (hS_sub ⟨hlu.le, hur.le⟩) hσS.continuousOn hrh hu_sol
    hu_bot hu_top hdu_bot hdu_top
  refine ⟨u, hu_sol, hu_all_Ioo, hu_bot, hu_top, hdu_bot, hdu_top, hddu_bot, hddu_top, ?_⟩
  intro w hw_sol hw_icc hw_bot hw_top
  obtain ⟨hw_Ioo, _, _, hdw_bot, _, _, _⟩ := range_mem_Ioo_of_isDampedSecondOrderSolution isOpen_Ioo
    (convex_Ioo _ _) hS_sub hσS hlu hrh hoE hc hw_sol (fun τ ↦ hS_sub (hw_icc τ)) hw_bot hw_top
  obtain ⟨τ₀, hτ₀, huniq⟩ := ODE.exists_unique_shift_of_isUnstableSaddleBranch_of_deriv_neg
    hf_cd hf_lip hf0 hfd0
    (isUnstableSaddleBranch_of_ode_in_Ioo hlu hur hsE hc hu_sol hu_all_Ioo hu_bot hdu_bot)
    (isUnstableSaddleBranch_of_ode_in_Ioo hlu hur hsE hc hw_sol hw_Ioo hw_bot hdw_bot)
  exact ⟨τ₀, fun τ ↦ by
      have h1 : w τ - uₗ = u (τ + τ₀) - uₗ := (div_left_inj₀ hL_pos.ne').mp (hτ₀ τ)
      linarith,
    fun τ₀' hτ₀' ↦ huniq τ₀' fun τ ↦ by rw [hτ₀' τ]⟩

end HeteroclinicODE

/-! ### 4. Existence and Uniqueness of Elasticity Traveling Waves (2-Shock and 1-Shock) -/

section TravelingWaves

/-- **Existence and uniqueness up to horizontal translations of 2-shock traveling waves** for
`\eqref{EDD}` on an open convex `C¹`-domain `U ⊇ [uₗ, u_s]`. -/
theorem exists_unique_travelingWave_twoShock_of_mem {σ : ℝ → ℝ} {U : Set ℝ}
    {ε δ s uₗ vₗ uᵣ vᵣ u_s : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Set.Icc uₗ u_s ⊆ U)
    (hσ : ContDiffOn ℝ 1 σ U)
    (hε : 0 < ε) (hδ : 0 < δ) (hlu : uₗ < uᵣ) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) :
    ∃ u v : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v ∧
      (∀ τ, u τ ∈ Set.Ioo uₗ u_s) ∧ (∀ τ, v τ = vₗ - s * (u τ - uₗ)) ∧
      ∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' → Set.range u' ⊆ U →
        ∃! τ₀ : ℝ, ∀ τ, u' τ = u (τ + τ₀) ∧ v' τ = v (τ + τ₀) := by
  have hc : 0 < s * ε / Real.sqrt δ := div_pos (mul_pos hL.1 hε) (Real.sqrt_pos.mpr hδ)
  obtain ⟨u, hu_sol, hu_Ioo, hu_bot, hu_top, hdu_bot, hdu_top, hddu_bot, hddu_top, huniq_ode⟩ :=
    exists_unique_heteroclinic_ode_twoShock hU_open hU_sub hσ hlu hrh hL hsE hoE hc
  refine ⟨u, fun τ ↦ vₗ - s * (u τ - uₗ), isElasticityTravelingWave_of_ode hε hδ hu_sol hu_bot
    hu_top hdu_bot hdu_top hddu_bot hddu_top (fun _ ↦ rfl) hrh hU_open
    (by rintro _ ⟨τ, rfl⟩; exact hU_sub (Ioo_subset_Icc_self (hu_Ioo τ))) hσ,
    hu_Ioo, fun _ ↦ rfl, fun u' v' htw' hu'_range ↦ ?_⟩
  obtain ⟨hv'_rel, _, hu'_ode⟩ := ode_of_isElasticityTravelingWave htw'
    (hσ.continuousOn.continuousAt (hU_open.mem_nhds
      (hU_sub (left_mem_Icc.mpr (hlu.trans hoE.1).le))))
    (hσ.continuousOn.continuousAt (hU_open.mem_nhds (hU_sub ⟨hlu.le, hoE.1.le⟩)))
  rcases htw' with ⟨_, _, _, hu'_bot, hu'_top, _⟩
  obtain ⟨hu'_Ioo, _⟩ := range_mem_Ioo_of_isDampedSecondOrderSolution hU_open hU_conv hU_sub hσ
    hlu hrh hoE hc hu'_ode (fun τ ↦ hu'_range ⟨τ, rfl⟩) hu'_bot hu'_top
  obtain ⟨τ₀, hτ₀, huniq⟩ := huniq_ode u' hu'_ode
    (fun τ ↦ Ioo_subset_Icc_self (hu'_Ioo τ)) hu'_bot hu'_top
  exact ⟨τ₀, fun τ ↦ ⟨hτ₀ τ, by rw [hv'_rel τ, hτ₀ τ]⟩,
    fun τ₀' hτ₀' ↦ huniq τ₀' fun τ ↦ (hτ₀' τ).1⟩

/-- **Theorem 1 (`thm:existence`, global `C¹(ℝ)` 2-shock case)**. -/
theorem exists_unique_travelingWave_twoShock {σ : ℝ → ℝ} {ε δ s uₗ vₗ uᵣ vᵣ u_s : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hε : 0 < ε) (hδ : 0 < δ) (hlu : uₗ < uᵣ)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hL : HasLaxTwoShockCond σ uₗ uᵣ s)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) :
    ∃ u v : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v ∧
      (∀ τ, u τ ∈ Set.Ioo uₗ u_s) ∧ (∀ τ, v τ = vₗ - s * (u τ - uₗ)) ∧
      ∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' →
        ∃! τ₀ : ℝ, ∀ τ, u' τ = u (τ + τ₀) ∧ v' τ = v (τ + τ₀) := by
  obtain ⟨u, v, htw, hu_Ioo, hv_rel, huniq⟩ :=
    exists_unique_travelingWave_twoShock_of_mem isOpen_univ convex_univ (subset_univ _)
      hσ.contDiffOn hε hδ hlu hrh hL hsE hoE
  exact ⟨u, v, htw, hu_Ioo, hv_rel, fun u' v' htw' ↦ huniq u' v' htw' (subset_univ _)⟩

private lemma twForce_reflect_eq_of_rh {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (x : ℝ) :
    twForce σ uᵣ (-s) x = twForce σ uₗ s x := by
  rw [twForce_eq_sub_right_of_rh hrh]; simp [twForce_apply]

private lemma isDampedSecondOrderSolution_neg_time_iff {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s c : ℝ}
    {u : ℝ → ℝ} (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) :
    ODE.IsDampedSecondOrderSolution (twForce σ uᵣ (-s)) (-c) (fun τ ↦ u (-τ)) ↔
      ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u := by
  have mp : ∀ (g₁ g₂ : ℝ → ℝ) (d : ℝ) (w : ℝ → ℝ), (∀ x, g₁ x = g₂ x) →
      ODE.IsDampedSecondOrderSolution g₂ d w →
      ODE.IsDampedSecondOrderSolution g₁ (-d) (fun τ ↦ w (-τ)) := fun g₁ g₂ d w hg hw ↦ by
    have hd : ∀ τ, HasDerivAt (fun t ↦ w (-t)) (-deriv w (-τ)) τ := fun τ ↦ by
      simpa [Function.comp_def] using (hw.hasDerivAt (-τ)).comp τ (hasDerivAt_id τ).neg
    have hdeq : deriv (fun t ↦ w (-t)) = fun t ↦ -deriv w (-t) := funext fun τ ↦ (hd τ).deriv
    intro τ; refine ⟨by rw [hdeq]; exact hd τ, ?_⟩; rw [hdeq]
    refine (((hw.hasDerivAt_deriv (-τ)).comp τ (hasDerivAt_id τ).neg).neg).congr_deriv ?_
    rw [hg]; ring
  refine ⟨fun h ↦ ?_, mp _ _ _ u (twForce_reflect_eq_of_rh hrh)⟩
  simpa [neg_neg] using mp _ _ _ (fun τ ↦ u (-τ)) (fun x ↦ (twForce_reflect_eq_of_rh hrh x).symm) h

private lemma travelingWave_neg_time_of_ode {σ : ℝ → ℝ} {U : Set ℝ}
    {ε δ s₁ v₁ u₁ v₂ u₂ : ℝ} {w : ℝ → ℝ} (hU_open : IsOpen U) (hσ : ContDiffOn ℝ 1 σ U)
    (hε : 0 < ε) (hδ : 0 < δ) (hrh : IsRankineHugoniot σ u₁ v₁ u₂ v₂ s₁)
    (hw_ode : ODE.IsDampedSecondOrderSolution (twForce σ u₂ (-s₁)) (-s₁ * ε / Real.sqrt δ) w)
    (hw_bot : Tendsto w atBot (𝓝 u₂)) (hw_top : Tendsto w atTop (𝓝 u₁))
    (hdw_bot : Tendsto (deriv w) atBot (𝓝 0)) (hdw_top : Tendsto (deriv w) atTop (𝓝 0))
    (hddw_bot : Tendsto (deriv (deriv w)) atBot (𝓝 0))
    (hddw_top : Tendsto (deriv (deriv w)) atTop (𝓝 0)) (hw_range : Set.range w ⊆ U) :
    ODE.IsDampedSecondOrderSolution (twForce σ u₁ s₁) (s₁ * ε / Real.sqrt δ) (fun τ ↦ w (-τ)) ∧
      IsElasticityTravelingWave σ ε δ s₁ u₁ v₁ u₂ v₂ (fun τ ↦ w (-τ))
        (fun τ ↦ v₁ - s₁ * (w (-τ) - u₁)) := by
  let u := fun τ ↦ w (-τ)
  have hu_ode : ODE.IsDampedSecondOrderSolution (twForce σ u₁ s₁) (s₁ * ε / Real.sqrt δ) u :=
    (isDampedSecondOrderSolution_neg_time_iff hrh (u := u)).mp
      (by simpa [u, neg_mul, neg_div] using hw_ode)
  have hd_eq : deriv u = fun τ ↦ -deriv w (-τ) := funext fun τ ↦ by
    simpa [u, Function.comp_def] using ((hw_ode.hasDerivAt (-τ)).comp τ (hasDerivAt_id τ).neg).deriv
  have hdd_eq : deriv (deriv u) = fun τ ↦ deriv (deriv w) (-τ) := funext fun τ ↦ by
    rw [hd_eq]; simpa [Function.comp_def] using
      (((hw_ode.differentiable_deriv (-τ)).hasDerivAt.comp τ (hasDerivAt_id τ).neg).neg).deriv
  exact ⟨hu_ode, isElasticityTravelingWave_of_ode hε hδ hu_ode
    (hw_top.comp tendsto_neg_atBot_atTop) (hw_bot.comp tendsto_neg_atTop_atBot)
    (by rw [hd_eq]; simpa using (hdw_top.comp tendsto_neg_atBot_atTop).neg)
    (by rw [hd_eq]; simpa using (hdw_bot.comp tendsto_neg_atTop_atBot).neg)
    (by rw [hdd_eq]; exact hddw_top.comp tendsto_neg_atBot_atTop)
    (by rw [hdd_eq]; exact hddw_bot.comp tendsto_neg_atTop_atBot)
    (fun _ ↦ rfl) hrh hU_open (by rintro _ ⟨τ, rfl⟩; exact hw_range ⟨-τ, rfl⟩) hσ⟩

private lemma tendsto_deriv_of_affine_vel {u v : ℝ → ℝ} {v₀ a u₀ : ℝ}
    (ha : a ≠ 0) (hu : Differentiable ℝ u) (hv : ∀ τ, v τ = v₀ - a * (u τ - u₀))
    (hbot : Tendsto (deriv v) atBot (𝓝 0)) (htop : Tendsto (deriv v) atTop (𝓝 0)) :
    Tendsto (deriv u) atBot (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0) := by
  have hd : deriv v = fun τ ↦ -a * deriv u τ := funext fun τ ↦ by
    rw [show v = fun t ↦ v₀ - a * (u t - u₀) from funext hv]
    exact (((hasDerivAt_const τ v₀).sub
      ((((hu τ).hasDerivAt).sub_const u₀).const_mul a)).congr_deriv (by ring)).deriv
  rw [hd] at hbot htop
  exact ⟨by simpa [ha] using hbot.div_const (-a), by simpa [ha] using htop.div_const (-a)⟩

/-- **Existence and uniqueness up to horizontal translations of 1-shock traveling waves** (`s < 0`,
`uᵣ < uₗ`) on an open convex `C¹`-domain `U ⊇ [uᵣ, u_s]`. -/
theorem exists_unique_travelingWave_oneShock_of_mem {σ : ℝ → ℝ} {U : Set ℝ}
    {ε δ s uₗ vₗ uᵣ vᵣ u_s : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Set.Icc uᵣ u_s ⊆ U)
    (hσ : ContDiffOn ℝ 1 σ U) (hε : 0 < ε) (hδ : 0 < δ) (hru : uᵣ < uₗ)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hL : IsLaxOneShock σ uₗ uᵣ s)
    (hsE : HasStrictWendroffE σ uᵣ uₗ (-s)) (hoE : HasOuterPotentialBarrier σ uᵣ uₗ u_s (-s)) :
    ∃ u v : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v ∧
      (∀ τ, u τ ∈ Set.Ioo uᵣ u_s) ∧ (∀ τ, v τ = vₗ - s * (u τ - uₗ)) ∧
      ∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' → Set.range u' ⊆ U →
        ∃! τ₀ : ℝ, ∀ τ, u' τ = u (τ + τ₀) ∧ v' τ = v (τ + τ₀) := by
  have hrh' := hrh.symm.neg_speed
  have hL' := (hasLaxTwoShockCond_iff_isLaxTwoShock σ uᵣ uₗ (-s)).mpr
    (isLaxOneShock_iff_twoShock_swap.mp hL)
  obtain ⟨u2, v2, htw_2, hu2_Ioo, hv2_rel, huniq_2⟩ :=
    exists_unique_travelingWave_twoShock_of_mem hU_open hU_conv hU_sub hσ hε hδ hru hrh' hL' hsE hoE
  have hσᵣ := hσ.continuousOn.continuousAt
    (hU_open.mem_nhds (hU_sub (left_mem_Icc.mpr (hru.trans hoE.1).le)))
  have hσₗ := hσ.continuousOn.continuousAt (hU_open.mem_nhds (hU_sub ⟨hru.le, hoE.1.le⟩))
  obtain ⟨_, _, hu2_ode⟩ := ode_of_isElasticityTravelingWave htw_2 hσᵣ hσₗ
  rcases htw_2 with ⟨_, _, _, hu2_bot, hu2_top, _, _, hdv2_bot, hdv2_top, hddu2_bot, hddu2_top⟩
  obtain ⟨hdu2_bot, hdu2_top⟩ := tendsto_deriv_of_affine_vel (neg_ne_zero.mpr hL.1.ne)
    hu2_ode.differentiable hv2_rel hdv2_bot hdv2_top
  obtain ⟨_, htw_1⟩ := travelingWave_neg_time_of_ode hU_open hσ hε hδ hrh
    (by simpa [neg_mul, neg_div] using hu2_ode) hu2_bot hu2_top hdu2_bot hdu2_top hddu2_bot
    hddu2_top (by rintro _ ⟨τ, rfl⟩; exact hU_sub (Ioo_subset_Icc_self (hu2_Ioo τ)))
  let u : ℝ → ℝ := fun τ ↦ u2 (-τ)
  refine ⟨u, fun τ ↦ vₗ - s * (u τ - uₗ), htw_1, fun τ ↦ hu2_Ioo (-τ), fun _ ↦ rfl,
    fun u' v' htw' hu'_range ↦ ?_⟩
  obtain ⟨hv'_rel, _, hu'_ode⟩ := ode_of_isElasticityTravelingWave htw' hσₗ hσᵣ
  rcases htw' with ⟨_, _, _, hu'_bot, hu'_top, _, _, hdv'_bot, hdv'_top, hddu'_bot, hddu'_top⟩
  obtain ⟨hdu'_bot, hdu'_top⟩ := tendsto_deriv_of_affine_vel hL.1.ne
    hu'_ode.differentiable hv'_rel hdv'_bot hdv'_top
  have h2 := travelingWave_neg_time_of_ode hU_open hσ hε hδ hrh'
    (by simpa [neg_neg, neg_mul, neg_div] using hu'_ode) hu'_bot hu'_top hdu'_bot hdu'_top
    hddu'_bot hddu'_top hu'_range
  obtain ⟨τ2, hτ2, huniq2⟩ := huniq_2 (fun τ ↦ u' (-τ)) (fun τ ↦ -vᵣ - (-s) * (u' (-τ) - uᵣ))
    h2.2 (by rintro _ ⟨τ, rfl⟩; exact hu'_range ⟨-τ, rfl⟩)
  refine ⟨-τ2, fun τ ↦ ?_, fun τ₀' hτ₀' ↦ ?_⟩
  · have hu_eq : u' τ = u (τ + -τ2) := by
      simpa [u, show -(τ + -τ2) = -τ + τ2 by ring] using (hτ2 (-τ)).1
    exact ⟨hu_eq, by rw [hv'_rel τ, hu_eq]⟩
  · have h3 : -τ₀' = τ2 := huniq2 (-τ₀') fun τ ↦ by
      have hu_eq : u' (-τ) = u2 (τ + -τ₀') := by
        rw [(hτ₀' (-τ)).1]; dsimp [u]; rw [show -(-τ + τ₀') = τ + -τ₀' by ring]
      exact ⟨hu_eq, by rw [hu_eq, hv2_rel (τ + -τ₀')]⟩
    linarith

/-- Global `C¹(ℝ)` corollary for 1-shock traveling waves (`s < 0`, `uᵣ < uₗ`). -/
theorem exists_unique_travelingWave_oneShock {σ : ℝ → ℝ} {ε δ s uₗ vₗ uᵣ vᵣ u_s : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hε : 0 < ε) (hδ : 0 < δ) (hru : uᵣ < uₗ)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hL : IsLaxOneShock σ uₗ uᵣ s)
    (hsE : HasStrictWendroffE σ uᵣ uₗ (-s)) (hoE : HasOuterPotentialBarrier σ uᵣ uₗ u_s (-s)) :
    ∃ u v : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v ∧
      (∀ τ, u τ ∈ Set.Ioo uᵣ u_s) ∧ (∀ τ, v τ = vₗ - s * (u τ - uₗ)) ∧
      ∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' →
        ∃! τ₀ : ℝ, ∀ τ, u' τ = u (τ + τ₀) ∧ v' τ = v (τ + τ₀) := by
  obtain ⟨u, v, htw, hu_Ioo, hv_rel, huniq⟩ := exists_unique_travelingWave_oneShock_of_mem
    isOpen_univ convex_univ (subset_univ _) hσ.contDiffOn hε hδ hru hrh hL hsE hoE
  exact ⟨u, v, htw, hu_Ioo, hv_rel, fun u' v' htw' ↦ huniq u' v' htw' (subset_univ _)⟩

end TravelingWaves

/-! ### 5. Monotone vs. Oscillatory Tail Dichotomy and Benchmark Witness -/

section TailDichotomy

private lemma twForce_bounds_and_neq_atTop {σ : ℝ → ℝ} {U : Set ℝ}
    {uₗ vₗ uᵣ vᵣ s c m₀ m : ℝ} {u : ℝ → ℝ}
    (hU_open : IsOpen U) (huᵣ_mem : uᵣ ∈ U) (hσ : ContDiffOn ℝ 1 σ U)
    (_hlu : uₗ < uᵣ) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hm₀ : m₀ < s ^ 2 - deriv σ uᵣ) (hm : s ^ 2 - deriv σ uᵣ < m)
    (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u)
    (hbot : Tendsto u atBot (𝓝 uₗ)) (htop : Tendsto u atTop (𝓝 uᵣ)) :
    ∃ T₀ : ℝ, (∀ t ≥ T₀,
        (uᵣ < u t → m₀ * (u t - uᵣ) ≤ twForce σ uₗ s (u t) ∧
          twForce σ uₗ s (u t) ≤ m * (u t - uᵣ)) ∧
        (u t < uᵣ → m * (u t - uᵣ) ≤ twForce σ uₗ s (u t) ∧
          twForce σ uₗ s (u t) ≤ m₀ * (u t - uᵣ))) ∧
      (∀ t, u t = uᵣ → deriv u t ≠ 0) := by
  have hσ_diff : DifferentiableAt ℝ σ uᵣ :=
    (hσ.differentiableOn one_ne_zero uᵣ huᵣ_mem).differentiableAt (hU_open.mem_nhds huᵣ_mem)
  have hslope : Tendsto (fun v ↦ twForce σ uₗ s v / (v - uᵣ)) (𝓝[≠] uᵣ)
      (𝓝 (s ^ 2 - deriv σ uᵣ)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_twForce (uₗ := uₗ) (s := s)
      hσ_diff.hasDerivAt)).congr' (Eventually.mono self_mem_nhdsWithin fun v _ ↦ by
      simp [slope_def_field, twForce_right_of_rh hrh])
  let ε : ℝ := min (s ^ 2 - deriv σ uᵣ - m₀) (m - (s ^ 2 - deriv σ uᵣ))
  obtain ⟨η, hη, hη_ball⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp hslope) ε (lt_min (by linarith) (by linarith))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds uᵣ hη))
  refine ⟨T₀, fun t ht ↦ ?_, fun t ht hdt ↦ ?_⟩
  · have hdist := hT₀ t ht; have hε1 : ε ≤ s ^ 2 - deriv σ uᵣ - m₀ := min_le_left _ _
    have hε2 : ε ≤ m - (s ^ 2 - deriv σ uᵣ) := min_le_right _ _
    exact ⟨fun hgt ↦ by
        have hsl := hη_ball hgt.ne' hdist; rw [Real.dist_eq, abs_lt] at hsl
        exact ⟨((lt_div_iff₀ (sub_pos.mpr hgt)).mp (by linarith)).le,
          ((div_lt_iff₀ (sub_pos.mpr hgt)).mp (by linarith)).le⟩,
      fun hlt ↦ by
        have hsl := hη_ball hlt.ne hdist; rw [Real.dist_eq, abs_lt] at hsl
        exact ⟨((div_lt_iff_of_neg (sub_neg.mpr hlt)).mp (by linarith)).le,
          ((lt_div_iff_of_neg (sub_neg.mpr hlt)).mp (by linarith)).le⟩⟩
  · have hall := eq_const_of_isDampedSecondOrderSolution hU_open hσ huᵣ_mem
      (twForce_right_of_rh hrh) hu ht hdt
    linarith [tendsto_nhds_unique hbot (tendsto_const_nhds.congr fun q ↦ (hall q).symm)]

private lemma eventually_monotone_tail_of_exp_force {z f : ℝ → ℝ} {c a T₀ : ℝ}
    (hz_diff : Differentiable ℝ z) (hdz_cont : Continuous (deriv z))
    (hdz2 : ∀ t, HasDerivAt (deriv z) (-c * deriv z t - f t) t)
    (hlim : Tendsto z atTop (𝓝 a)) (hpos : ∀ t ≥ T₀, a < z t) (hf_pos : ∀ t ≥ T₀, 0 < f t) :
    ∃ T₁ ≥ T₀, ∀ t ≥ T₁, a < z t ∧ deriv z t < 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (c * t) * deriv z t
  have hg_anti : StrictAntiOn g (Set.Ici T₀) := strictAntiOn_of_deriv_neg (convex_Ici T₀)
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul hdz_cont).continuousOn fun t ht ↦ by
    rw [interior_Ici] at ht
    have hd : HasDerivAt g (Real.exp (c * t) * (-f t)) t :=
      ((by simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp :
        HasDerivAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * t)) t).mul
        (hdz2 t)).congr_deriv (by ring)
    rw [hd.deriv]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr (hf_pos t ht.le))
  obtain ⟨T₁, hT₁, hdu₁⟩ : ∃ T₁ ≥ T₀, deriv z T₁ < 0 := by
    by_contra hno; push Not at hno
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici T₀) hz_diff.continuous.continuousOn
      hz_diff.differentiableOn fun t ht ↦ by rw [interior_Ici] at ht; exact hno t ht.le
    linarith [ge_of_tendsto hlim
      (eventually_ge_atTop T₀ |>.mono fun t ht ↦ hmono self_mem_Ici ht ht), hpos T₀ le_rfl]
  refine ⟨T₁, hT₁, fun t ht ↦ ⟨hpos t (hT₁.trans ht), (eq_or_lt_of_le ht).elim (· ▸ hdu₁) fun hlt ↦
    neg_of_mul_neg_right
      ((hg_anti hT₁ (hT₁.trans ht) hlt).trans (mul_neg_of_pos_of_neg (Real.exp_pos _) hdu₁))
      (Real.exp_pos _).le⟩⟩

private lemma exists_crossing_pos_seed {f : ℝ → ℝ} {s₀ a : ℝ}
    (hdiff : HasDerivAt f (deriv f s₀) s₀) (hfs₀ : f s₀ = a) (hds₀ : 0 < deriv f s₀)
    (hcont : ContinuousAt (deriv f) s₀) : ∃ t₀ > s₀, a < f t₀ ∧ 0 < deriv f t₀ := by
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hcont (deriv f s₀ / 2) (half_pos hds₀)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hdiff).mono_left
    (nhdsWithin_mono s₀ (s := Set.Ioi s₀) fun _ hx ↦ ne_of_gt hx)
  obtain ⟨t₀, ht₀_gt, ht₀_d⟩ := ((hslope.eventually (Ioi_mem_nhds hds₀)).and
    (Ioo_mem_nhdsGT (lt_add_of_pos_right s₀ hδ))).exists
  have hd := hδ_cont (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀_d.1)]; linarith [ht₀_d.2])
  rw [slope_def_field, hfs₀] at ht₀_gt; rw [Real.dist_eq, abs_lt] at hd
  exact ⟨t₀, ht₀_d.1, by
    linarith [(div_pos_iff.mp ht₀_gt).elim (·.1) (fun h ↦ absurd (sub_pos.mpr ht₀_d.1) h.2.not_gt)],
    by linarith⟩

private lemma barrier_tail_pos_of_crossing {z f : ℝ → ℝ} {c m r a s₀ : ℝ}
    (hr_poly : r ^ 2 + c * r + m = 0) (hr_nonpos : r ≤ 0)
    (hz_diff : Differentiable ℝ z) (hdz_cont : Continuous (deriv z))
    (hdz2 : ∀ t, HasDerivAt (deriv z) (-c * deriv z t - f t) t)
    (hs₀ : z s₀ = a) (hds₀ : 0 < deriv z s₀) (hf_ub : ∀ t ≥ s₀, a < z t → f t ≤ m * (z t - a)) :
    ∃ t₀ > s₀, ∀ t ≥ t₀, a < z t := by
  obtain ⟨t₀, hst₀, hzt₀, hdt₀⟩ := exists_crossing_pos_seed (hz_diff s₀).hasDerivAt hs₀ hds₀
    (hdz_cont.continuousAt (x := s₀))
  have hbar := ODE.pos_of_overdamped_barrier_Ici (z := fun t ↦ z t - a)
    (z' := deriv z) (z'' := fun t ↦ -c * deriv z t - f t) hr_poly
    (fun t _ ↦ ((hz_diff t).hasDerivAt.sub_const a).hasDerivWithinAt)
    (fun t _ ↦ (hdz2 t).hasDerivWithinAt) (sub_pos.mpr hzt₀) (by nlinarith [hr_nonpos, hzt₀, hdt₀])
    (fun t ht hpos ↦ by linarith [hf_ub t (hst₀.le.trans ht) (sub_pos.mp hpos)])
  exact ⟨t₀, hst₀, fun t ht ↦ by
    have := (hbar t ht).1; have := mul_pos (sub_pos.mpr hzt₀) (Real.exp_pos (r * (t - t₀)))
    linarith⟩

/-- **Overdamped eventual monotonicity** (`c² > 4 |α_+|`): in the node regime
`4 * |s² - σ'(uᵣ)| < c²`, every heteroclinic solution `u` with `u(-∞) = uₗ < uᵣ = u(+∞)`
crosses `uᵣ` at most finitely many times and eventually converges strictly monotonically. -/
theorem eventually_monotone_of_overdamped_twoShock {σ : ℝ → ℝ} {U : Set ℝ}
    {uₗ vₗ uᵣ vᵣ s c : ℝ} {u : ℝ → ℝ}
    (hU_open : IsOpen U) (huᵣ_mem : uᵣ ∈ U) (hσ : ContDiffOn ℝ 1 σ U)
    (hlu : uₗ < uᵣ) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hL : HasLaxTwoShockCond σ uₗ uᵣ s)
    (hc : 0 < c) (hover : 4 * |saddleAlphaRight σ uᵣ s| < c ^ 2)
    (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u)
    (hbot : Tendsto u atBot (𝓝 uₗ)) (htop : Tendsto u atTop (𝓝 uᵣ)) :
    ∃ T : ℝ, (∀ τ ≥ T, uᵣ < u τ ∧ deriv u τ < 0) ∨ (∀ τ ≥ T, u τ < uᵣ ∧ 0 < deriv u τ) := by
  have hα_abs : |saddleAlphaRight σ uᵣ s| = s ^ 2 - deriv σ uᵣ := by
    rw [abs_of_neg hL.saddleAlphaRight_neg, saddleAlphaRight_apply]; ring
  let αabs : ℝ := s ^ 2 - deriv σ uᵣ; let m₀ : ℝ := αabs / 2; let m : ℝ := (αabs + c ^ 2 / 4) / 2
  have hα_pos : 0 < αabs := by
    dsimp [αabs]; rw [← hα_abs]; exact abs_pos.mpr hL.saddleAlphaRight_neg.ne
  have hm₀ : 0 < m₀ := half_pos hα_pos; have hm₀_lt : m₀ < αabs := half_lt_self hα_pos
  have hm_gt : αabs < m := by dsimp [αabs, m] at *; linarith [hα_abs]
  obtain ⟨T₀, hbounds, hne_const⟩ := twForce_bounds_and_neq_atTop hU_open huᵣ_mem hσ hlu hrh
    hm₀_lt hm_gt hu hbot htop
  have hr_poly := ODE.dampedRoot1_char_poly (c := c) (α := m) (by dsimp [αabs, m] at *; linarith)
  have hr_neg : ODE.dampedRoot1 c m ≤ 0 :=
    (ODE.dampedRoot1_neg_of_pos hc (hm₀.trans hm₀_lt |>.trans hm_gt)).le
  have hderiv_neg : deriv (fun t ↦ -u t) = fun t ↦ -deriv u t :=
    funext fun t ↦ ((hu.hasDerivAt t).neg).deriv
  have pos_tail : ∀ t₀ ≥ T₀, (∀ t ≥ t₀, uᵣ < u t) →
      ∃ T₁, ∀ t ≥ T₁, uᵣ < u t ∧ deriv u t < 0 := fun t₀ ht₀ hpos_all ↦
    (eventually_monotone_tail_of_exp_force hu.differentiable hu.continuous_deriv hu.hasDerivAt_deriv
      htop hpos_all fun t ht ↦ lt_of_lt_of_le (mul_pos hm₀ (sub_pos.mpr (hpos_all t ht)))
        ((hbounds t (ht₀.trans ht)).1 (hpos_all t ht)).1).imp fun _ h ↦ h.2
  have neg_tail : ∀ t₀ ≥ T₀, (∀ t ≥ t₀, u t < uᵣ) →
      ∃ T₁, ∀ t ≥ T₁, u t < uᵣ ∧ 0 < deriv u t := fun t₀ ht₀ hneg_all ↦ by
    obtain ⟨T₁, _, hT₁⟩ := eventually_monotone_tail_of_exp_force (z := fun t ↦ -u t)
      (f := fun t ↦ -twForce σ uₗ s (u t)) hu.differentiable.neg
      (by rw [hderiv_neg]; exact hu.continuous_deriv.neg)
      (fun t ↦ by rw [hderiv_neg]; exact ((hu.hasDerivAt_deriv t).neg).congr_deriv (by ring))
      htop.neg (fun t ht ↦ neg_lt_neg (hneg_all t ht)) fun t ht ↦ neg_pos.mpr
        (lt_of_le_of_lt ((hbounds t (ht₀.trans ht)).2 (hneg_all t ht)).2
          (mul_neg_of_pos_of_neg hm₀ (sub_neg.mpr (hneg_all t ht))))
    exact ⟨T₁, fun t ht ↦ ⟨neg_lt_neg_iff.mp (hT₁ t ht).1, by
      have hd := (hT₁ t ht).2; rw [hderiv_neg] at hd; linarith⟩⟩
  by_cases hz : ∃ s₀ ≥ T₀, u s₀ = uᵣ
  · obtain ⟨s₀, hs₀, hus₀⟩ := hz
    rcases lt_or_gt_of_ne (hne_const s₀ hus₀) with hneg_d | hpos_d
    · obtain ⟨t₀, hst₀, hneg_all⟩ := barrier_tail_pos_of_crossing (z := fun t ↦ -u t)
        (f := fun t ↦ -twForce σ uₗ s (u t)) hr_poly hr_neg hu.differentiable.neg
        (by rw [hderiv_neg]; exact hu.continuous_deriv.neg)
        (fun t ↦ by rw [hderiv_neg]; exact ((hu.hasDerivAt_deriv t).neg).congr_deriv (by ring))
        (by rw [hus₀]) (by rw [hderiv_neg]; linarith) fun t ht hgt ↦ by
          have hbd := (hbounds t (hs₀.trans ht)).2 (neg_lt_neg_iff.mp hgt); linarith [hbd.1]
      exact (neg_tail t₀ (hs₀.trans hst₀.le) fun t ht ↦ neg_lt_neg_iff.mp (hneg_all t ht)).imp
        fun _ h ↦ Or.inr h
    · obtain ⟨t₀, hst₀, hpos_all⟩ := barrier_tail_pos_of_crossing (z := u)
        (f := fun t ↦ twForce σ uₗ s (u t)) hr_poly hr_neg hu.differentiable
        hu.continuous_deriv hu.hasDerivAt_deriv hus₀ hpos_d
        fun t ht hgt ↦ ((hbounds t (hs₀.trans ht)).1 hgt).2
      exact (pos_tail t₀ (hs₀.trans hst₀.le) hpos_all).imp fun _ h ↦ Or.inl h
  · push Not at hz; rcases lt_or_gt_of_ne (hz T₀ le_rfl) with hlt | hgt
    · refine (neg_tail T₀ le_rfl fun t ht ↦ ?_).imp fun _ h ↦ Or.inr h
      by_contra hno; obtain ⟨s₀, hs₀, hus₀⟩ :=
        intermediate_value_Icc ht hu.continuous.continuousOn ⟨hlt.le, not_lt.mp hno⟩
      exact hz s₀ hs₀.1 hus₀
    · refine (pos_tail T₀ le_rfl fun t ht ↦ ?_).imp fun _ h ↦ Or.inl h
      by_contra hno; obtain ⟨s₀, hs₀, hus₀⟩ :=
        intermediate_value_Icc' ht hu.continuous.continuousOn ⟨not_lt.mp hno, hgt.le⟩
      exact hz s₀ hs₀.1 hus₀

theorem eventually_monotone_travelingWave_twoShock {σ : ℝ → ℝ} {U : Set ℝ}
    {ε δ s uₗ vₗ uᵣ vᵣ : ℝ} {u v : ℝ → ℝ}
    (hU_open : IsOpen U) (huₗ_mem : uₗ ∈ U) (huᵣ_mem : uᵣ ∈ U) (hσ : ContDiffOn ℝ 1 σ U)
    (hlu : uₗ < uᵣ) (hL : HasLaxTwoShockCond σ uₗ uᵣ s)
    (htw : IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v)
    (hover : 4 * |saddleAlphaRight σ uᵣ s| < (s * ε / Real.sqrt δ) ^ 2) :
    ∃ T : ℝ, (∀ τ ≥ T, uᵣ < u τ ∧ deriv u τ < 0) ∨ (∀ τ ≥ T, u τ < uᵣ ∧ 0 < deriv u τ) := by
  obtain ⟨_, hrh, hu_ode⟩ := ode_of_isElasticityTravelingWave htw
    (hσ.continuousOn.continuousAt (hU_open.mem_nhds huₗ_mem))
    (hσ.continuousOn.continuousAt (hU_open.mem_nhds huᵣ_mem))
  exact eventually_monotone_of_overdamped_twoShock hU_open huᵣ_mem hσ hlu hrh hL
    (div_pos (mul_pos hL.1 htw.1) (Real.sqrt_pos.mpr htw.2.1)) hover hu_ode
    htw.2.2.2.1 htw.2.2.2.2.1

/-- **Underdamped infinitely oscillatory tail** (`0 < c² < 4 |α_+|`): in the weak-friction spiral
regime `c² < 4 * |s² - σ'(uᵣ)|`, every heteroclinic solution `u` oscillates infinitely often
across `uᵣ`. -/
theorem oscillatory_tail_of_underdamped_twoShock {σ : ℝ → ℝ} {U : Set ℝ}
    {uₗ vₗ uᵣ vᵣ s c : ℝ} {u : ℝ → ℝ}
    (hU_open : IsOpen U) (huᵣ_mem : uᵣ ∈ U) (hσ : ContDiffOn ℝ 1 σ U)
    (hlu : uₗ < uᵣ) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hL : HasLaxTwoShockCond σ uₗ uᵣ s)
    (hunder : c ^ 2 < 4 * |saddleAlphaRight σ uᵣ s|)
    (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u)
    (hbot : Tendsto u atBot (𝓝 uₗ)) (htop : Tendsto u atTop (𝓝 uᵣ)) :
    ∀ T : ℝ, (∃ τ₁ > T, uᵣ < u τ₁) ∧ (∃ τ₂ > T, u τ₂ < uᵣ) := by
  have hα_abs : |saddleAlphaRight σ uᵣ s| = s ^ 2 - deriv σ uᵣ := by
    rw [abs_of_neg hL.saddleAlphaRight_neg, saddleAlphaRight_apply]; ring
  let αabs : ℝ := s ^ 2 - deriv σ uᵣ; let m : ℝ := (c ^ 2 / 4 + αabs) / 2
  have hm_under : c ^ 2 < 4 * m := by dsimp [αabs, m] at *; linarith [hα_abs]
  obtain ⟨T₀, hbounds, hne_const⟩ := twForce_bounds_and_neq_atTop hU_open huᵣ_mem hσ hlu hrh
    (by dsimp [αabs, m] at *; linarith [hα_abs] : m < αabs)
    (by dsimp [αabs]; linarith : αabs < αabs + 1) hu hbot htop
  intro T; let T' : ℝ := max T T₀ + 1
  have hT'_gt : T < T' := by dsimp [T']; linarith [le_max_left T T₀]
  have hT'_ge : T₀ ≤ T' := by dsimp [T']; linarith [le_max_right T T₀]
  have hd1 : ∀ t ∈ Set.Ici (T' + 1), HasDerivWithinAt (fun t ↦ u t - uᵣ) (deriv u t)
      (Set.Ici (T' + 1)) t := fun t _ ↦ ((hu.hasDerivAt t).sub_const uᵣ).hasDerivWithinAt
  have hd2 : ∀ t ∈ Set.Ici (T' + 1), HasDerivWithinAt (deriv u) (deriv (deriv u) t)
      (Set.Ici (T' + 1)) t := fun t _ ↦
    ((hu.hasDerivAt_deriv t).congr_deriv (hu.deriv_deriv_eq t).symm).hasDerivWithinAt
  constructor
  · by_contra hno; push Not at hno
    refine ODE.not_forall_neg_Ici_of_underdamped_ge (c := c) (m := m) hm_under hd1 hd2
      (fun t ht hneg ↦ by rw [hu.deriv_deriv_eq t]; linarith [(hbounds t
        (hT'_ge.trans (by linarith [show T' + 1 ≤ t from ht]))).2 (sub_neg.mp hneg)])
      fun t ht ↦ (hno t (by linarith [show T' + 1 ≤ t from ht])).lt_or_eq.elim sub_neg.mpr
        fun heq ↦ by
          have hmax : IsLocalMax u t := Filter.Eventually.mono (Ioo_mem_nhds (a := T')
            (by linarith [show T' + 1 ≤ t from ht]) (lt_add_one t)) fun y hy ↦
              (hno y (hT'_gt.trans hy.1)).trans_eq heq.symm
          exact False.elim (hne_const t heq hmax.deriv_eq_zero)
  · by_contra hno; push Not at hno
    refine ODE.not_forall_pos_Ici_of_underdamped_le (c := c) (m := m) hm_under hd1 hd2
      (fun t ht hpos ↦ by rw [hu.deriv_deriv_eq t]; linarith [(hbounds t
        (hT'_ge.trans (by linarith [show T' + 1 ≤ t from ht]))).1 (sub_pos.mp hpos)])
      fun t ht ↦ (hno t (by linarith [show T' + 1 ≤ t from ht])).lt_or_eq.elim sub_pos.mpr
        fun heq ↦ by
          have hmin : IsLocalMin u t := Filter.Eventually.mono (Ioo_mem_nhds (a := T')
            (by linarith [show T' + 1 ≤ t from ht]) (lt_add_one t)) fun y hy ↦
              heq.symm.le.trans (hno y (hT'_gt.trans hy.1))
          exact False.elim (hne_const t heq.symm hmin.deriv_eq_zero)

theorem oscillatory_tail_travelingWave_twoShock {σ : ℝ → ℝ} {U : Set ℝ}
    {ε δ s uₗ vₗ uᵣ vᵣ : ℝ} {u v : ℝ → ℝ}
    (hU_open : IsOpen U) (huₗ_mem : uₗ ∈ U) (huᵣ_mem : uᵣ ∈ U) (hσ : ContDiffOn ℝ 1 σ U)
    (hlu : uₗ < uᵣ) (hL : HasLaxTwoShockCond σ uₗ uᵣ s)
    (htw : IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v)
    (hunder : (s * ε / Real.sqrt δ) ^ 2 < 4 * |saddleAlphaRight σ uᵣ s|) :
    ∀ T : ℝ, (∃ τ₁ > T, uᵣ < u τ₁) ∧ (∃ τ₂ > T, u τ₂ < uᵣ) := by
  obtain ⟨_, hrh, hu_ode⟩ := ode_of_isElasticityTravelingWave htw
    (hσ.continuousOn.continuousAt (hU_open.mem_nhds huₗ_mem))
    (hσ.continuousOn.continuousAt (hU_open.mem_nhds huᵣ_mem))
  exact oscillatory_tail_of_underdamped_twoShock hU_open huᵣ_mem hσ hlu hrh hL hunder hu_ode
    htw.2.2.2.1 htw.2.2.2.2.1

/-- Concrete non-vacuity benchmark witness on `σ(u) = √u`, `uₗ = 4`, `uᵣ = 5`, `s = √(√5 - 2)`,
`vₗ = 1`, `vᵣ = 1 - s`. -/
theorem sqrtStress_travelingWave_witness :
    let σ : ℝ → ℝ := Real.sqrt; let uₗ : ℝ := 4; let uᵣ : ℝ := 5
    let s : ℝ := Real.sqrt (Real.sqrt 5 - 2); let vₗ : ℝ := 1; let vᵣ : ℝ := 1 - s
    (∃ u₁ v₁ : ℝ → ℝ, IsElasticityTravelingWave σ 1 1 s uₗ vₗ uᵣ vᵣ u₁ v₁ ∧
        (∃ T : ℝ, (∀ τ ≥ T, uᵣ < u₁ τ ∧ deriv u₁ τ < 0) ∨
          (∀ τ ≥ T, u₁ τ < uᵣ ∧ 0 < deriv u₁ τ))) ∧
    (∃ u₂ v₂ : ℝ → ℝ, IsElasticityTravelingWave σ (1 / 100) 1 s uₗ vₗ uᵣ vᵣ u₂ v₂ ∧
        (∀ T : ℝ, (∃ τ₁ > T, uᵣ < u₂ τ₁) ∧ (∃ τ₂ > T, u₂ τ₂ < uᵣ))) := by
  intro σ uₗ uᵣ s vₗ vᵣ
  obtain ⟨_, _, _, hlu, _, hrh, hLax, hsE, _, _, u_s, hoE, _⟩ := sqrtStress_witness
  have hsub : Set.Icc uₗ u_s ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le (by norm_num [uₗ]) hx.1
  have hσ : ContDiffOn ℝ 1 σ (Set.Ioi 0) := fun x hx ↦
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  have h5_gt : (2 : ℝ) < Real.sqrt 5 := by
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (4 : ℝ) < 5)
  have h5_lt : Real.sqrt 5 < 9 / 4 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) < (9 / 4) ^ 2)
  have h5_lb : (223 / 100 : ℝ) < Real.sqrt 5 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 223 / 100)] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : ((223 / 100 : ℝ) ^ 2) < 5)
  have hs_sq : s ^ 2 = Real.sqrt 5 - 2 := Real.sq_sqrt (sub_pos.mpr h5_gt).le
  have hα_abs : |saddleAlphaRight σ uᵣ s| = s ^ 2 - 1 / (2 * Real.sqrt 5) := by
    rw [abs_of_neg hLax.saddleAlphaRight_neg, saddleAlphaRight_apply,
      (Real.hasDerivAt_sqrt (by norm_num [uᵣ] : uᵣ ≠ 0)).deriv]; ring
  have hα_ub : |saddleAlphaRight σ uᵣ s| < 1 / 36 := by
    have h1 : (2 / 9 : ℝ) < 1 / (2 * Real.sqrt 5) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 5)).mpr (by linarith)
    rw [hα_abs, hs_sq]; linarith [h1]
  have hα_lb : 1 / 200 < |saddleAlphaRight σ uᵣ s| := by
    have h1 : 1 / (2 * Real.sqrt 5) < 50 / 223 :=
      (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 5) (by norm_num)).mpr (by linarith)
    rw [hα_abs, hs_sq]; linarith [h1]
  obtain ⟨u₁, v₁, htw₁, _⟩ := exists_unique_travelingWave_twoShock_of_mem isOpen_Ioi (convex_Ioi 0)
    hsub hσ one_pos one_pos hlu hrh hLax hsE hoE
  obtain ⟨u₂, v₂, htw₂, _⟩ := exists_unique_travelingWave_twoShock_of_mem isOpen_Ioi (convex_Ioi 0)
    hsub hσ (ε := 1 / 100) (δ := 1) (by norm_num) one_pos hlu hrh hLax hsE hoE
  exact ⟨⟨u₁, v₁, htw₁, eventually_monotone_travelingWave_twoShock isOpen_Ioi
      (by norm_num [uₗ]) (by norm_num [uᵣ]) hσ hlu hLax htw₁
      (by simp only [mul_one, Real.sqrt_one, div_one]; rw [hs_sq]; linarith [hα_ub, h5_lb])⟩,
    ⟨u₂, v₂, htw₂, oscillatory_tail_travelingWave_twoShock isOpen_Ioi
      (by norm_num [uₗ]) (by norm_num [uᵣ]) hσ hlu hLax htw₂
      (by simp only [Real.sqrt_one, div_one, mul_pow]; rw [hs_sq]; linarith [hα_lb, h5_lt])⟩⟩

end TailDichotomy
end Papers.arxiv_2301_00197
