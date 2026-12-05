module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yesom Park, Chang hoon Song, Jooyoung Hahn,
   Myungjoo Kang, "ReSDF: Redistancing Implicit Surfaces using Neural Networks",
   arXiv:2305.08174 (v1), https://arxiv.org/abs/2305.08174v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Core Definitions for ReSDF: Signed Distance Functions, Augmented Networks, and Losses

This module formalizes the core mathematical objects of Park, Song, Hahn, and Kang,
*ReSDF: Redistancing Implicit Surfaces using Neural Networks* (`arXiv:2305.08174v1`), Sections 2,
3.1, and 3.2:

1. **Implicit domains and signed distance functions** (`sec:pre_work`): outer region `outerRegion`,
   inner region `innerRegion`, zero level set `zeroLevelSet`, and signed distance function
   `signedDistance`, together with partition properties, sign agreement, and local/convex
   `1`-Lipschitz regularity.
2. **Augmented neural network representation** (`sec:net`): smoothed sign function `smoothedSign`,
   shared-backbone multilayer perceptron specification `augmentedSpec` built on
   `TauCeti.Neuromanifold.MLPSpec`, scalar/vector heads `augmentedScalarOutput` and
   `augmentedVectorOutput`, hard-constrained SDF and unit-gradient ansätze `augmentedSDF` and
   `augmentedGrad`, and shared-backbone parameter-count comparisons.
3. **Continuous and discrete loss functionals** (`sec:objective`): extended-nonnegative-real
   Lebesgue integral losses `lossGM`, `lossSP`, `lossRS`, `totalLoss`, `eikonalEnergy`, their
   Bochner-integral counterpart `totalLossReal`, and finite-collocation losses `discreteLossGM`,
   `discreteLossSP`, `discreteLossRS`, `discreteLossRSStopGrad`, `discreteTotalLoss`, and
   `pinnEikonalLoss`.

## Main declarations

- `outerRegion`, `innerRegion`, `zeroLevelSet`, `signedDistance`: implicit-surface partition and
  signed distance function on a domain `Ω`.
- `locallyLipschitzOn_signedDistance`, `lipschitzOnWith_one_signedDistance`: local `1`-Lipschitz
  regularity on open domains and global `1`-Lipschitz regularity on convex domains.
- `smoothedSign`, `augmentedSpec`, `augmentedScalarOutput`, `augmentedVectorOutput`,
  `augmentedSDF`, `augmentedGrad`: augmented neural network ansatz enforcing zero-level-set
  preservation, sign agreement, and unit-norm gradient output.
- `lossGM`, `lossSP`, `lossRS`, `totalLoss`, `totalLossReal`, `eikonalEnergy`: continuous ReSDF
  and eikonal functionals.
- `discreteLossGM`, `discreteLossSP`, `discreteLossRS`, `discreteLossRSStopGrad`,
  `discreteTotalLoss`, `pinnEikonalLoss`: discrete collocation objectives.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2305.08174v1`):

- `\label{sec:pre_work}`, `\label{eq:sign_cond}` (`main.tex:201-215`): `outerRegion`, `innerRegion`,
  `zeroLevelSet`, `signedDistance`, `diff_zeroLevelSet_eq_union`, `sign_signedDistance`.
- `\label{eq:energy_eikonal}`, `\label{eq:pinn_eikonal}`
  (`main.tex:217-231`): `eikonalEnergy`, `eikonalVariationalEnergy`, `pinnEikonalLoss`.
- `\label{sec:net}`, `\label{eq:netV}`
  (`main.tex:249-294`): `smoothedSign`, `augmentedSpec`, `augmentedScalarOutput`,
  `augmentedVectorOutput`, `augmentedSDF`, `augmentedGrad`, `augmentedSDF_eq_zero_of_zero`,
  `sign_augmentedSDF`, `norm_augmentedGrad_eq_one`, `augmentedParamCount_lt_two_separate`.
- `\label{sec:objective}`, `\label{eq:total_loss}` (`main.tex:297-364, 390`):
  `lossGM`, `hqsSplittingLoss`, `lossSP`, `lossRS`, `totalLoss`, `totalLossReal`,
  `discreteLossGM`, `discreteLossSP`, `discreteLossRS`, `discreteLossRSStopGrad`,
  `discreteTotalLoss`.

## Formalization Notes

None in the definitions of this module; see `README.md#formalization-notes` for statement
discrepancies in Proposition 2 and Theorem 1.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2305_08174

/-! ### Implicit Regions and Signed Distance Functions (`sec:pre_work`) -/

section ImplicitRegions

variable {E : Type*}

/-- The outer region $\Omega^+ = \{x \in \Omega \mid \phi(x) > 0\}$ of a level set function
$\phi$ on $\Omega$. -/
def outerRegion (Ω : Set E) (φ : E → ℝ) : Set E :=
  {x ∈ Ω | 0 < φ x}

lemma outerRegion_def (Ω : Set E) (φ : E → ℝ) :
    outerRegion Ω φ = {x ∈ Ω | 0 < φ x} := by rfl

@[simp]
lemma mem_outerRegion_iff {Ω : Set E} {φ : E → ℝ} {x : E} :
    x ∈ outerRegion Ω φ ↔ x ∈ Ω ∧ 0 < φ x := by rfl

lemma outerRegion_subset (Ω : Set E) (φ : E → ℝ) : outerRegion Ω φ ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- The inner region $\Omega^- = \{x \in \Omega \mid \phi(x) < 0\}$ of a level set function
$\phi$ on $\Omega$. -/
def innerRegion (Ω : Set E) (φ : E → ℝ) : Set E :=
  {x ∈ Ω | φ x < 0}

lemma innerRegion_def (Ω : Set E) (φ : E → ℝ) :
    innerRegion Ω φ = {x ∈ Ω | φ x < 0} := by rfl

@[simp]
lemma mem_innerRegion_iff {Ω : Set E} {φ : E → ℝ} {x : E} :
    x ∈ innerRegion Ω φ ↔ x ∈ Ω ∧ φ x < 0 := by rfl

lemma innerRegion_subset (Ω : Set E) (φ : E → ℝ) : innerRegion Ω φ ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- The zero level set (interface) $\Gamma = \{x \in \Omega \mid \phi(x) = 0\}$ of $\phi$ on
$\Omega$. -/
def zeroLevelSet (Ω : Set E) (φ : E → ℝ) : Set E :=
  {x ∈ Ω | φ x = 0}

lemma zeroLevelSet_def (Ω : Set E) (φ : E → ℝ) :
    zeroLevelSet Ω φ = {x ∈ Ω | φ x = 0} := by rfl

@[simp]
lemma mem_zeroLevelSet_iff {Ω : Set E} {φ : E → ℝ} {x : E} :
    x ∈ zeroLevelSet Ω φ ↔ x ∈ Ω ∧ φ x = 0 := by rfl

lemma zeroLevelSet_subset (Ω : Set E) (φ : E → ℝ) : zeroLevelSet Ω φ ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- `zeroLevelSet Ω φ` coincides with the intersection of `Ω` and `EuclideanGeometry.levelSet φ 0`.
-/
lemma zeroLevelSet_eq_inter_levelSet (Ω : Set E) (φ : E → ℝ) :
    zeroLevelSet Ω φ = Ω ∩ EuclideanGeometry.levelSet φ 0 := by rfl

/-- The outer and inner regions $\Omega^+$ and $\Omega^-$ are disjoint. -/
theorem disjoint_outerRegion_innerRegion (Ω : Set E) (φ : E → ℝ) :
    Disjoint (outerRegion Ω φ) (innerRegion Ω φ) :=
  Set.disjoint_left.mpr fun _ hpos hneg ↦ lt_asymm hpos.2 hneg.2

/-- The complement $\Omega \setminus \Gamma$ is the disjoint union $\Omega^+ \cup \Omega^-$. -/
theorem diff_zeroLevelSet_eq_union (Ω : Set E) (φ : E → ℝ) :
    Ω \ zeroLevelSet Ω φ = outerRegion Ω φ ∪ innerRegion Ω φ := by
  ext x
  simp only [Set.mem_sdiff, mem_zeroLevelSet_iff, mem_union, mem_outerRegion_iff,
    mem_innerRegion_iff]
  constructor
  · rintro ⟨hxΩ, hne⟩
    have hφ : φ x ≠ 0 := fun h0 ↦ hne ⟨hxΩ, h0⟩
    rcases lt_or_gt_of_ne hφ with hlt | hgt
    · exact Or.inr ⟨hxΩ, hlt⟩
    · exact Or.inl ⟨hxΩ, hgt⟩
  · rintro (⟨hxΩ, hgt⟩ | ⟨hxΩ, hlt⟩)
    · exact ⟨hxΩ, fun h ↦ hgt.ne' h.2⟩
    · exact ⟨hxΩ, fun h ↦ hlt.ne h.2⟩

/-- When $\Omega$ is open and $\phi$ is continuous on $\Omega$, the outer region $\Omega^+$ is
open. -/
theorem isOpen_outerRegion [TopologicalSpace E] {Ω : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) : IsOpen (outerRegion Ω φ) := by
  have h := hφ.isOpen_inter_preimage hΩ (isOpen_Ioi (a := (0 : ℝ)))
  simpa only [outerRegion_def, inter_def, mem_preimage, mem_Ioi] using h

/-- When $\Omega$ is open and $\phi$ is continuous on $\Omega$, the inner region $\Omega^-$ is
open. -/
theorem isOpen_innerRegion [TopologicalSpace E] {Ω : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) : IsOpen (innerRegion Ω φ) := by
  have h := hφ.isOpen_inter_preimage hΩ (isOpen_Iio (a := (0 : ℝ)))
  simpa only [innerRegion_def, inter_def, mem_preimage, mem_Iio] using h

end ImplicitRegions

section SignedDistance

variable {E : Type*} [PseudoMetricSpace E]

/-- The signed distance function $u(x) = \mathrm{sgn}(\phi(x))\,d(x, \Gamma)$ to an interface
$\Gamma$ oriented by a level set function $\phi$. -/
noncomputable def signedDistance (φ : E → ℝ) (Γ : Set E) (x : E) : ℝ :=
  Real.sign (φ x) * Metric.infDist x Γ

lemma signedDistance_def (φ : E → ℝ) (Γ : Set E) :
    signedDistance φ Γ = fun x ↦ Real.sign (φ x) * Metric.infDist x Γ := by rfl

lemma signedDistance_apply (φ : E → ℝ) (Γ : Set E) (x : E) :
    signedDistance φ Γ x = Real.sign (φ x) * Metric.infDist x Γ := by rfl

lemma signedDistance_of_pos {φ : E → ℝ} {Γ : Set E} {x : E} (hx : 0 < φ x) :
    signedDistance φ Γ x = Metric.infDist x Γ := by
  rw [signedDistance_apply, Real.sign_of_pos hx, one_mul]

lemma signedDistance_of_zero {φ : E → ℝ} {Γ : Set E} {x : E} (hx : φ x = 0) :
    signedDistance φ Γ x = 0 := by
  rw [signedDistance_apply, hx, Real.sign_zero, zero_mul]

lemma signedDistance_of_neg {φ : E → ℝ} {Γ : Set E} {x : E} (hx : φ x < 0) :
    signedDistance φ Γ x = -Metric.infDist x Γ := by
  rw [signedDistance_apply, Real.sign_of_neg hx, neg_one_mul]

/-- The magnitude of the signed distance function equals `Metric.infDist x Γ` whenever every zero
of $\phi$ lies in $\Gamma$. -/
theorem abs_signedDistance {φ : E → ℝ} {Γ : Set E} {x : E} (hzero : φ x = 0 → x ∈ Γ) :
    |signedDistance φ Γ x| = Metric.infDist x Γ := by
  rcases lt_trichotomy (φ x) 0 with hneg | h0 | hpos
  · rw [signedDistance_of_neg hneg, abs_neg, abs_of_nonneg Metric.infDist_nonneg]
  · rw [signedDistance_of_zero h0, abs_zero, (Metric.infDist_zero_of_mem (hzero h0)).symm]
  · rw [signedDistance_of_pos hpos, abs_of_nonneg Metric.infDist_nonneg]

/-- Sign condition: for a nonempty closed interface $\Gamma$ matching the
zero set of $\phi$ at $x$, $\mathrm{sgn}(u(x)) = \mathrm{sgn}(\phi(x))$. -/
theorem sign_signedDistance {φ : E → ℝ} {Γ : Set E} (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    {x : E} (hxΓ : x ∈ Γ ↔ φ x = 0) :
    Real.sign (signedDistance φ Γ x) = Real.sign (φ x) := by
  rcases lt_trichotomy (φ x) 0 with hneg | h0 | hpos
  · have hx_not : x ∉ Γ := fun h ↦ hneg.ne (hxΓ.mp h)
    have hpos_d : 0 < Metric.infDist x Γ :=
      (hΓ_cl.notMem_iff_infDist_pos hΓ_ne).mp hx_not
    rw [signedDistance_of_neg hneg, Real.sign_of_neg (neg_lt_zero.mpr hpos_d),
      Real.sign_of_neg hneg]
  · rw [signedDistance_of_zero h0, h0, Real.sign_zero]
  · have hx_not : x ∉ Γ := fun h ↦ hpos.ne' (hxΓ.mp h)
    have hpos_d : 0 < Metric.infDist x Γ :=
      (hΓ_cl.notMem_iff_infDist_pos hΓ_ne).mp hx_not
    rw [signedDistance_of_pos hpos, Real.sign_of_pos hpos_d, Real.sign_of_pos hpos]

/-- Zero-level-set preservation for the signed distance function: $u(x) = 0 \iff x \in \Gamma$. -/
theorem signedDistance_eq_zero_iff {φ : E → ℝ} {Γ : Set E} (hΓ_ne : Γ.Nonempty)
    (hΓ_cl : IsClosed Γ) {x : E} (hxΓ : x ∈ Γ ↔ φ x = 0) :
    signedDistance φ Γ x = 0 ↔ x ∈ Γ := by
  rw [← Real.sign_eq_zero_iff, sign_signedDistance hΓ_ne hΓ_cl hxΓ, Real.sign_eq_zero_iff, hxΓ]

end SignedDistance

section SignedDistanceLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma abs_signedDistance_sub_le_of_pos_neg {Ω Γ : Set E} {φ : E → ℝ}
    (hφ : ContinuousOn φ Ω) (hsub : zeroLevelSet Ω φ ⊆ Γ) {x y : E}
    (hseg : segment ℝ x y ⊆ Ω) (hx : 0 < φ x) (hy : φ y < 0) :
    |signedDistance φ Γ x - signedDistance φ Γ y| ≤ dist x y := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦
    hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  have hcomp : ContinuousOn (φ ∘ γ) (Icc 0 1) :=
    hφ.comp (by fun_prop : Continuous γ).continuousOn hγ_mem
  have h0_mem : (0 : ℝ) ∈ Icc ((φ ∘ γ) 1) ((φ ∘ γ) 0) := by
    simp only [Function.comp_apply, γ, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero]
    exact ⟨hy.le, hx.le⟩
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' zero_le_one hcomp h0_mem
  have hzΓ : γ t ∈ Γ := hsub ⟨hγ_mem t ht, htz⟩
  have hdx : Metric.infDist x Γ ≤ dist x (γ t) := Metric.infDist_le_dist_of_mem hzΓ
  have hdy : Metric.infDist y Γ ≤ dist y (γ t) := Metric.infDist_le_dist_of_mem hzΓ
  have hdist_x : dist x (γ t) = t * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hvec : x - γ t = t • (x - y) := by
      simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rw [hvec, norm_smul, Real.norm_of_nonneg ht.1]
  have hdist_y : dist y (γ t) = (1 - t) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hvec : y - γ t = (1 - t) • (y - x) := by
      simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rw [hvec, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), norm_sub_rev]
  rw [signedDistance_of_pos hx, signedDistance_of_neg hy, sub_neg_eq_add,
    abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
  linarith

/-- Segmentwise `1`-Lipschitz bound for `signedDistance φ Γ`: whenever `segment ℝ x y ⊆ Ω`,
$\phi$ is continuous on $\Omega$, and `zeroLevelSet Ω φ ⊆ Γ`, we have $|u(x) - u(y)| \le
\mathrm{dist}(x, y)$. -/
theorem abs_signedDistance_sub_le_of_segment {Ω Γ : Set E} {φ : E → ℝ}
    (hφ : ContinuousOn φ Ω) (hsub : zeroLevelSet Ω φ ⊆ Γ) {x y : E}
    (hseg : segment ℝ x y ⊆ Ω) :
    |signedDistance φ Γ x - signedDistance φ Γ y| ≤ dist x y := by
  have hxΩ : x ∈ Ω := hseg (left_mem_segment ℝ x y)
  have hyΩ : y ∈ Ω := hseg (right_mem_segment ℝ x y)
  have hlip : ∀ a b : E, |Metric.infDist a Γ - Metric.infDist b Γ| ≤ dist a b := fun a b ↦ by
    simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt Γ).dist_le_mul a b
  rcases lt_trichotomy (φ x) 0 with hx_neg | hx_zero | hx_pos
  · rcases lt_trichotomy (φ y) 0 with hy_neg | hy_zero | hy_pos
    · rw [signedDistance_of_neg hx_neg, signedDistance_of_neg hy_neg,
        show -Metric.infDist x Γ - -Metric.infDist y Γ = -(Metric.infDist x Γ - Metric.infDist y Γ)
          by ring, abs_neg]
      exact hlip x y
    · rw [signedDistance_of_neg hx_neg, signedDistance_of_zero hy_zero, sub_zero, abs_neg,
        abs_of_nonneg Metric.infDist_nonneg]
      exact Metric.infDist_le_dist_of_mem (hsub ⟨hyΩ, hy_zero⟩)
    · rw [abs_sub_comm, dist_comm]
      exact abs_signedDistance_sub_le_of_pos_neg hφ hsub (segment_symm ℝ x y ▸ hseg) hy_pos hx_neg
  · rw [signedDistance_of_zero hx_zero, zero_sub, abs_neg]
    have hxΓ : x ∈ Γ := hsub ⟨hxΩ, hx_zero⟩
    rw [abs_signedDistance (fun h ↦ hsub ⟨hyΩ, h⟩), dist_comm]
    exact Metric.infDist_le_dist_of_mem hxΓ
  · rcases lt_trichotomy (φ y) 0 with hy_neg | hy_zero | hy_pos
    · exact abs_signedDistance_sub_le_of_pos_neg hφ hsub hseg hx_pos hy_neg
    · rw [signedDistance_of_pos hx_pos, signedDistance_of_zero hy_zero, sub_zero,
        abs_of_nonneg Metric.infDist_nonneg]
      exact Metric.infDist_le_dist_of_mem (hsub ⟨hyΩ, hy_zero⟩)
    · rw [signedDistance_of_pos hx_pos, signedDistance_of_pos hy_pos]
      exact hlip x y

/-- On any convex domain $\Omega$, the signed distance function is globally `1`-Lipschitz on
$\Omega$. -/
theorem lipschitzOnWith_one_signedDistance {Ω Γ : Set E} {φ : E → ℝ} (hΩ : Convex ℝ Ω)
    (hφ : ContinuousOn φ Ω) (hsub : zeroLevelSet Ω φ ⊆ Γ) :
    LipschitzOnWith 1 (signedDistance φ Γ) Ω :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa [Real.dist_eq] using
      abs_signedDistance_sub_le_of_segment hφ hsub (hΩ.segment_subset hx hy)

/-- On any open domain $\Omega$, the signed distance function is locally Lipschitz on $\Omega$
(specifically `1`-Lipschitz on every ball contained in $\Omega$). -/
theorem locallyLipschitzOn_signedDistance {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hsub : zeroLevelSet Ω φ ⊆ Γ) :
    LocallyLipschitzOn Ω (signedDistance φ Γ) := by
  intro x hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ x hx
  refine ⟨1, Metric.ball x r, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr_pos), ?_⟩
  exact lipschitzOnWith_one_signedDistance (convex_ball x r) (hφ.mono hr_sub)
    (fun z hz ↦ hsub ⟨hr_sub hz.1, hz.2⟩)

/-- On an open domain $\Omega$, the signed distance function is continuous on $\Omega$. -/
theorem continuousOn_signedDistance {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hsub : zeroLevelSet Ω φ ⊆ Γ) :
    ContinuousOn (signedDistance φ Γ) Ω :=
  (locallyLipschitzOn_signedDistance hΩ hφ hsub).continuousOn

end SignedDistanceLipschitz

/-! ### Augmented Neural Network Representation (`sec:net`) -/

section SmoothedSign

/-- The smoothed sign function $\mathcal{S}(y) = \gamma \tanh(\beta y)$ (`main.tex:272`). -/
noncomputable def smoothedSign (γ β y : ℝ) : ℝ :=
  γ * Real.tanh (β * y)

lemma smoothedSign_def (γ β : ℝ) :
    smoothedSign γ β = fun y ↦ γ * Real.tanh (β * y) := by rfl

lemma smoothedSign_apply (γ β y : ℝ) :
    smoothedSign γ β y = γ * Real.tanh (β * y) := by rfl

@[simp]
lemma smoothedSign_zero (γ β : ℝ) : smoothedSign γ β 0 = 0 := by
  simp [smoothedSign_apply]

lemma smoothedSign_neg (γ β y : ℝ) : smoothedSign γ β (-y) = -smoothedSign γ β y := by
  simp [smoothedSign_apply, Real.tanh_neg]

lemma smoothedSign_pos_iff {γ β y : ℝ} (hγ : 0 < γ) (hβ : 0 < β) :
    0 < smoothedSign γ β y ↔ 0 < y := by
  rw [smoothedSign_apply, mul_pos_iff_of_pos_left hγ]
  have h1 : (0 : ℝ) < Real.tanh (β * y) ↔ (0 : ℝ) < β * y := by
    simpa [Real.tanh_zero] using (@Real.tanh_lt_tanh_iff 0 (β * y))
  rw [h1, mul_pos_iff_of_pos_left hβ]

lemma smoothedSign_neg_iff {γ β y : ℝ} (hγ : 0 < γ) (hβ : 0 < β) :
    smoothedSign γ β y < 0 ↔ y < 0 := by
  rw [show smoothedSign γ β y < 0 ↔ 0 < smoothedSign γ β (-y) by
    rw [smoothedSign_neg]; constructor <;> intro h <;> linarith]
  rw [smoothedSign_pos_iff hγ hβ]
  exact neg_pos

lemma smoothedSign_eq_zero_iff {γ β y : ℝ} (hγ : 0 < γ) (hβ : 0 < β) :
    smoothedSign γ β y = 0 ↔ y = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy y 0 with hlt | rfl | hgt
    · exact absurd h ((smoothedSign_neg_iff hγ hβ).mpr hlt).ne
    · rfl
    · exact absurd h ((smoothedSign_pos_iff hγ hβ).mpr hgt).ne'
  · rintro rfl; exact smoothedSign_zero γ β

/-- For $\gamma > 0$ and $\beta > 0$, $\mathcal{S}(y)$ has the exact same sign as $y$. -/
theorem sign_smoothedSign {γ β y : ℝ} (hγ : 0 < γ) (hβ : 0 < β) :
    Real.sign (smoothedSign γ β y) = Real.sign y := by
  rcases lt_trichotomy y 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg ((smoothedSign_neg_iff hγ hβ).mpr hlt), Real.sign_of_neg hlt]
  · simp
  · rw [Real.sign_of_pos ((smoothedSign_pos_iff hγ hβ).mpr hgt), Real.sign_of_pos hgt]

/-- For $\gamma > 0$ and $\beta > 0$, $\mathcal{S}$ is strictly increasing. -/
theorem strictMono_smoothedSign {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) :
    StrictMono (smoothedSign γ β) := fun _ _ hab ↦
  mul_lt_mul_of_pos_left (Real.tanh_strictMono (mul_lt_mul_of_pos_left hab hβ)) hγ

/-- Smoothness of $\mathcal{S}(y) = \gamma \tanh(\beta y)$. -/
theorem contDiff_smoothedSign (γ β : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (smoothedSign γ β) := by
  rw [smoothedSign_def]
  exact contDiff_const.mul (Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id))

/-- Exact derivative $\mathcal{S}'(y) = \gamma \beta / \cosh(\beta y)^2$. -/
theorem hasDerivAt_smoothedSign (γ β y : ℝ) :
    HasDerivAt (smoothedSign γ β) (γ * β / Real.cosh (β * y) ^ 2) y := by
  rw [smoothedSign_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ β * t) β y := by
    simpa using (hasDerivAt_id y).const_mul β
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.tanh (β * t)) ((1 / Real.cosh (β * y) ^ 2) * β) y :=
    (Real.hasDerivAt_tanh (β * y)).comp y h1
  convert h2.const_mul γ using 1
  ring

theorem deriv_smoothedSign (γ β y : ℝ) :
    deriv (smoothedSign γ β) y = γ * β / Real.cosh (β * y) ^ 2 :=
  (hasDerivAt_smoothedSign γ β y).deriv

/-- The derivative $\mathcal{S}'(y)$ attains its global maximum $\gamma\beta$ at $y = 0$. -/
theorem deriv_smoothedSign_le_at_zero {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (y : ℝ) :
    deriv (smoothedSign γ β) y ≤ deriv (smoothedSign γ β) 0 := by
  rw [deriv_smoothedSign, deriv_smoothedSign, mul_zero, Real.cosh_zero, one_pow, div_one]
  have hcosh : (1 : ℝ) ≤ Real.cosh (β * y) := Real.one_le_cosh (β * y)
  have hsq : (1 : ℝ) ≤ Real.cosh (β * y) ^ 2 := by nlinarith
  exact div_le_self (mul_nonneg hγ hβ) hsq

end SmoothedSign

section AugmentedNetwork

/-- Width schedule with input width `n`, `L + 1` hidden widths `hiddenWidth`, and output width
`outDim`. -/
def mlpWidthSchedule (n L outDim : ℕ) (hiddenWidth : Fin (L + 1) → ℕ) (i : Fin (L + 3)) : ℕ :=
  if h0 : i.val = 0 then n
  else if hL : i.val = L + 2 then outDim
  else hiddenWidth ⟨i.val - 1, by omega⟩

@[simp]
lemma mlpWidthSchedule_zero (n L outDim : ℕ) (hiddenWidth : Fin (L + 1) → ℕ) :
    mlpWidthSchedule n L outDim hiddenWidth 0 = n := by
  simp [mlpWidthSchedule]

@[simp]
lemma mlpWidthSchedule_last (n L outDim : ℕ) (hiddenWidth : Fin (L + 1) → ℕ) :
    mlpWidthSchedule n L outDim hiddenWidth (Fin.last (L + 2)) = outDim := by
  simp [mlpWidthSchedule]

/-- MLP specification of depth `L + 2` with input dimension `n`, hidden widths `hiddenWidth`,
output dimension `outDim`, and shared hidden activation `σ`. -/
def backboneSpec (n L outDim : ℕ) (hiddenWidth : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) :
    TauCeti.Neuromanifold.MLPSpec ℝ (L + 2) where
  width := mlpWidthSchedule n L outDim hiddenWidth
  activation := fun _ ↦ σ

/-- The ReSDF augmented MLP specification built directly on `TauCeti.Neuromanifold.MLPSpec`:
input width $n$, $L + 1$ hidden layers with activation $\sigma$, and affine output layer of
dimension $n + 1$. -/
def augmentedSpec (n L : ℕ) (hiddenWidth : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) :
    TauCeti.Neuromanifold.MLPSpec ℝ (L + 2) :=
  backboneSpec n L (n + 1) hiddenWidth σ

@[simp]
lemma augmentedSpec_width_zero (n L : ℕ) (hiddenWidth : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) :
    (augmentedSpec n L hiddenWidth σ).width 0 = n := by
  exact mlpWidthSchedule_zero n L (n + 1) hiddenWidth

@[simp]
lemma augmentedSpec_width_last (n L : ℕ) (hiddenWidth : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) :
    (augmentedSpec n L hiddenWidth σ).width (Fin.last (L + 2)) = n + 1 := by
  exact mlpWidthSchedule_last n L (n + 1) hiddenWidth

lemma augmentedSpec_activation (n L : ℕ) (hiddenWidth : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    (j : Fin (L + 1)) :
    (augmentedSpec n L hiddenWidth σ).activation j = σ := by rfl

/-- Raw $(n + 1)$-dimensional realization $\tilde{\Psi}_\theta(x) \in \mathbb{R}^{n+1}$ of the
augmented network evaluated on `EuclideanSpace ℝ (Fin n)`. -/
def augmentedRawOutput {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters)
    (x : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  fun i ↦
    (augmentedSpec n L hiddenWidth σ).realize θ
      (fun j ↦ x (j.cast (augmentedSpec_width_zero ..)))
      (i.cast (augmentedSpec_width_last ..).symm)

lemma augmentedRawOutput_apply {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) :
    augmentedRawOutput θ x i =
      (augmentedSpec n L hiddenWidth σ).realize θ
        (fun j ↦ x (j.cast (augmentedSpec_width_zero n L hiddenWidth σ)))
        (i.cast (augmentedSpec_width_last n L hiddenWidth σ).symm) := by rfl

/-- Primary scalar head $\psi_\theta(x) \in \mathbb{R}$ (`eq:AugNet`, coordinate $0$). -/
def augmentedScalarOutput {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  augmentedRawOutput θ x 0

lemma augmentedScalarOutput_apply {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters) (x : EuclideanSpace ℝ (Fin n)) :
    augmentedScalarOutput θ x = augmentedRawOutput θ x 0 := by rfl

/-- Auxiliary vector head $\Psi_\theta(x) \in \mathbb{R}^n$ (`eq:AugNet`, coordinates
$1, \dots, n$). -/
def augmentedVectorOutput {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ augmentedRawOutput θ x i.succ

lemma augmentedVectorOutput_apply {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters) (x : EuclideanSpace ℝ (Fin n)) :
    augmentedVectorOutput θ x =
      WithLp.toLp 2 fun i : Fin n ↦ augmentedRawOutput θ x i.succ := by rfl

/-- Hard-constrained SDF ansatz $u_\theta(x) = \mathcal{S}(\phi(x)) |\psi_\theta(x)|$. -/
noncomputable def augmentedSDF {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    (γ β : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  smoothedSign γ β (φ x) * |augmentedScalarOutput θ x|

lemma augmentedSDF_apply {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    (γ β : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters) (x : EuclideanSpace ℝ (Fin n)) :
    augmentedSDF γ β φ θ x = smoothedSign γ β (φ x) * |augmentedScalarOutput θ x| := by rfl

/-- Hard-constrained unit-norm auxiliary gradient ansatz
$V_\theta(x) = \Psi_\theta(x) / \|\Psi_\theta(x)\|$. -/
noncomputable def augmentedGrad {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖augmentedVectorOutput θ x‖⁻¹ • augmentedVectorOutput θ x

lemma augmentedGrad_apply {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters) (x : EuclideanSpace ℝ (Fin n)) :
    augmentedGrad θ x = ‖augmentedVectorOutput θ x‖⁻¹ • augmentedVectorOutput θ x := by rfl

/-- Hard constraint (i-a): the augmented SDF ansatz automatically vanishes on the target interface
$\{\phi = 0\}$. -/
theorem augmentedSDF_eq_zero_of_zero {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    (γ β : ℝ) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters) {x : EuclideanSpace ℝ (Fin n)}
    (hx : φ x = 0) :
    augmentedSDF γ β φ θ x = 0 := by
  simp [augmentedSDF_apply, hx]

/-- Hard constraint (i-b): for $\gamma, \beta > 0$, $u_\theta(x)$ never has the opposite sign to
$\phi(x)$. -/
theorem mul_augmentedSDF_nonneg {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ φ x * augmentedSDF γ β φ θ x := by
  rw [augmentedSDF_apply, ← mul_assoc]
  refine mul_nonneg ?_ (abs_nonneg _)
  rcases lt_trichotomy (φ x) 0 with hlt | h0 | hgt
  · exact mul_nonneg_of_nonpos_of_nonpos hlt.le ((smoothedSign_neg_iff hγ hβ).mpr hlt).le
  · simp [h0]
  · exact mul_nonneg hgt.le ((smoothedSign_pos_iff hγ hβ).mpr hgt).le

/-- Hard constraint (i-c): whenever the scalar head is nonzero off the interface, $u_\theta$
satisfies the exact sign condition $\mathrm{sgn}(u_\theta(x)) = \mathrm{sgn}(\phi(x))$. -/
theorem sign_augmentedSDF {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters) {x : EuclideanSpace ℝ (Fin n)}
    (hψ : φ x ≠ 0 → augmentedScalarOutput θ x ≠ 0) :
    Real.sign (augmentedSDF γ β φ θ x) = Real.sign (φ x) := by
  rcases lt_trichotomy (φ x) 0 with hlt | h0 | hgt
  · have hpos : 0 < |augmentedScalarOutput θ x| := abs_pos.mpr (hψ hlt.ne)
    have hneg : smoothedSign γ β (φ x) < 0 := (smoothedSign_neg_iff hγ hβ).mpr hlt
    rw [augmentedSDF_apply, Real.sign_of_neg (mul_neg_of_neg_of_pos hneg hpos),
      Real.sign_of_neg hlt]
  · rw [augmentedSDF_eq_zero_of_zero γ β θ h0, h0, Real.sign_zero]
  · have hpos : 0 < |augmentedScalarOutput θ x| := abs_pos.mpr (hψ hgt.ne')
    have hS : 0 < smoothedSign γ β (φ x) := (smoothedSign_pos_iff hγ hβ).mpr hgt
    rw [augmentedSDF_apply, Real.sign_of_pos (mul_pos hS hpos), Real.sign_of_pos hgt]

/-- Hard constraint (ii): wherever the auxiliary head $\Psi_\theta(x)$ is nonzero, the normalized
vector $V_\theta(x)$ lies on the unit sphere $S^{n-1}$. -/
theorem norm_augmentedGrad_eq_one {n L : ℕ} {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    (θ : (augmentedSpec n L hiddenWidth σ).Parameters) {x : EuclideanSpace ℝ (Fin n)}
    (hΨ : augmentedVectorOutput θ x ≠ 0) :
    ‖augmentedGrad θ x‖ = 1 := by
  have hpos : 0 < ‖augmentedVectorOutput θ x‖ := norm_pos_iff.mpr hΨ
  rw [augmentedGrad_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Total scalar parameter count $\sum_{i=0}^{L-1} d_{i+1}(d_i + 1)$ of an `MLPSpec`. -/
def mlpParamCount {K : Type*} {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec K L) : ℕ :=
  ∑ i : Fin L, A.width i.succ * (A.width i.castSucc + 1)

private lemma mlpWidthSchedule_eq_of_lt {n L out₁ out₂ : ℕ} {hiddenWidth : Fin (L + 1) → ℕ}
    {i : Fin (L + 3)} (hi : i.val < L + 2) :
    mlpWidthSchedule n L out₁ hiddenWidth i = mlpWidthSchedule n L out₂ hiddenWidth i := by
  have hne : i.val ≠ L + 2 := hi.ne
  simp [mlpWidthSchedule, hne]

/-- Sharing hidden layers in the augmented network requires strictly fewer parameters than using
two separate networks (output dimensions $1$ and $n$) with identical hidden widths, provided the
first hidden layer has positive width (`main.tex:293-294`). -/
theorem augmentedParamCount_lt_two_separate {n L : ℕ} (hiddenWidth : Fin (L + 1) → ℕ)
    (σ : ℝ → ℝ) (hpos : 0 < hiddenWidth 0) :
    mlpParamCount (augmentedSpec n L hiddenWidth σ) <
      mlpParamCount (backboneSpec n L 1 hiddenWidth σ) +
      mlpParamCount (backboneSpec n L n hiddenWidth σ) := by
  simp only [mlpParamCount, augmentedSpec, backboneSpec, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _, ?_⟩
  · have hc_lt : i.castSucc.val < L + 2 := i.isLt
    have hc1 := mlpWidthSchedule_eq_of_lt (n := n) (L := L) (out₁ := n + 1) (out₂ := 1)
      (hiddenWidth := hiddenWidth) hc_lt
    have hc2 := mlpWidthSchedule_eq_of_lt (n := n) (L := L) (out₁ := n) (out₂ := 1)
      (hiddenWidth := hiddenWidth) hc_lt
    rw [hc1, hc2]
    by_cases hlast : i.val = L + 1
    · have hs_eq : i.succ = Fin.last (L + 2) := Fin.ext (by simp [hlast])
      rw [hs_eq, mlpWidthSchedule_last, mlpWidthSchedule_last, mlpWidthSchedule_last]
      rw [add_mul, one_mul, add_comm]
    · have hs_lt : i.succ.val < L + 2 := by
        have := i.isLt; simp only [Fin.val_succ]; omega
      have hs1 := mlpWidthSchedule_eq_of_lt (n := n) (L := L) (out₁ := n + 1) (out₂ := 1)
        (hiddenWidth := hiddenWidth) hs_lt
      have hs2 := mlpWidthSchedule_eq_of_lt (n := n) (L := L) (out₁ := n) (out₂ := 1)
        (hiddenWidth := hiddenWidth) hs_lt
      rw [hs1, hs2]
      exact Nat.le_add_right _ _
  · set i0 : Fin (L + 2) := ⟨0, Nat.succ_pos _⟩
    have hc0 : i0.castSucc = 0 := Fin.ext rfl
    have hs_lt : i0.succ.val < L + 2 := by simp [i0]
    have hs1 := mlpWidthSchedule_eq_of_lt (n := n) (L := L) (out₁ := n + 1) (out₂ := 1)
      (hiddenWidth := hiddenWidth) hs_lt
    have hs2 := mlpWidthSchedule_eq_of_lt (n := n) (L := L) (out₁ := n) (out₂ := 1)
      (hiddenWidth := hiddenWidth) hs_lt
    have hs_val : mlpWidthSchedule n L 1 hiddenWidth i0.succ = hiddenWidth 0 := by
      simp [mlpWidthSchedule, i0]
    rw [hc0, mlpWidthSchedule_zero, mlpWidthSchedule_zero, mlpWidthSchedule_zero,
      hs1, hs2, hs_val]
    have hmul : 0 < hiddenWidth 0 * (n + 1) := Nat.mul_pos hpos (Nat.succ_pos n)
    omega

end AugmentedNetwork

/-! ### Continuous and Discrete Loss Functionals (`sec:objective`) -/

section ContinuousLossesNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Continuous shortest-path term $\int_\Omega |\phi(x - u(x) V(x))|^2\,d\mu$
(second term of `\label{eq:total}`). -/
noncomputable def lossSP (μ : Measure E) (Ω : Set E) (φ u : E → ℝ) (V : E → E) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ENNReal.ofReal (|φ (x - u x • V x)| ^ 2) ∂μ

lemma lossSP_def (μ : Measure E) (Ω : Set E) (φ u : E → ℝ) (V : E → E) :
    lossSP μ Ω φ u V = ∫⁻ x in Ω, ENNReal.ofReal (|φ (x - u x • V x)| ^ 2) ∂μ := by rfl

/-- Continuous singularity-regularizing term
$\int_\Omega \|V(x) - V(x - \eta u(x) V(x))\|^2\,d\mu$ (third term of `\label{eq:total}`). -/
noncomputable def lossRS (μ : Measure E) (Ω : Set E) (η : ℝ) (u : E → ℝ) (V : E → E) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ENNReal.ofReal (‖V x - V (x - (η * u x) • V x)‖ ^ 2) ∂μ

lemma lossRS_def (μ : Measure E) (Ω : Set E) (η : ℝ) (u : E → ℝ) (V : E → E) :
    lossRS μ Ω η u V =
      ∫⁻ x in Ω, ENNReal.ofReal (‖V x - V (x - (η * u x) • V x)‖ ^ 2) ∂μ := by rfl

/-- Exact a.e. characterization of `lossSP = 0` under a.e. measurability of the pullback. -/
theorem lossSP_eq_zero_iff {μ : Measure E} {Ω : Set E} {φ u : E → ℝ} {V : E → E}
    (hm : AEMeasurable (fun x ↦ φ (x - u x • V x)) (μ.restrict Ω)) :
    lossSP μ Ω φ u V = 0 ↔ ∀ᵐ x ∂μ.restrict Ω, φ (x - u x • V x) = 0 := by
  have hm' : AEMeasurable (fun x ↦ ENNReal.ofReal (|φ (x - u x • V x)| ^ 2)) (μ.restrict Ω) :=
    ((hm.norm).pow_const 2).ennreal_ofReal
  rw [lossSP_def, lintegral_eq_zero_iff' hm']
  refine Filter.eventually_congr (Eventually.of_forall fun x ↦ ?_)
  simp [ENNReal.ofReal_eq_zero]

/-- Exact a.e. characterization of `lossRS = 0` under a.e. measurability of the ray difference. -/
theorem lossRS_eq_zero_iff [BorelSpace E] {μ : Measure E} {Ω : Set E} {η : ℝ}
    {u : E → ℝ} {V : E → E}
    (hm : AEMeasurable (fun x ↦ V x - V (x - (η * u x) • V x)) (μ.restrict Ω)) :
    lossRS μ Ω η u V = 0 ↔ ∀ᵐ x ∂μ.restrict Ω, V x = V (x - (η * u x) • V x) := by
  have hm' : AEMeasurable (fun x ↦ ENNReal.ofReal (‖V x - V (x - (η * u x) • V x)‖ ^ 2))
      (μ.restrict Ω) := ((hm.norm).pow_const 2).ennreal_ofReal
  rw [lossRS_def, lintegral_eq_zero_iff' hm']
  refine Filter.eventually_congr (Eventually.of_forall fun x ↦ ?_)
  simp [sub_eq_zero]

end ContinuousLossesNormed

section ContinuousLossesInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- Variational eikonal energy $\mathcal{E}(u) = \int_\Omega (\|\nabla u(x)\| - 1)^2\,d\mu$,
valued in $\mathbb{R}_{\ge 0}^\infty$ to avoid Bochner
non-integrability defaults. -/
noncomputable def eikonalEnergy (μ : Measure E) (Ω : Set E) (u : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ENNReal.ofReal ((‖gradient u x‖ - 1) ^ 2) ∂μ

lemma eikonalEnergy_def (μ : Measure E) (Ω : Set E) (u : E → ℝ) :
    eikonalEnergy μ Ω u = ∫⁻ x in Ω, ENNReal.ofReal ((‖gradient u x‖ - 1) ^ 2) ∂μ := by rfl

/-- Boundary-penalized variational eikonal objective
$\mathcal{E}(u) + \int_\Gamma |u|\,d\mu_\Gamma$ (`\label{eq:eik_variational}`, `main.tex:222`),
taking explicit bulk measure $\mu$ on $\Omega$ and interface measure $\mu_\Gamma$ on $\Gamma$. -/
noncomputable def eikonalVariationalEnergy (μ μΓ : Measure E) (Ω Γ : Set E) (u : E → ℝ) :
    ℝ≥0∞ :=
  eikonalEnergy μ Ω u + ∫⁻ x in Γ, ENNReal.ofReal |u x| ∂μΓ

lemma eikonalVariationalEnergy_def (μ μΓ : Measure E) (Ω Γ : Set E) (u : E → ℝ) :
    eikonalVariationalEnergy μ μΓ Ω Γ u =
      eikonalEnergy μ Ω u + ∫⁻ x in Γ, ENNReal.ofReal |u x| ∂μΓ := by rfl

/-- Continuous gradient-matching term $\int_\Omega \|\nabla u(x) - V(x)\|^2\,d\mu$
(first term of `\label{eq:total}`). -/
noncomputable def lossGM (μ : Measure E) (Ω : Set E) (u : E → ℝ) (V : E → E) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ENNReal.ofReal (‖gradient u x - V x‖ ^ 2) ∂μ

lemma lossGM_def (μ : Measure E) (Ω : Set E) (u : E → ℝ) (V : E → E) :
    lossGM μ Ω u V = ∫⁻ x in Ω, ENNReal.ofReal (‖gradient u x - V x‖ ^ 2) ∂μ := by rfl

/-- Splitting-regularized HQS functional
$\int_\Gamma |u|\,d\mu_\Gamma + \int_\Omega (\|V\| - 1)^2\,d\mu +
\lambda \int_\Omega \|\nabla u - V\|^2\,d\mu$ (`\label{eq:HQS}`, `main.tex:323`). -/
noncomputable def hqsSplittingLoss (μ μΓ : Measure E) (Ω Γ : Set E) (lam : ℝ≥0∞) (u : E → ℝ)
    (V : E → E) : ℝ≥0∞ :=
  (∫⁻ x in Γ, ENNReal.ofReal |u x| ∂μΓ) +
    (∫⁻ x in Ω, ENNReal.ofReal ((‖V x‖ - 1) ^ 2) ∂μ) +
    lam * lossGM μ Ω u V

lemma hqsSplittingLoss_def (μ μΓ : Measure E) (Ω Γ : Set E) (lam : ℝ≥0∞) (u : E → ℝ)
    (V : E → E) :
    hqsSplittingLoss μ μΓ Ω Γ lam u V =
      (∫⁻ x in Γ, ENNReal.ofReal |u x| ∂μΓ) +
        (∫⁻ x in Ω, ENNReal.ofReal ((‖V x‖ - 1) ^ 2) ∂μ) +
        lam * lossGM μ Ω u V := by rfl

/-- Under the augmented-network hard constraints ($u|_{\Gamma} = 0$ and $\|V(x)\| = 1$ on $\Omega$),
the boundary and unit-norm terms in `\label{eq:HQS}` vanish identically, reducing `hqsSplittingLoss`
to $\lambda \cdot \mathcal{L}_{\mathrm{GM}}(u, V)$ (`main.tex:324-326`). -/
theorem hqsSplittingLoss_eq_mul_lossGM (μ μΓ : Measure E) {Ω Γ : Set E}
    (hΩ : MeasurableSet Ω) (hΓ : MeasurableSet Γ) (lam : ℝ≥0∞)
    {u : E → ℝ} {V : E → E} (huΓ : ∀ x ∈ Γ, u x = 0) (hV : ∀ x ∈ Ω, ‖V x‖ = 1) :
    hqsSplittingLoss μ μΓ Ω Γ lam u V = lam * lossGM μ Ω u V := by
  have h1 : (∫⁻ x in Γ, ENNReal.ofReal |u x| ∂μΓ) = 0 := by
    have hae : (fun x ↦ ENNReal.ofReal |u x|) =ᵐ[μΓ.restrict Γ] fun _ ↦ 0 := by
      change ∀ᵐ x ∂μΓ.restrict Γ, ENNReal.ofReal |u x| = 0
      rw [ae_restrict_iff' hΓ]
      exact Eventually.of_forall fun x hx ↦ by simp [huΓ x hx]
    rw [lintegral_congr_ae hae, lintegral_zero]
  have h2 : (∫⁻ x in Ω, ENNReal.ofReal ((‖V x‖ - 1) ^ 2) ∂μ) = 0 := by
    have hae : (fun x ↦ ENNReal.ofReal ((‖V x‖ - 1) ^ 2)) =ᵐ[μ.restrict Ω] fun _ ↦ 0 := by
      change ∀ᵐ x ∂μ.restrict Ω, ENNReal.ofReal ((‖V x‖ - 1) ^ 2) = 0
      rw [ae_restrict_iff' hΩ]
      exact Eventually.of_forall fun x hx ↦ by simp [hV x hx]
    rw [lintegral_congr_ae hae, lintegral_zero]
  rw [hqsSplittingLoss_def, h1, h2, zero_add, zero_add]

/-- Continuous total ReSDF loss functional $\mathcal{L}(u, V)$, valued in
$\mathbb{R}_{\ge 0}^\infty$ so that vanishing is equivalent to a.e. vanishing of all three
integrands without hidden integrability artifacts. -/
noncomputable def totalLoss (μ : Measure E) (Ω : Set E) (φ : E → ℝ) (η : ℝ)
    (u : E → ℝ) (V : E → E) : ℝ≥0∞ :=
  lossGM μ Ω u V + lossSP μ Ω φ u V + lossRS μ Ω η u V

lemma totalLoss_def (μ : Measure E) (Ω : Set E) (φ : E → ℝ) (η : ℝ) (u : E → ℝ) (V : E → E) :
    totalLoss μ Ω φ η u V = lossGM μ Ω u V + lossSP μ Ω φ u V + lossRS μ Ω η u V := by rfl

/-- Real-valued Bochner-integral version of $\mathcal{L}(u, V)$. -/
noncomputable def totalLossReal (μ : Measure E) (Ω : Set E) (φ : E → ℝ) (η : ℝ)
    (u : E → ℝ) (V : E → E) : ℝ :=
  (∫ x in Ω, ‖gradient u x - V x‖ ^ 2 ∂μ) +
    (∫ x in Ω, |φ (x - u x • V x)| ^ 2 ∂μ) +
    (∫ x in Ω, ‖V x - V (x - (η * u x) • V x)‖ ^ 2 ∂μ)

lemma totalLossReal_def (μ : Measure E) (Ω : Set E) (φ : E → ℝ) (η : ℝ)
    (u : E → ℝ) (V : E → E) :
    totalLossReal μ Ω φ η u V =
      (∫ x in Ω, ‖gradient u x - V x‖ ^ 2 ∂μ) +
        (∫ x in Ω, |φ (x - u x • V x)| ^ 2 ∂μ) +
        (∫ x in Ω, ‖V x - V (x - (η * u x) • V x)‖ ^ 2 ∂μ) := by rfl

/-- When all three integrands are integrable on $\Omega$, `ENNReal.ofReal (totalLossReal ...)`
equals `totalLoss ...`. -/
theorem ofReal_totalLossReal_eq_totalLoss {μ : Measure E} {Ω : Set E} {φ : E → ℝ} {η : ℝ}
    {u : E → ℝ} {V : E → E}
    (h1 : IntegrableOn (fun x ↦ ‖gradient u x - V x‖ ^ 2) Ω μ)
    (h2 : IntegrableOn (fun x ↦ |φ (x - u x • V x)| ^ 2) Ω μ)
    (h3 : IntegrableOn (fun x ↦ ‖V x - V (x - (η * u x) • V x)‖ ^ 2) Ω μ) :
    ENNReal.ofReal (totalLossReal μ Ω φ η u V) = totalLoss μ Ω φ η u V := by
  have hi1 : 0 ≤ ∫ x in Ω, ‖gradient u x - V x‖ ^ 2 ∂μ :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hi2 : 0 ≤ ∫ x in Ω, |φ (x - u x • V x)| ^ 2 ∂μ :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hi3 : 0 ≤ ∫ x in Ω, ‖V x - V (x - (η * u x) • V x)‖ ^ 2 ∂μ :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  rw [totalLossReal_def, totalLoss_def, lossGM_def, lossSP_def, lossRS_def,
    ENNReal.ofReal_add (add_nonneg hi1 hi2) hi3, ENNReal.ofReal_add hi1 hi2,
    ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun _ ↦ sq_nonneg _)]

/-- `totalLoss` vanishes if and only if all three constituent loss integrals vanish. -/
theorem totalLoss_eq_zero_iff (μ : Measure E) (Ω : Set E) (φ : E → ℝ) (η : ℝ)
    (u : E → ℝ) (V : E → E) :
    totalLoss μ Ω φ η u V = 0 ↔
      lossGM μ Ω u V = 0 ∧ lossSP μ Ω φ u V = 0 ∧ lossRS μ Ω η u V = 0 := by
  simp only [totalLoss_def, add_eq_zero, and_assoc]

/-- Exact a.e. characterization of `lossGM = 0` under a.e. measurability of `V`. -/
theorem lossGM_eq_zero_iff [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} {Ω : Set E}
    {u : E → ℝ} {V : E → E} (hV : AEMeasurable V (μ.restrict Ω)) :
    lossGM μ Ω u V = 0 ↔ ∀ᵐ x ∂μ.restrict Ω, gradient u x = V x := by
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (‖gradient u x - V x‖ ^ 2)) (μ.restrict Ω) :=
    ((((TauCeti.measurable_gradient u).aemeasurable.sub hV).norm).pow_const 2).ennreal_ofReal
  rw [lossGM_def, lintegral_eq_zero_iff' hm]
  refine Filter.eventually_congr (Eventually.of_forall fun x ↦ ?_)
  simp [sub_eq_zero]

end ContinuousLossesInner

section DiscreteLossesNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete shortest-path loss $\mathcal{L}_{\mathrm{SP}}$. -/
noncomputable def discreteLossSP (𝒟 : Finset E) (φ u : E → ℝ) (V : E → E) : ℝ :=
  (𝒟.card : ℝ)⁻¹ * ∑ x ∈ 𝒟, |φ (x - u x • V x)| ^ 2

lemma discreteLossSP_def (𝒟 : Finset E) (φ u : E → ℝ) (V : E → E) :
    discreteLossSP 𝒟 φ u V = (𝒟.card : ℝ)⁻¹ * ∑ x ∈ 𝒟, |φ (x - u x • V x)| ^ 2 := by rfl

/-- Discrete regularizing-singularity loss $\mathcal{L}_{\mathrm{RS}}$. -/
noncomputable def discreteLossRS (𝒟 : Finset E) (η : ℝ) (u : E → ℝ) (V : E → E) : ℝ :=
  (𝒟.card : ℝ)⁻¹ * ∑ x ∈ 𝒟, ‖V x - V (x - (η * u x) • V x)‖ ^ 2

lemma discreteLossRS_def (𝒟 : Finset E) (η : ℝ) (u : E → ℝ) (V : E → E) :
    discreteLossRS 𝒟 η u V =
      (𝒟.card : ℝ)⁻¹ * ∑ x ∈ 𝒟, ‖V x - V (x - (η * u x) • V x)‖ ^ 2 := by rfl

/-- Stop-gradient variant of $\mathcal{L}_{\mathrm{RS}}$ (`main.tex:390`) where the nested
evaluation uses a detached target field $\hat{V}$. -/
noncomputable def discreteLossRSStopGrad (𝒟 : Finset E) (η : ℝ) (u : E → ℝ) (V Vhat : E → E) :
    ℝ :=
  (𝒟.card : ℝ)⁻¹ * ∑ x ∈ 𝒟, ‖V x - Vhat (x - (η * u x) • V x)‖ ^ 2

lemma discreteLossRSStopGrad_self (𝒟 : Finset E) (η : ℝ) (u : E → ℝ) (V : E → E) :
    discreteLossRSStopGrad 𝒟 η u V V = discreteLossRS 𝒟 η u V := by rfl

lemma discreteLossSP_nonneg (𝒟 : Finset E) (φ u : E → ℝ) (V : E → E) :
    0 ≤ discreteLossSP 𝒟 φ u V :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma discreteLossRS_nonneg (𝒟 : Finset E) (η : ℝ) (u : E → ℝ) (V : E → E) :
    0 ≤ discreteLossRS 𝒟 η u V :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end DiscreteLossesNormed

section DiscreteLossesInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Discrete PINN eikonal loss:
$\mathcal{L}_{\mathrm{Eik}} = \frac{1}{|\mathcal{D}|} \sum_{x \in \mathcal{D}} (\|\nabla u(x)\|
- 1)^2 + \lambda \mathcal{L}_R$. -/
noncomputable def pinnEikonalLoss (𝒟 : Finset E) (u : E → ℝ) (lam penalty : ℝ) : ℝ :=
  (𝒟.card : ℝ)⁻¹ * (∑ x ∈ 𝒟, (‖gradient u x‖ - 1) ^ 2) + lam * penalty

lemma pinnEikonalLoss_def (𝒟 : Finset E) (u : E → ℝ) (lam penalty : ℝ) :
    pinnEikonalLoss 𝒟 u lam penalty =
      (𝒟.card : ℝ)⁻¹ * (∑ x ∈ 𝒟, (‖gradient u x‖ - 1) ^ 2) + lam * penalty := by rfl

/-- Discrete gradient-matching loss $\mathcal{L}_{\mathrm{GM}}$. -/
noncomputable def discreteLossGM (𝒟 : Finset E) (u : E → ℝ) (V : E → E) : ℝ :=
  (𝒟.card : ℝ)⁻¹ * ∑ x ∈ 𝒟, ‖gradient u x - V x‖ ^ 2

lemma discreteLossGM_def (𝒟 : Finset E) (u : E → ℝ) (V : E → E) :
    discreteLossGM 𝒟 u V = (𝒟.card : ℝ)⁻¹ * ∑ x ∈ 𝒟, ‖gradient u x - V x‖ ^ 2 := by rfl

/-- Discrete total ReSDF loss $\mathcal{L}_{\mathrm{total}} = \mathcal{L}_{\mathrm{GM}} +
\mathcal{L}_{\mathrm{SP}} + \mathcal{L}_{\mathrm{RS}}$. -/
noncomputable def discreteTotalLoss (𝒟 : Finset E) (φ : E → ℝ) (η : ℝ) (u : E → ℝ) (V : E → E) :
    ℝ :=
  discreteLossGM 𝒟 u V + discreteLossSP 𝒟 φ u V + discreteLossRS 𝒟 η u V

lemma discreteTotalLoss_def (𝒟 : Finset E) (φ : E → ℝ) (η : ℝ) (u : E → ℝ) (V : E → E) :
    discreteTotalLoss 𝒟 φ η u V =
      discreteLossGM 𝒟 u V + discreteLossSP 𝒟 φ u V + discreteLossRS 𝒟 η u V := by rfl

lemma discreteLossGM_nonneg (𝒟 : Finset E) (u : E → ℝ) (V : E → E) :
    0 ≤ discreteLossGM 𝒟 u V :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma discreteTotalLoss_nonneg (𝒟 : Finset E) (φ : E → ℝ) (η : ℝ) (u : E → ℝ) (V : E → E) :
    0 ≤ discreteTotalLoss 𝒟 φ η u V :=
  add_nonneg (add_nonneg (discreteLossGM_nonneg ..) (discreteLossSP_nonneg ..))
    (discreteLossRS_nonneg ..)

/-- On a nonempty collocation set $\mathcal{D}$, `discreteTotalLoss` vanishes if and only if
gradient matching, shortest-path landing, and ray constancy hold at every $x \in \mathcal{D}$. -/
theorem discreteTotalLoss_eq_zero_iff {𝒟 : Finset E} (h𝒟 : 𝒟.Nonempty) (φ : E → ℝ) (η : ℝ)
    (u : E → ℝ) (V : E → E) :
    discreteTotalLoss 𝒟 φ η u V = 0 ↔
      (∀ x ∈ 𝒟, gradient u x = V x) ∧
      (∀ x ∈ 𝒟, φ (x - u x • V x) = 0) ∧
      (∀ x ∈ 𝒟, V x = V (x - (η * u x) • V x)) := by
  have hcard : (𝒟.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr h𝒟.card_pos.ne')
  rw [discreteTotalLoss_def,
    add_eq_zero_iff_of_nonneg (add_nonneg (discreteLossGM_nonneg ..) (discreteLossSP_nonneg ..))
      (discreteLossRS_nonneg ..),
    add_eq_zero_iff_of_nonneg (discreteLossGM_nonneg ..) (discreteLossSP_nonneg ..),
    and_assoc]
  simp only [discreteLossGM_def, discreteLossSP_def, discreteLossRS_def, mul_eq_zero, hcard,
    false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

end DiscreteLossesInner

end Papers.arxiv_2305_08174
