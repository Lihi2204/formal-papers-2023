module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Derumigny, Johannes Schmidt-Hieber,
   "Lower bounds for the trade-off between bias and mean absolute deviation", arXiv:2303.11706,
   https://arxiv.org/abs/2303.11706, DOI: https://doi.org/10.1016/j.spl.2024.110182. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11706.HolderSmoothness

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.MetricSpace.Holder

/-!
# $\beta$-Hölder Rescaling Estimate and Smooth Bump Kernel (`arXiv:2303.11706`)

This module establishes the rescaling norm inequality
$\|h^\beta K((\cdot - x_0)/h)\|_{\mathscr{C}^\beta(\mathbb{R})} \le
\|K\|_{\mathscr{C}^\beta(\mathbb{R})}$ for $0 < h \le 1$, membership of localized
perturbation families in $\mathscr{C}^\beta(R)$, and the existence of a smooth compactly supported
kernel $K \in \mathscr{C}^\beta(\mathbb{R})$ with $K(0) = 1$,
$\|K\|_{\mathscr{C}^\beta(\mathbb{R})} \ge 1$, and $0 < \|K\|_2^2 < \infty$.

## Main declarations

- **Rescaling inequalities**: `hasHolderDerivsOn_rescale`, `eholderNormOn_rescale_le`,
  `holderNormOn_rescale_le`, `rescale_mem_holderClass`, `rescale_mem_holderBall`.
- **Smooth bump kernel**: `bumpKernel`, `bumpKernel_zero`, `bumpKernel_nonneg`,
  `bumpKernel_le_one`, `bumpKernel_contDiff`, `bumpKernel_hasCompactSupport`,
  `bumpKernel_mem_holderClass`, `one_le_holderNormOn_bumpKernel`, `integrable_bumpKernel_sq`,
  `bumpKernel_sq_integral_pos`.

## Source correspondence

Corresponds to Section 4 of `main_StatsAndProbLetters.tex`
(`arXiv:2303.11706`, lines 614–620):
- Rescaling estimate $\|h^\beta K((\cdot - x_0)/h)\|_{\mathscr{C}^\beta(\mathbb{R})} \le
  \|K\|_{\mathscr{C}^\beta(\mathbb{R})}$ for $0 < h \le 1$ and inclusion
  $\mathscr{F} \subseteq \mathscr{C}^\beta(R)$: `hasHolderDerivsOn_rescale`,
  `eholderNormOn_rescale_le`, `holderNormOn_rescale_le`, `rescale_mem_holderClass`,
  `rescale_mem_holderBall`.
- Existence of $K \in \mathscr{C}^\beta(\mathbb{R})$ with $K(0) = 1$ and $\|K\|_2 < \infty$:
  `bumpKernel`, `bumpKernel_zero`, `bumpKernel_mem_holderClass`, `one_le_holderNormOn_bumpKernel`,
  `integrable_bumpKernel_sq`, `bumpKernel_sq_integral_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11706

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Rescaling estimates on $\mathscr{C}^\beta(\mathbb{R})$ and $\mathscr{C}^\beta(R)$ -/

private theorem iteratedDeriv_rescale_eq {l : ℕ} {K : ℝ → ℝ} (hK : ContDiff ℝ l K)
    (x₀ h c x : ℝ) :
    iteratedDeriv l (fun z ↦ c * K ((z - x₀) / h)) x =
      c * (h⁻¹) ^ l * iteratedDeriv l K ((x - x₀) / h) := by
  let φ : ℝ → ℝ := fun u ↦ K (h⁻¹ * u)
  have hfun : (fun z ↦ c * K ((z - x₀) / h)) = fun z ↦ c * φ (z - x₀) := by
    ext z; simp [φ, div_eq_inv_mul]
  rw [hfun, iteratedDeriv_const_mul_field]
  have hshift := congrFun (iteratedDeriv_comp_sub_const l φ x₀) x
  have hmul := congrFun (iteratedDeriv_comp_const_mul hK h⁻¹) (x - x₀)
  change c * iteratedDeriv l (fun z ↦ φ (z - x₀)) x = _
  rw [hshift, hmul, ← div_eq_inv_mul, mul_assoc]

/-- Rescaling `x ↦ h ^ β * K ((x - x₀) / h)` preserves `HasHolderDerivsOn` on `ℝ`. -/
theorem hasHolderDerivsOn_rescale {β : ℝ} (hβ : 0 < β) (x₀ h : ℝ)
    {K : ℝ → ℝ} (hK : K ∈ holderClass β Set.univ) :
    HasHolderDerivsOn β Set.univ (fun x ↦ h ^ β * K ((x - x₀) / h)) := by
  have hKc : ContDiff ℝ (holderFloor β) K :=
    contDiffOn_univ.mp (contDiffOn_of_mem_holderClass hK)
  have hgc : ContDiff ℝ (holderFloor β) (fun x ↦ h ^ β * K ((x - x₀) / h)) :=
    contDiff_const.mul (hKc.comp ((contDiff_id.sub contDiff_const).div_const h))
  rw [hasHolderDerivsOn_iff]
  refine ⟨hβ, fun l hl ↦ ?_⟩
  rw [iteratedDerivWithin_univ, differentiableOn_univ]
  exact hgc.differentiable_iteratedDeriv l (by exact_mod_cast hl)

/-- **Rescaling estimate for extended $\beta$-Hölder norms**: for `0 < β`, `x₀ : ℝ`, `0 < h ≤ 1`,
and `K ∈ holderClass β Set.univ`, the rescaled function `x ↦ h ^ β * K ((x - x₀) / h)` has
extended `β`-Hölder norm on `ℝ` bounded above by `eholderNormOn β Set.univ K`. -/
theorem eholderNormOn_rescale_le {β : ℝ} (hβ : 0 < β) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) {K : ℝ → ℝ} (hK : K ∈ holderClass β Set.univ) :
    eholderNormOn β Set.univ (fun x ↦ h ^ β * K ((x - x₀) / h)) ≤ eholderNormOn β Set.univ K := by
  have hKc : ContDiff ℝ (holderFloor β) K :=
    contDiffOn_univ.mp (contDiffOn_of_mem_holderClass hK)
  let g : ℝ → ℝ := fun x ↦ h ^ β * K ((x - x₀) / h)
  have hderiv : ∀ l ≤ holderFloor β, ∀ x : ℝ,
      iteratedDeriv l g x = h ^ (β - l) * iteratedDeriv l K ((x - x₀) / h) := by
    intro l hl x
    have hKl : ContDiff ℝ l K := hKc.of_le (by exact_mod_cast hl)
    rw [iteratedDeriv_rescale_eq hKl x₀ h (h ^ β) x]
    have hpow : h ^ β * (h⁻¹) ^ l = h ^ (β - l) := by
      rw [← Real.rpow_natCast (h⁻¹) l, Real.inv_rpow hh.le, ← Real.rpow_neg hh.le,
        ← Real.rpow_add hh, sub_eq_add_neg]
    rw [hpow]
  rw [eholderNormOn_def, eholderNormOn_def]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun l hl ↦ ?_
    have hl' : l ≤ holderFloor β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hβl : 0 ≤ β - l := by
      have : (l : ℝ) ≤ holderFloor β := by exact_mod_cast hl'
      linarith [holderFloor_lt hβ]
    have hrpow_nonneg : 0 ≤ h ^ (β - l) := Real.rpow_nonneg hh.le _
    have hrpow_le_one : h ^ (β - l) ≤ 1 := Real.rpow_le_one hh.le hh1 hβl
    refine iSup_le fun x ↦ iSup_le fun _ ↦ ?_
    rw [iteratedDerivWithin_univ, hderiv l hl' x, abs_mul, abs_of_nonneg hrpow_nonneg]
    calc
      ENNReal.ofReal (h ^ (β - l) * |iteratedDeriv l K ((x - x₀) / h)|)
          ≤ ENNReal.ofReal (1 * |iteratedDeriv l K ((x - x₀) / h)|) := by
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrpow_le_one (abs_nonneg _))
      _ = ENNReal.ofReal |iteratedDerivWithin l K Set.univ ((x - x₀) / h)| := by
        rw [one_mul, iteratedDerivWithin_univ]
      _ ≤ ⨆ y ∈ (Set.univ : Set ℝ), ENNReal.ofReal |iteratedDerivWithin l K Set.univ y| :=
        le_iSup₂_of_le ((x - x₀) / h) (Set.mem_univ _) le_rfl
  · refine eHolderNorm_le_iff.2 fun x y ↦ ?_
    set α : ℝ≥0 := (β - holderFloor β).toNNReal
    have hα_coe : (α : ℝ) = β - holderFloor β :=
      Real.coe_toNNReal _ (beta_sub_holderFloor_nonneg hβ)
    have hscale_pos : 0 < h ^ (β - holderFloor β) := Real.rpow_pos_of_pos hh _
    have hK_edist := edist_le_eHolderNorm_mul α
      (Set.univ.domRestrict (iteratedDerivWithin (holderFloor β) K Set.univ))
      ⟨(x.1 - x₀) / h, Set.mem_univ _⟩ ⟨(y.1 - x₀) / h, Set.mem_univ _⟩
    have hderiv_diff :
        iteratedDerivWithin (holderFloor β) g Set.univ x.1 -
          iteratedDerivWithin (holderFloor β) g Set.univ y.1 =
        h ^ (β - holderFloor β) *
          (iteratedDerivWithin (holderFloor β) K Set.univ ((x.1 - x₀) / h) -
            iteratedDerivWithin (holderFloor β) K Set.univ ((y.1 - x₀) / h)) := by
      simp only [iteratedDerivWithin_univ]
      rw [hderiv _ le_rfl x.1, hderiv _ le_rfl y.1, mul_sub]
    have hed_left :
        edist (Set.univ.domRestrict (iteratedDerivWithin (holderFloor β) g Set.univ) x)
          (Set.univ.domRestrict (iteratedDerivWithin (holderFloor β) g Set.univ) y) =
        ENNReal.ofReal (h ^ (β - holderFloor β)) *
          edist (Set.univ.domRestrict (iteratedDerivWithin (holderFloor β) K Set.univ)
              ⟨(x.1 - x₀) / h, Set.mem_univ _⟩)
            (Set.univ.domRestrict (iteratedDerivWithin (holderFloor β) K Set.univ)
              ⟨(y.1 - x₀) / h, Set.mem_univ _⟩) := by
      rw [edist_dist, Set.domRestrict_apply, Set.domRestrict_apply, Real.dist_eq, hderiv_diff,
        abs_mul, abs_of_nonneg hscale_pos.le, ENNReal.ofReal_mul hscale_pos.le, ← Real.dist_eq,
        ← edist_dist]
      rfl
    have hdist_dom :
        dist (⟨(x.1 - x₀) / h, Set.mem_univ _⟩ : (Set.univ : Set ℝ))
          ⟨(y.1 - x₀) / h, Set.mem_univ _⟩ = dist x y / h := by
      have hsub : (x.1 - x₀) / h - (y.1 - x₀) / h = (x.1 - y.1) / h := by ring
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hsub, abs_div,
        abs_of_pos hh]
    have hed_dom :
        edist (⟨(x.1 - x₀) / h, Set.mem_univ _⟩ : (Set.univ : Set ℝ))
          ⟨(y.1 - x₀) / h, Set.mem_univ _⟩ = edist x y / ENNReal.ofReal h := by
      rw [edist_dist, hdist_dom, ENNReal.ofReal_div_of_pos hh, ← edist_dist]
    have hed_pow :
        (edist x y / ENNReal.ofReal h) ^ (α : ℝ) =
          edist x y ^ (α : ℝ) / ENNReal.ofReal (h ^ (β - holderFloor β)) := by
      rw [ENNReal.div_rpow_of_nonneg _ _ α.coe_nonneg, hα_coe,
        ENNReal.ofReal_rpow_of_nonneg hh.le (beta_sub_holderFloor_nonneg hβ)]
    have hne0 : ENNReal.ofReal (h ^ (β - holderFloor β)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hscale_pos).ne'
    have hnetop : ENNReal.ofReal (h ^ (β - holderFloor β)) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [hed_left]
    refine (mul_le_mul_right hK_edist _).trans ?_
    rw [hed_dom, hed_pow, mul_left_comm, ENNReal.div_eq_inv_mul,
      ← mul_assoc (ENNReal.ofReal (h ^ (β - holderFloor β))),
      ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

/-- **Rescaling estimate for real-valued $\beta$-Hölder norms**: for `0 < β`, `x₀ : ℝ`, `0 < h ≤ 1`,
and `K ∈ holderClass β Set.univ`, `holderNormOn β Set.univ (fun x ↦ h ^ β * K ((x - x₀) / h)) ≤
holderNormOn β Set.univ K`. -/
theorem holderNormOn_rescale_le {β : ℝ} (hβ : 0 < β) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) {K : ℝ → ℝ} (hK : K ∈ holderClass β Set.univ) :
    holderNormOn β Set.univ (fun x ↦ h ^ β * K ((x - x₀) / h)) ≤ holderNormOn β Set.univ K := by
  rw [holderNormOn_def, holderNormOn_def]
  exact ENNReal.toReal_mono ((mem_holderClass_iff.mp hK).2).ne
    (eholderNormOn_rescale_le hβ x₀ hh hh1 hK)

/-- Rescaling `x ↦ h ^ β * K ((x - x₀) / h)` preserves membership in `holderClass β Set.univ`
for `0 < h ≤ 1`. -/
theorem rescale_mem_holderClass {β : ℝ} (hβ : 0 < β) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) {K : ℝ → ℝ} (hK : K ∈ holderClass β Set.univ) :
    (fun x ↦ h ^ β * K ((x - x₀) / h)) ∈ holderClass β Set.univ := by
  rw [mem_holderClass_iff]
  exact ⟨hasHolderDerivsOn_rescale hβ x₀ h hK,
    lt_of_le_of_lt (eholderNormOn_rescale_le hβ x₀ hh hh1 hK) (mem_holderClass_iff.mp hK).2⟩

/-- Rescaled and amplitude-normalized bump perturbations lie in `holderBall β R`. -/
theorem rescale_mem_holderBall {β R θ x₀ h : ℝ} (hβ : 0 < β) (hR : 0 < R) (hθ : |θ| ≤ 1)
    (hh : 0 < h) (hh1 : h ≤ 1) {K : ℝ → ℝ} (hK : K ∈ holderClass β Set.univ)
    (hKnorm : 0 < holderNormOn β Set.univ K) :
    (fun x ↦ θ * (R / holderNormOn β Set.univ K) * h ^ β * K ((x - x₀) / h)) ∈
      holderBall β R := by
  have hK_fin : eholderNormOn β Set.univ K < ⊤ := (mem_holderClass_iff.mp hK).2
  let V : ℝ := R / holderNormOn β Set.univ K
  let g : ℝ → ℝ := fun x ↦ h ^ β * K ((x - x₀) / h)
  have hfun : (fun x ↦ θ * V * h ^ β * K ((x - x₀) / h)) = (θ * V) • g := by
    ext x; simp [g, mul_assoc]
  rw [hfun]
  have hg_deriv : HasHolderDerivsOn β Set.univ g := hasHolderDerivsOn_rescale hβ x₀ h hK
  have hg_norm : eholderNormOn β Set.univ g ≤ eholderNormOn β Set.univ K :=
    eholderNormOn_rescale_le hβ x₀ hh hh1 hK
  have hg_class : (θ * V) • g ∈ holderClass β Set.univ := by
    rw [mem_holderClass_iff]
    refine ⟨hasHolderDerivsOn_smul hg_deriv, ?_⟩
    rw [eholderNormOn_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hg_norm hK_fin)
  refine mem_holderBall_of_holderClass_univ hg_class ?_
  rw [eholderNormOn_smul]
  have hK_eq : eholderNormOn β Set.univ K = ENNReal.ofReal (holderNormOn β Set.univ K) := by
    rw [holderNormOn_def, ENNReal.ofReal_toReal hK_fin.ne]
  have hV_nonneg : 0 ≤ V := div_nonneg hR.le hKnorm.le
  have hθV_bound : |θ * V| * holderNormOn β Set.univ K ≤ R := by
    rw [abs_mul, abs_of_nonneg hV_nonneg]
    calc
      |θ| * V * holderNormOn β Set.univ K ≤ 1 * V * holderNormOn β Set.univ K := by
        gcongr
      _ = R := by rw [one_mul]; exact div_mul_cancel₀ R hKnorm.ne'
  calc
    ENNReal.ofReal |θ * V| * eholderNormOn β Set.univ g
        ≤ ENNReal.ofReal |θ * V| * eholderNormOn β Set.univ K :=
      mul_le_mul_right hg_norm _
    _ = ENNReal.ofReal (|θ * V| * holderNormOn β Set.univ K) := by
      rw [hK_eq, ← ENNReal.ofReal_mul (abs_nonneg _)]
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal hθV_bound

/-! ### Concrete smooth bump kernel -/

private def unitBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1 / 2
    rOut := 1
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }

/-- Concrete smooth compactly supported kernel `bumpKernel : ℝ → ℝ`, equal to `1` on
`[-1/2, 1/2]` and supported on `(-1, 1)`, built from `ContDiffBump (0 : ℝ)`. -/
@[nolint defsWithUnderscore]
def bumpKernel (x : ℝ) : ℝ :=
  unitBump x

@[simp]
theorem bumpKernel_zero : bumpKernel 0 = 1 := by
  exact unitBump.one_of_mem_closedBall (Metric.mem_closedBall_self unitBump.rIn_pos.le)

/-- `bumpKernel` is everywhere nonnegative. -/
theorem bumpKernel_nonneg (x : ℝ) : 0 ≤ bumpKernel x := by
  exact unitBump.nonneg

/-- `bumpKernel` is everywhere bounded above by `1`. -/
theorem bumpKernel_le_one (x : ℝ) : bumpKernel x ≤ 1 := by
  exact unitBump.le_one

/-- `bumpKernel` is infinitely smooth (`C^∞`, and hence `C^n` for any `n : ℕ∞`). -/
theorem bumpKernel_contDiff (n : ℕ∞) : ContDiff ℝ n bumpKernel := by
  change ContDiff ℝ n unitBump
  exact unitBump.contDiff (n := n)

/-- `bumpKernel` has compact support. -/
theorem bumpKernel_hasCompactSupport : HasCompactSupport bumpKernel := by
  change HasCompactSupport unitBump
  exact unitBump.hasCompactSupport

private theorem bumpKernel_iteratedDeriv_bdd (l : ℕ) :
    ∃ C : ℝ≥0, ∀ x : ℝ, |iteratedDeriv l bumpKernel x| ≤ C := by
  have hcont : Continuous (iteratedDeriv l bumpKernel) :=
    (bumpKernel_contDiff (⊤ : ℕ∞)).continuous_iteratedDeriv l (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hM⟩ := isCompact_closedBall (0 : ℝ) 1 |>.exists_bound_of_continuousOn
    hcont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self zero_le_one))
  refine ⟨⟨M, hM0⟩, fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : ℝ) 1
  · exact_mod_cast (by simpa [Real.norm_eq_abs] using hM x hx : |iteratedDeriv l bumpKernel x| ≤ M)
  · have hnt : x ∉ tsupport bumpKernel := by
      rwa [show tsupport bumpKernel = Metric.closedBall (0 : ℝ) 1 from unitBump.tsupport_eq]
    have hev : bumpKernel =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
    have hval : iteratedDeriv l bumpKernel x = 0 := by
      simpa using hev.iteratedDeriv_eq l
    rw [hval, abs_zero]
    exact hM0

/-- `bumpKernel` belongs to `holderClass β Set.univ` for every `β > 0`. -/
theorem bumpKernel_mem_holderClass {β : ℝ} (hβ : 0 < β) :
    bumpKernel ∈ holderClass β Set.univ := by
  have hlt_inf : ∀ l : ℕ, (l : ℕ∞ω) < (∞ : ℕ∞ω) := fun l ↦
    WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top l)
  rw [mem_holderClass_iff, hasHolderDerivsOn_iff]
  refine ⟨⟨hβ, fun l _ ↦ ?_⟩, ?_⟩
  · rw [iteratedDerivWithin_univ, differentiableOn_univ]
    exact (bumpKernel_contDiff (⊤ : ℕ∞)).differentiable_iteratedDeriv l (hlt_inf l)
  · choose C hC using bumpKernel_iteratedDeriv_bdd
    have hsum_lt : (∑ l ∈ Finset.range (holderFloor β + 1),
        ⨆ x ∈ (Set.univ : Set ℝ), ENNReal.ofReal |iteratedDerivWithin l bumpKernel Set.univ x|) <
        ⊤ := by
      rw [ENNReal.sum_lt_top]
      intro l _
      refine lt_of_le_of_lt ?_ (ENNReal.coe_lt_top (r := C l))
      refine iSup_le fun x ↦ iSup_le fun _ ↦ ?_
      rw [iteratedDerivWithin_univ, ENNReal.coe_nnreal_eq]
      exact ENNReal.ofReal_le_ofReal (hC l x)
    have htop_diff : Differentiable ℝ (iteratedDeriv (holderFloor β) bumpKernel) :=
      (bumpKernel_contDiff (⊤ : ℕ∞)).differentiable_iteratedDeriv (holderFloor β) (hlt_inf _)
    have hderiv_eq : deriv (iteratedDeriv (holderFloor β) bumpKernel) =
        iteratedDeriv (holderFloor β + 1) bumpKernel :=
      iteratedDeriv_succ.symm
    have hlip : LipschitzWith (C (holderFloor β + 1)) (iteratedDeriv (holderFloor β) bumpKernel) :=
      lipschitzWith_of_nnNorm_deriv_le htop_diff fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, hderiv_eq, Real.norm_eq_abs]
        exact hC (holderFloor β + 1) x
    have hhold : HolderOnWith (C (holderFloor β + 1) + 2 * C (holderFloor β))
        (β - holderFloor β).toNNReal (iteratedDeriv (holderFloor β) bumpKernel) Set.univ :=
      LipschitzOnWith.holderOnWith_of_norm_le (hlip.lipschitzOnWith (s := Set.univ))
        (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hC (holderFloor β) x)
        (Real.toNNReal_le_iff_le_coe.mpr (by simpa using beta_sub_holderFloor_le_one hβ))
    have hsem_lt : eHolderNorm (β - holderFloor β).toNNReal
        (Set.univ.domRestrict (iteratedDerivWithin (holderFloor β) bumpKernel Set.univ)) < ⊤ := by
      rw [iteratedDerivWithin_univ]
      exact lt_of_le_of_lt (HolderWith.restrict_iff.mpr hhold).eHolderNorm_le ENNReal.coe_lt_top
    rw [eholderNormOn_def, ENNReal.add_lt_top]
    exact ⟨hsum_lt, hsem_lt⟩

/-- For every `β > 0`, `1 ≤ holderNormOn β Set.univ bumpKernel`. -/
theorem one_le_holderNormOn_bumpKernel {β : ℝ} (hβ : 0 < β) :
    1 ≤ holderNormOn β Set.univ bumpKernel := by
  have hfin : eholderNormOn β Set.univ bumpKernel < ⊤ :=
    (mem_holderClass_iff.mp (bumpKernel_mem_holderClass hβ)).2
  have h1 : (1 : ℝ≥0∞) ≤ eholderNormOn β Set.univ bumpKernel := by
    rw [eholderNormOn_def]
    refine le_trans ?_ le_self_add
    have h0mem : (0 : ℕ) ∈ Finset.range (holderFloor β + 1) :=
      Finset.mem_range.mpr (Nat.succ_pos _)
    refine le_trans ?_ (Finset.single_le_sum (f := fun l ↦
      ⨆ x ∈ (Set.univ : Set ℝ), ENNReal.ofReal |iteratedDerivWithin l bumpKernel Set.univ x|)
      (fun _ _ ↦ zero_le) h0mem)
    refine le_iSup₂_of_le (0 : ℝ) (Set.mem_univ (0 : ℝ)) ?_
    simp
  simpa [holderNormOn_def] using ENNReal.toReal_mono hfin.ne h1

/-- `fun x ↦ bumpKernel x ^ 2` is Lebesgue integrable on `ℝ`. -/
theorem integrable_bumpKernel_sq : Integrable (fun x ↦ bumpKernel x ^ 2) volume := by
  have hcont : Continuous (fun x ↦ bumpKernel x ^ 2) :=
    (bumpKernel_contDiff (⊤ : ℕ∞)).continuous.pow 2
  have hsupp : HasCompactSupport (fun x ↦ bumpKernel x ^ 2) :=
    bumpKernel_hasCompactSupport.comp_left (zero_pow two_ne_zero)
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- `0 < ∫ x : ℝ, bumpKernel x ^ 2`. -/
theorem bumpKernel_sq_integral_pos : 0 < ∫ x : ℝ, bumpKernel x ^ 2 := by
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg _) integrable_bumpKernel_sq]
  have hsub : Metric.ball (0 : ℝ) 1 ⊆ Function.support (fun x ↦ bumpKernel x ^ 2) := by
    intro x hx
    rw [Function.mem_support, ne_eq, sq_eq_zero_iff]
    exact (unitBump.pos_of_mem_ball hx).ne'
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 one_pos) (measure_mono hsub)

end Papers.arxiv_2303_11706
