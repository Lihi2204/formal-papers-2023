/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Alyaseen, Nikolay Atanasov, Jorge
   Cortes, "Continuity and Boundedness of Minimum-Norm CBF-Safe Controllers", arXiv:2306.07398v1,
   https://arxiv.org/abs/2306.07398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07398.Continuity

import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Invariance and Weak-CBF Nonemptiness of the Discontinuity Locus

Formalization of the structural properties of the discontinuity loci $\mathcal{Z}_{h,\alpha}$ and
$\mathcal{Z}_h$ of minimum-norm CBF-safe controllers (`arXiv:2306.07398v1`, Section 4): boundary
invariance of $\mathcal{Z}_{h,\alpha} \cap \partial \mathcal{C} = \mathcal{Z}_h$ with respect to
the extended class-$\kappa$ function $\alpha$, elimination of interior points of
$\mathcal{Z}_{h,\bar\alpha}$ via a redesigned comparison function $\bar\alpha(r) = \alpha(r) +
\max(r, 0)^2$ when $h > 0$ on $\mathrm{interior}(\mathcal{C})$, invariance $\mathcal{Z}_{h_1} =
\mathcal{Z}_{h_2}$ across $C^1$ barrier functions sharing the same safe set $\mathcal{C}$, and
nonemptiness of $\mathcal{Z}_h$ whenever $\mathcal{C}$ is compact and $h$ is a weak CBF.

## Main declarations

* `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_inter_frontier_eq`,
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_inter_frontier_eq_inter_frontier`: equality
  $\mathcal{Z}_{h,\alpha} \cap \partial \mathcal{C} = \mathcal{Z}_h$ and boundary invariance across
  validating extended class-$\kappa$ functions when $\partial \mathcal{C} \subseteq \mathcal{X}$.
* `Papers.arxiv_2306_07398.pos_of_mem_interior_cbfSafeSet_of_regular_zeros`,
  `Papers.arxiv_2306_07398.exists_isCBFOn_cbfDiscontSetAlpha_subset_frontier`,
  `Papers.arxiv_2306_07398.exists_isStrongCBFWith_cbfDiscontSetAlpha_subset_frontier`,
  `Papers.arxiv_2306_07398.exists_locallyLipschitzOn_minNormSafeController_of_frontier_pos`:
  strict interior positivity under regular zeros, existence of a redesigned extended class-$\kappa$
  function $\bar\alpha$ confining $\mathcal{Z}_{h,\bar\alpha}$ to $\partial \mathcal{C}$, and
  existence of $\bar\alpha$ rendering $u^*$ locally Lipschitz on $\mathcal{C}$ under boundary
  drift positivity.
* `Papers.arxiv_2306_07398.exists_pos_gradient_eq_smul_of_cbfSafeSet_eq`,
  `Papers.arxiv_2306_07398.cbfDiscontSet_eq_of_cbfSafeSet_eq`,
  `Papers.arxiv_2306_07398.cbfDiscontSet_eq_of_cbfSafeSet_eq_of_isClosed`: positive normal
  collinearity and invariance $\mathcal{Z}_{h_1} = \mathcal{Z}_{h_2}$ for $C^1$ functions sharing
  the same safe set.
* `Papers.arxiv_2306_07398.cbfDiscontSet_nonempty_of_isCBFOn_not_isStrongCBFWith`,
  `Papers.arxiv_2306_07398.cbfDiscontSet_nonempty_of_isWeakCBF`: nonemptiness of $\mathcal{Z}_h$
  whenever $\mathcal{C}$ is compact and $h$ is not a strong CBF.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.07398v1`, Section 4):
* `\label{eq:Z}`, `\label{lem:ZinBoundary}` (boundary invariance, repaired $\bar\alpha$ existence,
  and combined `\label{lem:LghNeq0}` corollary):
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_inter_frontier_eq`,
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_inter_frontier_eq_inter_frontier`,
  `Papers.arxiv_2306_07398.pos_of_mem_interior_cbfSafeSet_of_regular_zeros`,
  `Papers.arxiv_2306_07398.exists_isCBFOn_cbfDiscontSetAlpha_subset_frontier`,
  `Papers.arxiv_2306_07398.exists_isStrongCBFWith_cbfDiscontSetAlpha_subset_frontier`,
  `Papers.arxiv_2306_07398.exists_locallyLipschitzOn_minNormSafeController_of_frontier_pos`.
* `\label{lem:ZindependentOnH}`:
  `Papers.arxiv_2306_07398.exists_pos_gradient_eq_smul_of_cbfSafeSet_eq`,
  `Papers.arxiv_2306_07398.cbfDiscontSet_eq_of_cbfSafeSet_eq`,
  `Papers.arxiv_2306_07398.cbfDiscontSet_eq_of_cbfSafeSet_eq_of_isClosed`.
* `\label{lem:Znonempty}`:
  `Papers.arxiv_2306_07398.cbfDiscontSet_nonempty_of_isCBFOn_not_isStrongCBFWith`,
  `Papers.arxiv_2306_07398.cbfDiscontSet_nonempty_of_isWeakCBF`.

## Formalization Notes

One statement discrepancy in Section 4 of `arXiv:2306.07398v1` is repaired here (with
counterexample documented in `README.md#formalization-notes`):
* `\label{lem:ZinBoundary}`: eliminating interior points of $\mathcal{Z}_{h,\bar\alpha}$ via
  $\bar\alpha(r) > \alpha(r)$ for $r > 0$ requires $h(x) > 0$ on $\mathrm{interior}(\mathcal{C})$,
  because `\label{def:CBFs}` only enforces $\nabla h(x) \neq 0$ on $\partial \mathcal{C}$; an
  interior zero $x \in \mathrm{interior}(\mathcal{C})$ with $h(x) = 0$ has $\nabla h(x) = 0$ and
  remains in $\mathcal{Z}_{h,\bar\alpha}$ for every extended class-$\kappa$ function $\bar\alpha$.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07398

open Bornology Filter HasFDerivAt InnerProductSpace Metric Set
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Independence of the comparison function and interior elimination -/

section AlphaIndependence

variable {n m : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ}

/-- For any CBF `h` with `frontier (cbfSafeSet X h) ⊆ X`, the boundary slice
`cbfDiscontSetAlpha X f g h α ∩ frontier (cbfSafeSet X h)` equals the `α`-independent boundary
locus `cbfDiscontSet X f g h`. -/
theorem cbfDiscontSetAlpha_inter_frontier_eq {s : Set ℝ} {α : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hcbf : IsCBFOn X f g h s α D) (hfrX : frontier (cbfSafeSet X h) ⊆ X) :
    cbfDiscontSetAlpha X f g h α ∩ frontier (cbfSafeSet X h) = cbfDiscontSet X f g h := by
  ext x
  simp only [mem_inter_iff, mem_cbfDiscontSetAlpha_iff, mem_cbfDiscontSet_iff,
    cbfDriftMargin_apply]
  constructor
  · rintro ⟨⟨hxC, hN0, hG0⟩, hxfr⟩
    have hxX : x ∈ X := (mem_cbfSafeSet_iff.mp hxC).1
    have hcont : ContinuousAt h x :=
      hcbf.contDiffOn.continuousOn.continuousAt (hcbf.isOpen_domain.mem_nhds hxX)
    have hh0 : h x = 0 :=
      apply_eq_zero_of_mem_frontier_cbfSafeSet hcbf.isOpen_domain hxX hxfr hcont
    rw [hh0, hcbf.isExtendedClassKOn.map_zero, add_zero] at hN0
    exact ⟨hxfr, hN0, hG0⟩
  · rintro ⟨hxfr, hf0, hG0⟩
    have hxX : x ∈ X := hfrX hxfr
    have hcont : ContinuousAt h x :=
      hcbf.contDiffOn.continuousOn.continuousAt (hcbf.isOpen_domain.mem_nhds hxX)
    have hh0 : h x = 0 :=
      apply_eq_zero_of_mem_frontier_cbfSafeSet hcbf.isOpen_domain hxX hxfr hcont
    refine ⟨⟨mem_cbfSafeSet_iff.mpr ⟨hxX, hh0.ge⟩, ?_, hG0⟩, hxfr⟩
    rw [hf0, hh0, hcbf.isExtendedClassKOn.map_zero, add_zero]

/-- For any two extended class-$\kappa$ functions `α₁, α₂` validating the CBF condition for `h`
when `frontier (cbfSafeSet X h) ⊆ X`, their boundary discontinuity sets coincide. -/
theorem cbfDiscontSetAlpha_inter_frontier_eq_inter_frontier
    {s₁ s₂ : Set ℝ} {α₁ α₂ : ℝ → ℝ} {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hcbf₁ : IsCBFOn X f g h s₁ α₁ D₁) (hcbf₂ : IsCBFOn X f g h s₂ α₂ D₂)
    (hfrX : frontier (cbfSafeSet X h) ⊆ X) :
    cbfDiscontSetAlpha X f g h α₁ ∩ frontier (cbfSafeSet X h) =
      cbfDiscontSetAlpha X f g h α₂ ∩ frontier (cbfSafeSet X h) := by
  rw [cbfDiscontSetAlpha_inter_frontier_eq hcbf₁ hfrX,
    cbfDiscontSetAlpha_inter_frontier_eq hcbf₂ hfrX]

/-- When `0` is a regular value of `h` on `cbfSafeSet X h`, `h` is strictly positive on
`interior (cbfSafeSet X h)`. -/
theorem pos_of_mem_interior_cbfSafeSet_of_regular_zeros
    (hreg : ∀ x ∈ cbfSafeSet X h, h x = 0 → gradient h x ≠ 0) :
    ∀ x ∈ interior (cbfSafeSet X h), 0 < h x := by
  intro x hxint
  have hxC : x ∈ cbfSafeSet X h := interior_subset hxint
  have hge : 0 ≤ h x := (mem_cbfSafeSet_iff.mp hxC).2
  refine lt_of_le_of_ne hge fun h0 ↦ ?_
  exact hreg x hxC h0.symm
    (gradient_eq_zero_of_mem_interior_cbfSafeSet_of_eq_zero hxint h0.symm)

private lemma locallyLipschitzOn_sq_max_zero (s : Set ℝ) :
    LocallyLipschitzOn s (fun r : ℝ ↦ (max r 0) ^ 2) := by
  intro r₀ _
  let B : Set ℝ := Metric.closedBall r₀ 1
  have hB : B ∈ 𝓝[s] r₀ :=
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds r₀ zero_lt_one)
  let K : ℝ := 2 * (|r₀| + 1)
  refine ⟨_, B, hB, LipschitzOnWith.of_dist_le' (K := K) fun a ha b hb ↦ ?_⟩
  have hma : |max a 0| ≤ |r₀| + 1 := by
    have hd : |a - r₀| ≤ 1 := by rwa [← Real.dist_eq]
    have h1 : a ≤ |r₀| + 1 := by linarith [le_abs_self a, abs_sub_abs_le_abs_sub a r₀]
    rw [abs_of_nonneg (le_max_right a 0)]
    exact max_le h1 (by positivity)
  have hmb : |max b 0| ≤ |r₀| + 1 := by
    have hd : |b - r₀| ≤ 1 := by rwa [← Real.dist_eq]
    have h1 : b ≤ |r₀| + 1 := by linarith [le_abs_self b, abs_sub_abs_le_abs_sub b r₀]
    rw [abs_of_nonneg (le_max_right b 0)]
    exact max_le h1 (by positivity)
  have hmax_lip : |max a 0 - max b 0| ≤ dist a b := by
    rw [← Real.dist_eq]
    simpa only [id_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul a b
  rw [Real.dist_eq]
  calc
    |(max a 0) ^ 2 - (max b 0) ^ 2|
      = |max a 0 + max b 0| * |max a 0 - max b 0| := by
        rw [← abs_mul]
        ring_nf
    _ ≤ (|max a 0| + |max b 0|) * |max a 0 - max b 0| :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
    _ ≤ K * dist a b := by
        have hsum : |max a 0| + |max b 0| ≤ K := by dsimp [K]; linarith
        exact mul_le_mul hsum hmax_lip (abs_nonneg _) (by dsimp [K]; positivity)

private lemma isCBFOn_add_max_sq {s : Set ℝ} {α : ℝ → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hcbf : IsCBFOn X f g h s α D)
    (hint_pos : ∀ x ∈ interior (cbfSafeSet X h), 0 < h x) :
    let αBar : ℝ → ℝ := fun r ↦ α r + (max r 0) ^ 2
    IsCBFOn X f g h s αBar D ∧
      cbfDiscontSetAlpha X f g h αBar ⊆ frontier (cbfSafeSet X h) := by
  intro αBar
  have hα := hcbf.isExtendedClassKOn
  have hαBar_K : IsExtendedClassKOn s αBar := by
    rw [isExtendedClassKOn_iff]
    refine ⟨hα.zero_mem_interior, ?_, ?_, ?_⟩
    · exact hα.continuousOn.add (((continuous_id.max continuous_const).pow 2).continuousOn)
    · intro a ha b hb hab
      have h1 : α a < α b := hα.strictMonoOn ha hb hab
      have h2 : (max a 0) ^ 2 ≤ (max b 0) ^ 2 :=
        pow_le_pow_left₀ (le_max_right a 0) (max_le_max_right 0 hab.le) 2
      exact add_lt_add_of_lt_of_le h1 h2
    · simp [αBar, hα.map_zero]
  have hcbfBar : IsCBFOn X f g h s αBar D := isCBFOn_iff.mpr
    ⟨hcbf.isOpen_domain, hcbf.locallyLipschitzOn_drift, hcbf.locallyLipschitzOn_input,
      hcbf.contDiffOn, hαBar_K, hcbf.cbfSafeSet_subset, hcbf.subset_domain,
      hcbf.mapsTo_extendedDomain, fun _ hx ↦ hcbf.gradient_ne_zero_of_mem_frontier hx,
      fun x hx ↦ by
        obtain ⟨u, hu⟩ := hcbf.nonempty_cbfInputSet hx
        refine ⟨u, ?_⟩
        rw [mem_cbfInputSet_iff, cbfDriftMargin_apply] at hu ⊢
        have hsq : 0 ≤ (max (h x) 0) ^ 2 := sq_nonneg _
        dsimp only [αBar]
        linarith⟩
  refine ⟨hcbfBar, fun x hxZ ↦ ?_⟩
  obtain ⟨hxC, hNBar0, hG0⟩ := mem_cbfDiscontSetAlpha_iff.mp hxZ
  refine ⟨subset_closure hxC, fun hxint ↦ ?_⟩
  have hpos : 0 < h x := hint_pos x hxint
  have hmax_pos : 0 < (max (h x) 0) ^ 2 := by
    rw [max_eq_left hpos.le]
    exact sq_pos_of_pos hpos
  have hN_neg : cbfDriftMargin f h α x < 0 := by
    rw [cbfDriftMargin_apply] at hNBar0 ⊢
    dsimp only [αBar] at hNBar0
    linarith
  have hx_nz : x ∈ nonzeroControlSet f h α D :=
    mem_nonzeroControlSet_iff.mpr ⟨hcbf.cbfSafeSet_subset hxC, hN_neg⟩
  exact gradG_ne_zero_of_mem_nonzeroControlSet hcbf hx_nz hG0

/-- If `h` is a CBF on `D` and `0 < h x` for every `x ∈ interior (cbfSafeSet X h)`, then there
exists an extended class-$\kappa$ function `αBar` on `s` (explicitly `α r + (max r 0) ^ 2`, which
also preserves `LocallyLipschitzOn s`) validating the CBF condition on the same domain `D` such
that `cbfDiscontSetAlpha X f g h αBar ⊆ frontier (cbfSafeSet X h)` (and equals
`cbfDiscontSet X f g h` whenever `frontier (cbfSafeSet X h) ⊆ X`). -/
theorem exists_isCBFOn_cbfDiscontSetAlpha_subset_frontier
    {s : Set ℝ} {α : ℝ → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hcbf : IsCBFOn X f g h s α D)
    (hint_pos : ∀ x ∈ interior (cbfSafeSet X h), 0 < h x) :
    ∃ αBar : ℝ → ℝ,
      IsCBFOn X f g h s αBar D ∧
      (LocallyLipschitzOn s α → LocallyLipschitzOn s αBar) ∧
      cbfDiscontSetAlpha X f g h αBar ⊆ frontier (cbfSafeSet X h) ∧
      (frontier (cbfSafeSet X h) ⊆ X →
        cbfDiscontSetAlpha X f g h αBar = cbfDiscontSet X f g h) := by
  obtain ⟨hcbfBar, hsub⟩ := isCBFOn_add_max_sq hcbf hint_pos
  refine ⟨fun r ↦ α r + (max r 0) ^ 2, hcbfBar,
    fun hα_lip ↦ hα_lip.add (locallyLipschitzOn_sq_max_zero s), hsub, fun hfrX ↦ ?_⟩
  rw [← inter_eq_left.mpr hsub]
  exact cbfDiscontSetAlpha_inter_frontier_eq hcbfBar hfrX

/-- If `h` is a strong CBF with `α` and `0 < h x` on `interior (cbfSafeSet X h)`, there exists
`αBar` such that `IsStrongCBFWith X f g h s αBar` holds and
`cbfDiscontSetAlpha X f g h αBar ⊆ frontier (cbfSafeSet X h)`. -/
theorem exists_isStrongCBFWith_cbfDiscontSetAlpha_subset_frontier
    {s : Set ℝ} {α : ℝ → ℝ}
    (hstrong : IsStrongCBFWith X f g h s α)
    (hint_pos : ∀ x ∈ interior (cbfSafeSet X h), 0 < h x) :
    ∃ αBar : ℝ → ℝ,
      IsStrongCBFWith X f g h s αBar ∧
      cbfDiscontSetAlpha X f g h αBar ⊆ frontier (cbfSafeSet X h) := by
  obtain ⟨D, hD_open, hcbf⟩ := isStrongCBFWith_iff.mp hstrong
  obtain ⟨αBar, hcbfBar, _, hsub, _⟩ :=
    exists_isCBFOn_cbfDiscontSetAlpha_subset_frontier hcbf hint_pos
  exact ⟨αBar, isStrongCBFWith_iff.mpr ⟨D, hD_open, hcbfBar⟩, hsub⟩

/-- If `h` is a CBF on `D` with `0 < h x` on `interior (cbfSafeSet X h)`, locally Lipschitz
gradient on `X`, locally Lipschitz extended class-$\kappa$ function `α` on `s`, and
`0 < ⟪gradient h x, f x⟫_ℝ` at every boundary state `x ∈ frontier (cbfSafeSet X h)` where
`gradG g h x = 0`, then there exists an extended class-$\kappa$ function `αBar` on `s` validating
`IsCBFOn X f g h s αBar D` for which `cbfDiscontSetAlpha X f g h αBar = ∅` and
`minNormSafeController f g h αBar` is locally Lipschitz on `cbfSafeSet X h`. -/
theorem exists_locallyLipschitzOn_minNormSafeController_of_frontier_pos
    {s : Set ℝ} {α : ℝ → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hcbf : IsCBFOn X f g h s α D)
    (hint_pos : ∀ x ∈ interior (cbfSafeSet X h), 0 < h x)
    (hgrad : LocallyLipschitzOn X (gradient h))
    (hα : LocallyLipschitzOn s α)
    (hpos : ∀ x ∈ frontier (cbfSafeSet X h), gradG g h x = 0 → 0 < ⟪gradient h x, f x⟫_ℝ) :
    ∃ αBar : ℝ → ℝ,
      IsCBFOn X f g h s αBar D ∧
      cbfDiscontSetAlpha X f g h αBar = ∅ ∧
      LocallyLipschitzOn (cbfSafeSet X h) (minNormSafeController f g h αBar) := by
  obtain ⟨αBar, hcbfBar, hαBar_lip, hsub, _⟩ :=
    exists_isCBFOn_cbfDiscontSetAlpha_subset_frontier hcbf hint_pos
  have hempty : cbfDiscontSetAlpha X f g h αBar = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hxZ
    obtain ⟨hxC, hN0, hG0⟩ := mem_cbfDiscontSetAlpha_iff.mp hxZ
    have hxX : x ∈ X := (mem_cbfSafeSet_iff.mp hxC).1
    have hcont : ContinuousAt h x :=
      hcbfBar.contDiffOn.continuousOn.continuousAt (hcbfBar.isOpen_domain.mem_nhds hxX)
    have hh0 : h x = 0 :=
      apply_eq_zero_of_mem_frontier_cbfSafeSet hcbfBar.isOpen_domain hxX (hsub hxZ) hcont
    rw [cbfDriftMargin_apply, hh0, hcbfBar.isExtendedClassKOn.map_zero, add_zero] at hN0
    linarith [hpos x (hsub hxZ) hG0]
  exact ⟨αBar, hcbfBar, hempty,
    locallyLipschitzOn_minNormSafeController_of_frontier_pos hcbfBar hsub hgrad (hαBar_lip hα)
      hpos⟩

end AlphaIndependence

/-! ### 2. Independence of the defining barrier function -/

section BarrierIndependence

variable {n m : ℕ}
  {X₁ X₂ : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- At any boundary point `x ∈ frontier (cbfSafeSet X₁ h₁) ⊆ X₁ ∩ X₂` of two `C¹` functions
`h₁, h₂` on open domains `X₁, X₂` defining the same safe set with nonvanishing gradients at `x`,
`gradient h₂ x` is a strictly positive scalar multiple of `gradient h₁ x`. -/
theorem exists_pos_gradient_eq_smul_of_cbfSafeSet_eq
    (hX₁ : IsOpen X₁) (hX₂ : IsOpen X₂)
    (hC : cbfSafeSet X₁ h₁ = cbfSafeSet X₂ h₂)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (cbfSafeSet X₁ h₁))
    (hx₁ : x ∈ X₁) (hx₂ : x ∈ X₂)
    (hh₁ : ContDiffOn ℝ 1 h₁ X₁) (hh₂ : ContDiffOn ℝ 1 h₂ X₂)
    (hg₁ : gradient h₁ x ≠ 0) (hg₂ : gradient h₂ x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ gradient h₂ x = c • gradient h₁ x := by
  have hx' : x ∈ frontier (cbfSafeSet X₂ h₂) := hC ▸ hx
  have hd₁ : DifferentiableAt ℝ h₁ x :=
    ((hh₁ x hx₁).contDiffAt (hX₁.mem_nhds hx₁)).differentiableAt one_ne_zero
  have hd₂ : DifferentiableAt ℝ h₂ x :=
    ((hh₂ x hx₂).contDiffAt (hX₂.mem_nhds hx₂)).differentiableAt one_ne_zero
  have h₁0 : h₁ x = 0 := apply_eq_zero_of_mem_frontier_cbfSafeSet hX₁ hx₁ hx hd₁.continuousAt
  have h₂0 : h₂ x = 0 := apply_eq_zero_of_mem_frontier_cbfSafeSet hX₂ hx₂ hx' hd₂.continuousAt
  have hL₁ : fderiv ℝ h₁ x ≠ 0 := by
    intro h0
    apply hg₁
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradient, h0, map_zero]
  have hL₂ : fderiv ℝ h₂ x ≠ 0 := by
    intro h0
    apply hg₂
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradient, h0, map_zero]
  have heq : ∀ᶠ y in 𝓝 x, 0 ≤ h₁ y ↔ 0 ≤ h₂ y := by
    filter_upwards [hX₁.mem_nhds hx₁, hX₂.mem_nhds hx₂] with y hy₁ hy₂
    have hmem : y ∈ cbfSafeSet X₁ h₁ ↔ y ∈ cbfSafeSet X₂ h₂ := by rw [hC]
    simpa only [mem_cbfSafeSet_iff, hy₁, hy₂, true_and] using hmem
  obtain ⟨c, hc, hEq⟩ := exists_pos_fderiv_eq_smul_of_eventually_superlevel_eq
    hd₁.hasFDerivAt hd₂.hasFDerivAt h₁0 h₂0 hL₁ hL₂ heq
  refine ⟨c, hc, ?_⟩
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [map_smul, toDual_gradient, toDual_gradient, hEq]

/-- If `h₁ ∈ C¹(X₁)` and `h₂ ∈ C¹(X₂)` on open domains `X₁, X₂` share the same safe set
`cbfSafeSet X₁ h₁ = cbfSafeSet X₂ h₂` whose frontier lies in `X₁ ∩ X₂` and both gradients are
nonzero on that frontier, then `cbfDiscontSet X₁ f g h₁ = cbfDiscontSet X₂ f g h₂`. -/
theorem cbfDiscontSet_eq_of_cbfSafeSet_eq
    (hX₁ : IsOpen X₁) (hX₂ : IsOpen X₂)
    (hC : cbfSafeSet X₁ h₁ = cbfSafeSet X₂ h₂)
    (hfr : frontier (cbfSafeSet X₁ h₁) ⊆ X₁ ∩ X₂)
    (hh₁ : ContDiffOn ℝ 1 h₁ X₁) (hh₂ : ContDiffOn ℝ 1 h₂ X₂)
    (hg₁ : ∀ x ∈ frontier (cbfSafeSet X₁ h₁), gradient h₁ x ≠ 0)
    (hg₂ : ∀ x ∈ frontier (cbfSafeSet X₁ h₁), gradient h₂ x ≠ 0) :
    cbfDiscontSet X₁ f g h₁ = cbfDiscontSet X₂ f g h₂ := by
  ext x
  simp only [mem_cbfDiscontSet_iff]
  constructor
  · rintro ⟨hx, hf₁, hG₁⟩
    obtain ⟨c, _, hgrad⟩ := exists_pos_gradient_eq_smul_of_cbfSafeSet_eq
      hX₁ hX₂ hC hx (hfr hx).1 (hfr hx).2 hh₁ hh₂ (hg₁ x hx) (hg₂ x hx)
    refine ⟨hC ▸ hx, ?_, gradG_eq_zero_iff.mpr fun i ↦ ?_⟩
    · rw [hgrad, real_inner_smul_left, hf₁, mul_zero]
    · rw [hgrad, real_inner_smul_left, gradG_eq_zero_iff.mp hG₁ i, mul_zero]
  · rintro ⟨hx', hf₂, hG₂⟩
    have hx : x ∈ frontier (cbfSafeSet X₁ h₁) := hC.symm ▸ hx'
    obtain ⟨c, hc, hgrad⟩ := exists_pos_gradient_eq_smul_of_cbfSafeSet_eq
      hX₁ hX₂ hC hx (hfr hx).1 (hfr hx).2 hh₁ hh₂ (hg₁ x hx) (hg₂ x hx)
    refine ⟨hx, ?_, gradG_eq_zero_iff.mpr fun i ↦ ?_⟩
    · rw [hgrad, real_inner_smul_left, mul_eq_zero] at hf₂
      exact hf₂.resolve_left hc.ne'
    · have hi := gradG_eq_zero_iff.mp hG₂ i
      rw [hgrad, real_inner_smul_left, mul_eq_zero] at hi
      exact hi.resolve_left hc.ne'

/-- When `cbfSafeSet X₁ h₁` is closed (in particular when it is compact), equality of safe sets
`cbfSafeSet X₁ h₁ = cbfSafeSet X₂ h₂` automatically implies
`frontier (cbfSafeSet X₁ h₁) ⊆ X₁ ∩ X₂`, yielding
`cbfDiscontSet X₁ f g h₁ = cbfDiscontSet X₂ f g h₂`. -/
theorem cbfDiscontSet_eq_of_cbfSafeSet_eq_of_isClosed
    (hX₁ : IsOpen X₁) (hX₂ : IsOpen X₂)
    (hC : cbfSafeSet X₁ h₁ = cbfSafeSet X₂ h₂)
    (hclosed : IsClosed (cbfSafeSet X₁ h₁))
    (hh₁ : ContDiffOn ℝ 1 h₁ X₁) (hh₂ : ContDiffOn ℝ 1 h₂ X₂)
    (hg₁ : ∀ x ∈ frontier (cbfSafeSet X₁ h₁), gradient h₁ x ≠ 0)
    (hg₂ : ∀ x ∈ frontier (cbfSafeSet X₂ h₂), gradient h₂ x ≠ 0) :
    cbfDiscontSet X₁ f g h₁ = cbfDiscontSet X₂ f g h₂ := by
  refine cbfDiscontSet_eq_of_cbfSafeSet_eq hX₁ hX₂ hC (fun x hx ↦ ?_) hh₁ hh₂ hg₁
    (fun x hx ↦ hg₂ x (hC ▸ hx))
  have hx₁ : x ∈ cbfSafeSet X₁ h₁ := frontier_cbfSafeSet_subset_of_isClosed hclosed hx
  have hx₂ : x ∈ cbfSafeSet X₂ h₂ := hC ▸ hx₁
  exact ⟨(mem_cbfSafeSet_iff.mp hx₁).1, (mem_cbfSafeSet_iff.mp hx₂).1⟩

end BarrierIndependence

/-! ### 3. Nonemptiness of the boundary discontinuity locus for weak CBFs -/

section WeakCBFNonempty

variable {n m : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ}

/-- If `cbfSafeSet X h` is compact and `h` validates `IsCBFOn X f g h s α D` for a given `α`
without validating `IsStrongCBFWith X f g h s α`, then `(cbfDiscontSet X f g h).Nonempty`. -/
theorem cbfDiscontSet_nonempty_of_isCBFOn_not_isStrongCBFWith
    {s : Set ℝ} {α : ℝ → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact (cbfSafeSet X h))
    (hcbf : IsCBFOn X f g h s α D)
    (hnot_strong : ¬ IsStrongCBFWith X f g h s α) :
    (cbfDiscontSet X f g h).Nonempty := by
  let C := cbfSafeSet X h
  have hX : IsOpen X := hcbf.isOpen_domain
  have hh_cont : ContinuousOn h X := hcbf.contDiffOn.continuousOn
  obtain ⟨r₀, hr₀_pos, hball_s⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hcbf.isExtendedClassKOn.zero_mem_interior)
  let V : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ X | -r₀ < h x}
  have hV_open : IsOpen V := hh_cont.isOpen_inter_preimage hX isOpen_Ioi
  have hCV : C ⊆ V := fun x hx ↦ by
    obtain ⟨hxX, hx0⟩ := mem_cbfSafeSet_iff.mp hx
    exact ⟨hxX, lt_of_lt_of_le (neg_lt_zero.mpr hr₀_pos) hx0⟩
  have hVs : ∀ x ∈ V, h x ∈ s := fun x hx ↦ by
    by_cases hge : 0 ≤ h x
    · exact hcbf.mapsTo_extendedDomain (hcbf.cbfSafeSet_subset (mem_cbfSafeSet_iff.mpr ⟨hx.1, hge⟩))
    · have hneg : h x < 0 := not_le.mp hge
      refine hball_s ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hneg]
      linarith [hx.2]
  obtain ⟨δ₀, hδ₀_pos, hcthick_V⟩ := hcomp.exists_cthickening_subset_open hV_open hCV
  let δ : ℕ → ℝ := fun k ↦ δ₀ / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ div_pos hδ₀_pos (by positivity)
  have hδ_le : ∀ k : ℕ, δ k ≤ δ₀ := fun k ↦ div_le_self hδ₀_pos.le (by linarith)
  have hex_bad : ∀ k : ℕ, ∃ x ∈ Metric.thickening (δ k) C,
      ¬ (cbfInputSet f g h α x).Nonempty := by
    intro k
    by_contra hall
    push Not at hall
    have hsub_V : Metric.thickening (δ k) C ⊆ V :=
      (Metric.thickening_subset_cthickening_of_le (hδ_le k) C).trans hcthick_V
    have hcbf_k : IsCBFOn X f g h s α (Metric.thickening (δ k) C) := isCBFOn_iff.mpr
      ⟨hX, hcbf.locallyLipschitzOn_drift, hcbf.locallyLipschitzOn_input, hcbf.contDiffOn,
        hcbf.isExtendedClassKOn, Metric.self_subset_thickening (hδ_pos k) C,
        hsub_V.trans fun _ hx ↦ hx.1, fun x hx ↦ hVs x (hsub_V hx),
        fun _ hx ↦ hcbf.gradient_ne_zero_of_mem_frontier hx, hall⟩
    exact hnot_strong (isStrongCBFWith_iff.mpr
      ⟨Metric.thickening (δ k) C, Metric.isOpen_thickening, hcbf_k⟩)
  choose xSeq hxSeq_thick hxSeq_empty using hex_bad
  have hxSeq_notC : ∀ k : ℕ, xSeq k ∉ C := fun k hxC ↦
    hxSeq_empty k (hcbf.nonempty_cbfInputSet (hcbf.cbfSafeSet_subset hxC))
  have hxSeq_X : ∀ k : ℕ, xSeq k ∈ X := fun k ↦
    (hcthick_V (Metric.thickening_subset_cthickening_of_le (hδ_le k) C (hxSeq_thick k))).1
  have hxSeq_gradG : ∀ k : ℕ, gradG g h (xSeq k) = 0 := fun k ↦ by
    by_contra hne
    exact hxSeq_empty k ⟨minNormSafeController f g h α (xSeq k),
      mem_cbfInputSet_iff.mpr (by
        rw [minNormSafeController_def]
        exact minNormHalfSpace_mem (Or.inr hne))⟩
  have hxSeq_Nneg : ∀ k : ℕ, cbfDriftMargin f h α (xSeq k) < 0 := fun k ↦ by
    by_contra hge
    exact hxSeq_empty k ⟨0, mem_cbfInputSet_iff.mpr (by
      rw [inner_zero_right, add_zero]
      exact not_lt.mp hge)⟩
  have hxSeq_cthick : ∀ k : ℕ, xSeq k ∈ Metric.cthickening δ₀ C := fun k ↦
    Metric.thickening_subset_cthickening_of_le (hδ_le k) C (hxSeq_thick k)
  obtain ⟨yBar, _, φ, hφ_mono, hyBar_lim⟩ := hcomp.cthickening.tendsto_subseq hxSeq_cthick
  have hδ_zero : Tendsto (fun k : ℕ ↦ δ (φ k)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ δ₀ * (1 / ((m : ℝ) + 1))) atTop (𝓝 (δ₀ * 0)) :=
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at hinv
    have hδ_tend : Tendsto δ atTop (𝓝 0) := hinv.congr fun m ↦ by
      dsimp only [δ]
      ring
    exact hδ_tend.comp hφ_mono.tendsto_atTop
  have hex_z : ∀ k : ℕ, ∃ z ∈ C, dist (xSeq (φ k)) z < δ (φ k) := fun k ↦
    Metric.mem_thickening_iff.mp (hxSeq_thick (φ k))
  choose zSeq hzSeq_C hzSeq_dist using hex_z
  have hz_lim : Tendsto zSeq atTop (𝓝 yBar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle_left (zSeq k) yBar (xSeq (φ k))).trans
        (add_le_add (hzSeq_dist k).le le_rfl)) ?_
    simpa only [add_zero, Function.comp_apply] using
      hδ_zero.add (tendsto_iff_dist_tendsto_zero.mp hyBar_lim)
  have hyBar_C : yBar ∈ C :=
    hcomp.isClosed.mem_of_tendsto hz_lim (Eventually.of_forall hzSeq_C)
  have hyBar_X : yBar ∈ X := (mem_cbfSafeSet_iff.mp hyBar_C).1
  have hyBar_not_int : yBar ∉ interior C := by
    intro hyint
    obtain ⟨k, hk⟩ := (hyBar_lim.eventually (mem_interior_iff_mem_nhds.mp hyint)).exists
    exact hxSeq_notC (φ k) hk
  have hyBar_fr : yBar ∈ frontier C := ⟨subset_closure hyBar_C, hyBar_not_int⟩
  have hh_yBar_cont : ContinuousAt h yBar := hh_cont.continuousAt (hX.mem_nhds hyBar_X)
  have hyBar_h0 : h yBar = 0 :=
    apply_eq_zero_of_mem_frontier_cbfSafeSet hX hyBar_X hyBar_fr hh_yBar_cont
  have hgradG_cont : ContinuousAt (gradG g h) yBar :=
    (continuousOn_gradG hX hcbf.contDiffOn
      fun i ↦ (hcbf.locallyLipschitzOn_input i).continuousOn).continuousAt (hX.mem_nhds hyBar_X)
  have hyBar_gradG : gradG g h yBar = 0 := by
    have htend1 : Tendsto (gradG g h ∘ xSeq ∘ φ) atTop (𝓝 (gradG g h yBar)) :=
      hgradG_cont.tendsto.comp hyBar_lim
    have htend0 : Tendsto (gradG g h ∘ xSeq ∘ φ) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ (hxSeq_gradG (φ k)).symm
    exact tendsto_nhds_unique htend1 htend0
  have hgrad_cont : ContinuousOn (gradient h) X :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (hcbf.contDiffOn.continuousOn_fderiv_of_isOpen hX le_rfl)
  have hgrad_f_cont : ContinuousAt (fun z ↦ ⟪gradient h z, f z⟫_ℝ) yBar :=
    (hgrad_cont.inner hcbf.locallyLipschitzOn_drift.continuousOn).continuousAt (hX.mem_nhds hyBar_X)
  have hαh_tend : Tendsto (fun k : ℕ ↦ α (h (xSeq (φ k)))) atTop (𝓝 0) := by
    have hh_tend : Tendsto (fun k : ℕ ↦ h (xSeq (φ k))) atTop (𝓝 0) := by
      rw [← hyBar_h0]
      exact hh_yBar_cont.tendsto.comp hyBar_lim
    have hα0 := hcbf.isExtendedClassKOn.continuousAt_zero.tendsto
    rw [hcbf.isExtendedClassKOn.map_zero] at hα0
    exact hα0.comp hh_tend
  have hN_tend : Tendsto (fun k : ℕ ↦ cbfDriftMargin f h α (xSeq (φ k))) atTop
      (𝓝 ⟪gradient h yBar, f yBar⟫_ℝ) := by
    have hsum := (hgrad_f_cont.tendsto.comp hyBar_lim).add hαh_tend
    rw [add_zero] at hsum
    exact hsum.congr fun k ↦ (cbfDriftMargin_apply f h α (xSeq (φ k))).symm
  have hinner_le : ⟪gradient h yBar, f yBar⟫_ℝ ≤ 0 :=
    le_of_tendsto hN_tend (Eventually.of_forall fun k ↦ (hxSeq_Nneg (φ k)).le)
  have hinner_ge : 0 ≤ ⟪gradient h yBar, f yBar⟫_ℝ := by
    have hnn := cbfDriftMargin_nonneg_of_gradG_eq_zero hcbf
      (hcbf.cbfSafeSet_subset hyBar_C) hyBar_gradG
    rwa [cbfDriftMargin_apply, hyBar_h0, hcbf.isExtendedClassKOn.map_zero, add_zero] at hnn
  exact ⟨yBar, mem_cbfDiscontSet_iff.mpr ⟨hyBar_fr, le_antisymm hinner_le hinner_ge, hyBar_gradG⟩⟩

/-- If `h` is a weak CBF with compact safe set `cbfSafeSet X h`, then the boundary discontinuity
locus `cbfDiscontSet X f g h` is nonempty. -/
theorem cbfDiscontSet_nonempty_of_isWeakCBF
    (hcomp : IsCompact (cbfSafeSet X h))
    (hweak : IsWeakCBF X f g h) :
    (cbfDiscontSet X f g h).Nonempty := by
  obtain ⟨⟨s, α, D, hcbf⟩, hnot_strong⟩ := isWeakCBF_iff.mp hweak
  refine cbfDiscontSet_nonempty_of_isCBFOn_not_isStrongCBFWith hcomp hcbf fun hstr ↦ ?_
  obtain ⟨D', hD', hcbf'⟩ := isStrongCBFWith_iff.mp hstr
  exact hnot_strong (isStrongCBF_iff.mpr ⟨s, α, D', hD', hcbf'⟩)

end WeakCBFNonempty

end Papers.arxiv_2306_07398

end
