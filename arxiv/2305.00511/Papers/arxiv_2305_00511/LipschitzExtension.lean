module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, "Monotonic Extensions of
   Lipschitz Maps", arXiv:2305.00511 (v1), https://arxiv.org/abs/2305.00511v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.TypeTags
public import Papers.arxiv_2305_00511.Defs
import Mathlib.Order.Zorn

/-!
# Monotone Lipschitz Extensions on Radial Metric Posets

This module formalizes the characterization and construction of order-preserving Lipschitz
extensions on partially ordered metric spaces under standard Lean axioms, covering both
real-valued maps and Banach-lattice-valued maps into `ℓ^∞(T, ℝ)` (`lp (fun _ : T ↦ ℝ) ⊤`),
extremal extensions, and local pointwise Lipschitz extensions from closed subsets with finite
complement.

## Main declarations

* `Papers.arxiv_2305_00511.IsRadial.exists_monotone_lipschitzWith_extension`,
  `Papers.arxiv_2305_00511.IsRadial.exists_monotone_lipschitz_extension`:
  monotone `K`-Lipschitz extension of real-valued maps on radial partially ordered pseudometric
  spaces, together with range-preserving clamped extensions.
* `Papers.arxiv_2305_00511.exists_monotone_lipschitzWith_extension_lpInfty`,
  `Papers.arxiv_2305_00511.exists_monotone_lipschitz_extension_lpInfty`:
  monotone `K`-Lipschitz extension of maps taking values in `lp (fun _ : T ↦ ℝ) ⊤`.
* `Papers.arxiv_2305_00511.hasMonotoneLipschitzExtensionProperty_iff_isRadial`:
  equivalence between the monotone Lipschitz extension property and radiality on partially ordered
  metric spaces.
* `Papers.arxiv_2305_00511.mcshane_whitney_extension`:
  classical McShane–Whitney Lipschitz extension deduced by specializing the partial order to
  equality (`EqOrder`).
* `Papers.arxiv_2305_00511.hasMonotoneLipschitzExtensionProperty_iff_isRadiallyConvex`:
  equivalence between the monotone Lipschitz extension property and radial convexity on linearly
  ordered metric spaces.
* `Papers.arxiv_2305_00511.monotoneLipschitzExtensions`,
  `Papers.arxiv_2305_00511.exists_isLeast_monotoneLipschitzExtensions`,
  `Papers.arxiv_2305_00511.exists_isGreatest_monotoneLipschitzExtensions`:
  existence of smallest and largest order-preserving `K`-Lipschitz extensions into
  `lp (fun _ : T ↦ ℝ) ⊤` under the coordinatewise order.
* `Papers.arxiv_2305_00511.IsKGLipschitz`,
  `Papers.arxiv_2305_00511.IsMonotoneKGLipschitz`,
  `Papers.arxiv_2305_00511.IsRadialAlong`,
  `Papers.arxiv_2305_00511.exists_monotone_kgLipschitz_extension_lpInfty`,
  `Papers.arxiv_2305_00511.hasMonotoneKGLipschitzExtension_iff_isRadialAlong`:
  monotone `(K, g)`-Lipschitz extensions and pullback-radiality characterization.
* `Papers.arxiv_2305_00511.IsPointwiseLipschitz`,
  `Papers.arxiv_2305_00511.DiscreteWithTopNat`,
  `Papers.arxiv_2305_00511.natRangeInWithTop`,
  `Papers.arxiv_2305_00511.unboundedNatMap`,
  `Papers.arxiv_2305_00511.not_exists_monotone_extension_unboundedNatMap`,
  `Papers.arxiv_2305_00511.not_exists_monotone_pointwiseLipschitz_extension_unboundedNatMap`,
  `Papers.arxiv_2305_00511.exists_monotone_pointwiseLipschitz_extension_iff_of_finite_compl`,
  `Papers.arxiv_2305_00511.exists_monotone_pointwiseLipschitz_extension_mem_Icc_of_finite_compl`,
  `Papers.arxiv_2305_00511.exists_monotone_pointwiseLipschitz_extension_of_finite_compl`:
  pointwise Lipschitz maps, a counterexample for unbounded maps on closed subsets with singleton
  complement, the exact local trace-boundedness equivalence, and bounded-range monotone pointwise
  Lipschitz extensions.

## Source correspondence

* `arXiv:2305.00511v1`, Section 3, Theorem 2:
  `hasMonotoneLipschitzExtensionProperty_iff_isRadial`,
  `IsRadial.exists_monotone_lipschitz_extension`,
  `IsRadial.exists_monotone_lipschitzWith_extension`.
* `arXiv:2305.00511v1`, Section 3, McShane–Whitney specialization and Corollary 3:
  `mcshane_whitney_extension`, `hasMonotoneLipschitzExtensionProperty_iff_isRadiallyConvex`.
* `arXiv:2305.00511v1`, Section 3, Theorem 4:
  `exists_monotone_lipschitz_extension_lpInfty`,
  `exists_monotone_lipschitzWith_extension_lpInfty`.
* `arXiv:2305.00511v1`, Section 3, Remark 3:
  `monotoneLipschitzExtensions`, `exists_isLeast_monotoneLipschitzExtensions`,
  `exists_isGreatest_monotoneLipschitzExtensions`.
* `arXiv:2305.00511v1`, Section 3, Remark 4:
  `IsKGLipschitz`, `IsMonotoneKGLipschitz`, `IsRadialAlong`,
  `exists_monotone_kgLipschitz_extension_lpInfty`,
  `hasMonotoneKGLipschitzExtension_iff_isRadialAlong`.
* `arXiv:2305.00511v1`, Section 3, Remark 5:
  `IsPointwiseLipschitz`, `DiscreteWithTopNat`,
  `not_exists_monotone_pointwiseLipschitz_extension_unboundedNatMap`,
  `exists_monotone_pointwiseLipschitz_extension_iff_of_finite_compl`,
  `exists_monotone_pointwiseLipschitz_extension_mem_Icc_of_finite_compl`,
  `exists_monotone_pointwiseLipschitz_extension_of_finite_compl`.

## Formalization Notes

* In `arXiv:2305.00511v1`, Section 3, Remark 5 (lines 654–659), it is stated that on any radial
  partially ordered metric space `X` and any nonempty closed subset `S ⊆ X` with `|X \ S| < ∞`,
  every order-preserving pointwise Lipschitz map `f : S → ℝ` extends to an order-preserving
  pointwise Lipschitz map `F : X → ℝ`. Unlike a globally `K`-Lipschitz map, a pointwise Lipschitz
  map on a disconnected closed subset can be unbounded while lying strictly below a point of
  `X \ S` in the order. Specifically, equipping `WithTop ℕ` (`DiscreteWithTopNat`) with its
  standard linear order and `{0, 1}` discrete metric yields a radial metric loset in which `S = ℕ`
  (`natRangeInWithTop`) is nonempty, closed, and has complement `{⊤}` of cardinality `1`; the map
  `f(n) = n` (`unboundedNatMap`) is monotone and pointwise Lipschitz (with local constant `0` on
  balls of radius `1/2`), yet admits no real-valued monotone extension at `⊤`
  (`not_exists_monotone_extension_unboundedNatMap`). An exact necessary and sufficient condition
  for cofinite closed subsets is that at each `x ∈ X \ S` the lower trace `{f(z) : z ∈ S, z ≤ x}`
  is bounded above and the upper trace `{f(y) : y ∈ S, x ≤ y}` is bounded below
  (`exists_monotone_pointwiseLipschitz_extension_iff_of_finite_compl`); in particular, boundedness
  of the range (`BddBelow (Set.range f)` and `BddAbove (Set.range f)`) suffices without even
  needing radiality (`exists_monotone_pointwiseLipschitz_extension_of_finite_compl`).
-/

@[expose] public section

namespace Papers.arxiv_2305_00511

open scoped NNReal ENNReal

/-! ### 1. Real-Valued Monotone Lipschitz Extensions on Radial Spaces -/

section RealExtension

private noncomputable def mcshaneVal {X : Type*} [PseudoMetricSpace X] (S : Set X) (f : X → ℝ)
    (x : X) : ℝ :=
  sSup ((fun z : X ↦ f z - dist x z) '' S)

private noncomputable def whitneyVal {X : Type*} [PseudoMetricSpace X] (S : Set X) (f : X → ℝ)
    (x : X) : ℝ :=
  sInf ((fun y : X ↦ f y + dist x y) '' S)

private theorem bddAbove_mcshaneSet {X : Type*} [PseudoMetricSpace X] {S : Set X} (hS : S.Nonempty)
    {f : X → ℝ} (hf_lip : LipschitzOnWith 1 f S) (x : X) :
    BddAbove ((fun z : X ↦ f z - dist x z) '' S) := by
  obtain ⟨y₀, hy₀⟩ := hS
  refine ⟨f y₀ + dist x y₀, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hdist : f z - f y₀ ≤ dist z y₀ :=
    (le_abs_self _).trans (by simpa [Real.dist_eq] using hf_lip.dist_le_mul z hz y₀ hy₀)
  have htri : dist z y₀ ≤ dist x z + dist x y₀ := by
    simpa [dist_comm] using dist_triangle z x y₀
  linarith

private theorem bddBelow_whitneySet {X : Type*} [PseudoMetricSpace X] {S : Set X} (hS : S.Nonempty)
    {f : X → ℝ} (hf_lip : LipschitzOnWith 1 f S) (x : X) :
    BddBelow ((fun y : X ↦ f y + dist x y) '' S) := by
  obtain ⟨z₀, hz₀⟩ := hS
  refine ⟨f z₀ - dist x z₀, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hdist : f z₀ - f y ≤ dist z₀ y :=
    (le_abs_self _).trans (by simpa [Real.dist_eq] using hf_lip.dist_le_mul z₀ hz₀ y hy)
  have htri : dist z₀ y ≤ dist x z₀ + dist x y := by
    simpa [dist_comm] using dist_triangle z₀ x y
  linarith

private theorem le_mcshaneVal {X : Type*} [PseudoMetricSpace X] {S : Set X} {f : X → ℝ}
    (hf_lip : LipschitzOnWith 1 f S) {z : X} (hz : z ∈ S) (x : X) :
    f z - dist x z ≤ mcshaneVal S f x :=
  le_csSup (bddAbove_mcshaneSet ⟨z, hz⟩ hf_lip x) ⟨z, hz, rfl⟩

private theorem whitneyVal_le {X : Type*} [PseudoMetricSpace X] {S : Set X} {f : X → ℝ}
    (hf_lip : LipschitzOnWith 1 f S) {y : X} (hy : y ∈ S) (x : X) :
    whitneyVal S f x ≤ f y + dist x y :=
  csInf_le (bddBelow_whitneySet ⟨y, hy⟩ hf_lip x) ⟨y, hy, rfl⟩

private theorem mcshaneVal_le_whitneyVal {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : S.Nonempty) {f : X → ℝ} (hf_lip : LipschitzOnWith 1 f S) (x : X) :
    mcshaneVal S f x ≤ whitneyVal S f x := by
  refine csSup_le (hS.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hdist : f z - f y ≤ dist z y :=
    (le_abs_self _).trans (by simpa [Real.dist_eq] using hf_lip.dist_le_mul z hz y hy)
  have htri : dist z y ≤ dist x z + dist x y := by
    simpa [dist_comm] using dist_triangle z x y
  linarith

private theorem mcshaneVal_le_of_le {X : Type*} [PseudoMetricSpace X] [PartialOrder X]
    (hX : IsRadial X) {S : Set X} (hS : S.Nonempty) {f : X → ℝ} (hf_mono : MonotoneOn f S)
    (hf_lip : LipschitzOnWith 1 f S) {x y : X} (hy : y ∈ S) (hxy : x ≤ y) :
    mcshaneVal S f x ≤ f y := by
  refine csSup_le (hS.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  by_contra! hlt
  have hfy_lt_fz : f y < f z := by linarith [@dist_nonneg _ _ x z]
  have hzy_not : BulletRel z y := fun hzy ↦
    (not_le_of_gt hfy_lt_fz) (hf_mono hz hy hzy)
  have hlip_zy : f z - f y ≤ dist z y :=
    (le_abs_self _).trans (by simpa [Real.dist_eq] using hf_lip.dist_le_mul z hz y hy)
  rcases eq_or_lt_of_le hxy with rfl | hx_lt_y
  · rw [dist_comm x z] at hlt
    linarith
  · have hrad : dist z y ≤ dist z x := hX.condition1 hzy_not hx_lt_y
    rw [dist_comm z x] at hrad
    linarith

private theorem le_whitneyVal_of_le {X : Type*} [PseudoMetricSpace X] [PartialOrder X]
    (hX : IsRadial X) {S : Set X} (hS : S.Nonempty) {f : X → ℝ} (hf_mono : MonotoneOn f S)
    (hf_lip : LipschitzOnWith 1 f S) {x z : X} (hz : z ∈ S) (hzx : z ≤ x) :
    f z ≤ whitneyVal S f x := by
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  by_contra! hlt
  have hfy_lt_fz : f y < f z := by linarith [@dist_nonneg _ _ x y]
  have hzy_not : BulletRel z y := fun hzy ↦
    (not_le_of_gt hfy_lt_fz) (hf_mono hz hy hzy)
  have hlip_zy : f z - f y ≤ dist z y :=
    (le_abs_self _).trans (by simpa [Real.dist_eq] using hf_lip.dist_le_mul z hz y hy)
  rcases eq_or_lt_of_le hzx with rfl | hz_lt_x
  · linarith
  · have hrad : dist z y ≤ dist x y := hX.condition2 hz_lt_x hzy_not
    linarith

private theorem exists_one_point_value {X : Type*} [PseudoMetricSpace X] [PartialOrder X]
    (hX : IsRadial X) {S : Set X} (hS : S.Nonempty) {f : X → ℝ} (hf_mono : MonotoneOn f S)
    (hf_lip : LipschitzOnWith 1 f S) (x : X) :
    ∃ θ : ℝ,
      (∀ s ∈ S, |θ - f s| ≤ dist x s) ∧
      (∀ z ∈ S, z ≤ x → f z ≤ θ) ∧
      (∀ y ∈ S, x ≤ y → θ ≤ f y) := by
  have h_ab : mcshaneVal S f x ≤ whitneyVal S f x := mcshaneVal_le_whitneyVal hS hf_lip x
  have h_lip_from_bounds :
      ∀ θ : ℝ, mcshaneVal S f x ≤ θ → θ ≤ whitneyVal S f x → ∀ s ∈ S, |θ - f s| ≤ dist x s := by
    intro θ hlo hhi s hs
    have h1 : f s - dist x s ≤ θ := (le_mcshaneVal hf_lip hs x).trans hlo
    have h2 : θ ≤ f s + dist x s := hhi.trans (whitneyVal_le hf_lip hs x)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  by_cases hlow_ne : (S ∩ Set.Iic x).Nonempty
  · have hlow_bdd : BddAbove (f '' (S ∩ Set.Iic x)) := by
      refine ⟨whitneyVal S f x, ?_⟩
      rintro _ ⟨z, ⟨hzS, hzx⟩, rfl⟩
      exact le_whitneyVal_of_le hX hS hf_mono hf_lip hzS hzx
    let a_x : ℝ := sSup (f '' (S ∩ Set.Iic x))
    have ha_le_beta : a_x ≤ whitneyVal S f x := by
      refine csSup_le (hlow_ne.image f) ?_
      rintro _ ⟨z, ⟨hzS, hzx⟩, rfl⟩
      exact le_whitneyVal_of_le hX hS hf_mono hf_lip hzS hzx
    let θ : ℝ := max a_x (mcshaneVal S f x)
    refine ⟨θ, h_lip_from_bounds θ (le_max_right _ _) (max_le ha_le_beta h_ab), ?_, ?_⟩
    · intro z hzS hzx
      exact (le_csSup hlow_bdd ⟨z, ⟨hzS, hzx⟩, rfl⟩).trans (le_max_left _ _)
    · intro y hyS hxy
      refine max_le ?_ (mcshaneVal_le_of_le hX hS hf_mono hf_lip hyS hxy)
      refine csSup_le (hlow_ne.image f) ?_
      rintro _ ⟨z, ⟨hzS, hzx⟩, rfl⟩
      exact hf_mono hzS hyS (hzx.trans hxy)
  · refine ⟨mcshaneVal S f x, h_lip_from_bounds _ le_rfl h_ab, ?_, ?_⟩
    · intro z hzS hzx
      exact False.elim (hlow_ne ⟨z, hzS, hzx⟩)
    · intro y hyS hxy
      exact mcshaneVal_le_of_le hX hS hf_mono hf_lip hyS hxy

private theorem exists_insert_mono_oneLip {X : Type*} [PseudoMetricSpace X] [PartialOrder X]
    (hX : IsRadial X) {S : Set X} (hS : S.Nonempty) {f : X → ℝ} (hf_mono : MonotoneOn f S)
    (hf_lip : LipschitzOnWith 1 f S) {x : X} (hx : x ∉ S) :
    ∃ g : X → ℝ,
      Set.EqOn g f S ∧ MonotoneOn g (insert x S) ∧ LipschitzOnWith 1 g (insert x S) := by
  classical
  obtain ⟨θ, hθ_lip, hθ_lo, hθ_hi⟩ := exists_one_point_value hX hS hf_mono hf_lip x
  let g : X → ℝ := fun w ↦ if w = x then θ else f w
  have hg_x : g x = θ := by simp [g]
  have hg_S : ∀ w ∈ S, g w = f w := fun w hw ↦
    ite_eq_right (fun hwx : w = x ↦ hx (hwx ▸ hw))
  refine ⟨g, hg_S, ?_, ?_⟩
  · intro u hu v hv huv
    rcases Set.mem_insert_iff.mp hu with rfl | huS <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hvS
    · exact le_rfl
    · rw [hg_x, hg_S v hvS]
      exact hθ_hi v hvS huv
    · rw [hg_S u huS, hg_x]
      exact hθ_lo u huS huv
    · rw [hg_S u huS, hg_S v hvS]
      exact hf_mono huS hvS huv
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases Set.mem_insert_iff.mp hu with rfl | huS <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hvS
    · simp
    · rw [hg_x, hg_S v hvS]
      exact hθ_lip v hvS
    · rw [hg_S u huS, hg_x, abs_sub_comm, dist_comm]
      exact hθ_lip u huS
    · rw [hg_S u huS, hg_S v hvS]
      simpa [Real.dist_eq] using hf_lip.dist_le_mul u huS v hvS

private structure PartialMonoOneLip {X : Type*} [PseudoMetricSpace X] [PartialOrder X]
    (S : Set X) (f : X → ℝ) where
  dom : Set X
  fn : X → ℝ
  subset_dom : S ⊆ dom
  eqOn_base : Set.EqOn fn f S
  monoOn : MonotoneOn fn dom
  lipOn : LipschitzOnWith 1 fn dom

private instance instPreorderPartialMonoOneLip {X : Type*} [PseudoMetricSpace X] [PartialOrder X]
    (S : Set X) (f : X → ℝ) : Preorder (PartialMonoOneLip S f) where
  le p q := p.dom ⊆ q.dom ∧ Set.EqOn p.fn q.fn p.dom
  le_refl p := ⟨Set.Subset.rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ hpq hqr :=
    ⟨hpq.1.trans hqr.1, fun w hw ↦ (hpq.2 hw).trans (hqr.2 (hpq.1 hw))⟩

private theorem exists_monotone_oneLipschitz_extension_nonempty {X : Type*} [PseudoMetricSpace X]
    [PartialOrder X] (hX : IsRadial X) {S : Set X} (hS : S.Nonempty) {f : X → ℝ}
    (hf_mono : MonotoneOn f S) (hf_lip : LipschitzOnWith 1 f S) :
    ∃ F : X → ℝ, Monotone F ∧ LipschitzWith 1 F ∧ Set.EqOn F f S := by
  classical
  let base : PartialMonoOneLip S f :=
    ⟨S, f, Set.Subset.rfl, fun _ _ ↦ rfl, hf_mono, hf_lip⟩
  have : Nonempty (PartialMonoOneLip S f) := ⟨base⟩
  obtain ⟨m, hm⟩ : ∃ m : PartialMonoOneLip S f, IsMax m := by
    refine zorn_le_nonempty fun c hc hc_ne ↦ ?_
    obtain ⟨p₀, hp₀⟩ := hc_ne
    let U : Set X := ⋃ p ∈ c, p.dom
    have hSU : S ⊆ U := fun x hx ↦ Set.mem_iUnion₂.mpr ⟨p₀, hp₀, p₀.subset_dom hx⟩
    let g : X → ℝ := fun x ↦
      if hx : x ∈ U then
        (Classical.choose (Set.mem_iUnion₂.mp hx)).fn x
      else 0
    have hg_eq : ∀ p ∈ c, ∀ x ∈ p.dom, g x = p.fn x := by
      intro p hp x hxp
      have hxU : x ∈ U := Set.mem_iUnion₂.mpr ⟨p, hp, hxp⟩
      have hspec := Classical.choose_spec (Set.mem_iUnion₂.mp hxU)
      let q := Classical.choose (Set.mem_iUnion₂.mp hxU)
      have hq : q ∈ c := hspec.1
      have hxq : x ∈ q.dom := hspec.2
      change dite (x ∈ U) _ _ = p.fn x
      rw [dite_eq_left hxU]
      rcases hc.total hp hq with hpq | hqp
      · exact (hpq.2 hxp).symm
      · exact hqp.2 hxq
    have h_pair : ∀ x ∈ U, ∀ y ∈ U, ∃ p ∈ c, x ∈ p.dom ∧ y ∈ p.dom := by
      intro x hx y hy
      obtain ⟨p₁, hp₁, hxp₁⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨p₂, hp₂, hyp₂⟩ := Set.mem_iUnion₂.mp hy
      rcases hc.total hp₁ hp₂ with hp₁₂ | hp₂₁
      · exact ⟨p₂, hp₂, hp₁₂.1 hxp₁, hyp₂⟩
      · exact ⟨p₁, hp₁, hxp₁, hp₂₁.1 hyp₂⟩
    have hg_base : Set.EqOn g f S := fun x hx ↦
      (hg_eq p₀ hp₀ x (p₀.subset_dom hx)).trans (p₀.eqOn_base hx)
    have hg_mono : MonotoneOn g U := by
      intro x hx y hy hxy
      obtain ⟨p, hp, hxp, hyp⟩ := h_pair x hx y hy
      rw [hg_eq p hp x hxp, hg_eq p hp y hyp]
      exact p.monoOn hxp hyp hxy
    have hg_lip : LipschitzOnWith 1 g U := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      obtain ⟨p, hp, hxp, hyp⟩ := h_pair x hx y hy
      rw [hg_eq p hp x hxp, hg_eq p hp y hyp]
      exact p.lipOn.dist_le_mul x hxp y hyp
    refine ⟨⟨U, g, hSU, hg_base, hg_mono, hg_lip⟩, fun p hp ↦ ?_⟩
    exact ⟨fun x hxp ↦ Set.mem_iUnion₂.mpr ⟨p, hp, hxp⟩, fun x hxp ↦ (hg_eq p hp x hxp).symm⟩
  have hm_univ : m.dom = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    have hm_ne : m.dom.Nonempty := hS.mono m.subset_dom
    obtain ⟨g, hg_eq, hg_mono, hg_lip⟩ :=
      exists_insert_mono_oneLip hX hm_ne m.monoOn m.lipOn hx
    let m' : PartialMonoOneLip S f :=
      { dom := insert x m.dom
        fn := g
        subset_dom := m.subset_dom.trans (Set.subset_insert x m.dom)
        eqOn_base := fun s hs ↦ (hg_eq (m.subset_dom hs)).trans (m.eqOn_base hs)
        monoOn := hg_mono
        lipOn := hg_lip }
    have hm_le : m ≤ m' := ⟨Set.subset_insert x m.dom, fun w hw ↦ (hg_eq hw).symm⟩
    have hm'_le : m' ≤ m := hm hm_le
    exact hx (hm'_le.1 (Set.mem_insert x m.dom))
  refine ⟨m.fn, ?_, ?_, m.eqOn_base⟩
  · intro x y hxy
    exact m.monoOn (hm_univ ▸ Set.mem_univ x) (hm_univ ▸ Set.mem_univ y) hxy
  · exact lipschitzOnWith_univ.mp (hm_univ ▸ m.lipOn)

/-- On any radial partially ordered pseudometric space `X`, every map `f : X → ℝ` that is
order-preserving and `K`-Lipschitz (`K : ℝ≥0`) on a subset `S ⊆ X` extends to an order-preserving
`K`-Lipschitz map `F : X → ℝ` agreeing with `f` on `S`. -/
theorem IsRadial.exists_monotone_lipschitzWith_extension {X : Type*} [PseudoMetricSpace X]
    [PartialOrder X] (hX : IsRadial X) {K : ℝ≥0} {S : Set X} {f : X → ℝ}
    (hf_mono : MonotoneOn f S) (hf_lip : LipschitzOnWith K f S) :
    ∃ F : X → ℝ, Monotone F ∧ LipschitzWith K F ∧ Set.EqOn F f S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨fun _ ↦ 0, monotone_const,
      lipschitzWith_iff_dist_le_mul.mpr fun _ _ ↦ by simpa using mul_nonneg K.2 dist_nonneg,
      Set.eqOn_empty _ _⟩
  by_cases hK : K = 0
  · subst hK
    obtain ⟨s₀, hs₀⟩ := hS
    refine ⟨fun _ ↦ f s₀, monotone_const, LipschitzWith.const (f s₀), fun x hx ↦ ?_⟩
    have hd : dist (f x) (f s₀) ≤ (0 : ℝ≥0) * dist x s₀ := hf_lip.dist_le_mul x hx s₀ hs₀
    simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at hd
    exact hd.symm
  · have hKpos : 0 < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
    let g : X → ℝ := fun x ↦ (K : ℝ)⁻¹ * f x
    have hg_mono : MonotoneOn g S := fun x hx y hy hxy ↦
      mul_le_mul_of_nonneg_left (hf_mono hx hy hxy) (inv_nonneg.mpr (NNReal.coe_nonneg K))
    have hg_lip : LipschitzOnWith 1 g S := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, g]
      have hsub : (K : ℝ)⁻¹ * f x - (K : ℝ)⁻¹ * f y = (K : ℝ)⁻¹ * (f x - f y) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg K))]
      have h1 : |f x - f y| ≤ (K : ℝ) * dist x y := by
        simpa [Real.dist_eq] using hf_lip.dist_le_mul x hx y hy
      calc
        (K : ℝ)⁻¹ * |f x - f y| ≤ (K : ℝ)⁻¹ * ((K : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (NNReal.coe_nonneg K))
        _ = dist x y := inv_mul_cancel_left₀ hKne (dist x y)
    obtain ⟨G, hG_mono, hG_lip, hG_eq⟩ :=
      exists_monotone_oneLipschitz_extension_nonempty hX hS hg_mono hg_lip
    refine ⟨fun x ↦ (K : ℝ) * G x,
      fun x y hxy ↦ mul_le_mul_of_nonneg_left (hG_mono hxy) (NNReal.coe_nonneg K),
      ?_, fun x hx ↦ ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [Real.dist_eq]
      have hsub : (K : ℝ) * G x - (K : ℝ) * G y = (K : ℝ) * (G x - G y) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg K)]
      have h1 : |G x - G y| ≤ dist x y := by
        simpa [Real.dist_eq] using hG_lip.dist_le_mul x y
      exact mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg K)
    · dsimp only
      rw [hG_eq hx]
      exact mul_inv_cancel_left₀ hKne (f x)

private theorem extendSubtypeMonoLip {X Y : Type*} [PseudoMetricSpace X] [Preorder X]
    [PseudoMetricSpace Y] [Preorder Y] {K : ℝ} (hK : 0 ≤ K) {S : Set X} (d : Y) {f : S → Y}
    (hf : IsMonotoneKLipschitz K f) :
    ∃ f₀ : X → Y,
      (∀ x (hx : x ∈ S), f₀ x = f ⟨x, hx⟩) ∧
      MonotoneOn f₀ S ∧
      LipschitzOnWith (Real.toNNReal K) f₀ S := by
  classical
  let f₀ : X → Y := fun x ↦ if hx : x ∈ S then f ⟨x, hx⟩ else d
  have hf₀_eq : ∀ x (hx : x ∈ S), f₀ x = f ⟨x, hx⟩ := fun x hx ↦ dite_eq_left hx
  refine ⟨f₀, hf₀_eq, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hf₀_eq x hx, hf₀_eq y hy]
    exact hf.1 hxy
  · rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal K hK]
    intro x hx y hy
    rw [hf₀_eq x hx, hf₀_eq y hy]
    exact hf.2 ⟨x, hx⟩ ⟨y, hy⟩

/-- On any radial partially ordered pseudometric space `X`, every order-preserving `K`-Lipschitz
map `f : S → ℝ` (`0 ≤ K`) defined on a subtype `S : Set X` extends to an order-preserving
`K`-Lipschitz map `F : X → ℝ`. -/
theorem IsRadial.exists_monotone_lipschitz_extension {X : Type*} [PseudoMetricSpace X]
    [PartialOrder X] (hX : IsRadial X) {K : ℝ} (hK : 0 ≤ K) {S : Set X} {f : S → ℝ}
    (hf : IsMonotoneKLipschitz K f) :
    ∃ F : X → ℝ, IsMonotoneKLipschitz K F ∧ ∀ s : S, F s = f s := by
  obtain ⟨_, hf₀_eq, hf₀_mono, hf₀_lip⟩ := extendSubtypeMonoLip hK (0 : ℝ) hf
  obtain ⟨F, hF_mono, hF_lip, hF_eq⟩ :=
    hX.exists_monotone_lipschitzWith_extension hf₀_mono hf₀_lip
  refine ⟨F, ⟨hF_mono, (isKLipschitz_iff_lipschitzWith hK).mpr hF_lip⟩, fun s ↦ ?_⟩
  rw [hF_eq s.2, hf₀_eq s.1 s.2]

/-- Subset-restricted `IsMonotoneKLipschitzOn` extension on a radial partially ordered pseudometric
space. -/
theorem IsRadial.exists_monotone_lipschitzOn_extension {X : Type*} [PseudoMetricSpace X]
    [PartialOrder X] (hX : IsRadial X) {K : ℝ} (hK : 0 ≤ K) {S : Set X} {f : X → ℝ}
    (hf : IsMonotoneKLipschitzOn K f S) :
    ∃ F : X → ℝ, IsMonotoneKLipschitz K F ∧ Set.EqOn F f S := by
  obtain ⟨F, hF, hFeq⟩ :=
    hX.exists_monotone_lipschitz_extension hK (isMonotoneKLipschitzOn_iff_domRestrict.mp hf)
  exact ⟨F, hF, fun x hx ↦ hFeq ⟨x, hx⟩⟩

/-- Range-preserving monotone `K`-Lipschitz extension on a radial partially ordered pseudometric
space: when `S` is nonempty and `f '' S` is bounded below and above, the extension can be chosen to
take values in `[sInf (f '' S), sSup (f '' S)]`. -/
theorem IsRadial.exists_monotone_lipschitzWith_extension_mem_Icc {X : Type*} [PseudoMetricSpace X]
    [PartialOrder X] (hX : IsRadial X) {K : ℝ≥0} {S : Set X} (hS : S.Nonempty) {f : X → ℝ}
    (hf_mono : MonotoneOn f S) (hf_lip : LipschitzOnWith K f S) (hlow : BddBelow (f '' S))
    (hhigh : BddAbove (f '' S)) :
    ∃ F : X → ℝ,
      Monotone F ∧
      LipschitzWith K F ∧
      Set.EqOn F f S ∧
      ∀ x : X, F x ∈ Set.Icc (sInf (f '' S)) (sSup (f '' S)) := by
  obtain ⟨F₀, hF₀_mono, hF₀_lip, hF₀_eq⟩ :=
    hX.exists_monotone_lipschitzWith_extension hf_mono hf_lip
  have himg : F₀ '' S = f '' S := Set.image_congr hF₀_eq
  have hlow₀ : BddBelow (F₀ '' S) := himg ▸ hlow
  have hhigh₀ : BddAbove (F₀ '' S) := himg ▸ hhigh
  refine ⟨clampToSubset S F₀, monotone_clampToSubset S hF₀_mono,
    lipschitzWith_clampToSubset S hF₀_lip, ?_, ?_⟩
  · exact (eqOn_clampToSubset hlow₀ hhigh₀).trans hF₀_eq
  · intro x
    simpa [himg] using clampToSubset_mem_Icc hS hlow₀ hhigh₀ x

end RealExtension

/-! ### 2. Monotone `K`-Lipschitz Extensions into `ℓ^∞(T, ℝ)` -/

section LpInftyExtension

/-- On any radial partially ordered pseudometric space `X`, every map
`f : X → lp (fun _ : T ↦ ℝ) ⊤` that is coordinatewise order-preserving (`MonotoneOn f S`) and
`K`-Lipschitz (`LipschitzOnWith K f S`) on `S ⊆ X` extends to an order-preserving `K`-Lipschitz map
`F : X → lp (fun _ : T ↦ ℝ) ⊤` agreeing with `f` on `S`. -/
theorem exists_monotone_lipschitzWith_extension_lpInfty {X T : Type*} [PseudoMetricSpace X]
    [PartialOrder X] (hX : IsRadial X) {K : ℝ≥0} {S : Set X}
    {f : X → lp (fun _ : T ↦ ℝ) ⊤} (hf_mono : MonotoneOn f S)
    (hf_lip : LipschitzOnWith K f S) :
    ∃ F : X → lp (fun _ : T ↦ ℝ) ⊤, Monotone F ∧ LipschitzWith K F ∧ Set.EqOn F f S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨fun _ ↦ 0, monotone_const,
      lipschitzWith_iff_dist_le_mul.mpr fun _ _ ↦ by simpa using mul_nonneg K.2 dist_nonneg,
      Set.eqOn_empty _ _⟩
  have hf_coord_lip : ∀ t : T, LipschitzOnWith K (fun x : X ↦ f x t) S :=
    (LipschitzOnWith.coordinate f S K).mp hf_lip
  have hf_coord_mono : ∀ t : T, MonotoneOn (fun x : X ↦ f x t) S := fun t x hx y hy hxy ↦
    lp.le_def.mp (hf_mono hx hy hxy) t
  have hex : ∀ t : T, ∃ g : X → ℝ,
      Monotone g ∧ LipschitzWith K g ∧ Set.EqOn g (fun x : X ↦ f x t) S :=
    fun t ↦ hX.exists_monotone_lipschitzWith_extension (hf_coord_mono t) (hf_coord_lip t)
  choose g hg_mono hg_lip hg_eq using hex
  have hg_s₀ : Memℓp (fun t : T ↦ g t s₀) ⊤ := by
    have hfun : (fun t : T ↦ g t s₀) = ⇑(f s₀) := funext fun t ↦ hg_eq t hs₀
    rw [hfun]
    exact lp.memℓp (f s₀)
  have hg_mem : ∀ x : X, Memℓp (fun t : T ↦ g t x) ⊤ :=
    LipschitzWith.uniformly_bounded (fun x t ↦ g t x) hg_lip s₀ hg_s₀
  let F : X → lp (fun _ : T ↦ ℝ) ⊤ := fun x ↦ ⟨fun t ↦ g t x, hg_mem x⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x y hxy
    exact lp.le_def.mpr fun t ↦ hg_mono t hxy
  · exact (LipschitzWith.coordinate (f := F) K).mpr hg_lip
  · intro x hx
    ext t
    exact hg_eq t hx

/-- On any radial partially ordered metric space `X`, for every `K ≥ 0`, every nonempty subset
`S ⊆ X`, and every order-preserving `K`-Lipschitz map `f : S → lp (fun _ : T ↦ ℝ) ⊤`, there exists
an order-preserving `K`-Lipschitz map `F : X → lp (fun _ : T ↦ ℝ) ⊤` extending `f`. -/
theorem exists_monotone_lipschitz_extension_lpInfty {X T : Type*} [MetricSpace X]
    [PartialOrder X] (hX : IsRadial X) {K : ℝ} (hK : 0 ≤ K) {S : Set X} (hS : S.Nonempty)
    {f : S → lp (fun _ : T ↦ ℝ) ⊤} (hf : IsMonotoneKLipschitz K f) :
    ∃ F : X → lp (fun _ : T ↦ ℝ) ⊤, IsMonotoneKLipschitz K F ∧ ∀ s : S, F s = f s := by
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨f₀, hf₀_eq, hf₀_mono, hf₀_lip⟩ := extendSubtypeMonoLip hK (f ⟨s₀, hs₀⟩) hf
  obtain ⟨F, hF_mono, hF_lip, hF_eq⟩ :=
    exists_monotone_lipschitzWith_extension_lpInfty hX hf₀_mono hf₀_lip
  refine ⟨F, ⟨hF_mono, (isKLipschitz_iff_lipschitzWith hK).mpr hF_lip⟩, fun s ↦ ?_⟩
  rw [hF_eq s.2, hf₀_eq s.1 s.2]

end LpInftyExtension

/-! ### 3. Characterization, McShane–Whitney Specialization, and Linear Order Corollary -/

section CharacterizationAndCorollaries

private theorem twoPoint_isMonotoneOneLipschitz {X : Type*} [PseudoMetricSpace X] [PartialOrder X]
    {u v : X} (huv : BulletRel u v) :
    let S : Set X := {u, v}
    let f : S → ℝ := fun s ↦ @ite ℝ ((s : X) = u) (Classical.propDecidable _) (dist u v) 0
    IsMonotoneKLipschitz 1 f := by
  classical
  have huv_ne : u ≠ v := fun hEq ↦ huv (hEq ▸ le_rfl)
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl | hb⟩ ⟨b, rfl | hd⟩ hab
    · exact le_rfl
    · have habX : a ≤ b := hab
      exact False.elim (huv (habX.trans_eq (Set.mem_singleton_iff.mp hd)))
    · simp [Set.mem_singleton_iff.mp hb, huv_ne.symm, dist_nonneg]
    · simp [Set.mem_singleton_iff.mp hb, Set.mem_singleton_iff.mp hd, huv_ne.symm]
  · rintro ⟨a, rfl | hb⟩ ⟨b, rfl | hd⟩
    · simp
    · simp [Set.mem_singleton_iff.mp hd, huv_ne.symm, Subtype.dist_eq]
    · simp [Set.mem_singleton_iff.mp hb, huv_ne.symm, Subtype.dist_eq, dist_comm]
    · simp [Set.mem_singleton_iff.mp hb, Set.mem_singleton_iff.mp hd]

private theorem forall_monotoneKLipschitz_ext_iff_isRadial {X : Type*} [PseudoMetricSpace X]
    [PartialOrder X] :
    (∀ (S : Set X), S.Nonempty → ∀ (K : ℝ), 0 < K → ∀ f : S → ℝ,
      IsMonotoneKLipschitz K f → ∃ F : X → ℝ, IsMonotoneKLipschitz K F ∧ ∀ s : S, F s = f s) ↔
      IsRadial X := by
  constructor
  · intro hExt
    classical
    refine ⟨?_, ?_⟩
    · intro x y z hxy hzy
      by_contra! hdist
      have hxy_ne : x ≠ y := fun hEq ↦ hxy (hEq ▸ le_rfl)
      let S : Set X := {x, y}
      have hS : S.Nonempty := ⟨x, Set.mem_insert x {y}⟩
      let f : S → ℝ := fun s ↦ if (s : X) = x then dist x y else 0
      have hf : IsMonotoneKLipschitz 1 f := by
        simpa [S, f] using twoPoint_isMonotoneOneLipschitz hxy
      obtain ⟨F, ⟨hF_mono, hF_lip⟩, hF_eq⟩ := hExt S hS 1 zero_lt_one f hf
      have hFx : F x = dist x y := by simpa [f] using hF_eq ⟨x, Set.mem_insert x {y}⟩
      have hFy : F y = 0 := by simpa [f, hxy_ne.symm] using hF_eq ⟨y, Set.mem_insert_of_mem x rfl⟩
      have hFz_le : F z ≤ 0 := hFy ▸ hF_mono hzy.le
      have hFx_sub : F x - F z ≤ dist x z :=
        (le_abs_self _).trans (by simpa [Real.dist_eq] using hF_lip x z)
      linarith
    · intro x y z hyx hyz
      by_contra! hdist
      have hyz_ne : y ≠ z := fun hEq ↦ hyz (hEq ▸ le_rfl)
      let S : Set X := {y, z}
      have hS : S.Nonempty := ⟨y, Set.mem_insert y {z}⟩
      let f : S → ℝ := fun s ↦ if (s : X) = y then dist y z else 0
      have hf : IsMonotoneKLipschitz 1 f := by
        simpa [S, f] using twoPoint_isMonotoneOneLipschitz hyz
      obtain ⟨F, ⟨hF_mono, hF_lip⟩, hF_eq⟩ := hExt S hS 1 zero_lt_one f hf
      have hFy : F y = dist y z := by simpa [f] using hF_eq ⟨y, Set.mem_insert y {z}⟩
      have hFz : F z = 0 := by simpa [f, hyz_ne.symm] using hF_eq ⟨z, Set.mem_insert_of_mem y rfl⟩
      have hFy_le_Fx : dist y z ≤ F x := hFy ▸ hF_mono hyx.le
      have hFx_le : F x - F z ≤ dist x z :=
        (le_abs_self _).trans (by simpa [Real.dist_eq] using hF_lip x z)
      linarith
  · intro hRad S _ K hK f hf
    exact hRad.exists_monotone_lipschitz_extension hK.le hf

/-- A partially ordered metric space `X` has the monotone Lipschitz extension property if and only
if `X` is radial. -/
theorem hasMonotoneLipschitzExtensionProperty_iff_isRadial {X : Type*} [MetricSpace X]
    [PartialOrder X] :
    HasMonotoneLipschitzExtensionProperty X ↔ IsRadial X :=
  forall_monotoneKLipschitz_ext_iff_isRadial

/-- The real line with its standard metric and linear order has the monotone Lipschitz extension
property. -/
theorem hasMonotoneLipschitzExtensionProperty_real :
    HasMonotoneLipschitzExtensionProperty ℝ :=
  hasMonotoneLipschitzExtensionProperty_iff_isRadial.mpr isRadial_real

/-- The Euclidean plane `ℝ²` with coordinatewise partial order (`EuclideanPlanePoset`) is a
radially convex metric poset that fails to have the monotone Lipschitz extension property. -/
theorem not_hasMonotoneLipschitzExtensionProperty_euclideanPlanePoset :
    ¬ HasMonotoneLipschitzExtensionProperty EuclideanPlanePoset :=
  mt hasMonotoneLipschitzExtensionProperty_iff_isRadial.mp not_isRadial_euclideanPlanePoset

/-- Classical McShane–Whitney Lipschitz extension theorem, obtained by specializing the radial
monotone Lipschitz extension characterization to the discrete equality order `EqOrder X`. -/
theorem mcshane_whitney_extension {X : Type*} [MetricSpace X] {S : Set X} (hS : S.Nonempty)
    {K : ℝ} (hK : 0 ≤ K) {f : S → ℝ} (hf : IsKLipschitz K f) :
    ∃ F : X → ℝ, IsKLipschitz K F ∧ ∀ s : S, F s = f s := by
  have hExt : HasMonotoneLipschitzExtensionProperty (EqOrder X) :=
    hasMonotoneLipschitzExtensionProperty_iff_isRadial.mpr (isRadial_eqOrder X)
  rcases eq_or_lt_of_le hK with rfl | hKpos
  · obtain ⟨s₀, hs₀⟩ := hS
    refine ⟨fun _ ↦ f ⟨s₀, hs₀⟩, fun _ _ ↦ by simp, fun s ↦ ?_⟩
    have hd : dist (f s) (f ⟨s₀, hs₀⟩) ≤ 0 * dist s ⟨s₀, hs₀⟩ := hf s ⟨s₀, hs₀⟩
    simp only [zero_mul, dist_le_zero] at hd
    exact hd.symm
  · let S' : Set (EqOrder X) := {u : EqOrder X | u.ofEqOrder ∈ S}
    obtain ⟨s₀, hs₀⟩ := hS
    have hS' : S'.Nonempty := ⟨EqOrder.toEqOrder s₀, hs₀⟩
    let f' : S' → ℝ := fun u ↦ f ⟨u.1.ofEqOrder, u.2⟩
    have hf' : IsMonotoneKLipschitz K f' :=
      ⟨EqOrder.monotone_subtype f', fun u v ↦ hf ⟨u.1.ofEqOrder, u.2⟩ ⟨v.1.ofEqOrder, v.2⟩⟩
    obtain ⟨F', hF', hF'_eq⟩ := hExt S' hS' K hKpos f' hf'
    refine ⟨fun x ↦ F' (EqOrder.toEqOrder x),
      fun x y ↦ hF'.2 (EqOrder.toEqOrder x) (EqOrder.toEqOrder y),
      fun s ↦ hF'_eq ⟨EqOrder.toEqOrder s.1, s.2⟩⟩

/-- `LipschitzOnWith` / `Set.EqOn` companion to `mcshane_whitney_extension`. -/
theorem mcshane_whitney_lipschitzWith_extension {X : Type*} [MetricSpace X] {S : Set X}
    {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzOnWith K f S) :
    ∃ F : X → ℝ, LipschitzWith K F ∧ Set.EqOn F f S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨fun _ ↦ 0,
      lipschitzWith_iff_dist_le_mul.mpr fun _ _ ↦ by simpa using mul_nonneg K.2 dist_nonneg,
      Set.eqOn_empty _ _⟩
  have hf_sub : IsKLipschitz (K : ℝ) (S.domRestrict f) :=
    isKLipschitzOn_iff_domRestrict.mp (lipschitzOnWith_iff_isKLipschitzOn.mp hf)
  obtain ⟨F, hFLip, hFEq⟩ := mcshane_whitney_extension hS K.2 hf_sub
  exact ⟨F, lipschitzWith_iff_isKLipschitz.mpr hFLip, fun x hx ↦ hFEq ⟨x, hx⟩⟩

/-- A linearly ordered metric space has the monotone Lipschitz extension property if and only if it
is radially convex. -/
theorem hasMonotoneLipschitzExtensionProperty_iff_isRadiallyConvex {X : Type*} [MetricSpace X]
    [LinearOrder X] :
    HasMonotoneLipschitzExtensionProperty X ↔ IsRadiallyConvex X :=
  hasMonotoneLipschitzExtensionProperty_iff_isRadial.trans isRadial_iff_isRadiallyConvex

end CharacterizationAndCorollaries

/-! ### 4. Smallest and Largest Monotone `K`-Lipschitz Extensions -/

section ExtremalExtensions

/-- The set of all order-preserving `K`-Lipschitz maps `F : X → lp (fun _ : T ↦ ℝ) ⊤` extending a
given map `f : S → lp (fun _ : T ↦ ℝ) ⊤`. -/
def monotoneLipschitzExtensions {X T : Type*} [PseudoMetricSpace X] [Preorder X] (K : ℝ)
    (S : Set X) (f : S → lp (fun _ : T ↦ ℝ) ⊤) : Set (X → lp (fun _ : T ↦ ℝ) ⊤) :=
  {F : X → lp (fun _ : T ↦ ℝ) ⊤ | IsMonotoneKLipschitz K F ∧ ∀ s : S, F s = f s}

/-- Unfolding definition of `monotoneLipschitzExtensions`. -/
theorem monotoneLipschitzExtensions_def {X T : Type*} [PseudoMetricSpace X] [Preorder X] (K : ℝ)
    (S : Set X) (f : S → lp (fun _ : T ↦ ℝ) ⊤) :
    monotoneLipschitzExtensions K S f =
      {F : X → lp (fun _ : T ↦ ℝ) ⊤ | IsMonotoneKLipschitz K F ∧ ∀ s : S, F s = f s} :=
  rfl

/-- Membership characterization for `monotoneLipschitzExtensions`. -/
@[simp, grind =]
theorem mem_monotoneLipschitzExtensions_iff {X T : Type*} [PseudoMetricSpace X] [Preorder X]
    {K : ℝ} {S : Set X} {f : S → lp (fun _ : T ↦ ℝ) ⊤} {F : X → lp (fun _ : T ↦ ℝ) ⊤} :
    F ∈ monotoneLipschitzExtensions K S f ↔ IsMonotoneKLipschitz K F ∧ ∀ s : S, F s = f s :=
  Iff.rfl

/-- Nonemptiness of `monotoneLipschitzExtensions K S f` on a radial partially ordered metric space
when `0 ≤ K`, `S.Nonempty`, and `IsMonotoneKLipschitz K f`. -/
theorem monotoneLipschitzExtensions_nonempty {X T : Type*} [MetricSpace X] [PartialOrder X]
    (hX : IsRadial X) {K : ℝ} (hK : 0 ≤ K) {S : Set X} (hS : S.Nonempty)
    {f : S → lp (fun _ : T ↦ ℝ) ⊤} (hf : IsMonotoneKLipschitz K f) :
    (monotoneLipschitzExtensions K S f).Nonempty :=
  exists_monotone_lipschitz_extension_lpInfty hX hK hS hf

private theorem isBounded_eval_monotoneLipschitzExtensions {X T : Type*} [PseudoMetricSpace X]
    [Preorder X] {K : ℝ} {S : Set X} (hS : S.Nonempty) (f : S → lp (fun _ : T ↦ ℝ) ⊤) (x : X) :
    Bornology.IsBounded
      ((fun F : X → lp (fun _ : T ↦ ℝ) ⊤ ↦ F x) '' monotoneLipschitzExtensions K S f) := by
  obtain ⟨s₀, hs₀⟩ := hS
  let p₀ : S := ⟨s₀, hs₀⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨‖f p₀‖ + |K| * dist x s₀, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  have hFp₀ : F s₀ = f p₀ := hF.2 p₀
  have hdist : ‖F x - F s₀‖ ≤ K * dist x s₀ := by
    simpa [dist_eq_norm] using hF.1.2 x s₀
  have hK_le : K * dist x s₀ ≤ |K| * dist x s₀ :=
    mul_le_mul_of_nonneg_right (le_abs_self K) dist_nonneg
  calc
    ‖F x‖ = ‖F s₀ + (F x - F s₀)‖ := by abel_nf
    _ ≤ ‖F s₀‖ + ‖F x - F s₀‖ := norm_add_le _ _
    _ = ‖f p₀‖ + ‖F x - F s₀‖ := by rw [hFp₀]
    _ ≤ ‖f p₀‖ + |K| * dist x s₀ := by linarith

/-- Pointwise evaluation of `monotoneLipschitzExtensions K S f` at any `x : X` is bounded below in
the coordinatewise order of `lp (fun _ : T ↦ ℝ) ⊤`. -/
theorem bddBelow_eval_monotoneLipschitzExtensions {X T : Type*} [PseudoMetricSpace X] [Preorder X]
    {K : ℝ} {S : Set X} (hS : S.Nonempty) (f : S → lp (fun _ : T ↦ ℝ) ⊤) (x : X) :
    BddBelow
      ((fun F : X → lp (fun _ : T ↦ ℝ) ⊤ ↦ F x) '' monotoneLipschitzExtensions K S f) :=
  lp.bddBelow_of_isBounded (isBounded_eval_monotoneLipschitzExtensions hS f x)

/-- Pointwise evaluation of `monotoneLipschitzExtensions K S f` at any `x : X` is bounded above in
the coordinatewise order of `lp (fun _ : T ↦ ℝ) ⊤`. -/
theorem bddAbove_eval_monotoneLipschitzExtensions {X T : Type*} [PseudoMetricSpace X] [Preorder X]
    {K : ℝ} {S : Set X} (hS : S.Nonempty) (f : S → lp (fun _ : T ↦ ℝ) ⊤) (x : X) :
    BddAbove
      ((fun F : X → lp (fun _ : T ↦ ℝ) ⊤ ↦ F x) '' monotoneLipschitzExtensions K S f) :=
  lp.bddAbove_of_isBounded (isBounded_eval_monotoneLipschitzExtensions hS f x)

/-- Under the hypotheses of the `ℓ^∞(T, ℝ)` monotone Lipschitz extension theorem, there exists a
smallest order-preserving `K`-Lipschitz extension (`IsLeast`) with respect to the pointwise
coordinatewise order. -/
theorem exists_isLeast_monotoneLipschitzExtensions {X T : Type*} [MetricSpace X] [PartialOrder X]
    (hX : IsRadial X) {K : ℝ} (hK : 0 ≤ K) {S : Set X} (hS : S.Nonempty)
    {f : S → lp (fun _ : T ↦ ℝ) ⊤} (hf : IsMonotoneKLipschitz K f) :
    ∃ F_min : X → lp (fun _ : T ↦ ℝ) ⊤,
      IsLeast (monotoneLipschitzExtensions K S f) F_min := by
  let ℰ := monotoneLipschitzExtensions K S f
  have hℰ_ne : ℰ.Nonempty := monotoneLipschitzExtensions_nonempty hX hK hS hf
  have ⟨F₀, hF₀⟩ := hℰ_ne
  have hbdd : ∀ x : X, BddBelow ((fun F : X → lp (fun _ : T ↦ ℝ) ⊤ ↦ F x) '' ℰ) :=
    bddBelow_eval_monotoneLipschitzExtensions hS f
  have hne_x : ∀ x : X, ((fun F : X → lp (fun _ : T ↦ ℝ) ⊤ ↦ F x) '' ℰ).Nonempty :=
    fun x ↦ hℰ_ne.image _
  let F_min : X → lp (fun _ : T ↦ ℝ) ⊤ :=
    fun x ↦ sInf ((fun F : X → lp (fun _ : T ↦ ℝ) ⊤ ↦ F x) '' ℰ)
  have hF_min_le : ∀ F ∈ ℰ, F_min ≤ F := fun F hF x ↦ csInf_le (hbdd x) ⟨F, hF, rfl⟩
  have h_sub_le : ∀ x y : X, ∀ t : T, F_min x t - F_min y t ≤ K * dist x y := by
    intro x y t
    have hy_eval : F_min y t = sInf ((fun F : X → lp (fun _ : T ↦ ℝ) ⊤ ↦ F y t) '' ℰ) := by
      rw [lp.csInf_apply (hne_x y) (hbdd y) t, Set.image_image]
    suffices hle : F_min x t - K * dist x y ≤ F_min y t by linarith
    rw [hy_eval]
    refine le_csInf (hℰ_ne.image _) ?_
    rintro _ ⟨G, hG, rfl⟩
    have h1 : F_min x t ≤ G x t := lp.le_def.mp (hF_min_le G hG x) t
    have h2 : |G x t - G y t| ≤ K * dist x y := by
      have hcoord : ‖(G x - G y) t‖ ≤ ‖G x - G y‖ :=
        lp.norm_apply_le_norm ENNReal.top_ne_zero (G x - G y) t
      have hnorm : ‖G x - G y‖ ≤ K * dist x y := by simpa [dist_eq_norm] using hG.1.2 x y
      simpa [Real.norm_eq_abs] using hcoord.trans hnorm
    linarith [le_abs_self (G x t - G y t)]
  refine ⟨F_min, ⟨⟨?_, ?_⟩, ?_⟩, hF_min_le⟩
  · intro x y hxy
    refine le_csInf (hne_x y) ?_
    rintro _ ⟨G, hG, rfl⟩
    exact (hF_min_le G hG x).trans (hG.1.1 hxy)
  · intro x y
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le (mul_nonneg hK dist_nonneg) fun t ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨h_sub_le x y t, dist_comm y x ▸ h_sub_le y x t⟩
  · intro s
    refine le_antisymm ?_ ?_
    · exact (hF_min_le F₀ hF₀ s).trans (hF₀.2 s).le
    · refine le_csInf (hne_x s) ?_
      rintro _ ⟨G, hG, rfl⟩
      exact (hG.2 s).ge

/-- Under the hypotheses of the `ℓ^∞(T, ℝ)` monotone Lipschitz extension theorem, there exists a
largest order-preserving `K`-Lipschitz extension (`IsGreatest`) with respect to the pointwise
coordinatewise order. -/
theorem exists_isGreatest_monotoneLipschitzExtensions {X T : Type*} [MetricSpace X]
    [PartialOrder X] (hX : IsRadial X) {K : ℝ} (hK : 0 ≤ K) {S : Set X} (hS : S.Nonempty)
    {f : S → lp (fun _ : T ↦ ℝ) ⊤} (hf : IsMonotoneKLipschitz K f) :
    ∃ F_max : X → lp (fun _ : T ↦ ℝ) ⊤,
      IsGreatest (monotoneLipschitzExtensions K S f) F_max := by
  let ℰ := monotoneLipschitzExtensions K S f
  have hℰ_ne : ℰ.Nonempty := monotoneLipschitzExtensions_nonempty hX hK hS hf
  have ⟨F₀, hF₀⟩ := hℰ_ne
  have hbdd : ∀ x : X, BddAbove ((fun F : X → lp (fun _ : T ↦ ℝ) ⊤ ↦ F x) '' ℰ) :=
    bddAbove_eval_monotoneLipschitzExtensions hS f
  have hne_x : ∀ x : X, ((fun F : X → lp (fun _ : T ↦ ℝ) ⊤ ↦ F x) '' ℰ).Nonempty :=
    fun x ↦ hℰ_ne.image _
  let F_max : X → lp (fun _ : T ↦ ℝ) ⊤ :=
    fun x ↦ sSup ((fun F : X → lp (fun _ : T ↦ ℝ) ⊤ ↦ F x) '' ℰ)
  have hle_F_max : ∀ F ∈ ℰ, F ≤ F_max := fun F hF x ↦ le_csSup (hbdd x) ⟨F, hF, rfl⟩
  have h_sub_le : ∀ x y : X, ∀ t : T, F_max x t - F_max y t ≤ K * dist x y := by
    intro x y t
    have hx_eval : F_max x t = sSup ((fun F : X → lp (fun _ : T ↦ ℝ) ⊤ ↦ F x t) '' ℰ) := by
      rw [lp.csSup_apply (hne_x x) (hbdd x) t, Set.image_image]
    suffices hle : F_max x t ≤ F_max y t + K * dist x y by linarith
    rw [hx_eval]
    refine csSup_le (hℰ_ne.image _) ?_
    rintro _ ⟨G, hG, rfl⟩
    have h1 : G y t ≤ F_max y t := lp.le_def.mp (hle_F_max G hG y) t
    have h2 : |G x t - G y t| ≤ K * dist x y := by
      have hcoord : ‖(G x - G y) t‖ ≤ ‖G x - G y‖ :=
        lp.norm_apply_le_norm ENNReal.top_ne_zero (G x - G y) t
      have hnorm : ‖G x - G y‖ ≤ K * dist x y := by simpa [dist_eq_norm] using hG.1.2 x y
      simpa [Real.norm_eq_abs] using hcoord.trans hnorm
    linarith [le_abs_self (G x t - G y t)]
  refine ⟨F_max, ⟨⟨?_, ?_⟩, ?_⟩, hle_F_max⟩
  · intro x y hxy
    refine csSup_le (hne_x x) ?_
    rintro _ ⟨G, hG, rfl⟩
    exact (hG.1.1 hxy).trans (hle_F_max G hG y)
  · intro x y
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le (mul_nonneg hK dist_nonneg) fun t ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨h_sub_le x y t, dist_comm y x ▸ h_sub_le y x t⟩
  · intro s
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne_x s) ?_
      rintro _ ⟨G, hG, rfl⟩
      exact (hG.2 s).le
    · exact (hF₀.2 s).symm.le.trans (hle_F_max F₀ hF₀ s)

end ExtremalExtensions

/-! ### 5. Generalized `(K, g)`-Lipschitz Monotone Extensions -/

section GeneralizedLipschitz

/-- A map `f : X → Y` is `(K, g)`-Lipschitz with respect to `g : X → Z` if
`dist (f x) (f y) ≤ K * dist (g x) (g y)` for all `x, y : X`. -/
def IsKGLipschitz {X Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z] (K : ℝ)
    (g : X → Z) (f : X → Y) : Prop :=
  ∀ x y : X, dist (f x) (f y) ≤ K * dist (g x) (g y)

/-- Unfolding characterization of `IsKGLipschitz`. -/
theorem isKGLipschitz_def {X Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z] (K : ℝ)
    (g : X → Z) (f : X → Y) :
    IsKGLipschitz K g f ↔ ∀ x y : X, dist (f x) (f y) ≤ K * dist (g x) (g y) :=
  Iff.rfl

/-- Order-preserving `(K, g)`-Lipschitz predicate `Monotone f ∧ IsKGLipschitz K g f`. -/
def IsMonotoneKGLipschitz {X Y Z : Type*} [Preorder X] [PseudoMetricSpace Y] [Preorder Y]
    [PseudoMetricSpace Z] (K : ℝ) (g : X → Z) (f : X → Y) : Prop :=
  Monotone f ∧ IsKGLipschitz K g f

/-- Unfolding characterization of `IsMonotoneKGLipschitz`. -/
theorem isMonotoneKGLipschitz_def {X Y Z : Type*} [Preorder X] [PseudoMetricSpace Y] [Preorder Y]
    [PseudoMetricSpace Z] (K : ℝ) (g : X → Z) (f : X → Y) :
    IsMonotoneKGLipschitz K g f ↔ Monotone f ∧ IsKGLipschitz K g f :=
  Iff.rfl

/-- Simp characterization of `IsMonotoneKGLipschitz`. -/
@[simp, grind =]
theorem isMonotoneKGLipschitz_iff {X Y Z : Type*} [Preorder X] [PseudoMetricSpace Y] [Preorder Y]
    [PseudoMetricSpace Z] {K : ℝ} {g : X → Z} {f : X → Y} :
    IsMonotoneKGLipschitz K g f ↔ Monotone f ∧ IsKGLipschitz K g f :=
  Iff.rfl

/-- Radiality of a preordered type `X` with respect to the pseudometric pulled back along
`g : X → Z`. -/
def IsRadialAlong {X Z : Type*} [Preorder X] [PseudoMetricSpace Z] (g : X → Z) : Prop :=
  (∀ ⦃x y z : X⦄, BulletRel x y → z < y → dist (g x) (g y) ≤ dist (g x) (g z)) ∧
    (∀ ⦃x y z : X⦄, y < x → BulletRel y z → dist (g y) (g z) ≤ dist (g x) (g z))

/-- Unfolding characterization of `IsRadialAlong`. -/
theorem isRadialAlong_def {X Z : Type*} [Preorder X] [PseudoMetricSpace Z] (g : X → Z) :
    IsRadialAlong g ↔
      (∀ ⦃x y z : X⦄, BulletRel x y → z < y → dist (g x) (g y) ≤ dist (g x) (g z)) ∧
        (∀ ⦃x y z : X⦄, y < x → BulletRel y z → dist (g y) (g z) ≤ dist (g x) (g z)) :=
  Iff.rfl

/-- Along the identity map `id : X → X`, `IsRadialAlong` coincides with `IsRadial X`. -/
@[simp, grind =]
theorem isRadialAlong_id_iff {X : Type*} [PseudoMetricSpace X] [Preorder X] :
    IsRadialAlong (id : X → X) ↔ IsRadial X :=
  Iff.rfl

/-- Monotone `(K, g)`-Lipschitz extension into `lp (fun _ : T ↦ ℝ) ⊤` when `X` is radial along
`g : X → Z`. -/
theorem exists_monotone_kgLipschitz_extension_lpInfty {X Z T : Type*} [PartialOrder X]
    [PseudoMetricSpace Z] {g : X → Z} (hg : IsRadialAlong g) {K : ℝ} (hK : 0 ≤ K) {S : Set X}
    (hS : S.Nonempty) {f : S → lp (fun _ : T ↦ ℝ) ⊤}
    (hf : IsMonotoneKGLipschitz K (fun s : S ↦ g s.1) f) :
    ∃ F : X → lp (fun _ : T ↦ ℝ) ⊤, IsMonotoneKGLipschitz K g F ∧ ∀ s : S, F s = f s := by
  obtain ⟨s₀, hs₀⟩ := hS
  let pm : PseudoMetricSpace X := PseudoMetricSpace.induced g inferInstance
  obtain ⟨f₀, hf₀_eq, hf₀_mono, hf₀_lip⟩ :=
    @extendSubtypeMonoLip X (lp (fun _ : T ↦ ℝ) ⊤) pm _ _ _ K hK S (f ⟨s₀, hs₀⟩) f hf
  obtain ⟨F, hF_mono, hF_lip, hF_eq⟩ :=
    @exists_monotone_lipschitzWith_extension_lpInfty X T pm _ hg (Real.toNNReal K) S f₀
      hf₀_mono hf₀_lip
  refine ⟨F, ⟨hF_mono, fun x y ↦ ?_⟩, fun s ↦ ?_⟩
  · have hd := (@lipschitzWith_iff_dist_le_mul X (lp (fun _ : T ↦ ℝ) ⊤) pm _
      (Real.toNNReal K) F).mp hF_lip x y
    rwa [Real.coe_toNNReal K hK] at hd
  · rw [hF_eq s.2, hf₀_eq s.1 s.2]

/-- Characterization of the real-valued monotone `(K, g)`-Lipschitz extension property on a
partially ordered type `X` along `g : X → Z`: every monotone `(K, g|_S)`-Lipschitz map `f : S → ℝ`
(`S` nonempty, `K > 0`) extends to a monotone `(K, g)`-Lipschitz map `F : X → ℝ` if and only if
`IsRadialAlong g`. -/
theorem hasMonotoneKGLipschitzExtension_iff_isRadialAlong {X Z : Type*} [PartialOrder X]
    [PseudoMetricSpace Z] (g : X → Z) :
    (∀ (S : Set X), S.Nonempty → ∀ (K : ℝ), 0 < K → ∀ f : S → ℝ,
      IsMonotoneKGLipschitz K (fun s : S ↦ g s.1) f →
        ∃ F : X → ℝ, IsMonotoneKGLipschitz K g F ∧ ∀ s : S, F s = f s) ↔
      IsRadialAlong g :=
  @forall_monotoneKLipschitz_ext_iff_isRadial X (PseudoMetricSpace.induced g inferInstance) _

/-- Non-identity scaling `x ↦ 2 * x` on `ℝ` satisfies `IsRadialAlong`. -/
theorem isRadialAlong_two_mul_real : IsRadialAlong (fun x : ℝ ↦ (2 : ℝ) * x) := by
  rw [isRadialAlong_def]
  constructor
  · intro x y z hxy hzy
    have hyx : y < x := lt_of_not_ge (bulletRel_iff.mp hxy)
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  · intro x y z hyx hyz
    have hzy : z < y := lt_of_not_ge (bulletRel_iff.mp hyz)
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith

/-- Non-degenerate joint-hypothesis witness for real-valued monotone `(K, g)`-Lipschitz extension
along the non-identity map `g(x) = 2 * x` on `ℝ` from `[0, 1]`. -/
theorem exists_monotone_kgLipschitz_extension_witness :
    let g : ℝ → ℝ := fun x ↦ (2 : ℝ) * x
    let S : Set ℝ := Set.Icc (0 : ℝ) 1
    let f : S → ℝ := fun s ↦ (s : ℝ)
    IsMonotoneKGLipschitz 1 (fun s : S ↦ g s.1) f ∧
      ∃ F : ℝ → ℝ, IsMonotoneKGLipschitz 1 g F ∧ ∀ s : S, F s = f s := by
  intro g S f
  have hf : IsMonotoneKGLipschitz 1 (fun s : S ↦ g s.1) f := by
    refine isMonotoneKGLipschitz_iff.mpr ⟨fun a b hab ↦ hab, fun a b ↦ ?_⟩
    change dist (a : ℝ) (b : ℝ) ≤ 1 * dist ((2 : ℝ) * a) ((2 : ℝ) * b)
    rw [Real.dist_eq, Real.dist_eq, one_mul, ← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [abs_nonneg ((a : ℝ) - (b : ℝ))]
  have hS : S.Nonempty := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hExt := (hasMonotoneKGLipschitzExtension_iff_isRadialAlong g).mpr
    isRadialAlong_two_mul_real S hS 1 zero_lt_one f hf
  exact ⟨hf, hExt⟩

end GeneralizedLipschitz

/-! ### 6. Pointwise Lipschitz Extensions: Counterexample and Sharp Repair -/

section PointwiseLipschitz

/-- A real-valued function `f : X → ℝ` on a pseudometric space is pointwise Lipschitz if at every
point `y : X` there exist `K ≥ 0` and `δ > 0` such that `|f x - f y| ≤ K * dist x y` whenever
`dist x y < δ`. -/
def IsPointwiseLipschitz {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) : Prop :=
  ∀ y : X, ∃ K : ℝ, 0 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, dist x y < δ → |f x - f y| ≤ K * dist x y

/-- Unfolding characterization of `IsPointwiseLipschitz`. -/
theorem isPointwiseLipschitz_def {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) :
    IsPointwiseLipschitz f ↔
      ∀ y : X, ∃ K : ℝ, 0 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ x : X, dist x y < δ → |f x - f y| ≤ K * dist x y :=
  Iff.rfl

/-- Simp characterization of `IsPointwiseLipschitz`. -/
@[simp, grind =]
theorem isPointwiseLipschitz_iff {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} :
    IsPointwiseLipschitz f ↔
      ∀ y : X, ∃ K : ℝ, 0 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ x : X, dist x y < δ → |f x - f y| ≤ K * dist x y :=
  Iff.rfl

/-- Every globally `K`-Lipschitz map (`0 ≤ K`) is pointwise Lipschitz. -/
theorem IsKLipschitz.isPointwiseLipschitz {X : Type*} [PseudoMetricSpace X] {K : ℝ} (hK : 0 ≤ K)
    {f : X → ℝ} (hf : IsKLipschitz K f) : IsPointwiseLipschitz f :=
  fun y ↦ ⟨K, hK, 1, zero_lt_one, fun x _ ↦ by simpa [Real.dist_eq] using hf x y⟩

/-- Type wrapper around `WithTop ℕ` carrying the standard linear order of `WithTop ℕ` and the
discrete `{0, 1}` metric. -/
@[ext]
structure DiscreteWithTopNat where
  /-- Wrap an element of `WithTop ℕ` in `DiscreteWithTopNat`. -/
  ofWithTop ::
  /-- Underlying element of `WithTop ℕ`. -/
  toWithTop : WithTop ℕ
  deriving DecidableEq

/-- Standard linear order on `DiscreteWithTopNat` inherited from `WithTop ℕ`. -/
instance instLinearOrderDiscreteWithTopNat : LinearOrder DiscreteWithTopNat where
  le u v := u.toWithTop ≤ v.toWithTop
  lt u v := u.toWithTop < v.toWithTop
  le_refl u := le_refl u.toWithTop
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ huv hvu := DiscreteWithTopNat.ext (le_antisymm huv hvu)
  le_total u v := le_total u.toWithTop v.toWithTop
  toDecidableLE u v := inferInstanceAs (Decidable (u.toWithTop ≤ v.toWithTop))
  toDecidableEq := inferInstance
  toDecidableLT u v := inferInstanceAs (Decidable (u.toWithTop < v.toWithTop))

/-- Order comparison on `DiscreteWithTopNat` reduces to `WithTop ℕ`. -/
@[simp, grind =]
theorem DiscreteWithTopNat.le_iff {u v : DiscreteWithTopNat} :
    u ≤ v ↔ u.toWithTop ≤ v.toWithTop :=
  Iff.rfl

/-- Strict order comparison on `DiscreteWithTopNat` reduces to `WithTop ℕ`. -/
@[simp, grind =]
theorem DiscreteWithTopNat.lt_iff {u v : DiscreteWithTopNat} :
    u < v ↔ u.toWithTop < v.toWithTop :=
  Iff.rfl

/-- Discrete `{0, 1}` metric structure on `DiscreteWithTopNat`. -/
noncomputable instance instMetricSpaceDiscreteWithTopNat : MetricSpace DiscreteWithTopNat where
  dist u v := if u = v then 0 else 1
  dist_self _ := ite_eq_left rfl
  dist_comm u v := by
    by_cases huv : u = v
    · subst huv
      rfl
    · rw [ite_eq_right huv, ite_eq_right (Ne.symm huv)]
  dist_triangle u v w := by
    by_cases huv : u = v <;> by_cases hvw : v = w <;> by_cases huw : u = w
    all_goals simp_all
  eq_of_dist_eq_zero {u v} h := by
    split_ifs at h with huv
    · exact huv
    · norm_num at h

/-- Distance formula on `DiscreteWithTopNat`. -/
@[simp, grind =]
theorem DiscreteWithTopNat.dist_eq (u v : DiscreteWithTopNat) :
    dist u v = if u = v then 0 else 1 :=
  rfl

/-- Every subset of `DiscreteWithTopNat` is open in the `{0, 1}` metric topology. -/
theorem DiscreteWithTopNat.isOpen_set (A : Set DiscreteWithTopNat) : IsOpen A := by
  rw [Metric.isOpen_iff]
  intro u hu
  refine ⟨1 / 2, by positivity, fun v hv ↦ ?_⟩
  rw [Metric.mem_ball, DiscreteWithTopNat.dist_eq] at hv
  split_ifs at hv with hvu
  · exact hvu ▸ hu
  · norm_num at hv

/-- `DiscreteWithTopNat` has the discrete topology. -/
instance instDiscreteTopologyDiscreteWithTopNat : DiscreteTopology DiscreteWithTopNat :=
  discreteTopology_iff_forall_isOpen.mpr DiscreteWithTopNat.isOpen_set

/-- `DiscreteWithTopNat` is a metric poset (its linear order is closed in the product topology). -/
theorem isMetricPoset_discreteWithTopNat : IsMetricPoset DiscreteWithTopNat :=
  isClosed_discrete _

/-- `DiscreteWithTopNat` is radial under its `{0, 1}` metric and linear order. -/
theorem isRadial_discreteWithTopNat : IsRadial DiscreteWithTopNat :=
  isRadial_of_dist_eq_one fun _ _ huv ↦ ite_eq_right huv

/-- `DiscreteWithTopNat` satisfies the global monotone Lipschitz extension property. -/
theorem hasMonotoneLipschitzExtensionProperty_discreteWithTopNat :
    HasMonotoneLipschitzExtensionProperty DiscreteWithTopNat :=
  hasMonotoneLipschitzExtensionProperty_iff_isRadial.mpr isRadial_discreteWithTopNat

/-- The embedded copy `{ofWithTop (n : WithTop ℕ) | n : ℕ}` of `ℕ` inside `DiscreteWithTopNat`. -/
def natRangeInWithTop : Set DiscreteWithTopNat :=
  Set.range fun n : ℕ ↦ DiscreteWithTopNat.ofWithTop (n : WithTop ℕ)

/-- Membership in `natRangeInWithTop` holds iff the underlying `WithTop ℕ` element is finite. -/
@[simp, grind =]
theorem mem_natRangeInWithTop_iff {u : DiscreteWithTopNat} :
    u ∈ natRangeInWithTop ↔ ∃ n : ℕ, DiscreteWithTopNat.ofWithTop (n : WithTop ℕ) = u :=
  Iff.rfl

/-- `natRangeInWithTop` is nonempty. -/
theorem natRangeInWithTop_nonempty : natRangeInWithTop.Nonempty :=
  ⟨DiscreteWithTopNat.ofWithTop (0 : ℕ), 0, rfl⟩

/-- `natRangeInWithTop` is closed in `DiscreteWithTopNat`. -/
theorem isClosed_natRangeInWithTop : IsClosed natRangeInWithTop :=
  isClosed_discrete natRangeInWithTop

/-- The complement of `natRangeInWithTop` in `DiscreteWithTopNat` is the singleton `{⊤}`. -/
theorem compl_natRangeInWithTop_eq :
    natRangeInWithTopᶜ = {DiscreteWithTopNat.ofWithTop ⊤} := by
  ext ⟨w⟩
  cases w with
  | top =>
    simp [natRangeInWithTop]
  | coe n =>
    simp only [Set.mem_compl_iff, mem_natRangeInWithTop_iff, Set.mem_singleton_iff,
      DiscreteWithTopNat.ext_iff, WithTop.coe_ne_top, iff_false, not_not]
    exact ⟨n, rfl⟩

/-- The complement of `natRangeInWithTop` in `DiscreteWithTopNat` is finite. -/
theorem finite_compl_natRangeInWithTop : (natRangeInWithTopᶜ).Finite := by
  rw [compl_natRangeInWithTop_eq]
  exact Set.finite_singleton _

/-- The unbounded natural-number valuation `s ↦ n` on `natRangeInWithTop`. -/
def unboundedNatMap (s : natRangeInWithTop) : ℝ :=
  s.1.toWithTop.recTopCoe 0 fun n : ℕ ↦ (n : ℝ)

/-- Evaluation of `unboundedNatMap` on a natural number `n : ℕ`. -/
@[simp, grind =]
theorem unboundedNatMap_coe_nat (n : ℕ) :
    unboundedNatMap ⟨DiscreteWithTopNat.ofWithTop (n : WithTop ℕ), ⟨n, rfl⟩⟩ = (n : ℝ) :=
  rfl

/-- `unboundedNatMap` is monotone on `natRangeInWithTop`. -/
theorem monotone_unboundedNatMap : Monotone unboundedNatMap := by
  rintro ⟨_, ⟨m, rfl⟩⟩ ⟨_, ⟨n, rfl⟩⟩ hmn
  rw [unboundedNatMap_coe_nat, unboundedNatMap_coe_nat]
  exact Nat.cast_le.mpr (WithTop.coe_le_coe.mp hmn)

/-- `unboundedNatMap` is pointwise Lipschitz on `natRangeInWithTop` (taking `K = 0` and
`δ = 1 / 2`, since distinct points lie at distance `1`). -/
theorem isPointwiseLipschitz_unboundedNatMap : IsPointwiseLipschitz unboundedNatMap := by
  intro y
  refine ⟨0, le_rfl, 1 / 2, by positivity, fun x hxy ↦ ?_⟩
  have hdist : dist x.1 y.1 < 1 / 2 := hxy
  rw [DiscreteWithTopNat.dist_eq] at hdist
  split_ifs at hdist with hEq
  · have hsub : x = y := Subtype.ext hEq
    subst hsub
    simp
  · norm_num at hdist

/-- `unboundedNatMap` is bounded below (by `0`) but not bounded above. -/
theorem not_bddAbove_range_unboundedNatMap : ¬ BddAbove (Set.range unboundedNatMap) := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hle : (n : ℝ) ≤ B :=
    hB ⟨⟨DiscreteWithTopNat.ofWithTop (n : WithTop ℕ), ⟨n, rfl⟩⟩, unboundedNatMap_coe_nat n⟩
  linarith

/-- Despite `DiscreteWithTopNat` being a radial metric loset and `natRangeInWithTop` being nonempty,
closed, and cofinite (`|DiscreteWithTopNat \ natRangeInWithTop| = 1`), the monotone pointwise
Lipschitz map `unboundedNatMap` admits no real-valued monotone extension to `DiscreteWithTopNat`. -/
theorem not_exists_monotone_extension_unboundedNatMap :
    ¬ ∃ F : DiscreteWithTopNat → ℝ, Monotone F ∧
      ∀ s : natRangeInWithTop, F s = unboundedNatMap s :=
  fun ⟨F, hF_mono, hF_eq⟩ ↦ by
    let topPt : DiscreteWithTopNat := DiscreteWithTopNat.ofWithTop ⊤
    obtain ⟨n, hn⟩ := exists_nat_gt (F topPt)
    let sn : natRangeInWithTop := ⟨DiscreteWithTopNat.ofWithTop (n : WithTop ℕ), ⟨n, rfl⟩⟩
    have hsn_le : sn.1 ≤ topPt := DiscreteWithTopNat.le_iff.mpr le_top
    have hFn : (n : ℝ) ≤ F topPt := by
      have h1 : F sn.1 ≤ F topPt := hF_mono hsn_le
      rwa [hF_eq sn, unboundedNatMap_coe_nat] at h1
    linarith

/-- Counterexample showing that monotone pointwise Lipschitz maps on nonempty closed subsets with
finite complement in a radial metric poset need not extend to monotone pointwise Lipschitz maps
when their range is unbounded. -/
theorem not_exists_monotone_pointwiseLipschitz_extension_unboundedNatMap :
    ¬ ∃ F : DiscreteWithTopNat → ℝ,
      Monotone F ∧ IsPointwiseLipschitz F ∧ ∀ s : natRangeInWithTop, F s = unboundedNatMap s :=
  fun ⟨F, hF_mono, _, hF_eq⟩ ↦ not_exists_monotone_extension_unboundedNatMap ⟨F, hF_mono, hF_eq⟩

/-- If `S` is a closed subset of a metric space `X` with finite complement `(Sᶜ).Finite`, then any
map `F : X → ℝ` agreeing on `S` with a pointwise Lipschitz map `f : S → ℝ` is automatically
pointwise Lipschitz on `X` (since `S` is open and every point of `Sᶜ` is isolated in `X`). -/
theorem isPointwiseLipschitz_of_eqOn_of_isClosed_of_finite_compl {X : Type*} [MetricSpace X]
    {S : Set X} (hS_cl : IsClosed S) (hS_fin : (Sᶜ).Finite) {f : S → ℝ}
    (hf_lip : IsPointwiseLipschitz f) {F : X → ℝ} (hF_eq : ∀ s : S, F s = f s) :
    IsPointwiseLipschitz F := by
  have hS_open : IsOpen S := compl_compl S ▸ hS_fin.isClosed.isOpen_compl
  intro y
  by_cases hy : y ∈ S
  · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hS_open y hy
    obtain ⟨K, hK, δ, hδ_pos, hlip⟩ := hf_lip ⟨y, hy⟩
    refine ⟨K, hK, min δ r, lt_min hδ_pos hr_pos, fun x hxy ↦ ?_⟩
    have hx : x ∈ S := hr_ball (Metric.mem_ball.mpr (hxy.trans_le (min_le_right _ _)))
    rw [hF_eq ⟨x, hx⟩, hF_eq ⟨y, hy⟩]
    exact hlip ⟨x, hx⟩ (hxy.trans_le (min_le_left _ _))
  · have h_compl_cl : IsClosed (S ∪ (Sᶜ \ {y})) :=
      hS_cl.union (hS_fin.subset Set.sdiff_subset).isClosed
    have h_eq : (S ∪ (Sᶜ \ {y}))ᶜ = ({y} : Set X) := by
      ext z
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hz : z = y <;> by_cases hzS : z ∈ S <;> simp [hz, hzS, hy]
    have hy_open : IsOpen ({y} : Set X) := h_eq ▸ h_compl_cl.isOpen_compl
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hy_open y (Set.mem_singleton y)
    refine ⟨0, le_rfl, r, hr_pos, fun x hxy ↦ ?_⟩
    have hxy_eq : x = y := Set.mem_singleton_iff.mp (hr_ball (Metric.mem_ball.mpr hxy))
    rw [hxy_eq, sub_self, abs_zero, zero_mul]

/-- Sharp local order-boundedness characterization for monotone pointwise Lipschitz extensions from
cofinite closed subsets: on any partially ordered metric space `X` and any closed subset `S ⊆ X`
with finite complement `(Sᶜ).Finite`, a monotone pointwise Lipschitz map `f : S → ℝ` extends to a
monotone pointwise Lipschitz map `F : X → ℝ` if and only if for every `x ∈ Sᶜ`, the lower trace
`f '' {s : S | (s : X) ≤ x}` is bounded above and the upper trace `f '' {s : S | x ≤ (s : X)}` is
bounded below. -/
theorem exists_monotone_pointwiseLipschitz_extension_iff_of_finite_compl {X : Type*}
    [MetricSpace X] [PartialOrder X] {S : Set X} (hS_cl : IsClosed S) (hS_fin : (Sᶜ).Finite)
    {f : S → ℝ} (hf_mono : Monotone f) (hf_lip : IsPointwiseLipschitz f) :
    (∃ F : X → ℝ, Monotone F ∧ IsPointwiseLipschitz F ∧ ∀ s : S, F s = f s) ↔
      ∀ x ∈ Sᶜ,
        BddAbove (f '' {s : S | (s : X) ≤ x}) ∧ BddBelow (f '' {s : S | x ≤ (s : X)}) := by
  constructor
  · rintro ⟨F, hF_mono, _, hF_eq⟩ x _
    refine ⟨⟨F x, ?_⟩, ⟨F x, ?_⟩⟩
    · rintro _ ⟨s, hs, rfl⟩
      rw [← hF_eq s]
      exact hF_mono hs
    · rintro _ ⟨s, hs, rfl⟩
      rw [← hF_eq s]
      exact hF_mono hs
  · intro hTraces
    suffices hMonoExt : ∃ F : X → ℝ, Monotone F ∧ ∀ s : S, F s = f s by
      obtain ⟨F, hF_mono, hF_eq⟩ := hMonoExt
      exact ⟨F, hF_mono,
        isPointwiseLipschitz_of_eqOn_of_isClosed_of_finite_compl hS_cl hS_fin hf_lip hF_eq, hF_eq⟩
    suffices hInd : ∀ (A : Set X), A.Finite →
        ∀ (S : Set X), Sᶜ = A → ∀ (f : S → ℝ), Monotone f →
          (∀ x ∈ Sᶜ,
            BddAbove (f '' {s : S | (s : X) ≤ x}) ∧ BddBelow (f '' {s : S | x ≤ (s : X)})) →
          ∃ F : X → ℝ, Monotone F ∧ ∀ s : S, F s = f s by
      exact hInd (Sᶜ) hS_fin S rfl f hf_mono hTraces
    intro A hA
    refine Set.Finite.induction_on A hA ?_ ?_
    · intro S hSA f hf_mono _
      have hmem : ∀ x : X, x ∈ S := fun x ↦ by
        by_contra hx
        exact Set.notMem_empty x (hSA ▸ hx)
      exact ⟨fun x ↦ f ⟨x, hmem x⟩, fun _ _ hxy ↦ hf_mono hxy, fun _ ↦ rfl⟩
    · intro x A hxA _ ih S hSA f hf_mono hTr
      classical
      have hx_compl : x ∈ Sᶜ := hSA ▸ Set.mem_insert x A
      obtain ⟨hLx_bdd, hUx_bdd⟩ := hTr x hx_compl
      let Lx : Set S := {s : S | (s : X) ≤ x}
      let Ux : Set S := {s : S | x ≤ (s : X)}
      let val_x : ℝ :=
        if Lx.Nonempty then sSup (f '' Lx)
        else if Ux.Nonempty then sInf (f '' Ux)
        else 0
      have hval_lo : ∀ s : S, (s : X) ≤ x → f s ≤ val_x := by
        intro s hs
        have hsL : s ∈ Lx := hs
        have hL_ne : Lx.Nonempty := ⟨s, hsL⟩
        dsimp only [val_x]
        rw [ite_eq_left hL_ne]
        exact le_csSup hLx_bdd ⟨s, hsL, rfl⟩
      have hval_hi : ∀ s : S, x ≤ (s : X) → val_x ≤ f s := by
        intro s hs
        have hsU : s ∈ Ux := hs
        have hU_ne : Ux.Nonempty := ⟨s, hsU⟩
        dsimp only [val_x]
        by_cases hL_ne : Lx.Nonempty
        · rw [ite_eq_left hL_ne]
          refine csSup_le (hL_ne.image f) ?_
          rintro _ ⟨z, hzL, rfl⟩
          exact hf_mono (hzL.trans hs)
        · rw [ite_eq_right hL_ne, ite_eq_left hU_ne]
          exact csInf_le hUx_bdd ⟨s, hsU, rfl⟩
      let g : ↥(insert x S) → ℝ := fun w ↦ if hw : (w : X) ∈ S then f ⟨w.1, hw⟩ else val_x
      have hg_S : ∀ (w : ↥(insert x S)) (hw : (w : X) ∈ S), g w = f ⟨w.1, hw⟩ :=
        fun w hw ↦ dite_eq_left hw
      have hg_notS : ∀ (w : ↥(insert x S)), (w : X) ∉ S → (w : X) = x ∧ g w = val_x :=
        fun w hw ↦ ⟨w.2.resolve_right hw, dite_eq_right hw⟩
      have hg_mono : Monotone g := by
        intro u v huv
        by_cases hu : (u : X) ∈ S <;> by_cases hv : (v : X) ∈ S
        · rw [hg_S u hu, hg_S v hv]
          exact hf_mono huv
        · obtain ⟨hvx, hgv⟩ := hg_notS v hv
          rw [hg_S u hu, hgv]
          have huvX : (u : X) ≤ (v : X) := huv
          exact hval_lo ⟨u.1, hu⟩ (huvX.trans_eq hvx)
        · obtain ⟨hux, hgu⟩ := hg_notS u hu
          rw [hgu, hg_S v hv]
          have huvX : (u : X) ≤ (v : X) := huv
          exact hval_hi ⟨v.1, hv⟩ (hux.symm.le.trans huvX)
        · rw [(hg_notS u hu).2, (hg_notS v hv).2]
      have hInsert_compl : (insert x S)ᶜ = A := by
        ext w
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or]
        constructor
        · rintro ⟨hwx, hwS⟩
          have hw : w ∈ insert x A := hSA ▸ (hwS : w ∈ Sᶜ)
          exact hw.resolve_left hwx
        · intro hwA
          refine ⟨fun hEq ↦ hxA (hEq ▸ hwA), fun hwS ↦ ?_⟩
          have hw_notS : w ∈ Sᶜ := hSA.symm ▸ (Or.inr hwA : w ∈ insert x A)
          exact hw_notS hwS
      have hg_tr : ∀ w ∈ (insert x S)ᶜ,
          BddAbove (g '' {u : ↥(insert x S) | (u : X) ≤ w}) ∧
          BddBelow (g '' {u : ↥(insert x S) | w ≤ (u : X)}) := by
        intro w hw
        have hw_compl : w ∈ Sᶜ := fun hwS ↦ hw (Set.mem_insert_of_mem x hwS)
        obtain ⟨⟨B, hB⟩, ⟨C, hC⟩⟩ := hTr w hw_compl
        refine ⟨⟨max B val_x, ?_⟩, ⟨min C val_x, ?_⟩⟩
        · rintro _ ⟨u, huw, rfl⟩
          by_cases huS : (u : X) ∈ S
          · rw [hg_S u huS]
            exact (hB ⟨⟨u.1, huS⟩, huw, rfl⟩).trans (le_max_left _ _)
          · rw [(hg_notS u huS).2]
            exact le_max_right _ _
        · rintro _ ⟨u, hwu, rfl⟩
          by_cases huS : (u : X) ∈ S
          · rw [hg_S u huS]
            exact (min_le_left _ _).trans (hC ⟨⟨u.1, huS⟩, hwu, rfl⟩)
          · rw [(hg_notS u huS).2]
            exact min_le_right _ _
      obtain ⟨F, hF_mono, hF_eq⟩ := ih (insert x S) hInsert_compl g hg_mono hg_tr
      refine ⟨F, hF_mono, fun s ↦ ?_⟩
      rw [hF_eq ⟨s.1, Set.mem_insert_of_mem x s.2⟩, hg_S _ s.2]

/-- Range-preserving monotone pointwise Lipschitz extension from a nonempty closed subset `S ⊆ X`
with finite complement `(Sᶜ).Finite`: when `Set.range f` is bounded below and above, there exists a
monotone pointwise Lipschitz extension `F : X → ℝ` taking values in
`[sInf (Set.range f), sSup (Set.range f)]`. -/
theorem exists_monotone_pointwiseLipschitz_extension_mem_Icc_of_finite_compl {X : Type*}
    [MetricSpace X] [PartialOrder X] {S : Set X} (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_fin : (Sᶜ).Finite) {f : S → ℝ} (hf_mono : Monotone f) (hf_lip : IsPointwiseLipschitz f)
    (hf_below : BddBelow (Set.range f)) (hf_above : BddAbove (Set.range f)) :
    ∃ F : X → ℝ,
      Monotone F ∧
      IsPointwiseLipschitz F ∧
      (∀ s : S, F s = f s) ∧
      ∀ x : X, F x ∈ Set.Icc (sInf (Set.range f)) (sSup (Set.range f)) := by
  obtain ⟨s₀, hs₀⟩ := hS_ne
  have hrange_ne : (Set.range f).Nonempty := ⟨f ⟨s₀, hs₀⟩, ⟨s₀, hs₀⟩, rfl⟩
  obtain ⟨F₀, hF₀_mono, _, hF₀_eq⟩ :=
    (exists_monotone_pointwiseLipschitz_extension_iff_of_finite_compl hS_cl hS_fin hf_mono
      hf_lip).mpr fun x _ ↦
        ⟨hf_above.mono (Set.image_subset_range f _), hf_below.mono (Set.image_subset_range f _)⟩
  let F : X → ℝ := clampRange (sInf (Set.range f)) (sSup (Set.range f)) F₀
  have hF_eq : ∀ s : S, F s = f s := fun s ↦ by
    have hmem : F₀ s ∈ Set.Icc (sInf (Set.range f)) (sSup (Set.range f)) := by
      rw [hF₀_eq s]
      exact ⟨csInf_le hf_below ⟨s, rfl⟩, le_csSup hf_above ⟨s, rfl⟩⟩
    exact (clampRange_eq_of_mem_Icc hmem).trans (hF₀_eq s)
  exact ⟨F, monotone_clampRange _ _ hF₀_mono,
    isPointwiseLipschitz_of_eqOn_of_isClosed_of_finite_compl hS_cl hS_fin hf_lip hF_eq, hF_eq,
    clampRange_mem_Icc (csInf_le_csSup hrange_ne hf_below hf_above) F₀⟩

/-- Let `X` be a partially ordered metric space and `S ⊆ X` a nonempty closed subset with finite
complement `(Sᶜ).Finite`. Every monotone pointwise Lipschitz map `f : S → ℝ` whose range is bounded
below and bounded above extends to a monotone pointwise Lipschitz map `F : X → ℝ`. -/
theorem exists_monotone_pointwiseLipschitz_extension_of_finite_compl {X : Type*} [MetricSpace X]
    [PartialOrder X] {S : Set X} (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_fin : (Sᶜ).Finite) {f : S → ℝ} (hf_mono : Monotone f) (hf_lip : IsPointwiseLipschitz f)
    (hf_below : BddBelow (Set.range f)) (hf_above : BddAbove (Set.range f)) :
    ∃ F : X → ℝ, Monotone F ∧ IsPointwiseLipschitz F ∧ ∀ s : S, F s = f s := by
  obtain ⟨F, hF_mono, hF_lip, hF_eq, _⟩ :=
    exists_monotone_pointwiseLipschitz_extension_mem_Icc_of_finite_compl hS_ne hS_cl hS_fin hf_mono
      hf_lip hf_below hf_above
  exact ⟨F, hF_mono, hF_lip, hF_eq⟩

/-- Reformulation of `exists_monotone_pointwiseLipschitz_extension_of_finite_compl` assuming metric
boundedness `Bornology.IsBounded (Set.range f)` of the range. -/
theorem exists_monotone_pointwiseLipschitz_extension_of_isBounded_of_finite_compl {X : Type*}
    [MetricSpace X] [PartialOrder X] {S : Set X} (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_fin : (Sᶜ).Finite) {f : S → ℝ} (hf_mono : Monotone f) (hf_lip : IsPointwiseLipschitz f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    ∃ F : X → ℝ, Monotone F ∧ IsPointwiseLipschitz F ∧ ∀ s : S, F s = f s :=
  exists_monotone_pointwiseLipschitz_extension_of_finite_compl hS_ne hS_cl hS_fin hf_mono hf_lip
    hf_bdd.bddBelow hf_bdd.bddAbove

/-- Concrete non-vacuity check on `DiscreteWithTopNat`: the bounded monotone pointwise Lipschitz map
`n ↦ 1 - 1 / (n + 1)` on `natRangeInWithTop` extends to a monotone pointwise Lipschitz map on all
of `DiscreteWithTopNat`. -/
theorem exists_monotone_pointwiseLipschitz_extension_boundedNatMap :
    let f : natRangeInWithTop → ℝ := fun s ↦
      s.1.toWithTop.recTopCoe 1 fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 1)
    ∃ F : DiscreteWithTopNat → ℝ, Monotone F ∧ IsPointwiseLipschitz F ∧
      ∀ s : natRangeInWithTop, F s = f s := by
  intro f
  refine exists_monotone_pointwiseLipschitz_extension_of_finite_compl natRangeInWithTop_nonempty
    isClosed_natRangeInWithTop finite_compl_natRangeInWithTop ?_ ?_ ?_ ?_
  · rintro ⟨_, ⟨m, rfl⟩⟩ ⟨_, ⟨n, rfl⟩⟩ hmn
    have hmn_nat : m ≤ n := WithTop.coe_le_coe.mp hmn
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn_nat 1
    have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le hm_pos hle
    change 1 - (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 - (1 : ℝ) / ((n : ℝ) + 1)
    linarith
  · intro y
    refine ⟨0, le_rfl, 1 / 2, by positivity, fun x hxy ↦ ?_⟩
    have hdist : dist x.1 y.1 < 1 / 2 := hxy
    rw [DiscreteWithTopNat.dist_eq] at hdist
    split_ifs at hdist with hEq
    · have hsub : x = y := Subtype.ext hEq
      subst hsub
      simp
    · norm_num at hdist
  · refine ⟨0, ?_⟩
    rintro _ ⟨⟨_, ⟨n, rfl⟩⟩, rfl⟩
    change (0 : ℝ) ≤ 1 - (1 : ℝ) / ((n : ℝ) + 1)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
    linarith
  · refine ⟨1, ?_⟩
    rintro _ ⟨⟨_, ⟨n, rfl⟩⟩, rfl⟩
    change 1 - (1 : ℝ) / ((n : ℝ) + 1) ≤ 1
    have hdiv : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith

end PointwiseLipschitz

end Papers.arxiv_2305_00511
