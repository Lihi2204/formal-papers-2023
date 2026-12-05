module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v1),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
public import Papers.arxiv_2310_13668.HadamardMeans
public import Papers.arxiv_2310_13668.HadamardGrowth
public import Papers.arxiv_2310_13668.MedianReduction
public import Papers.arxiv_2310_13668.MedianReductionHadamard
public import Papers.arxiv_2310_13668.MedianUniqueCore
public import Papers.arxiv_2310_13668.MedianLeftRight
public import Papers.arxiv_2310_13668.MedianExtensionUnion
public import Papers.arxiv_2310_13668.MedianUnique

/-!
# Geodesic and Convex-Support Uniqueness Criteria for the Fréchet Median

Formalization of `cor:unqiueCriteriaGeod`, `cor:convexUnique`, and the non-branching
geodesic-extension property (Section 6.2, `ssec:median:unique` in `sec_varineq_hadamard_median.tex`)
of Christof Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
`arXiv:2310.13668v1`:

* In any non-branching CAT(0) space (`IsNonbranchingMidpoint Q`), overlapping unit-speed geodesics
  coincide on their overlap, and `geodesicExtensionUnion γ₀ (Icc a b)` (`a < b`) is the image of
  a single unit-speed geodesic (`geodesicExtensionUnion_eq_single_geodesic_of_nonbranching`).
* Measurability of the image of any convex interval under a unit-speed geodesic
  (`measurableSet_image_of_isUnitSpeedGeodesicOn`).
* Geodesic uniqueness criteria (`cor:unqiueCriteriaGeod` (i)–(ii)):
  `unique_frechetMedian_of_not_concentrated_on_extensionUnion` and
  `unique_frechetMedian_of_not_concentrated_on_geodesic`.
* Convex-support uniqueness criterion (`cor:convexUnique`):
  `unique_transformedFrechetMean_of_convex_support`.

## Source correspondence

* `cor:unqiueCriteriaGeod` (i) ↔ `unique_frechetMedian_of_not_concentrated_on_extensionUnion`.
* `cor:unqiueCriteriaGeod` (ii) ↔ `unique_frechetMedian_of_not_concentrated_on_geodesic`.
* `cor:convexUnique` ↔ `unique_transformedFrechetMean_of_convex_support`.

## Formalization Notes

None (see `MedianTripodExample.lean` for the branching counterexample to the general-pair equality
in `rem:nearmedianunique` (ii)).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Non-branching extension of geodesics -/

section NonbranchingExtension

/-- In a CAT(0) space satisfying `IsNonbranchingMidpoint Q`, two unit-speed geodesics starting at
the same point and agreeing on `[0, r]` (`r > 0`) agree on `[0, min T₁ T₂]`. -/
theorem nonbranching_eqOn_of_eqOn_Icc {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    (hnb : IsNonbranchingMidpoint Q) {γ₁ γ₂ : ℝ → Q} {T₁ T₂ r : ℝ}
    (hγ₁ : IsUnitSpeedGeodesicOn γ₁ (Icc 0 T₁))
    (hγ₂ : IsUnitSpeedGeodesicOn γ₂ (Icc 0 T₂))
    (hr : 0 < r) (hr1 : r ≤ T₁) (hr2 : r ≤ T₂) (heq : EqOn γ₁ γ₂ (Icc 0 r)) :
    EqOn γ₁ γ₂ (Icc 0 (min T₁ T₂)) := by
  set T := min T₁ T₂
  have hrT : r ≤ T := le_min hr1 hr2
  have hT_pos : 0 < T := hr.trans_le hrT
  let S : Set ℝ := {t ∈ Icc r T | γ₁ t = γ₂ t}
  have hrS : r ∈ S := ⟨⟨le_rfl, hrT⟩, heq ⟨hr.le, le_rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  set t₀ := sSup S
  have hrt₀ : r ≤ t₀ := le_csSup hS_bdd hrS
  have ht₀T : t₀ ≤ T := csSup_le ⟨r, hrS⟩ fun _ ht ↦ ht.1.2
  have ht₀_pos : 0 < t₀ := hr.trans_le hrt₀
  have ht₀_eq : γ₁ t₀ = γ₂ t₀ := by
    have hex (n : ℕ) : ∃ u ∈ S, t₀ - 1 / (n + 1 : ℝ) < u :=
      exists_lt_of_lt_csSup ⟨r, hrS⟩
        (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
    let u : ℕ → ℝ := fun n ↦ (hex n).choose
    have hu_mem (n : ℕ) : u n ∈ S := (hex n).choose_spec.1
    have hu_lim : Tendsto u atTop (𝓝 t₀) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [sub_zero] using
          (tendsto_const_nhds (x := t₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
        tendsto_const_nhds (fun n ↦ (hex n).choose_spec.2.le)
        (fun n ↦ le_csSup hS_bdd (hu_mem n))
    have hcont1 : ContinuousWithinAt γ₁ (Icc 0 T₁) t₀ := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb ↦ ?_).continuousOn
        t₀ ⟨ht₀_pos.le, ht₀T.trans (min_le_left _ _)⟩
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      exact ((isUnitSpeedGeodesicOn_iff.1 hγ₁).2 a ha b hb).le
    have hcont2 : ContinuousWithinAt γ₂ (Icc 0 T₂) t₀ := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb ↦ ?_).continuousOn
        t₀ ⟨ht₀_pos.le, ht₀T.trans (min_le_right _ _)⟩
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      exact ((isUnitSpeedGeodesicOn_iff.1 hγ₂).2 a ha b hb).le
    have hu_in1 : ∀ n, u n ∈ Icc 0 T₁ := fun n ↦
      ⟨hr.le.trans (hu_mem n).1.1, (hu_mem n).1.2.trans (min_le_left _ _)⟩
    have hu_in2 : ∀ n, u n ∈ Icc 0 T₂ := fun n ↦
      ⟨hr.le.trans (hu_mem n).1.1, (hu_mem n).1.2.trans (min_le_right _ _)⟩
    have hlim1 : Tendsto (fun n ↦ γ₁ (u n)) atTop (𝓝 (γ₁ t₀)) :=
      hcont1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu_lim, Eventually.of_forall hu_in1⟩)
    have hlim2 : Tendsto (fun n ↦ γ₂ (u n)) atTop (𝓝 (γ₂ t₀)) :=
      hcont2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu_lim, Eventually.of_forall hu_in2⟩)
    have hlim12 : Tendsto (fun n ↦ γ₁ (u n)) atTop (𝓝 (γ₂ t₀)) :=
      hlim2.congr fun n ↦ ((hu_mem n).2).symm
    exact tendsto_nhds_unique hlim1 hlim12
  have heq_t₀ : EqOn γ₁ γ₂ (Icc 0 t₀) := by
    have h0 : γ₁ 0 = γ₂ 0 := heq ⟨le_rfl, hr.le⟩
    have h1 := unitSpeedGeodesic_eqOn_catZeroUnitGeodesic (hT := hr.le.trans hr1) hγ₁ rfl
      ⟨ht₀_pos.le, ht₀T.trans (min_le_left _ _)⟩ (rfl : γ₁ t₀ = γ₁ t₀)
    have h2 := unitSpeedGeodesic_eqOn_catZeroUnitGeodesic (hT := hr.le.trans hr2) hγ₂ h0.symm
      ⟨ht₀_pos.le, ht₀T.trans (min_le_right _ _)⟩ ht₀_eq.symm
    have hd_eq : dist (γ₁ 0) (γ₁ t₀) = t₀ := h1.1.symm
    intro s hs
    have hs' : s ∈ Icc 0 (dist (γ₁ 0) (γ₁ t₀)) := by rwa [hd_eq]
    exact (h1.2 hs').trans (h2.2 hs').symm
  have ht₀_eq_T : t₀ = T := by
    by_contra hne
    have hlt : t₀ < T := lt_of_le_of_ne ht₀T hne
    set δ := min t₀ (T - t₀)
    have hδ : 0 < δ := lt_min ht₀_pos (sub_pos.2 hlt)
    set t₁ := t₀ - δ
    set t₂ := t₀ + δ
    have ht₁_nn : 0 ≤ t₁ := by dsimp [t₁, δ]; linarith [min_le_left t₀ (T - t₀)]
    have ht₁_le : t₁ ≤ t₀ := by dsimp [t₁]; linarith
    have ht₂_le : t₂ ≤ T := by dsimp [t₂, δ]; linarith [min_le_right t₀ (T - t₀)]
    set y := γ₁ t₁
    set p := γ₁ t₂
    set q := γ₂ t₂
    have hy2 : γ₂ t₁ = y := (heq_t₀ ⟨ht₁_nn, ht₁_le⟩).symm
    have hd_yp : dist y p = 2 * δ := by
      have ht₁_1 : t₁ ∈ Icc 0 T₁ := ⟨ht₁_nn, (ht₁_le.trans ht₀T).trans (min_le_left _ _)⟩
      have ht₂_1 : t₂ ∈ Icc 0 T₁ := ⟨by linarith, ht₂_le.trans (min_le_left _ _)⟩
      rw [show y = γ₁ t₁ from rfl, show p = γ₁ t₂ from rfl,
        (isUnitSpeedGeodesicOn_iff.1 hγ₁).2 t₁ ht₁_1 t₂ ht₂_1,
        show t₁ - t₂ = -(2 * δ) by dsimp [t₁, t₂]; ring, abs_neg, abs_of_pos (by linarith)]
    have hd_yq : dist y q = 2 * δ := by
      have ht₁_2 : t₁ ∈ Icc 0 T₂ := ⟨ht₁_nn, (ht₁_le.trans ht₀T).trans (min_le_right _ _)⟩
      have ht₂_2 : t₂ ∈ Icc 0 T₂ := ⟨by linarith, ht₂_le.trans (min_le_right _ _)⟩
      rw [← hy2, show q = γ₂ t₂ from rfl,
        (isUnitSpeedGeodesicOn_iff.1 hγ₂).2 t₁ ht₁_2 t₂ ht₂_2,
        show t₁ - t₂ = -(2 * δ) by dsimp [t₁, t₂]; ring, abs_neg, abs_of_pos (by linarith)]
    let η₁ : ℝ → Q := fun u ↦ γ₁ (t₁ + u)
    let η₂ : ℝ → Q := fun u ↦ γ₂ (t₁ + u)
    have hT_le1 : T ≤ T₁ := min_le_left _ _
    have hT_le2 : T ≤ T₂ := min_le_right _ _
    have hη₁ : IsUnitSpeedGeodesicOn η₁ (Icc 0 (dist y p)) := by
      rw [hd_yp, isUnitSpeedGeodesicOn_iff]
      refine ⟨convex_Icc 0 (2 * δ), fun a ha b hb ↦ ?_⟩
      have ha1 : t₁ + a ∈ Icc 0 T₁ :=
        ⟨by linarith [ha.1], by dsimp [t₁, t₂] at ha ht₂_le ⊢; linarith [ha.2, hT_le1]⟩
      have hb1 : t₁ + b ∈ Icc 0 T₁ :=
        ⟨by linarith [hb.1], by dsimp [t₁, t₂] at hb ht₂_le ⊢; linarith [hb.2, hT_le1]⟩
      simpa [η₁, add_sub_add_left_eq_sub] using (isUnitSpeedGeodesicOn_iff.1 hγ₁).2 _ ha1 _ hb1
    have hη₂ : IsUnitSpeedGeodesicOn η₂ (Icc 0 (dist y q)) := by
      rw [hd_yq, isUnitSpeedGeodesicOn_iff]
      refine ⟨convex_Icc 0 (2 * δ), fun a ha b hb ↦ ?_⟩
      have ha2 : t₁ + a ∈ Icc 0 T₂ :=
        ⟨by linarith [ha.1], by dsimp [t₁, t₂] at ha ht₂_le ⊢; linarith [ha.2, hT_le2]⟩
      have hb2 : t₁ + b ∈ Icc 0 T₂ :=
        ⟨by linarith [hb.1], by dsimp [t₁, t₂] at hb ht₂_le ⊢; linarith [hb.2, hT_le2]⟩
      simpa [η₂, add_sub_add_left_eq_sub] using (isUnitSpeedGeodesicOn_iff.1 hγ₂).2 _ ha2 _ hb2
    have hmid : η₁ (dist y p / 2) = η₂ (dist y q / 2) := by
      rw [hd_yp, hd_yq, show (2 * δ) / 2 = δ by ring]
      dsimp [η₁, η₂, t₁]
      rw [show t₀ - δ + δ = t₀ by ring]
      exact ht₀_eq
    have hpq : p = q := (isNonbranchingMidpoint_iff.1 hnb) y p q η₁ η₂ hη₁ hη₂
      (by simp [η₁, y]) (by dsimp [η₁, p, t₁, t₂]; rw [hd_yp]; congr 1; ring)
      (by simp [η₂, hy2]) (by dsimp [η₂, q, t₁, t₂]; rw [hd_yq]; congr 1; ring) hmid
    have ht₂_S : t₂ ∈ S := ⟨⟨by dsimp [t₂]; linarith, ht₂_le⟩, hpq⟩
    have hle_sSup := le_csSup hS_bdd ht₂_S
    dsimp [t₂] at hle_sSup
    linarith
  exact ht₀_eq_T ▸ heq_t₀

/-- In a non-branching CAT(0) space, the extension union `geodesicExtensionUnion γ₀ (Icc a b)`
for `a < b` equals the image of a single unit-speed geodesic extending `(γ₀, Icc a b)`. -/
theorem geodesicExtensionUnion_eq_single_geodesic_of_nonbranching {Q : Type*} [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] (hnb : IsNonbranchingMidpoint Q)
    {γ₀ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ₀ : IsUnitSpeedGeodesicOn γ₀ (Icc a b)) :
    ∃ (γ : ℝ → Q) (I : Set ℝ),
      IsUnitSpeedGeodesicOn γ I ∧ Icc a b ⊆ I ∧ EqOn γ γ₀ (Icc a b) ∧
        geodesicExtensionUnion γ₀ (Icc a b) = γ '' I := by
  classical
  let leftC (y : Q) (t : ℝ) : Q :=
    if t ≤ a then catZeroUnitGeodesic (γ₀ a) y (a - t) else γ₀ t
  let rightC (y : Q) (t : ℝ) : Q :=
    if b ≤ t then catZeroUnitGeodesic (γ₀ b) y (t - b) else γ₀ t
  have hleft_agree : ∀ y₁ ∈ geodesicLeftSet γ₀ (Icc a b), ∀ y₂ ∈ geodesicLeftSet γ₀ (Icc a b),
      ∀ t : ℝ, a - dist y₁ (γ₀ a) ≤ t → a - dist y₂ (γ₀ a) ≤ t → t ≤ b →
        leftC y₁ t = leftC y₂ t := by
    intro y₁ hy₁ y₂ hy₂ t ht₁ ht₂ htb
    obtain ⟨hη₁, -, heq₁⟩ := unitSpeedGeodesicOn_leftConcat hab hγ₀ hy₁
    obtain ⟨hη₂, -, heq₂⟩ := unitSpeedGeodesicOn_leftConcat hab hγ₀ hy₂
    set T₁ := b - a + dist y₁ (γ₀ a)
    set T₂ := b - a + dist y₂ (γ₀ a)
    let ξ₁ : ℝ → Q := fun u ↦ leftC y₁ (b - u)
    let ξ₂ : ℝ → Q := fun u ↦ leftC y₂ (b - u)
    have hξ₁ : IsUnitSpeedGeodesicOn ξ₁ (Icc 0 T₁) := by
      rw [isUnitSpeedGeodesicOn_iff]
      refine ⟨convex_Icc 0 T₁, fun r hr s hs ↦ ?_⟩
      have hr' : b - r ∈ Icc (a - dist y₁ (γ₀ a)) b :=
        ⟨by dsimp [T₁] at hr; linarith [hr.2], by linarith [hr.1]⟩
      have hs' : b - s ∈ Icc (a - dist y₁ (γ₀ a)) b :=
        ⟨by dsimp [T₁] at hs; linarith [hs.2], by linarith [hs.1]⟩
      simpa [ξ₁, leftC, abs_sub_comm] using
        (isUnitSpeedGeodesicOn_iff.1 hη₁).2 (b - r) hr' (b - s) hs'
    have hξ₂ : IsUnitSpeedGeodesicOn ξ₂ (Icc 0 T₂) := by
      rw [isUnitSpeedGeodesicOn_iff]
      refine ⟨convex_Icc 0 T₂, fun r hr s hs ↦ ?_⟩
      have hr' : b - r ∈ Icc (a - dist y₂ (γ₀ a)) b :=
        ⟨by dsimp [T₂] at hr; linarith [hr.2], by linarith [hr.1]⟩
      have hs' : b - s ∈ Icc (a - dist y₂ (γ₀ a)) b :=
        ⟨by dsimp [T₂] at hs; linarith [hs.2], by linarith [hs.1]⟩
      simpa [ξ₂, leftC, abs_sub_comm] using
        (isUnitSpeedGeodesicOn_iff.1 hη₂).2 (b - r) hr' (b - s) hs'
    have heq_base : EqOn ξ₁ ξ₂ (Icc 0 (b - a)) := fun u hu ↦ by
      have hu' : b - u ∈ Icc a b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact (heq₁ hu').trans (heq₂ hu').symm
    have heq_min := nonbranching_eqOn_of_eqOn_Icc hnb hξ₁ hξ₂ (sub_pos.2 hab)
      (by dsimp [T₁]; linarith [dist_nonneg (x := y₁) (y := γ₀ a)])
      (by dsimp [T₂]; linarith [dist_nonneg (x := y₂) (y := γ₀ a)]) heq_base
    have hbu_mem : b - t ∈ Icc 0 (min T₁ T₂) :=
      ⟨sub_nonneg.2 htb, le_min (by dsimp [T₁]; linarith) (by dsimp [T₂]; linarith)⟩
    have hres := heq_min hbu_mem
    simpa [ξ₁, ξ₂] using hres
  have hright_agree : ∀ y₁ ∈ geodesicRightSet γ₀ (Icc a b), ∀ y₂ ∈ geodesicRightSet γ₀ (Icc a b),
      ∀ t : ℝ, a ≤ t → t ≤ b + dist y₁ (γ₀ b) → t ≤ b + dist y₂ (γ₀ b) →
        rightC y₁ t = rightC y₂ t := by
    intro y₁ hy₁ y₂ hy₂ t hat ht₁ ht₂
    obtain ⟨hρ₁, -, heq₁⟩ := unitSpeedGeodesicOn_rightConcat hab hγ₀ hy₁
    obtain ⟨hρ₂, -, heq₂⟩ := unitSpeedGeodesicOn_rightConcat hab hγ₀ hy₂
    set T₁ := b - a + dist y₁ (γ₀ b)
    set T₂ := b - a + dist y₂ (γ₀ b)
    let ξ₁ : ℝ → Q := fun u ↦ rightC y₁ (a + u)
    let ξ₂ : ℝ → Q := fun u ↦ rightC y₂ (a + u)
    have hξ₁ : IsUnitSpeedGeodesicOn ξ₁ (Icc 0 T₁) := by
      rw [isUnitSpeedGeodesicOn_iff]
      refine ⟨convex_Icc 0 T₁, fun r hr s hs ↦ ?_⟩
      have hr' : a + r ∈ Icc a (b + dist y₁ (γ₀ b)) :=
        ⟨by linarith [hr.1], by dsimp [T₁] at hr; linarith [hr.2]⟩
      have hs' : a + s ∈ Icc a (b + dist y₁ (γ₀ b)) :=
        ⟨by linarith [hs.1], by dsimp [T₁] at hs; linarith [hs.2]⟩
      simpa [ξ₁, rightC, add_sub_add_left_eq_sub] using
        (isUnitSpeedGeodesicOn_iff.1 hρ₁).2 (a + r) hr' (a + s) hs'
    have hξ₂ : IsUnitSpeedGeodesicOn ξ₂ (Icc 0 T₂) := by
      rw [isUnitSpeedGeodesicOn_iff]
      refine ⟨convex_Icc 0 T₂, fun r hr s hs ↦ ?_⟩
      have hr' : a + r ∈ Icc a (b + dist y₂ (γ₀ b)) :=
        ⟨by linarith [hr.1], by dsimp [T₂] at hr; linarith [hr.2]⟩
      have hs' : a + s ∈ Icc a (b + dist y₂ (γ₀ b)) :=
        ⟨by linarith [hs.1], by dsimp [T₂] at hs; linarith [hs.2]⟩
      simpa [ξ₂, rightC, add_sub_add_left_eq_sub] using
        (isUnitSpeedGeodesicOn_iff.1 hρ₂).2 (a + r) hr' (a + s) hs'
    have heq_base : EqOn ξ₁ ξ₂ (Icc 0 (b - a)) := fun u hu ↦ by
      have hu' : a + u ∈ Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact (heq₁ hu').trans (heq₂ hu').symm
    have heq_min := nonbranching_eqOn_of_eqOn_Icc hnb hξ₁ hξ₂ (sub_pos.2 hab)
      (by dsimp [T₁]; linarith [dist_nonneg (x := y₁) (y := γ₀ b)])
      (by dsimp [T₂]; linarith [dist_nonneg (x := y₂) (y := γ₀ b)]) heq_base
    have hau_mem : t - a ∈ Icc 0 (min T₁ T₂) :=
      ⟨sub_nonneg.2 hat, le_min (by dsimp [T₁]; linarith) (by dsimp [T₂]; linarith)⟩
    have hres := heq_min hau_mem
    simpa [ξ₁, ξ₂] using hres
  let I_L : Set ℝ :=
    {t : ℝ | t ≤ b ∧ ∃ y ∈ geodesicLeftSet γ₀ (Icc a b), a - dist y (γ₀ a) ≤ t}
  let I_R : Set ℝ :=
    {t : ℝ | a ≤ t ∧ ∃ y ∈ geodesicRightSet γ₀ (Icc a b), t ≤ b + dist y (γ₀ b)}
  let I : Set ℝ := I_L ∪ I_R
  have haL : γ₀ a ∈ geodesicLeftSet γ₀ (Icc a b) := by
    rw [mem_geodesicLeftSet_Icc_iff hab hγ₀, dist_self, sub_zero,
      (isUnitSpeedGeodesicOn_iff.1 hγ₀).2 a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le),
      abs_of_nonpos (sub_nonpos.2 hab.le), neg_sub]
  have hbR : γ₀ b ∈ geodesicRightSet γ₀ (Icc a b) := by
    rw [mem_geodesicRightSet_Icc_iff hab hγ₀, dist_self, sub_zero,
      (isUnitSpeedGeodesicOn_iff.1 hγ₀).2 b (right_mem_Icc.2 hab.le) a (left_mem_Icc.2 hab.le),
      abs_of_nonneg (sub_nonneg.2 hab.le)]
  have hIcc_L : Icc a b ⊆ I_L := fun t ht ↦
    ⟨ht.2, γ₀ a, haL, by rw [dist_self, sub_zero]; exact ht.1⟩
  have hIcc_R : Icc a b ⊆ I_R := fun t ht ↦
    ⟨ht.1, γ₀ b, hbR, by rw [dist_self, add_zero]; exact ht.2⟩
  have hIcc_sub : Icc a b ⊆ I := hIcc_L.trans subset_union_left
  have hI_conv : Convex ℝ I := convex_iff_ordConnected.2 ⟨fun u hu v hv w hw ↦ by
    rcases le_or_gt w b with hwb | hbw
    · rcases le_or_gt a w with haw | hwa
      · exact hIcc_sub ⟨haw, hwb⟩
      · have hu_lt : u < a := hw.1.trans_lt hwa
        have huL : u ∈ I_L := hu.elim id fun huR ↦ absurd hu_lt (not_lt.2 huR.1)
        obtain ⟨-, y, hy, hyu⟩ := huL
        exact Or.inl ⟨hwb, y, hy, hyu.trans hw.1⟩
    · have hvb : b < v := hbw.trans_le hw.2
      have hvR : v ∈ I_R := hv.elim (fun hvL ↦ absurd hvb (not_lt.2 hvL.1)) id
      obtain ⟨-, y, hy, hyv⟩ := hvR
      exact Or.inr ⟨hab.le.trans hbw.le, y, hy, hw.2.trans hyv⟩⟩
  let γ : ℝ → Q := fun t ↦
    if htL : t < a ∧ ∃ y ∈ geodesicLeftSet γ₀ (Icc a b), a - dist y (γ₀ a) ≤ t then
      catZeroUnitGeodesic (γ₀ a) htL.2.choose (a - t)
    else if htR : b < t ∧ ∃ y ∈ geodesicRightSet γ₀ (Icc a b), t ≤ b + dist y (γ₀ b) then
      catZeroUnitGeodesic (γ₀ b) htR.2.choose (t - b)
    else
      γ₀ t
  have hγ_base : EqOn γ γ₀ (Icc a b) := fun t ht ↦ by
    have hna : ¬ t < a := not_lt.2 ht.1
    have hnb' : ¬ b < t := not_lt.2 ht.2
    dsimp [γ]
    split_ifs with h1 h2
    · exact absurd h1.1 hna
    · exact absurd h2.1 hnb'
    · rfl
  have hγ_left : ∀ y ∈ geodesicLeftSet γ₀ (Icc a b),
      EqOn γ (leftC y) (Icc (a - dist y (γ₀ a)) b) := by
    intro y hy t ht
    by_cases hta : t < a
    · dsimp [γ]
      split_ifs with h1
      · have hspec := h1.2.choose_spec
        have heq := hleft_agree h1.2.choose hspec.1 y hy t hspec.2 ht.1 ht.2
        simpa [leftC, hta.le] using heq
      · exact absurd ⟨hta, y, hy, ht.1⟩ h1
      · exact absurd ⟨hta, y, hy, ht.1⟩ h1
    · have htb : t ∈ Icc a b := ⟨not_lt.1 hta, ht.2⟩
      rw [hγ_base htb]
      rcases (not_lt.1 hta).eq_or_lt with rfl | hat
      · simp [leftC, catZeroUnitGeodesic_zero]
      · dsimp [leftC]; simp only [not_le.2 hat, ↓reduceIte]
  have hγ_right : ∀ y ∈ geodesicRightSet γ₀ (Icc a b),
      EqOn γ (rightC y) (Icc a (b + dist y (γ₀ b))) := by
    intro y hy t ht
    by_cases hbt : b < t
    · dsimp [γ]
      split_ifs with h1 h2
      · exact absurd h1.1 (not_lt.2 (hab.le.trans hbt.le))
      · have hspec := h2.2.choose_spec
        have heq := hright_agree h2.2.choose hspec.1 y hy t ht.1 hspec.2 ht.2
        simpa [rightC, hbt.le] using heq
      · exact absurd ⟨hbt, y, hy, ht.2⟩ h2
    · have htb : t ∈ Icc a b := ⟨ht.1, not_lt.1 hbt⟩
      rw [hγ_base htb]
      rcases (not_lt.1 hbt).eq_or_lt with rfl | htb'
      · simp [rightC, catZeroUnitGeodesic_zero]
      · dsimp [rightC]; simp only [not_le.2 htb', ↓reduceIte]
  have hγ_geod : IsUnitSpeedGeodesicOn γ I := by
    rw [isUnitSpeedGeodesicOn_iff]
    refine ⟨hI_conv, fun u hu v hv ↦ ?_⟩
    wlog huv : u ≤ v generalizing u v
    · rw [dist_comm, abs_sub_comm]; exact this v hv u hu (le_of_not_ge huv)
    rcases le_or_gt v b with hvb | hbv
    · rcases le_or_gt a u with hau | hua
      · rw [hγ_base ⟨hau, huv.trans hvb⟩, hγ_base ⟨hau.trans huv, hvb⟩]
        exact (isUnitSpeedGeodesicOn_iff.1 hγ₀).2 u ⟨hau, huv.trans hvb⟩ v ⟨hau.trans huv, hvb⟩
      · have huL : u ∈ I_L := hu.elim id fun huR ↦ absurd hua (not_lt.2 huR.1)
        obtain ⟨-, yL, hyL, hyu⟩ := huL
        obtain ⟨hη, -, -⟩ := unitSpeedGeodesicOn_leftConcat hab hγ₀ hyL
        have hu' : u ∈ Icc (a - dist yL (γ₀ a)) b := ⟨hyu, huv.trans hvb⟩
        have hv' : v ∈ Icc (a - dist yL (γ₀ a)) b := ⟨hyu.trans huv, hvb⟩
        rw [hγ_left yL hyL hu', hγ_left yL hyL hv']
        exact (isUnitSpeedGeodesicOn_iff.1 hη).2 u hu' v hv'
    · rcases le_or_gt a u with hau | hua
      · have hvR : v ∈ I_R := hv.elim (fun hvL ↦ absurd hbv (not_lt.2 hvL.1)) id
        obtain ⟨-, yR, hyR, hyv⟩ := hvR
        obtain ⟨hρ, -, -⟩ := unitSpeedGeodesicOn_rightConcat hab hγ₀ hyR
        have hu' : u ∈ Icc a (b + dist yR (γ₀ b)) := ⟨hau, huv.trans hyv⟩
        have hv' : v ∈ Icc a (b + dist yR (γ₀ b)) := ⟨hau.trans huv, hyv⟩
        rw [hγ_right yR hyR hu', hγ_right yR hyR hv']
        exact (isUnitSpeedGeodesicOn_iff.1 hρ).2 u hu' v hv'
      · have huL : u ∈ I_L := hu.elim id fun huR ↦ absurd hua (not_lt.2 huR.1)
        have hvR : v ∈ I_R := hv.elim (fun hvL ↦ absurd hbv (not_lt.2 hvL.1)) id
        obtain ⟨-, yL, hyL, hyu⟩ := huL
        obtain ⟨-, yR, hyR, hyv⟩ := hvR
        obtain ⟨hη, -, -⟩ := unitSpeedGeodesicOn_leftConcat hab hγ₀ hyL
        obtain ⟨hρ, -, -⟩ := unitSpeedGeodesicOn_rightConcat hab hγ₀ hyR
        let ξ : ℝ → Q := fun s ↦ γ (a + s)
        have hξ₁ : IsUnitSpeedGeodesicOn ξ (Icc (-(dist yL (γ₀ a))) (b - a)) := by
          rw [isUnitSpeedGeodesicOn_iff]
          refine ⟨convex_Icc _ _, fun r hr s hs ↦ ?_⟩
          have hr' : a + r ∈ Icc (a - dist yL (γ₀ a)) b := ⟨by linarith [hr.1], by linarith [hr.2]⟩
          have hs' : a + s ∈ Icc (a - dist yL (γ₀ a)) b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          dsimp [ξ]
          rw [hγ_left yL hyL hr', hγ_left yL hyL hs',
            (isUnitSpeedGeodesicOn_iff.1 hη).2 (a + r) hr' (a + s) hs', add_sub_add_left_eq_sub]
        have hξ₂ : IsUnitSpeedGeodesicOn ξ (Icc 0 (b - a + dist yR (γ₀ b))) := by
          rw [isUnitSpeedGeodesicOn_iff]
          refine ⟨convex_Icc _ _, fun r hr s hs ↦ ?_⟩
          have hr' : a + r ∈ Icc a (b + dist yR (γ₀ b)) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
          have hs' : a + s ∈ Icc a (b + dist yR (γ₀ b)) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          dsimp [ξ]
          rw [hγ_right yR hyR hr', hγ_right yR hyR hs',
            (isUnitSpeedGeodesicOn_iff.1 hρ).2 (a + r) hr' (a + s) hs', add_sub_add_left_eq_sub]
        have hξ_all := dist_eq_add_of_unitSpeedGeodesic_overlap
          (by linarith [dist_nonneg (x := yL) (y := γ₀ a)]) (sub_pos.2 hab)
          (by linarith [dist_nonneg (x := yR) (y := γ₀ b)]) hξ₁ hξ₂
        have hu' : u - a ∈ Icc (-(dist yL (γ₀ a))) (b - a + dist yR (γ₀ b)) :=
          ⟨by linarith, by linarith [dist_nonneg (x := yR) (y := γ₀ b)]⟩
        have hv' : v - a ∈ Icc (-(dist yL (γ₀ a))) (b - a + dist yR (γ₀ b)) :=
          ⟨by linarith, by linarith⟩
        have hd := (isUnitSpeedGeodesicOn_iff.1 hξ_all).2 (u - a) hu' (v - a) hv'
        simpa [ξ] using hd
  have himg_eq : geodesicExtensionUnion γ₀ (Icc a b) = γ '' I := by
    apply Subset.antisymm
    · rw [(geodesicExtensionUnion_Icc_eq hab hγ₀).1]
      rintro y ((hyL | ⟨t, ht, rfl⟩) | hyR)
      · have hη := (unitSpeedGeodesicOn_leftConcat hab hγ₀ hyL).2.1
        have ht_mem : a - dist y (γ₀ a) ∈ I :=
          Or.inl ⟨by linarith [dist_nonneg (x := y) (y := γ₀ a)], y, hyL, le_rfl⟩
        have ht_sub : a - dist y (γ₀ a) ∈ Icc (a - dist y (γ₀ a)) b :=
          ⟨le_rfl, by linarith [dist_nonneg (x := y) (y := γ₀ a)]⟩
        refine ⟨a - dist y (γ₀ a), ht_mem, ?_⟩
        rw [hγ_left y hyL ht_sub]
        exact hη
      · exact ⟨t, hIcc_sub (Ioo_subset_Icc_self ht), hγ_base (Ioo_subset_Icc_self ht)⟩
      · have hρ := (unitSpeedGeodesicOn_rightConcat hab hγ₀ hyR).2.1
        have ht_mem : b + dist y (γ₀ b) ∈ I :=
          Or.inr ⟨by linarith [dist_nonneg (x := y) (y := γ₀ b)], y, hyR, le_rfl⟩
        have ht_sub : b + dist y (γ₀ b) ∈ Icc a (b + dist y (γ₀ b)) :=
          ⟨by linarith [dist_nonneg (x := y) (y := γ₀ b)], le_rfl⟩
        refine ⟨b + dist y (γ₀ b), ht_mem, ?_⟩
        rw [hγ_right y hyR ht_sub]
        exact hρ
    · rintro _ ⟨t, ht, rfl⟩
      rw [mem_geodesicExtensionUnion_iff]
      exact ⟨γ, I, hγ_geod, hIcc_sub, hγ_base, t, ht, rfl⟩
  exact ⟨γ, I, hγ_geod, hIcc_sub, hγ_base, himg_eq⟩

/-- Every image `γ '' I` of a convex subset `I ⊆ ℝ` under a unit-speed geodesic in a metric
space is Borel measurable (`F_σ`). -/
lemma measurableSet_image_of_isUnitSpeedGeodesicOn {Q : Type*} [MetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {γ : ℝ → Q} {I : Set ℝ}
    (hγ : IsUnitSpeedGeodesicOn γ I) :
    MeasurableSet (γ '' I) := by
  classical
  by_cases hI_ne : I.Nonempty
  · let L : Set ℝ :=
      if h : ∃ a₀ ∈ I, ∀ t ∈ I, a₀ ≤ t then {h.choose} else ((↑) '' {q : ℚ | (q : ℝ) ∈ I})
    let R : Set ℝ :=
      if h : ∃ b₀ ∈ I, ∀ t ∈ I, t ≤ b₀ then {h.choose} else ((↑) '' {q : ℚ | (q : ℝ) ∈ I})
    have hL_cnt : L.Countable := by
      dsimp [L]; split_ifs <;> [exact countable_singleton _; exact (to_countable _).image _]
    have hR_cnt : R.Countable := by
      dsimp [R]; split_ifs <;> [exact countable_singleton _; exact (to_countable _).image _]
    have hL_sub : L ⊆ I := by
      dsimp [L]; split_ifs with h
      · exact singleton_subset_iff.2 h.choose_spec.1
      · rintro _ ⟨q, hq, rfl⟩; exact hq
    have hR_sub : R ⊆ I := by
      dsimp [R]; split_ifs with h
      · exact singleton_subset_iff.2 h.choose_spec.1
      · rintro _ ⟨q, hq, rfl⟩; exact hq
    have hI_eq : I = ⋃ l ∈ L, ⋃ r ∈ R, if l ≤ r then Icc l r else ∅ := by
      apply Subset.antisymm
      · intro t ht
        have hl : ∃ l ∈ L, l ≤ t := by
          dsimp [L]; split_ifs with h
          · exact ⟨h.choose, mem_singleton _, h.choose_spec.2 t ht⟩
          · push Not at h
            obtain ⟨s, hs, hst⟩ := h t ht
            obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hst
            exact ⟨q, ⟨q, (isUnitSpeedGeodesicOn_iff.1 hγ).1.ordConnected.out hs ht
              ⟨hsq.le, hqt.le⟩, rfl⟩, hqt.le⟩
        have hr : ∃ r ∈ R, t ≤ r := by
          dsimp [R]; split_ifs with h
          · exact ⟨h.choose, mem_singleton _, h.choose_spec.2 t ht⟩
          · push Not at h
            obtain ⟨u, hu, htu⟩ := h t ht
            obtain ⟨q, htq, hqu⟩ := exists_rat_btwn htu
            exact ⟨q, ⟨q, (isUnitSpeedGeodesicOn_iff.1 hγ).1.ordConnected.out ht hu
              ⟨htq.le, hqu.le⟩, rfl⟩, htq.le⟩
        obtain ⟨l, hlL, hlt⟩ := hl
        obtain ⟨r, hrR, htr⟩ := hr
        exact mem_biUnion hlL (mem_biUnion hrR
          (by simp only [hlt.trans htr, ↓reduceIte]; exact ⟨hlt, htr⟩))
      · refine iUnion₂_subset fun l hl ↦ iUnion₂_subset fun r hr ↦ ?_
        split_ifs with hlr
        · exact (isUnitSpeedGeodesicOn_iff.1 hγ).1.ordConnected.out (hL_sub hl) (hR_sub hr)
        · exact empty_subset _
    rw [hI_eq, image_iUnion₂]
    refine MeasurableSet.biUnion hL_cnt fun l _ ↦ ?_
    rw [image_iUnion₂]
    refine MeasurableSet.biUnion hR_cnt fun r _ ↦ ?_
    split_ifs with hlr
    · exact (isClosed_image_Icc_of_isUnitSpeedGeodesicOn hγ
        ((isUnitSpeedGeodesicOn_iff.1 hγ).1.ordConnected.out
          (hL_sub ‹_›) (hR_sub ‹_›))).measurableSet
    · simp
  · rw [not_nonempty_iff_eq_empty] at hI_ne
    rw [hI_ne, image_empty]
    exact MeasurableSet.empty

end NonbranchingExtension

/-! ### Uniqueness criteria for the Fréchet median (`cor:unqiueCriteriaGeod`) -/

section GeodesicUniquenessCriteria

private lemma tauDeriv_id_eq_one {x : ℝ} (hx : 0 ≤ x) : tauDeriv id x = 1 := by
  rcases hx.eq_or_lt with rfl | hp
  · rw [tauDeriv_zero]
    exact (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp)).limUnder_eq
  · rw [tauDeriv_of_pos hp]; simp

private lemma hint_id_of_measurable {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [MeasurableSpace Q] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q}
    (_ : Measurable Y) (o : Q) :
    Integrable (fun ω ↦ tauDeriv id (dist (Y ω) o)) P := by
  simp_rw [tauDeriv_id_eq_one dist_nonneg]; exact integrable_const 1

private lemma frechetMedians_eq_local {Ω Q : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Q]
    (P : Measure Ω) (Y : Ω → Q) (o : Q) :
    frechetMedians P Y o = transformedFrechetMeans id P Y o :=
  Set.ext fun _ ↦ mem_frechetMedians_iff.trans mem_transformedFrechetMeans_iff.symm

variable {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q] [CompleteSpace Q]
  [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q}

/-- Corollary `cor:unqiueCriteriaGeod` (i): in a Hadamard space, if $Y$ is not concentrated on
any union of geodesics that intersect in a common geodesic segment of positive length (i.e.
`(P.map Y).real (geodesicExtensionUnion γ (Icc a b)) < 1` for every unit-speed geodesic on
`[a, b]` with `a < b`), then the Fréchet median is unique. -/
theorem unique_frechetMedian_of_not_concentrated_on_extensionUnion
    (hY : Measurable Y) (o : Q)
    (hnot : ∀ (γ : ℝ → Q) (a b : ℝ), a < b → IsUnitSpeedGeodesicOn γ (Icc a b) →
      (P.map Y).real (geodesicExtensionUnion γ (Icc a b)) < 1) :
    (frechetMedians P Y o).Subsingleton ∧ ∃! m : Q, m ∈ frechetMedians P Y o := by
  have hint := hint_id_of_measurable (P := P) hY o
  have hM_ne : (frechetMedians P Y o).Nonempty := by
    rw [frechetMedians_eq_local]; exact nonempty_transformedFrechetMeans hY isClassS0Plus_id hint
  have hM_cl : IsClosed (frechetMedians P Y o) := by
    rw [frechetMedians_eq_local]; exact isClosed_transformedFrechetMeans hY isClassS0Plus_id hint
  have hM_bdd : Bornology.IsBounded (frechetMedians P Y o) := by
    rw [frechetMedians_eq_local]; exact isBounded_transformedFrechetMeans hY isClassS0Plus_id hint
  have hsub : (frechetMedians P Y o).Subsingleton := by
    by_contra hnt
    rw [not_subsingleton_iff] at hnt
    have hseg := (medianConcentration (P := P) hY o).1
    obtain ⟨-, -, γM, I, -, hγM, hM_eq⟩ := isGeodesicSegmentSet_iff.1 hseg
    obtain ⟨a, b, hab, rfl⟩ :=
      domain_eq_Icc_of_isClosed_isBounded_nontrivial hM_cl hM_bdd hnt hγM hM_eq.symm
    have hprob :=
      (medianConcentration_extensionUnion_prob (P := P) hY o hγM hM_eq.symm hnt).1
    linarith [hnot γM a b hab hγM]
  obtain ⟨m, hm⟩ := hM_ne
  exact ⟨hsub, m, hm, fun q hq ↦ hsub hq hm⟩

/-- Corollary `cor:unqiueCriteriaGeod` (ii): in a non-branching Hadamard space
(`IsNonbranchingMidpoint Q`), if $Y$ is not concentrated on any geodesic
(`(P.map Y).real (γ '' I) < 1` for every unit-speed geodesic `(γ, I)`), then the Fréchet median is
unique. -/
theorem unique_frechetMedian_of_not_concentrated_on_geodesic
    (hnb : IsNonbranchingMidpoint Q) (hY : Measurable Y) (o : Q)
    (hnot : ∀ (γ : ℝ → Q) (I : Set ℝ), IsUnitSpeedGeodesicOn γ I →
      (P.map Y).real (γ '' I) < 1) :
    (frechetMedians P Y o).Subsingleton ∧ ∃! m : Q, m ∈ frechetMedians P Y o := by
  refine unique_frechetMedian_of_not_concentrated_on_extensionUnion hY o fun γ a b hab hγ ↦ ?_
  obtain ⟨γ_all, I_all, hγ_all, -, -, himg_eq⟩ :=
    geodesicExtensionUnion_eq_single_geodesic_of_nonbranching hnb hab hγ
  rw [himg_eq]
  exact hnot γ_all I_all hγ_all

end GeodesicUniquenessCriteria

/-! ### Uniqueness under convex support (`cor:convexUnique`) -/

section ConvexSupportUniqueness

/-- Corollary `cor:convexUnique` (`sec_varineq_hadamard_median.tex:510-516`): if $\tau \in
\mathcal{S}_0^+$, $(\mathcal{Q}, d)$ is separable and Hadamard, $\mathbb{E}[\tau'(d(Y, o))] <
\infty$, and the support `(P.map Y).support` is geodesically convex, then the $\tau$-Fréchet mean
of $Y$ is unique. -/
theorem unique_transformedFrechetMean_of_convex_support {Ω Q : Type*} [MeasurableSpace Ω]
    [MetricSpace Q] [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q]
    [TopologicalSpace.SeparableSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y)
    {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ) {o : Q}
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    (hsupp_conv : IsGeodesicallyConvexSet (P.map Y).support) :
    (transformedFrechetMeans τ P Y o).Subsingleton ∧
      ∃! m : Q, IsTransformedFrechetMean τ P Y o m := by
  have hM_ne : (transformedFrechetMeans τ P Y o).Nonempty :=
    nonempty_transformedFrechetMeans hY hτ hint
  have hM_sub_supp : transformedFrechetMeans τ P Y o ⊆ (P.map Y).support :=
    (transformedFrechetMeans_subset_closedConvexHull_support hY hτ hint).trans
      (sInter_subset_of_mem ⟨Measure.isClosed_support, hsupp_conv, Subset.rfl⟩)
  have hsub : (transformedFrechetMeans τ P Y o).Subsingleton := by
    by_contra hnt
    rw [not_subsingleton_iff] at hnt
    have hthr_zero : tauFlatThreshold τ = 0 := by
      by_contra hnz
      obtain ⟨m, hm, q, hq, hmq⟩ := hnt
      have hm_supp : m ∈ (P.map Y).support := hM_sub_supp hm
      have hprob_lt : 0 < P.real {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} := by
        rcases eq_top_or_lt_top (tauFlatThreshold τ) with htop | hfin
        · have huniv : {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} = univ := by
            ext ω; simp [htop]
          rw [huniv, probReal_univ]; norm_num
        · have hr_pos : 0 < (tauFlatThreshold τ).toReal :=
            ENNReal.toReal_pos hnz hfin.ne
          have hball_pos : 0 < P.map Y (Metric.ball m (tauFlatThreshold τ).toReal) :=
            (Measure.mem_support_iff_forall m).1 hm_supp _ (Metric.isOpen_ball.mem_nhds
              (Metric.mem_ball_self hr_pos))
          have hset_eq : {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} =
              Y ⁻¹' Metric.ball m (tauFlatThreshold τ).toReal := by
            ext ω
            simp only [mem_ofPred_eq, mem_preimage, Metric.mem_ball]
            exact ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg hfin.ne
          rw [hset_eq, Measure.real_def, ← Measure.map_apply hY Metric.isOpen_ball.measurableSet]
          exact ENNReal.toReal_pos hball_pos.ne' (measure_ne_top _ _)
      have hsub' := (unique_transformedFrechetMean_of_lt_tauFlatThreshold hY hτ hint
        (mem_transformedFrechetMeans_iff.1 hm) hprob_lt).1
      exact hmq (hsub' hm hq)
    obtain ⟨m, hm⟩ := hM_ne
    have hthr_fin : tauFlatThreshold τ < ⊤ := hthr_zero ▸ ENNReal.zero_lt_top
    have hm_b0 : P.real {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} = 0 := by
      have hempty : {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} = ∅ := by
        ext ω; simp [hthr_zero]
      rw [hempty, measureReal_empty]
    have hred :=
      affineReduction_hadamard hY hτ hthr_fin (mem_transformedFrechetMeans_iff.1 hm) hm_b0
    have hB0_univ :
        {q : Q | P.real {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold τ} = 0} = univ := by
      ext q
      have hempty : {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold τ} = ∅ := by
        ext ω; simp [hthr_zero]
      simp [hempty]
    have hM_med : transformedFrechetMeans τ P Y o = frechetMedians P Y o := by
      rw [hred.1, hB0_univ, univ_inter]
    have hmed_nt : (frechetMedians P Y o).Nontrivial := hM_med ▸ hnt
    have hint_id := hint_id_of_measurable (P := P) hY o
    have hM_cl : IsClosed (frechetMedians P Y o) := by
      rw [frechetMedians_eq_local]
      exact isClosed_transformedFrechetMeans hY isClassS0Plus_id hint_id
    have hM_bdd : Bornology.IsBounded (frechetMedians P Y o) := by
      rw [frechetMedians_eq_local]
      exact isBounded_transformedFrechetMeans hY isClassS0Plus_id hint_id
    have hconc := medianConcentration (P := P) hY o
    obtain ⟨-, -, γM, I, -, hγM, hM_eq⟩ := isGeodesicSegmentSet_iff.1 hconc.1
    obtain ⟨a, b, hab, rfl⟩ :=
      domain_eq_Icc_of_isClosed_isBounded_nontrivial hM_cl hM_bdd hmed_nt hγM hM_eq.symm
    obtain ⟨hprob_all, hU_eq, -, -, -⟩ :=
      medianConcentration_extensionUnion_prob (P := P) hY o hγM hM_eq.symm hmed_nt
    rw [interiorInterval_Icc hab] at hU_eq
    have hP_int := (hconc.2 γM (Icc a b) hγM hM_eq.symm hmed_nt).2.2
    rw [interiorInterval_Icc hab] at hP_int
    have hU_closed : IsClosed (geodesicExtensionUnion γM (Icc a b)) := by
      rw [(geodesicExtensionUnion_Icc_eq hab hγM).1]
      have haL : γM a ∈ geodesicLeftSet γM (Icc a b) := by
        rw [mem_geodesicLeftSet_Icc_iff hab hγM, dist_self, sub_zero,
          (isUnitSpeedGeodesicOn_iff.1 hγM).2 a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le),
          abs_of_nonpos (sub_nonpos.2 hab.le), neg_sub]
      have hbR : γM b ∈ geodesicRightSet γM (Icc a b) := by
        rw [mem_geodesicRightSet_Icc_iff hab hγM, dist_self, sub_zero,
          (isUnitSpeedGeodesicOn_iff.1 hγM).2 b (right_mem_Icc.2 hab.le) a (left_mem_Icc.2 hab.le),
          abs_of_nonneg (sub_nonneg.2 hab.le)]
      have heq_cl : geodesicLeftSet γM (Icc a b) ∪ γM '' Ioo a b ∪ geodesicRightSet γM (Icc a b) =
          geodesicLeftSet γM (Icc a b) ∪ γM '' Icc a b ∪ geodesicRightSet γM (Icc a b) := by
        apply Subset.antisymm
        · exact union_subset (union_subset (subset_union_left.trans subset_union_left)
            ((image_mono Ioo_subset_Icc_self).trans (subset_union_right.trans subset_union_left)))
            subset_union_right
        · rintro y ((hyL | ⟨t, ht, rfl⟩) | hyR)
          · exact Or.inl (Or.inl hyL)
          · rcases ht.1.eq_or_lt with rfl | hat
            · exact Or.inl (Or.inl haL)
            · rcases ht.2.eq_or_lt with rfl | htb
              · exact Or.inr hbR
              · exact Or.inl (Or.inr ⟨t, ⟨hat, htb⟩, rfl⟩)
          · exact Or.inr hyR
      rw [heq_cl]
      exact ((isClosed_geodesicLeftSet_Icc hab hγM).union
        (isClosed_image_Icc_of_isUnitSpeedGeodesicOn hγM Subset.rfl)).union
        (isClosed_geodesicRightSet_Icc hab hγM)
    have hU_ae : geodesicExtensionUnion γM (Icc a b) ∈ ae (P.map Y) := by
      have hmeas_U := measurableSet_geodesicExtensionUnion_Icc hab hγM
      have hcompl : (P.map Y).real (geodesicExtensionUnion γM (Icc a b))ᶜ = 0 := by
        rw [measureReal_compl hmeas_U, probReal_univ, hprob_all, sub_self]
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hcompl
    have hsupp_sub_U : (P.map Y).support ⊆ geodesicExtensionUnion γM (Icc a b) :=
      Measure.support_subset_of_isClosed hU_closed hU_ae
    set t₀ := (a + b) / 2
    have ht₀_ioo : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have hm₀_mem : γM t₀ ∈ frechetMedians P Y o :=
      hM_eq.symm ▸ ⟨t₀, Ioo_subset_Icc_self ht₀_ioo, rfl⟩
    have hm₀_supp : γM t₀ ∈ (P.map Y).support := hM_sub_supp (hM_med ▸ hm₀_mem)
    set ε := (b - a) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hball_pos : 0 < P.map Y (Metric.ball (γM t₀) ε) :=
      (Measure.mem_support_iff_forall (γM t₀)).1 hm₀_supp _
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos))
    have hball_sub : Metric.ball (γM t₀) ε ∩ (P.map Y).support ⊆ γM '' Ioo a b := by
      rintro y ⟨hy_ball, hy_supp⟩
      have hy_U : y ∈ geodesicExtensionUnion γM (Icc a b) := hsupp_sub_U hy_supp
      rw [hU_eq] at hy_U
      rcases hy_U with (hyL | hy_int) | hyR
      · have hd := dist_eq_of_mem_geodesicLeftSet_Icc hab hγM hyL (Ioo_subset_Icc_self ht₀_ioo)
        have hlt := Metric.mem_ball.1 hy_ball
        have heps : t₀ - a = ε := by dsimp [t₀, ε]; ring
        linarith [dist_nonneg (x := y) (y := γM a)]
      · exact hy_int
      · have hd := dist_eq_of_mem_geodesicRightSet_Icc hab hγM hyR (Ioo_subset_Icc_self ht₀_ioo)
        have hlt := Metric.mem_ball.1 hy_ball
        have heps : b - t₀ = ε := by dsimp [t₀, ε]; ring
        linarith [dist_nonneg (x := y) (y := γM b)]
    have hball_zero : P.map Y (Metric.ball (γM t₀) ε) = 0 := by
      have h1 : P.map Y (Metric.ball (γM t₀) ε) ≤
          P.map Y (Metric.ball (γM t₀) ε ∩ (P.map Y).support) +
            P.map Y ((P.map Y).support)ᶜ := by
        calc P.map Y (Metric.ball (γM t₀) ε)
            ≤ P.map Y (Metric.ball (γM t₀) ε ∩ (P.map Y).support ∪ (P.map Y).supportᶜ) :=
              measure_mono fun y hy ↦ by
                by_cases hs : y ∈ (P.map Y).support
                · exact Or.inl ⟨hy, hs⟩
                · exact Or.inr hs
          _ ≤ _ := measure_union_le _ _
      have h2 : P.map Y (Metric.ball (γM t₀) ε ∩ (P.map Y).support) ≤ P.map Y (γM '' Ioo a b) :=
        measure_mono hball_sub
      have h3 : P.map Y (γM '' Ioo a b) = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hP_int
      have h4 : P.map Y ((P.map Y).support)ᶜ = 0 := Measure.measure_compl_support
      rw [h3] at h2
      have h20 : P.map Y (Metric.ball (γM t₀) ε ∩ (P.map Y).support) = 0 :=
        le_antisymm h2 bot_le
      rw [h20, h4, add_zero] at h1
      exact le_antisymm h1 bot_le
    exact hball_pos.ne' hball_zero
  obtain ⟨m, hm⟩ := hM_ne
  exact ⟨hsub, m, mem_transformedFrechetMeans_iff.1 hm, fun q hq ↦
    hsub (mem_transformedFrechetMeans_iff.2 hq) hm⟩

end ConvexSupportUniqueness

end

end Papers.arxiv_2310_13668
