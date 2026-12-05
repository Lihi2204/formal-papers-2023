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
public import Papers.arxiv_2310_13668.MedianLeftRight
import Papers.arxiv_2310_13668.MedianUniqueCore

/-!
# Geodesic Extension Unions in Hadamard Spaces

Formalization of `geodesicExtensionUnion`, left and right geodesic concatenation, and
`geodesicExtensionUnion_Icc_eq` (`rem:nearmedianunique` (ii)) from Section 6.2 of
Christof Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
`arXiv:2310.13668v1`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

section LeftRightSets

/-- The union of all unit-speed geodesics extending `(γ, I)` on domain `I`. -/
def geodesicExtensionUnion {Q : Type*} [PseudoMetricSpace Q] (γ : ℝ → Q) (I : Set ℝ) : Set Q :=
  {y : Q | ∃ (γ' : ℝ → Q) (I' : Set ℝ),
    IsUnitSpeedGeodesicOn γ' I' ∧ I ⊆ I' ∧ EqOn γ' γ I ∧ y ∈ γ' '' I'}

lemma mem_geodesicExtensionUnion_iff {Q : Type*} [PseudoMetricSpace Q]
    {γ : ℝ → Q} {I : Set ℝ} {y : Q} :
    y ∈ geodesicExtensionUnion γ I ↔ ∃ (γ' : ℝ → Q) (I' : Set ℝ),
      IsUnitSpeedGeodesicOn γ' I' ∧ I ⊆ I' ∧ EqOn γ' γ I ∧ y ∈ γ' '' I' := by
  rw [geodesicExtensionUnion]; rfl

/-- Concatenation of `catZeroUnitGeodesic y (γ a)` on `[a - dist y (γ a), a]` with a unit-speed
geodesic `γ` on `[a, b]` whenever `y ∈ geodesicLeftSet γ (Icc a b)`. -/
lemma unitSpeedGeodesicOn_leftConcat {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {γ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ : IsUnitSpeedGeodesicOn γ (Icc a b))
    {y : Q} (hy : y ∈ geodesicLeftSet γ (Icc a b)) :
    let t₀ := a - dist y (γ a)
    let η : ℝ → Q := fun t ↦ if t ≤ a then catZeroUnitGeodesic (γ a) y (a - t) else γ t
    IsUnitSpeedGeodesicOn η (Icc t₀ b) ∧ η t₀ = y ∧ EqOn η γ (Icc a b) := by
  intro t₀ η
  have hle_b : t₀ ≤ b := by dsimp [t₀]; linarith [dist_nonneg (x := y) (y := γ a)]
  have hη_a : η a = γ a := by
    dsimp [η]; simp only [le_rfl, ↓reduceIte, sub_self, catZeroUnitGeodesic_zero]
  have heq : EqOn η γ (Icc a b) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · exact hη_a
    · dsimp [η]; simp only [not_le.2 hlt, ↓reduceIte]
  have hy_eq : η t₀ = y := by
    dsimp [η, t₀]
    simp only [show a - dist y (γ a) ≤ a by linarith [dist_nonneg (x := y) (y := γ a)], ↓reduceIte,
      show a - (a - dist y (γ a)) = dist (γ a) y by rw [dist_comm]; ring,
      catZeroUnitGeodesic_dist]
  refine ⟨?_, hy_eq, heq⟩
  rw [isUnitSpeedGeodesicOn_iff]
  refine ⟨convex_Icc t₀ b, fun u hu v hv ↦ ?_⟩
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, abs_sub_comm]; exact this v hv u hu (le_of_not_ge huv)
  rw [abs_of_nonpos (sub_nonpos.2 huv), neg_sub]
  have hcat := isUnitSpeedGeodesicOn_iff.1 (isUnitSpeedGeodesicOn_catZeroUnitGeodesic (γ a) y)
  rcases le_or_gt u a with hua | hua <;> rcases le_or_gt v a with hva | hva
  · have hu' : a - u ∈ Icc 0 (dist (γ a) y) := by
      dsimp [t₀] at hu; rw [dist_comm]; exact ⟨sub_nonneg.2 hua, by linarith [hu.1]⟩
    have hv' : a - v ∈ Icc 0 (dist (γ a) y) := by
      dsimp [t₀] at hv; rw [dist_comm]; exact ⟨sub_nonneg.2 hva, by linarith [hv.1]⟩
    dsimp [η]; simp only [hua, hva, ↓reduceIte]
    rw [hcat.2 _ hu' _ hv', show a - u - (a - v) = v - u by ring,
      abs_of_nonneg (sub_nonneg.2 huv)]
  · have hu' : a - u ∈ Icc 0 (dist (γ a) y) := by
      dsimp [t₀] at hu; rw [dist_comm]; exact ⟨sub_nonneg.2 hua, by linarith [hu.1]⟩
    have hηu : η u = catZeroUnitGeodesic (γ a) y (a - u) := by
      dsimp [η]; simp only [hua, ↓reduceIte]
    have hηv : η v = γ v := by
      dsimp [η]; simp only [not_le.2 hva, ↓reduceIte]
    rw [hηu, hηv]
    have hdua : dist (catZeroUnitGeodesic (γ a) y (a - u)) (γ a) = a - u := by
      have hd := hcat.2 (a - u) hu' 0 (left_mem_Icc.2 dist_nonneg)
      rwa [catZeroUnitGeodesic_zero, sub_zero, abs_of_nonneg (sub_nonneg.2 hua)] at hd
    have hduy : dist y (catZeroUnitGeodesic (γ a) y (a - u)) = dist y (γ a) - (a - u) := by
      have hd := hcat.2 (dist (γ a) y) (right_mem_Icc.2 dist_nonneg) (a - u) hu'
      rw [catZeroUnitGeodesic_dist, dist_comm (γ a) y,
        abs_of_nonneg (by dsimp [t₀] at hu; linarith [hu.1])] at hd
      exact hd
    have hdv_a : dist (γ a) (γ v) = v - a := by
      rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 a (left_mem_Icc.2 hab.le) v ⟨hva.le, hv.2⟩,
        abs_of_nonpos (sub_nonpos.2 hva.le), neg_sub]
    have hupper := dist_triangle (catZeroUnitGeodesic (γ a) y (a - u)) (γ a) (γ v)
    have hlower := dist_triangle y (catZeroUnitGeodesic (γ a) y (a - u)) (γ v)
    have hdyv := dist_eq_of_mem_geodesicLeftSet_Icc hab hγ hy ⟨hva.le, hv.2⟩
    linarith
  · exact absurd (hua.trans_le huv) (not_lt.2 hva)
  · dsimp [η]; simp only [not_le.2 hua, not_le.2 hva, ↓reduceIte]
    have hd := (isUnitSpeedGeodesicOn_iff.1 hγ).2 u ⟨hua.le, hu.2⟩ v ⟨hva.le, hv.2⟩
    rwa [abs_of_nonpos (sub_nonpos.2 huv), neg_sub] at hd

/-- Concatenation of a unit-speed geodesic `γ` on `[a, b]` with `catZeroUnitGeodesic (γ b) y` on
`[b, b + dist y (γ b)]` whenever `y ∈ geodesicRightSet γ (Icc a b)`. -/
lemma unitSpeedGeodesicOn_rightConcat {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {γ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ : IsUnitSpeedGeodesicOn γ (Icc a b))
    {y : Q} (hy : y ∈ geodesicRightSet γ (Icc a b)) :
    let t₁ := b + dist y (γ b)
    let ρ : ℝ → Q := fun t ↦ if b ≤ t then catZeroUnitGeodesic (γ b) y (t - b) else γ t
    IsUnitSpeedGeodesicOn ρ (Icc a t₁) ∧ ρ t₁ = y ∧ EqOn ρ γ (Icc a b) := by
  intro t₁ ρ
  have hle_a : a ≤ t₁ := by dsimp [t₁]; linarith [dist_nonneg (x := y) (y := γ b)]
  have hρ_b : ρ b = γ b := by
    dsimp [ρ]; simp only [le_rfl, ↓reduceIte, sub_self, catZeroUnitGeodesic_zero]
  have heq : EqOn ρ γ (Icc a b) := fun t ht ↦ by
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact hρ_b
    · dsimp [ρ]; simp only [not_le.2 hlt, ↓reduceIte]
  have hy_eq : ρ t₁ = y := by
    dsimp [ρ, t₁]
    simp only [show b ≤ b + dist y (γ b) by linarith [dist_nonneg (x := y) (y := γ b)], ↓reduceIte,
      show b + dist y (γ b) - b = dist (γ b) y by rw [dist_comm]; ring,
      catZeroUnitGeodesic_dist]
  refine ⟨?_, hy_eq, heq⟩
  rw [isUnitSpeedGeodesicOn_iff]
  refine ⟨convex_Icc a t₁, fun u hu v hv ↦ ?_⟩
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, abs_sub_comm]; exact this v hv u hu (le_of_not_ge huv)
  rw [abs_of_nonpos (sub_nonpos.2 huv), neg_sub]
  have hcat := isUnitSpeedGeodesicOn_iff.1 (isUnitSpeedGeodesicOn_catZeroUnitGeodesic (γ b) y)
  rcases lt_or_ge u b with hub | hub <;> rcases lt_or_ge v b with hvb | hvb
  · dsimp [ρ]; simp only [not_le.2 hub, not_le.2 hvb, ↓reduceIte]
    have hd := (isUnitSpeedGeodesicOn_iff.1 hγ).2 u ⟨hu.1, hub.le⟩ v ⟨hv.1, hvb.le⟩
    rwa [abs_of_nonpos (sub_nonpos.2 huv), neg_sub] at hd
  · have hv' : v - b ∈ Icc 0 (dist (γ b) y) := by
      dsimp [t₁] at hv; rw [dist_comm]; exact ⟨sub_nonneg.2 hvb, by linarith [hv.2]⟩
    have hρu : ρ u = γ u := by
      dsimp [ρ]; simp only [not_le.2 hub, ↓reduceIte]
    have hρv : ρ v = catZeroUnitGeodesic (γ b) y (v - b) := by
      dsimp [ρ]; simp only [hvb, ↓reduceIte]
    rw [hρu, hρv]
    have hdub : dist (γ u) (γ b) = b - u := by
      rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 u ⟨hu.1, hub.le⟩ b (right_mem_Icc.2 hab.le),
        abs_of_nonpos (sub_nonpos.2 hub.le), neg_sub]
    have hdvb : dist (γ b) (catZeroUnitGeodesic (γ b) y (v - b)) = v - b := by
      have hd := hcat.2 0 (left_mem_Icc.2 dist_nonneg) (v - b) hv'
      rwa [catZeroUnitGeodesic_zero, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.2 hvb)] at hd
    have hdvy : dist (catZeroUnitGeodesic (γ b) y (v - b)) y = dist y (γ b) - (v - b) := by
      have hd := hcat.2 (v - b) hv' (dist (γ b) y) (right_mem_Icc.2 dist_nonneg)
      rw [catZeroUnitGeodesic_dist, dist_comm (γ b) y,
        abs_of_nonpos (by dsimp [t₁] at hv; linarith [hv.2]), neg_sub] at hd
      exact hd
    have hupper := dist_triangle (γ u) (γ b) (catZeroUnitGeodesic (γ b) y (v - b))
    have hlower := dist_triangle (γ u) (catZeroUnitGeodesic (γ b) y (v - b)) y
    have hdyu := dist_eq_of_mem_geodesicRightSet_Icc hab hγ hy ⟨hu.1, hub.le⟩
    rw [dist_comm (γ u) y] at hlower
    linarith
  · exact absurd ((hub.trans huv).trans_lt hvb) (lt_irrefl b)
  · have hu' : u - b ∈ Icc 0 (dist (γ b) y) := by
      dsimp [t₁] at hu; rw [dist_comm]; exact ⟨sub_nonneg.2 hub, by linarith [hu.2]⟩
    have hv' : v - b ∈ Icc 0 (dist (γ b) y) := by
      dsimp [t₁] at hv; rw [dist_comm]; exact ⟨sub_nonneg.2 hvb, by linarith [hv.2]⟩
    dsimp [ρ]; simp only [hub, hvb, ↓reduceIte]
    rw [hcat.2 _ hu' _ hv', show u - b - (v - b) = u - v by ring,
      abs_of_nonpos (sub_nonpos.2 huv), neg_sub]

/-- Decomposition of the geodesic extension union of `(γ, Icc a b)` (`a < b`) in any Hadamard space
into the pairwise disjoint union `L(γ) ∪ γ '' Ioo a b ∪ R(γ)`, and equality with the
image-inclusion union. -/
theorem geodesicExtensionUnion_Icc_eq {Q : Type*} [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] {γ : ℝ → Q} {a b : ℝ} (hab : a < b)
    (hγ : IsUnitSpeedGeodesicOn γ (Icc a b)) :
    geodesicExtensionUnion γ (Icc a b) =
        geodesicLeftSet γ (Icc a b) ∪ γ '' Ioo a b ∪ geodesicRightSet γ (Icc a b) ∧
      geodesicExtensionUnion γ (Icc a b) =
        {y : Q | ∃ (γ' : ℝ → Q) (I' : Set ℝ),
          IsUnitSpeedGeodesicOn γ' I' ∧ γ '' Icc a b ⊆ γ' '' I' ∧ y ∈ γ' '' I'} := by
  have heq1 : geodesicExtensionUnion γ (Icc a b) =
      geodesicLeftSet γ (Icc a b) ∪ γ '' Ioo a b ∪ geodesicRightSet γ (Icc a b) := by
    ext y
    constructor
    · rintro ⟨γ', I', hγ', hsub, heq, t, ht, rfl⟩
      rcases le_or_gt t a with hta | hta
      · left; left
        rw [mem_geodesicLeftSet_Icc_iff hab hγ]
        rw [← heq (right_mem_Icc.2 hab.le), ← heq (left_mem_Icc.2 hab.le),
          (isUnitSpeedGeodesicOn_iff.1 hγ').2 t ht b (hsub (right_mem_Icc.2 hab.le)),
          (isUnitSpeedGeodesicOn_iff.1 hγ').2 t ht a (hsub (left_mem_Icc.2 hab.le)),
          abs_of_nonpos (sub_nonpos.2 (hta.trans hab.le)), abs_of_nonpos (sub_nonpos.2 hta)]
        ring
      · rcases lt_or_ge t b with htb | htb
        · left; right; exact ⟨t, ⟨hta, htb⟩, (heq ⟨hta.le, htb.le⟩).symm⟩
        · right
          rw [mem_geodesicRightSet_Icc_iff hab hγ]
          rw [← heq (left_mem_Icc.2 hab.le), ← heq (right_mem_Icc.2 hab.le),
            (isUnitSpeedGeodesicOn_iff.1 hγ').2 t ht a (hsub (left_mem_Icc.2 hab.le)),
            (isUnitSpeedGeodesicOn_iff.1 hγ').2 t ht b (hsub (right_mem_Icc.2 hab.le)),
            abs_of_nonneg (sub_nonneg.2 (hab.le.trans htb)), abs_of_nonneg (sub_nonneg.2 htb)]
          ring
    · rintro ((hyL | ⟨t, ht, rfl⟩) | hyR)
      · obtain ⟨hη, hη_y, hη_eq⟩ := unitSpeedGeodesicOn_leftConcat hab hγ hyL
        exact ⟨_, _, hη, fun s hs ↦ ⟨by linarith [hs.1, dist_nonneg (x := y) (y := γ a)], hs.2⟩,
          hη_eq, a - dist y (γ a), ⟨le_rfl, by linarith [dist_nonneg (x := y) (y := γ a)]⟩, hη_y⟩
      · exact ⟨γ, Icc a b, hγ, Subset.rfl, fun _ _ ↦ rfl, t, Ioo_subset_Icc_self ht, rfl⟩
      · obtain ⟨hρ, hρ_y, hρ_eq⟩ := unitSpeedGeodesicOn_rightConcat hab hγ hyR
        exact ⟨_, _, hρ, fun s hs ↦ ⟨hs.1, by linarith [hs.2, dist_nonneg (x := y) (y := γ b)]⟩,
          hρ_eq, b + dist y (γ b), ⟨by linarith [dist_nonneg (x := y) (y := γ b)], le_rfl⟩, hρ_y⟩
  have heq2 : geodesicExtensionUnion γ (Icc a b) =
      {y : Q | ∃ (γ' : ℝ → Q) (I' : Set ℝ),
        IsUnitSpeedGeodesicOn γ' I' ∧ γ '' Icc a b ⊆ γ' '' I' ∧ y ∈ γ' '' I'} := by
    ext y
    constructor
    · rintro ⟨γ', I', hγ', hsub, heq, hy⟩
      refine ⟨γ', I', hγ', fun x hx ↦ ?_, hy⟩
      obtain ⟨t, ht, htx⟩ := hx
      exact ⟨t, hsub ht, (heq ht).trans htx⟩
    · rintro ⟨γ', I', hγ', himg, t, ht, rfl⟩
      obtain ⟨u, hu, hua⟩ := himg ⟨a, left_mem_Icc.2 hab.le, rfl⟩
      obtain ⟨v, hv, hvb⟩ := himg ⟨b, right_mem_Icc.2 hab.le, rfl⟩
      have huv_abs : |u - v| = b - a := by
        rw [← (isUnitSpeedGeodesicOn_iff.1 hγ').2 u hu v hv, hua, hvb,
          (isUnitSpeedGeodesicOn_iff.1 hγ).2 a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le),
          abs_of_nonpos (sub_nonpos.2 hab.le), neg_sub]
      rcases lt_trichotomy u v with huv | rfl | hvu
      · have huv_eq : v - u = b - a := by rwa [abs_sub_comm, abs_of_pos (sub_pos.2 huv)] at huv_abs
        let φ : ℝ → ℝ := fun s ↦ s - a + u
        let γ'' : ℝ → Q := fun s ↦ γ' (φ s)
        let I'' : Set ℝ := φ ⁻¹' I'
        have hγ'' : IsUnitSpeedGeodesicOn γ'' I'' := by
          rw [isUnitSpeedGeodesicOn_iff]
          refine ⟨fun r hr s hs p q hp hq hpq ↦ ?_, fun r hr s hs ↦ ?_⟩
          · change φ (p • r + q • s) ∈ I'
            rw [show φ (p • r + q • s) = p • φ r + q • φ s by
              dsimp only [φ]; simp only [smul_eq_mul]; linear_combination (a - u) * hpq]
            exact (isUnitSpeedGeodesicOn_iff.1 hγ').1 hr hs hp hq hpq
          · simpa [γ'', φ, sub_sub_sub_cancel_right] using
              (isUnitSpeedGeodesicOn_iff.1 hγ').2 (φ r) hr (φ s) hs
        have hsub : Icc a b ⊆ I'' := fun s hs ↦ (isUnitSpeedGeodesicOn_iff.1 hγ').1.ordConnected.out
          hu hv ⟨by dsimp [φ]; linarith [hs.1], by dsimp [φ]; linarith [hs.2]⟩
        have h01 : EqOn γ'' γ (Icc a b) := by
          let ξ : ℝ → Q := fun s ↦ γ'' (s + a)
          let ζ : ℝ → Q := fun s ↦ γ (s + a)
          have hd_ab : dist (γ a) (γ b) = b - a := by
            rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 a (left_mem_Icc.2 hab.le) b
              (right_mem_Icc.2 hab.le), abs_of_nonpos (sub_nonpos.2 hab.le), neg_sub]
          have hξ : IsUnitSpeedGeodesicOn ξ (Icc 0 (dist (γ a) (γ b))) := by
            rw [isUnitSpeedGeodesicOn_iff]
            refine ⟨convex_Icc 0 _, fun r hr s hs ↦ ?_⟩
            rw [hd_ab] at hr hs
            simpa [ξ] using (isUnitSpeedGeodesicOn_iff.1 hγ'').2 (r + a)
              (hsub ⟨by linarith [hr.1], by linarith [hr.2]⟩) (s + a)
              (hsub ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          have hζ : IsUnitSpeedGeodesicOn ζ (Icc 0 (dist (γ a) (γ b))) := by
            rw [isUnitSpeedGeodesicOn_iff]
            refine ⟨convex_Icc 0 _, fun r hr s hs ↦ ?_⟩
            rw [hd_ab] at hr hs
            simpa [ζ] using (isUnitSpeedGeodesicOn_iff.1 hγ).2 (r + a)
              ⟨by linarith [hr.1], by linarith [hr.2]⟩ (s + a)
              ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hξ_eq := (unitSpeedGeodesic_eqOn_catZeroUnitGeodesic (q := γ a) (p := γ b)
            dist_nonneg hξ (by dsimp [ξ, γ'', φ]; rw [zero_add, sub_self, zero_add]; exact hua)
            (right_mem_Icc.2 dist_nonneg)
            (by dsimp [ξ, γ'', φ]; rw [hd_ab, show b - a + a - a + u = v by linarith]; exact hvb)).2
          have hζ_eq := (unitSpeedGeodesic_eqOn_catZeroUnitGeodesic (q := γ a) (p := γ b)
            dist_nonneg hζ (by dsimp [ζ]; rw [zero_add]) (right_mem_Icc.2 dist_nonneg)
            (by dsimp [ζ]; rw [hd_ab, sub_add_cancel])).2
          intro s hs
          have hs0 : s - a ∈ Icc 0 (dist (γ a) (γ b)) :=
            ⟨sub_nonneg.2 hs.1, by rw [hd_ab]; linarith [hs.2]⟩
          have h1 := hξ_eq hs0
          have h2 := hζ_eq hs0
          dsimp [ξ, ζ] at h1 h2
          rw [sub_add_cancel] at h1 h2
          exact h1.trans h2.symm
        exact ⟨γ'', I'', hγ'', hsub, h01, t - u + a,
          by change φ (t - u + a) ∈ I'; rw [show φ (t - u + a) = t by dsimp [φ]; ring]; exact ht,
          by dsimp [γ'', φ]; rw [show t - u + a - a + u = t by ring]⟩
      · rw [sub_self, abs_zero] at huv_abs; linarith
      · have hvu_eq : u - v = b - a := by rwa [abs_of_pos (sub_pos.2 hvu)] at huv_abs
        let φ : ℝ → ℝ := fun s ↦ u - (s - a)
        let γ'' : ℝ → Q := fun s ↦ γ' (φ s)
        let I'' : Set ℝ := φ ⁻¹' I'
        have hγ'' : IsUnitSpeedGeodesicOn γ'' I'' := by
          rw [isUnitSpeedGeodesicOn_iff]
          refine ⟨fun r hr s hs p q hp hq hpq ↦ ?_, fun r hr s hs ↦ ?_⟩
          · change φ (p • r + q • s) ∈ I'
            rw [show φ (p • r + q • s) = p • φ r + q • φ s by
              dsimp only [φ]; simp only [smul_eq_mul]; linear_combination -(u + a) * hpq]
            exact (isUnitSpeedGeodesicOn_iff.1 hγ').1 hr hs hp hq hpq
          · have heq' := (isUnitSpeedGeodesicOn_iff.1 hγ').2 (φ r) hr (φ s) hs
            simpa [γ'', φ, abs_sub_comm, show φ r - φ s = -(r - s) by dsimp [φ]; ring, abs_neg]
              using heq'
        have hsub : Icc a b ⊆ I'' := fun s hs ↦ (isUnitSpeedGeodesicOn_iff.1 hγ').1.ordConnected.out
          hv hu ⟨by dsimp [φ]; linarith [hs.2], by dsimp [φ]; linarith [hs.1]⟩
        have h01 : EqOn γ'' γ (Icc a b) := by
          let ξ : ℝ → Q := fun s ↦ γ'' (s + a)
          let ζ : ℝ → Q := fun s ↦ γ (s + a)
          have hd_ab : dist (γ a) (γ b) = b - a := by
            rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 a (left_mem_Icc.2 hab.le) b
              (right_mem_Icc.2 hab.le), abs_of_nonpos (sub_nonpos.2 hab.le), neg_sub]
          have hξ : IsUnitSpeedGeodesicOn ξ (Icc 0 (dist (γ a) (γ b))) := by
            rw [isUnitSpeedGeodesicOn_iff]
            refine ⟨convex_Icc 0 _, fun r hr s hs ↦ ?_⟩
            rw [hd_ab] at hr hs
            simpa [ξ] using (isUnitSpeedGeodesicOn_iff.1 hγ'').2 (r + a)
              (hsub ⟨by linarith [hr.1], by linarith [hr.2]⟩) (s + a)
              (hsub ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          have hζ : IsUnitSpeedGeodesicOn ζ (Icc 0 (dist (γ a) (γ b))) := by
            rw [isUnitSpeedGeodesicOn_iff]
            refine ⟨convex_Icc 0 _, fun r hr s hs ↦ ?_⟩
            rw [hd_ab] at hr hs
            simpa [ζ] using (isUnitSpeedGeodesicOn_iff.1 hγ).2 (r + a)
              ⟨by linarith [hr.1], by linarith [hr.2]⟩ (s + a)
              ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hξ_eq := (unitSpeedGeodesic_eqOn_catZeroUnitGeodesic (q := γ a) (p := γ b)
            dist_nonneg hξ
            (by dsimp [ξ, γ'', φ]; rw [zero_add, sub_self, sub_zero]; exact hua)
            (right_mem_Icc.2 dist_nonneg)
            (by
              dsimp [ξ, γ'', φ]
              rw [hd_ab, show u - (b - a + a - a) = v by linarith]
              exact hvb)).2
          have hζ_eq := (unitSpeedGeodesic_eqOn_catZeroUnitGeodesic (q := γ a) (p := γ b)
            dist_nonneg hζ (by dsimp [ζ]; rw [zero_add]) (right_mem_Icc.2 dist_nonneg)
            (by dsimp [ζ]; rw [hd_ab, sub_add_cancel])).2
          intro s hs
          have hs0 : s - a ∈ Icc 0 (dist (γ a) (γ b)) :=
            ⟨sub_nonneg.2 hs.1, by rw [hd_ab]; linarith [hs.2]⟩
          have h1 := hξ_eq hs0
          have h2 := hζ_eq hs0
          dsimp [ξ, ζ] at h1 h2
          rw [sub_add_cancel] at h1 h2
          exact h1.trans h2.symm
        exact ⟨γ'', I'', hγ'', hsub, h01, u - t + a,
          by change φ (u - t + a) ∈ I'; rw [show φ (u - t + a) = t by dsimp [φ]; ring]; exact ht,
          by dsimp [γ'', φ]; rw [show u - (u - t + a - a) = t by ring]⟩
  exact ⟨heq1, heq2⟩

lemma measurableSet_geodesicExtensionUnion_Icc {Q : Type*} [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {γ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ : IsUnitSpeedGeodesicOn γ (Icc a b)) :
    MeasurableSet (geodesicExtensionUnion γ (Icc a b)) := by
  rw [(geodesicExtensionUnion_Icc_eq hab hγ).1]
  exact ((isClosed_geodesicLeftSet_Icc hab hγ).measurableSet.union
    (measurableSet_image_Ioo_of_isUnitSpeedGeodesicOn hγ)).union
    (isClosed_geodesicRightSet_Icc hab hγ).measurableSet

end LeftRightSets

end

end Papers.arxiv_2310_13668
