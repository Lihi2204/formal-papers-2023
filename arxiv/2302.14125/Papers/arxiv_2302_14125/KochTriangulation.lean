module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Manuel Wettstein, "A Note on
   the Faces of the Dual Koch Arrangement", arXiv:2302.14125 (v1),
   https://arxiv.org/abs/2302.14125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzExtension.FacetConnectivity
public import Papers.arxiv_2302_14125.KochOrderType

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Polyhedron.Simplex

/-!
# Upper Shadows, Point-Set Triangulations, and Unavoidable Consecutive Edges of $K_s$

Formalizes the upper-shadow property of cross-copy segments (`kochPoint_notMem_upperShadow_cross`),
point-set triangulations of $K_s$ (`IsPointSetTriangulation`, `convexHull_kochChainFinset_eq`),
consecutive-edge unavoidability (`segment_mem_of_isPointSetTriangulation_kochChainFinset`), and
finite triangulations (`exists_finite_pointSetTriangulation_kochChainFinset`).

## Main declarations

- `Papers.arxiv_2302_14125.upperShadow`
- `Papers.arxiv_2302_14125.kochPoint_notMem_upperShadow_cross`
- `Papers.arxiv_2302_14125.IsPointSetTriangulation`
- `Papers.arxiv_2302_14125.convexHull_kochChainFinset_eq`
- `Papers.arxiv_2302_14125.segment_mem_of_isPointSetTriangulation_kochChainFinset`
- `Papers.arxiv_2302_14125.exists_finite_pointSetTriangulation_kochChainFinset`

## Source correspondence
`main.tex` (`arXiv:2302.14125v1`, lines 66–68).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_14125

open EuclideanGeometry EuclideanSpace Finset Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Upper shadow of cross-copy segments -/

/-- The closed **upper shadow** of the segment $p q$ in `EuclideanSpace ℝ (Fin 2)`: points lying
vertically on or above $(1 - t) p + t q$ for some $0 \le t \le 1$. -/
def upperShadow (p q : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r 0 = (1 - t) * p 0 + t * q 0 ∧ (1 - t) * p 1 + t * q 1 ≤ r 1}

theorem upperShadow_def (p q : EuclideanSpace ℝ (Fin 2)) :
    upperShadow p q = {r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r 0 = (1 - t) * p 0 + t * q 0 ∧
      (1 - t) * p 1 + t * q 1 ≤ r 1} := by rfl

@[simp]
theorem mem_upperShadow_iff {p q r : EuclideanSpace ℝ (Fin 2)} :
    r ∈ upperShadow p q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r 0 = (1 - t) * p 0 + t * q 0 ∧
      (1 - t) * p 1 + t * q 1 ≤ r 1 := Iff.rfl

/-- In $K_{s+1}$ ($s \ge 1$) under any sufficiently flat schedule, for $i < 0 < k$ and $j \ne i, k$,
$p_j$ does not lie in the upper shadow of $p_i p_k$. -/
theorem kochPoint_notMem_upperShadow_cross {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε (s + 1)) {i j k : KochIndex (s + 1)}
    (hi : i.1 < 0) (hk : 0 < k.1) (hji : j ≠ i) (hjk : j ≠ k) :
    kochPoint ε (s + 1) j ∉ upperShadow (kochPoint ε (s + 1) i) (kochPoint ε (s + 1) k) := by
  rintro ⟨t, ht0, ht1, hjx, hjy⟩
  have hmono := strictMono_kochPoint_x (by omega : 1 ≤ s + 1) hflat
  have hpik : kochPoint ε (s + 1) i 0 < kochPoint ε (s + 1) k 0 := hmono (show i.1 < k.1 by omega)
  rcases lt_or_gt_of_ne hji with hji_lt | hij
  · have := hmono hji_lt; nlinarith
  · rcases lt_or_gt_of_ne hjk with hjk_lt | hkj
    · have hdet := cross_copy_orientationDet_pos (by omega : 2 ≤ s + 1) hflat hi hk hij hjk_lt
      rw [orientationDet_three, hjx] at hdet; nlinarith
    · have := hmono hkj; nlinarith

/-! ### 2. Point-set triangulations of $K_s$ and unavoidable consecutive edges -/

/-- A simplicial triangulation `𝔗` is a **point-set triangulation** of a finite planar point set
`P` if `𝔗` triangulates `convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))` and its singleton
simplices are precisely `{p}` for `p ∈ P`. -/
def IsPointSetTriangulation (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (𝔗 : Set (Set (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  IsTriangulation 𝔗 (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    (∀ p ∈ P, ({p} : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝔗) ∧
    (∀ v, ({v} : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝔗 → v ∈ P)

theorem isPointSetTriangulation_def (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (𝔗 : Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    IsPointSetTriangulation P 𝔗 =
      (IsTriangulation 𝔗 (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ p ∈ P, ({p} : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝔗) ∧
        (∀ v, ({v} : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝔗 → v ∈ P)) := by rfl

@[simp]
theorem isPointSetTriangulation_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {𝔗 : Set (Set (EuclideanSpace ℝ (Fin 2)))} :
    IsPointSetTriangulation P 𝔗 ↔
      IsTriangulation 𝔗 (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ p ∈ P, ({p} : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝔗) ∧
        (∀ v, ({v} : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝔗 → v ∈ P) := Iff.rfl

private lemma mem_kochChainFinset_iff {ε : ℕ → ℝ} {s : ℕ} {p : Plane} :
    p ∈ kochChainFinset ε s ↔ ∃ i : KochIndex s, kochPoint ε s i = p :=
  ⟨fun hp ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hp; ⟨i, hi⟩,
    fun ⟨i, hi⟩ ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩⟩

private lemma kochPoint_mem_kochChainFinset (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) :
    kochPoint ε s i ∈ kochChainFinset ε s := mem_kochChainFinset_iff.mpr ⟨i, rfl⟩

private lemma initVertices_subset_kochChainFinset (ε : ℕ → ℝ) (s : ℕ) :
    ({mkPoint2 (-1) 0, mkPoint2 0 (-1), mkPoint2 1 0} : Finset Plane) ⊆ kochChainFinset ε s := by
  intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
  · rw [← kochPoint_leftEndpoint ε s]; exact kochPoint_mem_kochChainFinset ε s _
  · rcases Finset.mem_insert.mp hp' with rfl | hp''
    · rw [← kochPoint_midPoint ε s]; exact kochPoint_mem_kochChainFinset ε s _
    · rw [Finset.mem_singleton.mp hp'', ← kochPoint_rightEndpoint ε s]
      exact kochPoint_mem_kochChainFinset ε s _

/-- For every $s \ge 1$ and sufficiently flat schedule $\varepsilon$, the convex hull of $K_s$
equals the closed initial triangle with vertices $(-1, 0)$, $(0, -1)$, and $(1, 0)$. -/
theorem convexHull_kochChainFinset_eq {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) :
    convexHull ℝ (kochChainFinset ε s : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ ({mkPoint2 (-1) 0, mkPoint2 0 (-1), mkPoint2 1 0} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  let S₀ : Set Plane := {mkPoint2 (-1) 0, mkPoint2 0 (-1), mkPoint2 1 0}
  refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ S₀)) (convexHull_mono fun p hp ↦
    Finset.mem_coe.mpr (initVertices_subset_kochChainFinset ε s (by simpa [S₀] using hp)))
  intro p hp; obtain ⟨i, rfl⟩ := mem_kochChainFinset_iff.mp hp
  by_cases hL : i = leftEndpoint s
  · rw [hL, kochPoint_leftEndpoint]; exact subset_convexHull ℝ S₀ (by simp [S₀])
  · by_cases hM : i = midPoint s
    · rw [hM, kochPoint_midPoint]; exact subset_convexHull ℝ S₀ (by simp [S₀])
    · by_cases hR : i = rightEndpoint s
      · rw [hR, kochPoint_rightEndpoint]; exact subset_convexHull ℝ S₀ (by simp [S₀])
      · obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, hp_eq⟩ :=
          exists_pos_barycentric_of_inInitialTriangleInterior
            (inInitialTriangleInterior_kochPoint hs hflat hL hM hR)
        rw [← hp_eq]; have hconv := convex_convexHull ℝ S₀; have hw₂₃ : 0 < w₂ + w₃ := by linarith
        have hq := hconv (subset_convexHull ℝ S₀ (by simp [S₀] : mkPoint2 0 (-1) ∈ S₀))
          (subset_convexHull ℝ S₀ (by simp [S₀] : mkPoint2 1 0 ∈ S₀))
          (show 0 ≤ w₂ / (w₂ + w₃) by positivity) (show 0 ≤ w₃ / (w₂ + w₃) by positivity)
          (by field_simp)
        have hcomb := hconv (subset_convexHull ℝ S₀ (by simp [S₀] : mkPoint2 (-1) 0 ∈ S₀)) hq
          hw₁.le hw₂₃.le (by linarith)
        rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw₂₃.ne',
          mul_div_cancel₀ _ hw₂₃.ne', ← add_assoc] at hcomb

private lemma notMem_kochChainFinset_of_mem_openSegment_consecutive {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i i' : KochIndex s} (hi' : i'.1 = i.1 + 1) {z : Plane}
    (hz : z ∈ openSegment ℝ (kochPoint ε s i) (kochPoint ε s i')) : z ∉ kochChainFinset ε s := by
  intro hzK; obtain ⟨j, rfl⟩ := mem_kochChainFinset_iff.mp hzK
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hz; have hmono := strictMono_kochPoint_x hs hflat
  have hpq : kochPoint ε s i 0 < kochPoint ε s i' 0 := hmono (show i.1 < i'.1 by omega)
  have hz0 : kochPoint ε s j 0 = (1 - b) * kochPoint ε s i 0 + b * kochPoint ε s i' 0 := by
    rw [show 1 - b = a by linarith]; exact congrArg (fun p : Plane ↦ p 0) heq.symm
  have hij : i.1 < j.1 := hmono.lt_iff_lt.mp (by nlinarith : kochPoint ε s i 0 < kochPoint ε s j 0)
  have hji' : j.1 < i'.1 :=
    hmono.lt_iff_lt.mp (by nlinarith : kochPoint ε s j 0 < kochPoint ε s i' 0)
  omega

private lemma eq_pair_of_mem_openSegment_consecutive_of_mem_segment {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i i' : KochIndex s} (hi' : i'.1 = i.1 + 1) {u w z : Plane}
    (hu : u ∈ kochChainFinset ε s) (hw : w ∈ kochChainFinset ε s) (huw : u ≠ w)
    (hz_open : z ∈ openSegment ℝ (kochPoint ε s i) (kochPoint ε s i'))
    (hz_seg : z ∈ segment ℝ u w) :
    ({u, w} : Finset Plane) = {kochPoint ε s i, kochPoint ε s i'} := by
  have hz_notK := notMem_kochChainFinset_of_mem_openSegment_consecutive hs hflat hi' hz_open
  have hz_open_uw : z ∈ openSegment ℝ u w := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_seg
    refine ⟨a, b, lt_of_le_of_ne ha fun ha0 ↦ ?_, lt_of_le_of_ne hb fun hb0 ↦ ?_, hab, rfl⟩
    · subst ha0; rw [zero_add] at hab; subst hab
      rw [zero_smul, one_smul, zero_add] at hz_notK; exact hz_notK hw
    · subst hb0; rw [add_zero] at hab; subst hab
      rw [one_smul, zero_smul, add_zero] at hz_notK; exact hz_notK hu
  obtain ⟨a, rfl⟩ := mem_kochChainFinset_iff.mp hu; obtain ⟨b, rfl⟩ := mem_kochChainFinset_iff.mp hw
  rcases lt_or_gt_of_ne (fun h : a = b ↦ huw (congrArg _ h)) with hab | hba
  · by_contra hpair; exact Set.disjoint_left.mp (disjoint_openSegment_consecutive hs hflat hi' hab
      fun ⟨ha, hb⟩ ↦ hpair (by rw [ha, hb])) hz_open hz_open_uw
  · rw [openSegment_symm] at hz_open_uw
    have hpair : b = i ∧ a = i' := by
      by_contra hne; exact Set.disjoint_left.mp
        (disjoint_openSegment_consecutive hs hflat hi' hba hne) hz_open hz_open_uw
    rw [hpair.1, hpair.2, Finset.pair_comm]

private lemma eq_of_convexHull_eq_of_affineIndependent {s t : Finset Plane}
    (hs : AffineIndependent ℝ ((↑) : s → Plane)) (ht : AffineIndependent ℝ ((↑) : t → Plane))
    (heq : convexHull ℝ (s : Set Plane) = convexHull ℝ (t : Set Plane)) : s = t := by
  have hext : ∀ {u : Finset Plane}, AffineIndependent ℝ ((↑) : u → Plane) →
      (convexHull ℝ (u : Set Plane)).extremePoints ℝ = (u : Set Plane) := fun {u} hu ↦ by
    refine Subset.antisymm extremePoints_convexHull_subset fun x hx ↦ ?_
    rw [← isExtreme_singleton]; have him : ((↑) : u → Plane) '' ({⟨x, hx⟩} : Set u) = {x} := by simp
    have hr : Set.range ((↑) : u → Plane) = (u : Set Plane) := Subtype.range_coe
    simpa only [hr, him, convexHull_singleton] using hu.isExtreme_convexHull ({⟨x, hx⟩} : Set u)
  rw [← Finset.coe_inj, ← hext hs, ← hext ht, heq]

private noncomputable def affineBasisOfCardThree {V : Finset Plane}
    (hV_ind : AffineIndependent ℝ ((↑) : V → Plane)) (hcard : V.card = 3) : AffineBasis V ℝ Plane :=
  let _ : Fintype V := V.fintypeCoeSort
  ⟨Subtype.val, hV_ind, hV_ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by rw [Fintype.card_coe, hcard, finrank_euclideanSpace_fin])⟩

private lemma coe_affineBasisOfCardThree {V : Finset Plane}
    (hV_ind : AffineIndependent ℝ ((↑) : V → Plane)) (hcard : V.card = 3) :
    (affineBasisOfCardThree hV_ind hcard : V → Plane) = (↑) := rfl

private lemma mem_convexHull_subset_iff_coord {V t : Finset Plane} (b : AffineBasis V ℝ Plane)
    (hb : (b : V → Plane) = (↑)) (htV : t ⊆ V) (z : Plane) :
    z ∈ convexHull ℝ (t : Set Plane) ↔
      (∀ j : V, 0 ≤ b.coord j z) ∧ (∀ j : V, (j : Plane) ∉ t → b.coord j z = 0) := by
  let _ : Fintype V := V.fintypeCoeSort; constructor
  · intro hz; have hzV : z ∈ convexHull ℝ (Set.range b) := by
      rw [hb, Subtype.range_coe]; exact convexHull_mono (Finset.coe_subset.mpr htV) hz
    refine ⟨by rwa [b.convexHull_eq_nonneg_coord] at hzV, fun j hjt ↦ ?_⟩
    obtain ⟨w, _, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hz
    have hmap : b.coord j z = ∑ u ∈ t, w u * b.coord j u := by
      rw [← hw_eq, ← Finset.affineCombination_eq_linear_combination _ _ _ hw_sum,
        Finset.map_affineCombination _ _ _ hw_sum,
        Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]; rfl
    rw [hmap]; refine Finset.sum_eq_zero fun u hut ↦ ?_
    have hc0 : b.coord j (b ⟨u, htV hut⟩) = 0 := b.coord_apply_ne fun heq ↦ hjt (heq ▸ hut)
    rw [hb] at hc0; rw [hc0, mul_zero]
  · rintro ⟨hnn, hzero⟩; let S : Finset V := Finset.univ.filter fun j : V ↦ (j : Plane) ∈ t
    have houtS : ∀ j : V, j ∉ S → b.coord j z = 0 := fun j hjS ↦
      hzero j (fun hjt ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjt⟩))
    have hsumS : ∑ j ∈ S, b.coord j z = 1 := by
      rw [← b.sum_coord_apply_eq_one z]
      exact Finset.sum_subset (Finset.subset_univ S) fun j _ ↦ houtS j
    have hcombS : ∑ j ∈ S, b.coord j z • (j : Plane) = z := by
      have hcomb : ∑ j : V, b.coord j z • (j : Plane) = z := by
        simpa only [hb] using b.linear_combination_coord_eq_self z
      conv_rhs => rw [← hcomb]
      exact Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by rw [houtS j hjS, zero_smul]
    rw [← hcombS]
    exact (convex_convexHull ℝ (t : Set Plane)).sum_mem (fun j _ ↦ hnn j) hsumS fun j hjS ↦
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hjS).2)

/-- Every point-set triangulation of the Koch chain $K_s$ ($s \ge 1$) under a sufficiently flat
schedule contains the closed segment connecting any two consecutive points $p_i$ and $p_{i+1}$. -/
theorem segment_mem_of_isPointSetTriangulation_kochChainFinset {ε : ℕ → ℝ} {s : ℕ}
    (hs : 1 ≤ s) (hflat : IsSufficientlyFlat ε s) {𝔗 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (h𝔗 : IsPointSetTriangulation (kochChainFinset ε s) 𝔗) {i i' : KochIndex s}
    (hi' : i'.1 = i.1 + 1) : segment ℝ (kochPoint ε s i) (kochPoint ε s i') ∈ 𝔗 := by
  classical
  let K := kochChainFinset ε s; let p := kochPoint ε s i; let q := kochPoint ε s i'
  have hpK : p ∈ K := kochPoint_mem_kochChainFinset ε s i
  have hqK : q ∈ K := kochPoint_mem_kochChainFinset ε s i'
  let m : Plane := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hm_open : m ∈ openSegment ℝ p q := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm_notK := notMem_kochChainFinset_of_mem_openSegment_consecutive hs hflat hi' hm_open
  have hm_hull : m ∈ convexHull ℝ (K : Set Plane) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpK))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hqK)) (by norm_num) (by norm_num) (by norm_num)
  rw [← h𝔗.1.biUnion_eq, Set.mem_iUnion₂] at hm_hull; obtain ⟨Δ, hΔ, hmΔ⟩ := hm_hull
  obtain ⟨V, hV_ne, hV_ind, hΔ_eq⟩ := isClosedSimplex_iff.mp (h𝔗.1.isClosedSimplex hΔ)
  have hV_sub_K : ∀ v ∈ V, v ∈ K := fun v hv ↦
    h𝔗.2.2 v (h𝔗.1.face_mem hΔ (Set.singleton_nonempty v) (isSimplexFace_iff.mpr
      ⟨V, hV_ind, hΔ_eq, {v}, Finset.singleton_subset_iff.mpr hv,
        by rw [Finset.coe_singleton, convexHull_singleton]⟩))
  have hV_card_le : V.card ≤ 3 := by
    let _ : Fintype V := V.fintypeCoeSort; have _ : Nonempty V := hV_ne.to_subtype
    have hfr := hV_ind.finrank_vectorSpan_add_one
    have hle := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : V → Plane)))
    rw [Fintype.card_coe] at hfr; rw [finrank_euclideanSpace_fin] at hle; omega
  have hV_card_pos : 1 ≤ V.card := Finset.card_pos.mpr hV_ne
  rcases (by omega : V.card = 1 ∨ V.card = 2 ∨ V.card = 3) with hcard1 | hcard2 | hcard3
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
    rw [hΔ_eq, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hmΔ
    exact (hm_notK (hmΔ ▸ hV_sub_K v (Finset.mem_singleton_self v))).elim
  · obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard2
    have hseg : Δ = segment ℝ u w := by
      rw [hΔ_eq, Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
    have hpair := eq_pair_of_mem_openSegment_consecutive_of_mem_segment hs hflat hi'
      (hV_sub_K u (by simp)) (hV_sub_K w (by simp)) huw hm_open (hseg ▸ hmΔ)
    rwa [show Δ = segment ℝ p q by
      rw [hΔ_eq, hpair, Finset.coe_insert, Finset.coe_singleton, convexHull_pair]] at hΔ
  · by_cases hpqV : p ∈ V ∧ q ∈ V
    · have hsub : ({p, q} : Finset Plane) ⊆ V := fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hpqV.1)
          (fun hx' ↦ Finset.mem_singleton.mp hx' ▸ hpqV.2)
      exact h𝔗.1.face_mem hΔ ⟨p, left_mem_segment ℝ p q⟩
        (isSimplexFace_iff.mpr ⟨V, hV_ind, hΔ_eq, {p, q}, hsub,
          by rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]⟩)
    · exfalso
      obtain ⟨r, hrK, hr_notV, hr_pq⟩ : ∃ r : Plane, r ∈ K ∧ r ∉ V ∧ (r = p ∨ r = q) := by
        by_cases hpV : p ∈ V
        · exact ⟨q, hqK, fun hqV ↦ hpqV ⟨hpV, hqV⟩, Or.inr rfl⟩
        · exact ⟨p, hpK, hpV, Or.inl rfl⟩
      have hr_notΔ : r ∉ Δ := fun hrΔ ↦ by
        have hinter : ({r} : Set Plane) ∩ Δ = {r} :=
          Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hrΔ)
        obtain ⟨_, hface⟩ := h𝔗.1.inter_isSimplexFace (h𝔗.2.1 r hrK) hΔ ⟨r, rfl, hrΔ⟩
        rw [hinter] at hface
        obtain ⟨s', hs'_ind, hΔ_s', t, hts', hr_t⟩ := isSimplexFace_iff.mp hface
        have hs'V :=
          eq_of_convexHull_eq_of_affineIndependent hs'_ind hV_ind (hΔ_s'.symm.trans hΔ_eq)
        obtain ⟨x, hxt⟩ : (t : Set Plane).Nonempty := by
          rw [← convexHull_nonempty_iff (𝕜 := ℝ), ← hr_t]; exact Set.singleton_nonempty r
        have hxr : x = r := Set.mem_singleton_iff.mp (hr_t ▸ subset_convexHull ℝ _ hxt)
        exact hr_notV (hs'V ▸ hts' (hxr ▸ hxt))
      let b := affineBasisOfCardThree hV_ind hcard3; let _ : Fintype V := V.fintypeCoeSort
      have hb := coe_affineBasisOfCardThree hV_ind hcard3
      have hm_coord :=
        ((mem_convexHull_subset_iff_coord b hb Finset.Subset.rfl m).mp (hΔ_eq ▸ hmΔ)).1
      have hex_neg : ∃ j : V, b.coord j r < 0 := by
        by_contra! hge
        exact hr_notΔ (hΔ_eq ▸ (mem_convexHull_subset_iff_coord b hb Finset.Subset.rfl r).mpr
          ⟨hge, fun j hj ↦ (hj j.2).elim⟩)
      let NegJ : Finset V := Finset.univ.filter fun j : V ↦ b.coord j r < 0
      have hNegJ : NegJ.Nonempty :=
        let ⟨j, hj⟩ := hex_neg; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let ratio : V → ℝ := fun j ↦ b.coord j m / (b.coord j m - b.coord j r)
      obtain ⟨j_star, hj_star_mem, hj_star_min⟩ := Finset.exists_min_image NegJ ratio hNegJ
      have hj_star_neg : b.coord j_star r < 0 := (Finset.mem_filter.mp hj_star_mem).2
      let t_star : ℝ := ratio j_star; let z : Plane := AffineMap.lineMap m r t_star
      have hden_star : 0 < b.coord j_star m - b.coord j_star r := by linarith [hm_coord j_star]
      have ht_nonneg : 0 ≤ t_star := div_nonneg (hm_coord j_star) hden_star.le
      have ht_lt_one : t_star < 1 := (div_lt_one hden_star).mpr (by linarith)
      have hz_line : ∀ j : V, b.coord j z = (1 - t_star) * b.coord j m + t_star * b.coord j r :=
        fun j ↦ by
          change b.coord j (AffineMap.lineMap m r t_star) = _
          rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']; ring
      have hz_nn : ∀ j : V, 0 ≤ b.coord j z := fun j ↦ by
        rw [hz_line j]; by_cases hj : b.coord j r < 0
        · have hle := hj_star_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
          linarith [(le_div_iff₀ (by linarith [hm_coord j] : 0 < b.coord j m - b.coord j r)).mp hle]
        · push Not at hj; nlinarith [hm_coord j]
      have hz_zero : b.coord j_star z = 0 := by
        rw [hz_line j_star]; dsimp only [t_star, ratio]; field_simp [hden_star.ne']; ring
      have hz_erase : z ∈ convexHull ℝ ((V.erase j_star.1 : Finset _) : Set Plane) := by
        rw [mem_convexHull_subset_iff_coord b hb (Finset.erase_subset _ _)]
        refine ⟨hz_nn, fun j hj_not ↦ ?_⟩
        have hjeq : j = j_star := Subtype.ext (by
          by_contra hne; exact hj_not (Finset.mem_erase.mpr ⟨hne, j.2⟩))
        rw [hjeq, hz_zero]
      obtain ⟨u, w, huw, herase_eq⟩ := Finset.card_eq_two.mp (show (V.erase j_star.1).card = 2 by
        rw [Finset.card_erase_of_mem j_star.2, hcard3])
      have huV : u ∈ V := Finset.erase_subset _ _ (herase_eq.symm ▸ Finset.mem_insert_self u {w})
      have hwV : w ∈ V := Finset.erase_subset _ _
        (herase_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      have hz_seg : z ∈ segment ℝ u w := by
        rwa [herase_eq, Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hz_erase
      have hz_open : z ∈ openSegment ℝ p q := by
        have hz_eq : z = (1 - t_star) • ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) + t_star • r := by
          change AffineMap.lineMap m r t_star = _; rw [AffineMap.lineMap_apply_module]
        rcases hr_pq with rfl | rfl
        · refine ⟨(1 + t_star) / 2, (1 - t_star) / 2, by linarith, by linarith, by ring, ?_⟩
          rw [hz_eq]; module
        · refine ⟨(1 - t_star) / 2, (1 + t_star) / 2, by linarith, by linarith, by ring, ?_⟩
          rw [hz_eq]; module
      have hpair := eq_pair_of_mem_openSegment_consecutive_of_mem_segment hs hflat hi'
        (hV_sub_K u huV) (hV_sub_K w hwV) huw hz_open hz_seg
      have hr_uw : r ∈ ({u, w} : Finset Plane) := by
        rw [hpair]; rcases hr_pq with rfl | rfl <;> simp [p, q]
      exact (Finset.mem_insert.mp hr_uw).elim (fun h ↦ hr_notV (h ▸ huV))
        (fun hrw ↦ hr_notV (Finset.mem_singleton.mp hrw ▸ hwV))

/-! ### 3. Existence of finite point-set triangulations of $K_s$ -/

private lemma affineIndependent_of_subset_kochChainFinset {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {t : Finset Plane}
    (ht : ∀ x ∈ t, x ∈ kochChainFinset ε s) (hcard : t.card ≤ 3) :
    AffineIndependent ℝ ((↑) : t → Plane) := by
  classical
  rcases (by omega : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3) with hc0 | hc1 | hc2 | hc3
  · rw [Finset.card_eq_zero] at hc0; subst hc0; exact affineIndependent_of_subsingleton ℝ _
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1; exact affineIndependent_of_subsingleton ℝ _
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
    let e : Fin 2 ≃ ({a, b} : Finset Plane) :=
      (Finset.equivFinOfCardEq (Finset.card_pair hab)).symm
    rw [← affineIndependent_equiv e]
    have he01 : (e 0 : Plane) ≠ (e 1 : Plane) :=
      fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (e.injective (Subtype.ext h))
    have hpair : (Subtype.val ∘ e : Fin 2 → Plane) = ![(e 0 : Plane), (e 1 : Plane)] := by
      funext k; fin_cases k <;> rfl
    rw [hpair]; exact affineIndependent_of_ne ℝ he01
  · let e : Fin 3 ≃ t := (Finset.equivFinOfCardEq hc3).symm
    rw [← affineIndependent_equiv e,
      ← PaperLib.EuclideanSpace.orientationDet_ne_zero_iff_affineIndependent]
    choose idx hidx using fun k : Fin 3 ↦ mem_kochChainFinset_iff.mp (ht (e k).1 (e k).2)
    let emb : Fin 3 ↪ KochIndex s :=
      ⟨idx, fun k₁ k₂ h ↦ e.injective (Subtype.ext (by rw [← hidx k₁, ← hidx k₂, h]))⟩
    rw [show (Subtype.val ∘ e : Fin 3 → Plane) = kochPoint ε s ∘ emb from
      funext fun k ↦ (hidx k).symm]; exact orientationDet_kochPoint_ne_zero hs hflat emb

private lemma mem_convexHull_insert_iff_coord {s₀ t : Finset Plane} (b : AffineBasis s₀ ℝ Plane)
    (hb : (b : s₀ → Plane) = (↑)) (hts₀ : t ⊆ s₀) {x : Plane} (hx_not : x ∉ s₀) (z : Plane) :
    z ∈ convexHull ℝ ((insert x t : Finset _) : Set Plane) ↔
      ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ (∀ j : s₀, α * b.coord j x ≤ b.coord j z) ∧
        (∀ j : s₀, (j : Plane) ∉ t → b.coord j z = α * b.coord j x) := by
  classical
  let _ : Fintype s₀ := s₀.fintypeCoeSort; have hxt : x ∉ t := fun h ↦ hx_not (hts₀ h)
  constructor
  · intro hz; obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hz
    have hmap : ∀ j : s₀, b.coord j z = w x * b.coord j x + ∑ u ∈ t, w u * b.coord j u := fun j ↦ by
      rw [← hw_eq, ← Finset.affineCombination_eq_linear_combination _ _ _ hw_sum,
        Finset.map_affineCombination _ _ _ hw_sum,
        Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Finset.sum_insert hxt]; rfl
    have hwx_le : w x ≤ 1 := by
      rw [Finset.sum_insert hxt] at hw_sum
      linarith [Finset.sum_nonneg fun u hu ↦ hw_nn u (Finset.mem_insert_of_mem hu)]
    refine ⟨w x, hw_nn x (Finset.mem_insert_self x t), hwx_le, fun j ↦ ?_, fun j hjt ↦ ?_⟩
    · rw [hmap j]; linarith [Finset.sum_nonneg fun u hut ↦
        mul_nonneg (hw_nn u (Finset.mem_insert_of_mem hut))
          (((mem_convexHull_subset_iff_coord b hb Finset.Subset.rfl u).mp
            (subset_convexHull ℝ _ (hts₀ hut))).1 j)]
    · rw [hmap j]; have hsum0 : ∑ u ∈ t, w u * b.coord j u = 0 := Finset.sum_eq_zero fun u hut ↦ by
        have hc0 := b.coord_apply_ne (i := j) (j := ⟨u, hts₀ hut⟩) (fun h ↦ hjt (h ▸ hut))
        rw [hb] at hc0; rw [hc0, mul_zero]
      linarith
  · rintro ⟨α, hα0, _, hle, heq_out⟩
    let w' : Option s₀ → ℝ := fun o ↦ o.elim α (fun j ↦ b.coord j z - α * b.coord j x)
    let p' : Option s₀ → Plane := fun o ↦ o.elim x (fun j ↦ if (j : Plane) ∈ t then j.1 else x)
    have hw'_sum : ∑ o : Option s₀, w' o = 1 := by
      simp only [Fintype.sum_option, w', Option.elim_none, Option.elim_some,
        Finset.sum_sub_distrib, ← Finset.mul_sum, b.sum_coord_apply_eq_one]; ring
    have hp'_comb : ∑ o : Option s₀, w' o • p' o = z := by
      simp only [Fintype.sum_option, w', p', Option.elim_none, Option.elim_some]
      have hcongr : ∑ j : s₀, (b.coord j z - α * b.coord j x) •
          (if (j : Plane) ∈ t then (j : Plane) else x) =
          ∑ j : s₀, (b.coord j z - α * b.coord j x) • (j : Plane) :=
        Finset.sum_congr rfl fun j _ ↦ by
          split_ifs with hjt <;> [rfl; rw [heq_out j hjt, sub_self, zero_smul, zero_smul]]
      rw [hcongr]
      have hx_comb : ∑ j : s₀, b.coord j x • (j : Plane) = x := by
        simpa only [hb] using b.linear_combination_coord_eq_self x
      have hz_comb : ∑ j : s₀, b.coord j z • (j : Plane) = z := by
        simpa only [hb] using b.linear_combination_coord_eq_self z
      have hsmul_x : α • x = ∑ j : s₀, (α * b.coord j x) • (j : Plane) := by
        conv_lhs => rw [← hx_comb]
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul α (b.coord j x) _
      conv_rhs => rw [← hz_comb]
      rw [hsmul_x, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by module
    rw [← hp'_comb]; refine (convex_convexHull ℝ ((insert x t : Finset _) : Set Plane)).sum_mem
      (fun o _ ↦ ?_) hw'_sum (fun o _ ↦ ?_)
    · cases o with | none => exact hα0 | some j => exact sub_nonneg.mpr (hle j)
    · cases o with
      | none => exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self x t))
      | some j =>
        change (if (j : Plane) ∈ t then j.1 else x) ∈ _; split_ifs with hjt
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hjt))
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self x t))

private def IsKochFaceComplex (P : Finset Plane) (faces : Finset (Finset Plane)) : Prop :=
  (∀ f ∈ faces, f.Nonempty) ∧ (∀ f ∈ faces, f ⊆ P) ∧ (∀ f ∈ faces, f.card ≤ 3) ∧
    (∀ f ∈ faces, ∀ t ⊆ f, t.Nonempty → t ∈ faces) ∧
    (∀ v, ({v} : Finset Plane) ∈ faces ↔ v ∈ P) ∧
    (⋃ f ∈ faces, convexHull ℝ (f : Set Plane)) = convexHull ℝ (P : Set Plane) ∧
    ∀ f₁ ∈ faces, ∀ f₂ ∈ faces, convexHull ℝ (f₁ : Set Plane) ∩ convexHull ℝ (f₂ : Set Plane) ⊆
      convexHull ℝ ((f₁ ∩ f₂ : Finset _) : Set Plane)

private lemma IsKochFaceComplex.toFinitePointSetTriangulation {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {P : Finset Plane} (hPK : P ⊆ kochChainFinset ε s)
    {faces : Finset (Finset Plane)} (hC : IsKochFaceComplex P faces) :
    ∃ 𝔗 : Set (Set Plane), 𝔗.Finite ∧ IsPointSetTriangulation P 𝔗 := by
  classical
  rcases hC with ⟨hne_f, hsub_P, hcard_f, hdown, hsingle, hunion, hinter⟩
  let 𝔗 : Set (Set Plane) :=
    (fun f : Finset Plane ↦ convexHull ℝ (f : Set Plane)) '' (faces : Set _)
  have hfin : 𝔗.Finite := faces.finite_toSet.image _
  have hind : ∀ f ∈ faces, AffineIndependent ℝ ((↑) : f → Plane) := fun f hf ↦
    affineIndependent_of_subset_kochChainFinset hs hflat
      (fun x hx ↦ hPK (hsub_P f hf hx)) (hcard_f f hf)
  refine ⟨𝔗, hfin, ⟨isTriangulation_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · rintro Δ ⟨f, hf, rfl⟩; exact isClosedSimplex_iff.mpr ⟨f, hne_f f hf, hind f hf, rfl⟩
  · rw [Set.biUnion_image]; simpa only [Finset.mem_coe] using hunion
  · rintro Δ ⟨f, hf, rfl⟩ F hFne hface
    obtain ⟨s', hs'_ind, heq_s', t, hts', rfl⟩ := isSimplexFace_iff.mp hface
    have hs'f : s' = f := eq_of_convexHull_eq_of_affineIndependent hs'_ind (hind f hf) heq_s'.symm
    have htne : t.Nonempty := by rwa [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨t, hdown f hf t (hs'f ▸ hts') htne, rfl⟩
  · rintro Δ₁ ⟨f₁, hf₁, rfl⟩ Δ₂ ⟨f₂, hf₂, rfl⟩ _
    have hinter_eq : convexHull ℝ (f₁ : Set Plane) ∩ convexHull ℝ (f₂ : Set Plane) =
        convexHull ℝ ((f₁ ∩ f₂ : Finset _) : Set Plane) :=
      Subset.antisymm (hinter f₁ hf₁ f₂ hf₂)
        (subset_inter (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left))
          (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
    exact ⟨isSimplexFace_iff.mpr ⟨f₁, hind f₁ hf₁, rfl, f₁ ∩ f₂, Finset.inter_subset_left,
        hinter_eq⟩, isSimplexFace_iff.mpr ⟨f₂, hind f₂ hf₂, rfl, f₁ ∩ f₂,
        Finset.inter_subset_right, hinter_eq⟩⟩
  · have : Finite 𝔗 := hfin.to_subtype; exact locallyFinite_of_finite _
  · intro p hp; refine ⟨{p}, (hsingle p).mpr hp, ?_⟩
    dsimp only; rw [Finset.coe_singleton, convexHull_singleton]
  · rintro v ⟨f, hf, hvf⟩; dsimp only at hvf
    have hfv : f = {v} := eq_of_convexHull_eq_of_affineIndependent (hind f hf)
      (affineIndependent_of_subsingleton ℝ _)
      (by rw [hvf, Finset.coe_singleton, convexHull_singleton])
    exact (hsingle v).mp (hfv ▸ hf)

private lemma exists_initial_kochFaceComplex {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) :
    ∃ faces, IsKochFaceComplex {mkPoint2 (-1) 0, mkPoint2 0 (-1), mkPoint2 1 0} faces := by
  classical
  let P₀ : Finset Plane := {mkPoint2 (-1) 0, mkPoint2 0 (-1), mkPoint2 1 0}
  have hP₀_sub := initVertices_subset_kochChainFinset ε s
  have hcard3 : P₀.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · intro h; have := congrArg (fun q : Plane ↦ q 0) (Finset.mem_singleton.mp h); norm_num at this
    · intro h; rcases Finset.mem_insert.mp h with h1 | h2
      · have := congrArg (fun q : Plane ↦ q 0) h1; norm_num at this
      · have := congrArg (fun q : Plane ↦ q 0) (Finset.mem_singleton.mp h2); norm_num at this
  have hP₀_ind :=
    affineIndependent_of_subset_kochChainFinset hs hflat (fun x hx ↦ hP₀_sub hx) hcard3.le
  let b := affineBasisOfCardThree hP₀_ind hcard3
  have hb := coe_affineBasisOfCardThree hP₀_ind hcard3
  refine ⟨P₀.powerset.filter Finset.Nonempty, fun f hf ↦ (Finset.mem_filter.mp hf).2,
    fun f hf ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hf).1,
    fun f hf ↦
      (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hf).1)).trans hcard3.le,
    fun f hf t htf htne ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (htf.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hf).1)), htne⟩,
    fun v ↦ by simp [Finset.singleton_subset_iff, P₀], ?_, ?_⟩
  · refine Subset.antisymm (Set.iUnion₂_subset fun f hf ↦ convexHull_mono (Finset.coe_subset.mpr
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hf).1))) fun z hz ↦
      Set.mem_iUnion₂.mpr ⟨P₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
        Finset.card_pos.mp (by rw [hcard3]; decide)⟩, hz⟩
  · intro f₁ hf₁ f₂ hf₂ z ⟨hz₁, hz₂⟩
    have hf₁P := Finset.mem_powerset.mp (Finset.mem_filter.mp hf₁).1
    have hf₂P := Finset.mem_powerset.mp (Finset.mem_filter.mp hf₂).1
    obtain ⟨hnn, hz₁_out⟩ := (mem_convexHull_subset_iff_coord b hb hf₁P z).mp hz₁
    obtain ⟨_, hz₂_out⟩ := (mem_convexHull_subset_iff_coord b hb hf₂P z).mp hz₂
    refine (mem_convexHull_subset_iff_coord b hb (Finset.inter_subset_left.trans hf₁P) z).mpr
      ⟨hnn, fun j hj ↦ ?_⟩
    by_cases hj₁ : (j : Plane) ∈ f₁
    · exact hz₂_out j (fun hj₂ ↦ hj (Finset.mem_inter.mpr ⟨hj₁, hj₂⟩))
    · exact hz₁_out j hj₁

private lemma exists_insert_kochFaceComplex {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {P : Finset Plane} (hPK : P ⊆ kochChainFinset ε s)
    {faces : Finset (Finset Plane)} (hC : IsKochFaceComplex P faces) {x : Plane}
    (hxK : x ∈ kochChainFinset ε s) (hxP : x ∉ P) (hx_hull : x ∈ convexHull ℝ (P : Set Plane)) :
    ∃ faces', IsKochFaceComplex (insert x P) faces' := by
  classical
  rcases hC with ⟨hne_f, hsub_P, hcard_f, hdown, hsingle, hunion, hinter⟩
  have hx_not_le2 : ∀ f : Finset Plane, f ⊆ P → f.card ≤ 2 → x ∉ convexHull ℝ (f : Set Plane) := by
    intro f hfP hf_card hxf; have hxf_not : x ∉ f := fun h ↦ hxP (hfP h)
    have hind_f := affineIndependent_of_subset_kochChainFinset hs hflat
      (fun y hy ↦ hPK (hfP hy)) (hf_card.trans (by omega))
    have hind_ins := affineIndependent_of_subset_kochChainFinset hs hflat
      (fun y hy ↦ (Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ hxK) fun hyf ↦ hPK (hfP hyf))
      ((Finset.card_insert_le x f).trans (by omega))
    have heq_hull : convexHull ℝ ((insert x f : Finset _) : Set Plane) =
        convexHull ℝ (f : Set Plane) :=
      Subset.antisymm (convexHull_min (fun y hy ↦ (Finset.mem_insert.mp hy).elim
          (fun h ↦ h ▸ hxf) fun hyf ↦ subset_convexHull ℝ _ hyf) (convex_convexHull ℝ _))
        (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert x f)))
    exact hxf_not (eq_of_convexHull_eq_of_affineIndependent hind_ins hind_f heq_hull ▸
      Finset.mem_insert_self x f)
  obtain ⟨s₀, hs₀_mem, hxs₀⟩ := Set.mem_iUnion₂.mp (hunion.symm ▸ hx_hull)
  have hs₀_sub : s₀ ⊆ P := hsub_P s₀ hs₀_mem; have hxs₀_not : x ∉ s₀ := fun h ↦ hxP (hs₀_sub h)
  have hs₀_card : s₀.card = 3 := by
    have hle := hcard_f s₀ hs₀_mem; by_contra hne; exact hx_not_le2 s₀ hs₀_sub (by omega) hxs₀
  have hs₀_ind :=
    affineIndependent_of_subset_kochChainFinset hs hflat (fun y hy ↦ hPK (hs₀_sub hy)) hs₀_card.le
  let b := affineBasisOfCardThree hs₀_ind hs₀_card; let _ : Fintype s₀ := s₀.fintypeCoeSort
  have hb := coe_affineBasisOfCardThree hs₀_ind hs₀_card
  have hx_pos : ∀ j : s₀, 0 < b.coord j x := fun j ↦ by
    have hnn := ((mem_convexHull_subset_iff_coord b hb Finset.Subset.rfl x).mp hxs₀).1
    refine lt_of_le_of_ne (hnn j) fun h0 ↦ ?_
    refine hx_not_le2 (s₀.erase j.1) ((Finset.erase_subset _ _).trans hs₀_sub)
      (by rw [Finset.card_erase_of_mem j.2, hs₀_card])
      ((mem_convexHull_subset_iff_coord b hb (Finset.erase_subset _ _) x).mpr ⟨hnn, fun k hk ↦ ?_⟩)
    have hkj : k = j := Subtype.ext (by by_contra hne; exact hk (Finset.mem_erase.mpr ⟨hne, k.2⟩))
    rw [hkj, ← h0]
  let starFaces := (s₀.powerset.filter fun t ↦ t.card ≤ 2).image (insert x)
  have hstar_sub_s₀ : ∀ t ⊆ s₀,
      convexHull ℝ ((insert x t : Finset _) : Set Plane) ⊆ convexHull ℝ (s₀ : Set Plane) :=
    fun t hts₀ ↦ convexHull_min (fun y hy ↦ (Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ hxs₀)
      (fun hyt ↦ subset_convexHull ℝ _ (hts₀ hyt))) (convex_convexHull ℝ _)
  have hinter_old_star : ∀ f ∈ faces.erase s₀, ∀ t ⊆ s₀, t.card ≤ 2 →
      convexHull ℝ (f : Set Plane) ∩ convexHull ℝ ((insert x t : Finset _) : Set Plane) ⊆
        convexHull ℝ ((f ∩ insert x t : Finset _) : Set Plane) := by
    intro f hfold t hts₀ _ z ⟨hz₁, hz₂⟩
    have hz_fs₀ :=
      hinter f (Finset.erase_subset _ _ hfold) s₀ hs₀_mem ⟨hz₁, hstar_sub_s₀ t hts₀ hz₂⟩
    have hfs₀_card : (f ∩ s₀).card ≤ 2 := by
      by_contra hgt; have hle_f := hcard_f f (Finset.erase_subset _ _ hfold)
      have heq₁ : f ∩ s₀ = f := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have heq₂ : f ∩ s₀ = s₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact (Finset.mem_erase.mp hfold).1 (heq₁.symm.trans heq₂)
    obtain ⟨hnn₁, hout₁⟩ :=
      (mem_convexHull_subset_iff_coord b hb Finset.inter_subset_right z).mp hz_fs₀
    obtain ⟨α, _, _, hle₂, hout₂⟩ := (mem_convexHull_insert_iff_coord b hb hts₀ hxs₀_not z).mp hz₂
    obtain ⟨u₀, hu₀⟩ : (s₀ \ (f ∩ s₀)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega
    let j₀ : s₀ := ⟨u₀, (Finset.mem_sdiff.mp hu₀).1⟩
    have hα0 : α = 0 := by
      have h1 := hle₂ j₀; rw [hout₁ j₀ (Finset.mem_sdiff.mp hu₀).2] at h1; nlinarith [hx_pos j₀]
    have hsub_fin : (f ∩ s₀) ∩ t ⊆ f ∩ insert x t := fun y hy ↦
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1,
        Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩
    refine convexHull_mono (Finset.coe_subset.mpr hsub_fin) ((mem_convexHull_subset_iff_coord b hb
      (Finset.inter_subset_left.trans Finset.inter_subset_right) z).mpr ⟨hnn₁, fun j hj ↦ ?_⟩)
    by_cases hj₁ : (j : Plane) ∈ f ∩ s₀
    · rw [hout₂ j (fun h₂ ↦ hj (Finset.mem_inter.mpr ⟨hj₁, h₂⟩)), hα0, zero_mul]
    · exact hout₁ j hj₁
  refine ⟨faces.erase s₀ ∪ starFaces, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun f hf ↦ (Finset.mem_union.mp hf).elim (fun h ↦ hne_f f (Finset.erase_subset _ _ h))
      fun h ↦ let ⟨t, _, hEq⟩ := Finset.mem_image.mp h; hEq ▸ Finset.insert_nonempty x t
  · intro f hf; rcases Finset.mem_union.mp hf with hfold | hfstar
    · exact (hsub_P f (Finset.erase_subset _ _ hfold)).trans (Finset.subset_insert x P)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hfstar
      exact Finset.insert_subset_insert x
        ((Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1).trans hs₀_sub)
  · intro f hf; rcases Finset.mem_union.mp hf with hfold | hfstar
    · exact hcard_f f (Finset.erase_subset _ _ hfold)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hfstar
      have htc := (Finset.mem_filter.mp ht).2; exact (Finset.card_insert_le x t).trans (by omega)
  · intro f hf t htf htne; rcases Finset.mem_union.mp hf with hfold | hfstar
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨fun hts₀ ↦ ?_,
        hdown f (Finset.erase_subset _ _ hfold) t htf htne⟩))
      subst hts₀; have hle := hcard_f f (Finset.erase_subset _ _ hfold)
      exact (Finset.mem_erase.mp hfold).1 (Finset.eq_of_subset_of_card_le htf (by omega)).symm
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hfstar
      have hus₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
      have huc := (Finset.mem_filter.mp hu).2; by_cases hxt : x ∈ t
      · have hsub : t.erase x ⊆ u := fun y hy ↦
          (Finset.mem_insert.mp (htf (Finset.erase_subset _ _ hy))).resolve_left
            (Finset.mem_erase.mp hy).1
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨t.erase x, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hsub.trans hus₀), (Finset.card_le_card hsub).trans huc⟩,
          Finset.insert_erase hxt⟩))
      · have htu : t ⊆ u := fun y hy ↦
          (Finset.mem_insert.mp (htf hy)).resolve_left fun hyx ↦ hxt (hyx ▸ hy)
        have htc : t.card ≤ 2 := (Finset.card_le_card htu).trans huc
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr
          ⟨fun h_eq ↦ by subst h_eq; omega, hdown s₀ hs₀_mem t (htu.trans hus₀) htne⟩))
  · intro v; simp only [Finset.mem_union, Finset.mem_erase, hsingle, Finset.mem_insert]
    refine ⟨fun h ↦ h.elim (fun ⟨_, hvP⟩ ↦ Or.inr hvP) fun hfstar ↦ ?_, fun h ↦ h.elim ?_ ?_⟩
    · obtain ⟨t, _, htv⟩ := Finset.mem_image.mp hfstar
      exact Or.inl (Finset.mem_singleton.mp (htv ▸ Finset.mem_insert_self x t)).symm
    · rintro rfl; exact Or.inr (Finset.mem_image.mpr ⟨∅, by simp, rfl⟩)
    · intro hvP; exact Or.inl ⟨fun heq ↦ by have := heq ▸ Finset.card_singleton v; omega, hvP⟩
  · have hP_ins :
        convexHull ℝ ((insert x P : Finset _) : Set Plane) = convexHull ℝ (P : Set Plane) :=
      Subset.antisymm (convexHull_min (fun y hy ↦ (Finset.mem_insert.mp hy).elim
          (fun h ↦ h ▸ hx_hull) (fun hyP ↦ subset_convexHull ℝ _ hyP)) (convex_convexHull ℝ _))
        (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert x P)))
    rw [hP_ins, ← hunion]
    refine Subset.antisymm (Set.iUnion₂_subset fun f hf ↦ ?_) (Set.iUnion₂_subset fun f hf ↦ ?_)
    · rcases Finset.mem_union.mp hf with hfold | hfstar
      · exact fun z hz ↦ Set.mem_iUnion₂.mpr ⟨f, Finset.erase_subset _ _ hfold, hz⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hfstar
        exact fun z hz ↦ Set.mem_iUnion₂.mpr ⟨s₀, hs₀_mem,
          hstar_sub_s₀ t (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1) hz⟩
    · by_cases hfs₀ : f = s₀
      · intro z hz; rw [hfs₀] at hz; have _ : Nonempty s₀ := (hne_f s₀ hs₀_mem).to_subtype
        have hz_nn := ((mem_convexHull_subset_iff_coord b hb Finset.Subset.rfl z).mp hz).1
        obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ
          (fun j : s₀ ↦ b.coord j z / b.coord j x) Finset.univ_nonempty
        let α := b.coord j₀ z / b.coord j₀ x
        have hle_j : ∀ j : s₀, α * b.coord j x ≤ b.coord j z := fun j ↦
          (le_div_iff₀ (hx_pos j)).mp (hj₀_min j (Finset.mem_univ j))
        have hα1 : α ≤ 1 := by
          have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hle_j j
          rwa [← Finset.mul_sum, b.sum_coord_apply_eq_one x, b.sum_coord_apply_eq_one z, mul_one]
            at hsum_le
        let t₀ := s₀.erase j₀.1
        have hf_mem : insert x t₀ ∈ faces.erase s₀ ∪ starFaces :=
          Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨t₀, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _),
              by dsimp only [t₀]; rw [Finset.card_erase_of_mem j₀.2, hs₀_card]⟩, rfl⟩))
        refine Set.mem_iUnion₂.mpr ⟨insert x t₀, hf_mem,
          (mem_convexHull_insert_iff_coord b hb (Finset.erase_subset _ _) hxs₀_not z).mpr
            ⟨α, div_nonneg (hz_nn j₀) (hx_pos j₀).le, hα1, hle_j, fun j hjt₀ ↦ ?_⟩⟩
        have hjj₀ : j = j₀ := Subtype.ext (by
          by_contra hne; exact hjt₀ (Finset.mem_erase.mpr ⟨hne, j.2⟩))
        rw [hjj₀]; exact (div_mul_cancel₀ _ (hx_pos j₀).ne').symm
      · exact fun z hz ↦ Set.mem_iUnion₂.mpr
          ⟨f, Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hfs₀, hf⟩)), hz⟩
  · intro f₁ hf₁ f₂ hf₂; rcases Finset.mem_union.mp hf₁ with hfold₁ | hfstar₁
    · rcases Finset.mem_union.mp hf₂ with hfold₂ | hfstar₂
      · exact hinter f₁ (Finset.erase_subset _ _ hfold₁) f₂ (Finset.erase_subset _ _ hfold₂)
      · obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hfstar₂
        exact hinter_old_star f₁ hfold₁ t₂
          (Finset.mem_powerset.mp (Finset.mem_filter.mp ht₂).1) (Finset.mem_filter.mp ht₂).2
    · rcases Finset.mem_union.mp hf₂ with hfold₂ | hfstar₂
      · obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hfstar₁; intro z ⟨hz₁, hz₂⟩
        simpa only [Finset.inter_comm] using hinter_old_star f₂ hfold₂ t₁
          (Finset.mem_powerset.mp (Finset.mem_filter.mp ht₁).1) (Finset.mem_filter.mp ht₁).2
          ⟨hz₂, hz₁⟩
      · obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hfstar₁
        obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hfstar₂
        have ht₁s₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp ht₁).1
        have ht₁c := (Finset.mem_filter.mp ht₁).2; have ht₂c := (Finset.mem_filter.mp ht₂).2
        have ht₂s₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp ht₂).1
        intro z ⟨hz₁, hz₂⟩
        obtain ⟨α₁, hα₁0, hα₁1, hle₁, hout₁⟩ :=
          (mem_convexHull_insert_iff_coord b hb ht₁s₀ hxs₀_not z).mp hz₁
        obtain ⟨α₂, _, _, hle₂, hout₂⟩ :=
          (mem_convexHull_insert_iff_coord b hb ht₂s₀ hxs₀_not z).mp hz₂
        obtain ⟨u₁, hu₁⟩ : (s₀ \ t₁).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset ht₁s₀]; omega
        obtain ⟨u₂, hu₂⟩ : (s₀ \ t₂).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset ht₂s₀]; omega
        let j₁ : s₀ := ⟨u₁, (Finset.mem_sdiff.mp hu₁).1⟩
        let j₂ : s₀ := ⟨u₂, (Finset.mem_sdiff.mp hu₂).1⟩
        have hα₂_le : α₂ ≤ α₁ := by
          have h1 := hle₂ j₁; rw [hout₁ j₁ (Finset.mem_sdiff.mp hu₁).2] at h1; nlinarith [hx_pos j₁]
        have hα₁_le : α₁ ≤ α₂ := by
          have h2 := hle₁ j₂; rw [hout₂ j₂ (Finset.mem_sdiff.mp hu₂).2] at h2; nlinarith [hx_pos j₂]
        have hα_eq : α₁ = α₂ := le_antisymm hα₁_le hα₂_le
        have hinter_ins : insert x t₁ ∩ insert x t₂ = insert x (t₁ ∩ t₂) := by
          ext y; simp [or_and_left]
        rw [hinter_ins, mem_convexHull_insert_iff_coord b hb
          (Finset.inter_subset_left.trans ht₁s₀) hxs₀_not]
        refine ⟨α₁, hα₁0, hα₁1, hle₁, fun j hj ↦ ?_⟩; by_cases hj₁ : (j : Plane) ∈ t₁
        · rw [hout₂ j (fun h₂ ↦ hj (Finset.mem_inter.mpr ⟨hj₁, h₂⟩)), ← hα_eq]
        · exact hout₁ j hj₁

/-- Every Koch chain $K_s$ ($s \ge 1$) under any sufficiently flat schedule admits a finite
point-set triangulation. -/
theorem exists_finite_pointSetTriangulation_kochChainFinset {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) :
    ∃ 𝔗 : Set (Set (EuclideanSpace ℝ (Fin 2))),
      𝔗.Finite ∧ IsPointSetTriangulation (kochChainFinset ε s) 𝔗 := by
  classical
  let P₀ : Finset Plane := {mkPoint2 (-1) 0, mkPoint2 0 (-1), mkPoint2 1 0}
  have hP₀_sub := initVertices_subset_kochChainFinset ε s
  let R : Finset Plane := kochChainFinset ε s \ P₀
  have hstep : ∀ A : Finset Plane, A ⊆ R → ∃ faces, IsKochFaceComplex (A ∪ P₀) faces := by
    intro A; induction A using Finset.induction_on with
    | empty => intro _; rw [Finset.empty_union]; exact exists_initial_kochFaceComplex hs hflat
    | @insert x B hxB ih =>
      intro hAB; have hBR : B ⊆ R := (Finset.subset_insert x B).trans hAB
      obtain ⟨faces_B, hCB⟩ := ih hBR; have hxR : x ∈ R := hAB (Finset.mem_insert_self x B)
      have hxK : x ∈ kochChainFinset ε s := (Finset.mem_sdiff.mp hxR).1
      have hx_not_BP₀ : x ∉ B ∪ P₀ := fun h ↦
        (Finset.mem_union.mp h).elim hxB (Finset.mem_sdiff.mp hxR).2
      have hBP₀_sub : B ∪ P₀ ⊆ kochChainFinset ε s :=
        Finset.union_subset (hBR.trans Finset.sdiff_subset) hP₀_sub
      have hx_hull : x ∈ convexHull ℝ ((B ∪ P₀ : Finset _) : Set Plane) := by
        have h1 := subset_convexHull ℝ (kochChainFinset ε s : Set Plane) hxK
        rw [convexHull_kochChainFinset_eq hs hflat] at h1
        exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right)
          (by simpa [P₀] using h1)
      rw [Finset.insert_union]
      exact exists_insert_kochFaceComplex hs hflat hBP₀_sub hCB hxK hx_not_BP₀ hx_hull
  obtain ⟨faces_all, hCall⟩ := hstep R Finset.Subset.rfl
  rw [Finset.sdiff_union_of_subset hP₀_sub] at hCall
  exact hCall.toFinitePointSetTriangulation hs hflat Finset.Subset.rfl

/-- At base iteration $s = 1$, `kochChainFinset ε 1` admits a finite point-set triangulation. -/
theorem exists_finite_pointSetTriangulation_kochChainFinset_one (ε : ℕ → ℝ) :
    ∃ 𝔗 : Set (Set (EuclideanSpace ℝ (Fin 2))),
      𝔗.Finite ∧ IsPointSetTriangulation (kochChainFinset ε 1) 𝔗 :=
  exists_finite_pointSetTriangulation_kochChainFinset le_rfl (fun _ hr1 hr2 ↦ by omega)

end Papers.arxiv_2302_14125
