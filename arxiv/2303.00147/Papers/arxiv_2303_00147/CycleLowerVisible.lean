module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PathRadial
public import Papers.arxiv_2303_00147.PathLower
public import Papers.arxiv_2303_00147.BridgeGeometry

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Visible-Vertex Path Lower Bounds for Polygonalizations (Section 4.2)

Formalizes Section 4.2 of David Eppstein's *"Non-crossing Hamiltonian Paths and Cycles in
Output-Polynomial Time"*:

* Horizontal reflection symmetry `reflX` preserving non-crossing paths, convex hulls, and swapping
  the two halves `(A, B)` of a balanced separating line.
* Lemma `lem:distinct-paths` (`choose_le_card_visibleVertexPaths_generalPosition`): a set of `n ≥ 2`
  points in general position with hull vertex `p` has at least `Nat.choose (n - 1) ((n - 1) / 2)`
  distinct maximal visible-vertex paths starting at other hull vertices and ending at `p`.
* Lemma `lem:nongen` (`exists_exp_hamPaths_endpoints_of_few_collinear`): any planar point set `S`
  with at most `|S| / 6` points on any line and hull vertex `p` has singly exponentially many
  non-crossing Hamiltonian paths starting at other hull vertices and ending at `p`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Horizontal Reflection Symmetry `reflX` -/

/-- Horizontal reflection `(x, y) ↦ (-x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def reflX (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -(z 0) else z 1)

/-- Coordinate formulas for `reflX`. -/
theorem reflX_zero (z : EuclideanSpace ℝ (Fin 2)) : reflX z 0 = -(z 0) := by
  unfold reflX; simp

/-- Second coordinate formula for `reflX`. -/
theorem reflX_one (z : EuclideanSpace ℝ (Fin 2)) : reflX z 1 = z 1 := by
  unfold reflX; simp

/-- `reflX` is an involution. -/
theorem reflX_involutive : Function.Involutive reflX := by
  intro z; exact eq_of_coord_eq (by simp [reflX_zero]) (by simp [reflX_one])

/-- `reflX` is injective. -/
theorem reflX_injective : Function.Injective reflX := reflX_involutive.injective

/-- `reflX` is linear (preserves affine combinations). -/
theorem reflX_combo (t₁ t₂ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    reflX (t₁ • x + t₂ • y) = t₁ • reflX x + t₂ • reflX y := by
  refine eq_of_coord_eq ?_ ?_
  · simp only [reflX_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [reflX_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- `reflX` negates `orient2D`. -/
theorem orient2D_reflX (u v w : EuclideanSpace ℝ (Fin 2)) :
    orient2D (reflX u) (reflX v) (reflX w) = -orient2D u v w := by
  rw [orient2D_eq, orient2D_eq, reflX_zero, reflX_zero, reflX_zero, reflX_one, reflX_one, reflX_one]
  ring

/-- `reflX` preserves `lineProj`. -/
theorem lineProj_reflX (a b z : EuclideanSpace ℝ (Fin 2)) :
    lineProj (reflX a) (reflX b) (reflX z) = lineProj a b z := by
  rw [lineProj_eq, lineProj_eq, reflX_zero, reflX_zero, reflX_zero, reflX_one, reflX_one, reflX_one]
  ring

/-- `reflX` preserves `openSegment`. -/
theorem mem_openSegment_reflX_iff {x y z : EuclideanSpace ℝ (Fin 2)} :
    reflX z ∈ openSegment ℝ (reflX x) (reflX y) ↔ z ∈ openSegment ℝ x y := by
  constructor
  · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, heq⟩
    refine ⟨t₁, t₂, ht₁, ht₂, hsum, ?_⟩
    apply reflX_injective; rw [reflX_combo, heq]
  · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    exact ⟨t₁, t₂, ht₁, ht₂, hsum, (reflX_combo t₁ t₂ x y).symm⟩

/-- `reflX` preserves `segment`. -/
theorem mem_segment_reflX_iff {x y z : EuclideanSpace ℝ (Fin 2)} :
    reflX z ∈ segment ℝ (reflX x) (reflX y) ↔ z ∈ segment ℝ x y := by
  constructor
  · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, heq⟩
    refine ⟨t₁, t₂, ht₁, ht₂, hsum, ?_⟩
    apply reflX_injective; rw [reflX_combo, heq]
  · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    exact ⟨t₁, t₂, ht₁, ht₂, hsum, (reflX_combo t₁ t₂ x y).symm⟩

/-- `reflX` preserves `SegmentsNoncrossing`. -/
theorem segmentsNoncrossing_reflX {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing a b c d) :
    SegmentsNoncrossing (reflX a) (reflX b) (reflX c) (reflX d) := by
  rw [segmentsNoncrossing_iff] at h ⊢
  intro z ⟨hz1, hz2⟩
  have h1 : reflX z ∈ segment ℝ a b := by
    rw [← mem_segment_reflX_iff, reflX_involutive z]; exact hz1
  have h2 : reflX z ∈ segment ℝ c d := by
    rw [← mem_segment_reflX_iff, reflX_involutive z]; exact hz2
  have hmem := h ⟨h1, h2⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  rcases hmem with ⟨ha | hb, hc | hd⟩
  · exact ⟨Or.inl (by rw [← reflX_involutive z, ha]), Or.inl (by rw [← reflX_involutive z, hc])⟩
  · exact ⟨Or.inl (by rw [← reflX_involutive z, ha]), Or.inr (by rw [← reflX_involutive z, hd])⟩
  · exact ⟨Or.inr (by rw [← reflX_involutive z, hb]), Or.inl (by rw [← reflX_involutive z, hc])⟩
  · exact ⟨Or.inr (by rw [← reflX_involutive z, hb]), Or.inr (by rw [← reflX_involutive z, hd])⟩

/-- `reflX` preserves `IsNoncrossingPathSeq`. -/
theorem isNoncrossingPathSeq_map_reflX {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (h : IsNoncrossingPathSeq S l) :
    IsNoncrossingPathSeq (S.image reflX) (l.map reflX) := by
  rcases isNoncrossingPathSeq_iff.mp h with ⟨hnd, hmem, hopen, hnc⟩
  rw [isNoncrossingPathSeq_iff]
  refine ⟨hnd.map reflX_injective, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Finset.mem_image_of_mem reflX (hmem y hy)
  · intro i hi
    rw [List.length_map] at hi
    rw [List.getElem_map, List.getElem_map, Set.disjoint_left]
    intro z hz hzS
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzS)
    exact Set.disjoint_left.mp (hopen i hi) (mem_openSegment_reflX_iff.mp hz)
      (Finset.mem_coe.mpr hyS)
  · intro i j hi hj hij
    rw [List.length_map] at hi hj
    rw [List.getElem_map, List.getElem_map, List.getElem_map, List.getElem_map]
    exact segmentsNoncrossing_reflX (hnc i j hi hj hij)

/-- `reflX` preserves `IsHamiltonianPathSeq`. -/
theorem isHamiltonianPathSeq_map_reflX {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (h : IsHamiltonianPathSeq S l) :
    IsHamiltonianPathSeq (S.image reflX) (l.map reflX) := by
  rcases isHamiltonianPathSeq_iff.mp h with ⟨hne, hnc, hlen⟩
  rw [isHamiltonianPathSeq_iff]
  exact ⟨by simpa using hne, isNoncrossingPathSeq_map_reflX hnc,
    by rw [List.length_map, Finset.card_image_of_injective _ reflX_injective, hlen]⟩

/-- `reflX` maps `convexHull ℝ S` to `convexHull ℝ (S.image reflX)`. -/
theorem mem_convexHull_image_reflX_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} :
    reflX z ∈ convexHull ℝ ((S.image reflX : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ↔
      z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hfwd : ∀ (T : Finset (EuclideanSpace ℝ (Fin 2))) (w : EuclideanSpace ℝ (Fin 2)),
      w ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
      reflX w ∈ convexHull ℝ ((T.image reflX : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro T w hw
    have hconv : Convex ℝ {u : EuclideanSpace ℝ (Fin 2) | reflX u ∈ convexHull ℝ
        ((T.image reflX : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))} := by
      intro x hx y hy a b ha hb hsum
      change reflX (a • x + b • y) ∈ convexHull ℝ
        ((T.image reflX : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))
      rw [reflX_combo]
      exact convex_convexHull ℝ _ hx hy ha hb hsum
    have hsub : (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {u : EuclideanSpace ℝ (Fin 2) | reflX u ∈ convexHull ℝ
          ((T.image reflX : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))} :=
      fun x hx ↦ subset_convexHull ℝ
        ((T.image reflX : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem reflX (Finset.mem_coe.mp hx)))
    exact convexHull_min hsub hconv hw
  refine ⟨fun h ↦ ?_, hfwd S z⟩
  have h2 := hfwd (S.image reflX) (reflX z) h
  have hinv : (S.image reflX).image reflX = S := by
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [reflX_involutive]
    · intro hx; exact ⟨reflX x, ⟨x, hx, rfl⟩, reflX_involutive x⟩
  rw [reflX_involutive, hinv] at h2; exact h2

/-- `reflX` maps `hullVertices S` onto `hullVertices (S.image reflX)`. -/
theorem mem_hullVertices_image_reflX_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)} :
    reflX v ∈ hullVertices (S.image reflX) ↔ v ∈ hullVertices S := by
  rw [mem_hullVertices_iff, mem_hullVertices_iff]
  constructor
  · rintro ⟨hv, hmem, hext⟩
    refine ⟨?_, mem_convexHull_image_reflX_iff.mp hmem, fun x hx y hy hv_open ↦ ?_⟩
    · obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp hv
      exact (reflX_injective hweq) ▸ hw
    · have := hext (mem_convexHull_image_reflX_iff.mpr hx) (mem_convexHull_image_reflX_iff.mpr hy)
        (mem_openSegment_reflX_iff.mpr hv_open)
      exact reflX_injective this
  · rintro ⟨hv, hmem, hext⟩
    refine ⟨Finset.mem_image_of_mem reflX hv, mem_convexHull_image_reflX_iff.mpr hmem,
      fun x hx y hy hv_open ↦ ?_⟩
    have hx' : reflX x ∈ convexHull ℝ (S : Set _) := by
      rw [← mem_convexHull_image_reflX_iff, reflX_involutive]; exact hx
    have hy' : reflX y ∈ convexHull ℝ (S : Set _) := by
      rw [← mem_convexHull_image_reflX_iff, reflX_involutive]; exact hy
    have hop' : v ∈ openSegment ℝ (reflX x) (reflX y) := by
      rw [← mem_openSegment_reflX_iff, reflX_involutive, reflX_involutive]; exact hv_open
    have := hext hx' hy' hop'
    rw [← reflX_involutive x, this]

/-- Dual supporting direction under `reflX`: preserves `orient2D p b` and negates `cutFunc`. -/
def reflDir (p b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  reflX ((2 : ℝ) • p - b)

/-- `reflX` with `reflDir p b` preserves `orient2D p b`. -/
theorem orient2D_reflX_reflDir (p b w : EuclideanSpace ℝ (Fin 2)) :
    orient2D (reflX p) (reflDir p b) (reflX w) = orient2D p b w := by
  rw [reflDir, orient2D_eq, orient2D_eq, reflX_zero, reflX_zero, reflX_zero,
    reflX_one, reflX_one, reflX_one]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- `reflX` with `reflDir p b` negates `lineProj p b`. -/
theorem lineProj_reflX_reflDir (p b w : EuclideanSpace ℝ (Fin 2)) :
    lineProj (reflX p) (reflDir p b) (reflX w) = -lineProj p b w := by
  rw [reflDir, lineProj_eq, lineProj_eq, reflX_zero, reflX_zero, reflX_zero,
    reflX_one, reflX_one, reflX_one]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- `reflX` with `reflDir p b` and `-s` negates `cutFunc p b p s`. -/
theorem cutFunc_reflX_reflDir (p b w : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    cutFunc (reflX p) (reflDir p b) (reflX p) (-s) (reflX w) = -cutFunc p b p s w := by
  rw [cutFunc_eq, cutFunc_eq, lineProj_reflX_reflDir, lineProj_reflX_reflDir,
    orient2D_reflX_reflDir]
  ring

/-- `reflX` with `reflDir p b` and `-s` preserves `bridgeHeight` while swapping endpoints. -/
theorem bridgeHeight_reflX_reflDir (p b u v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    bridgeHeight (reflX p) (reflDir p b) (-s) (reflX v) (reflX u) = bridgeHeight p b s u v := by
  rw [bridgeHeight_eq, bridgeHeight_eq, cutFunc_reflX_reflDir, cutFunc_reflX_reflDir,
    orient2D_reflX_reflDir, orient2D_reflX_reflDir]
  have h1 : -cutFunc p b p s u * orient2D p b v - -cutFunc p b p s v * orient2D p b u =
      cutFunc p b p s v * orient2D p b u - cutFunc p b p s u * orient2D p b v := by ring
  have h2 : -cutFunc p b p s u - -cutFunc p b p s v =
      cutFunc p b p s v - cutFunc p b p s u := by ring
  rw [h1, h2]

/-! ### 2. Binary Sequences and Lemma `lem:distinct-paths` (General Position) -/

/-- All binary lists with `a` `false` entries and `b` `true` entries. -/
def bitSeqs : ℕ → ℕ → Finset (List Bool)
  | 0, b => {List.replicate b true}
  | a + 1, 0 => {List.replicate (a + 1) false}
  | a + 1, b + 1 =>
      (bitSeqs a (b + 1)).image (false :: ·) ∪ (bitSeqs (a + 1) b).image (true :: ·)

/-- Membership characterization for `bitSeqs`. -/
theorem mem_bitSeqs_iff {a b : ℕ} {σ : List Bool} :
    σ ∈ bitSeqs a b ↔ σ.count false = a ∧ σ.count true = b := by
  have hlen_of_counts : ∀ (τ : List Bool) (cf ct : ℕ),
      τ.count false = cf → τ.count true = ct → τ.length = cf + ct := by
    have hsum : ∀ τ : List Bool, τ.length = τ.count false + τ.count true := by
      intro τ; induction τ with
      | nil => simp
      | cons b tl ih =>
          have hft : (false == true) = false := rfl
          have htf : (true == false) = false := rfl
          cases b
          · simp only [List.length_cons, List.count_cons, beq_self_eq_true, hft,
              Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [List.length_cons, List.count_cons, beq_self_eq_true, htf,
              Bool.false_eq_true, ↓reduceIte]; omega
    intro τ cf ct hf ht; have := hsum τ; omega
  induction a generalizing b σ with
  | zero =>
      simp only [bitSeqs, Finset.mem_singleton]
      constructor
      · rintro rfl; simp [List.count_replicate]
      · rintro ⟨hf, ht⟩
        have hlen : σ.length = b := by have := hlen_of_counts σ 0 b hf ht; omega
        refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
        rw [List.getElem_replicate]
        cases h : σ[i]'hi1 with
        | true => rfl
        | false =>
            have hmem : false ∈ σ := h ▸ List.getElem_mem hi1
            have := List.count_pos_iff.mpr hmem; omega
  | succ a iha =>
      induction b generalizing σ with
      | zero =>
          simp only [bitSeqs, Finset.mem_singleton]
          constructor
          · rintro rfl; simp [List.count_replicate]
          · rintro ⟨hf, ht⟩
            have hlen : σ.length = a + 1 := by have := hlen_of_counts σ (a + 1) 0 hf ht; omega
            refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
            rw [List.getElem_replicate]
            cases h : σ[i]'hi1 with
            | false => rfl
            | true =>
                have hmem : true ∈ σ := h ▸ List.getElem_mem hi1
                have := List.count_pos_iff.mpr hmem; omega
      | succ b ihb =>
          simp only [bitSeqs, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
            · obtain ⟨h1, h2⟩ := (iha (b := b + 1) (σ := τ)).mp hτ
              simp [h1, h2]
            · obtain ⟨h1, h2⟩ := (ihb (σ := τ)).mp hτ
              simp [h1, h2]
          · rintro ⟨hf, ht⟩
            cases σ with
            | nil => simp at hf
            | cons x τ =>
                cases x with
                | false =>
                    left; refine ⟨τ, (iha (b := b + 1) (σ := τ)).mpr ?_, rfl⟩
                    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hf
                    have hft : (false == true) = false := rfl
                    simp only [List.count_cons, hft, Bool.false_eq_true, ↓reduceIte] at ht
                    exact ⟨by omega, ht⟩
                | true =>
                    right; refine ⟨τ, (ihb (σ := τ)).mpr ?_, rfl⟩
                    have htf : (true == false) = false := rfl
                    simp only [List.count_cons, htf, Bool.false_eq_true, ↓reduceIte] at hf
                    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at ht
                    exact ⟨hf, by omega⟩

/-- Cardinality of `bitSeqs a b` equals `Nat.choose (a + b) a`. -/
theorem card_bitSeqs (a b : ℕ) : (bitSeqs a b).card = Nat.choose (a + b) a := by
  induction a generalizing b with
  | zero => simp [bitSeqs]
  | succ a iha =>
      induction b with
      | zero => simp [bitSeqs]
      | succ b ihb =>
          rw [bitSeqs, Finset.card_union_of_disjoint,
            Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
            Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
            iha (b + 1), ihb]
          · have h1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
            have h2 : a + (b + 1) = a + b + 1 := by omega
            have h3 : a + 1 + b = a + b + 1 := by omega
            rw [h1, h2, h3, Nat.choose_succ_succ (a + b + 1) a]
          · rw [Finset.disjoint_left]
            intro σ h1 h2
            obtain ⟨τ₁, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨τ₂, _, heq⟩ := Finset.mem_image.mp h2
            simp at heq

/-- Half-plane `{z | orient2D a b z < 0 ∨ z = b}` is convex. -/
private lemma convex_orient2D_neg_or_eq (a b : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | orient2D a b z < 0 ∨ z = b} := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  have hx_le : orient2D a b x ≤ 0 := by
    rcases hx with h | hx_eq
    · exact h.le
    · rw [hx_eq]; exact (orient2D_self_right a b).le
  have hy_le : orient2D a b y ≤ 0 := by
    rcases hy with h | hy_eq
    · exact h.le
    · rw [hy_eq]; exact (orient2D_self_right a b).le
  have hor := orient2D_combo a b x y hsum
  rcases lt_or_eq_of_le (show orient2D a b (t₁ • x + t₂ • y) ≤ 0 by nlinarith) with hlt | h0
  · exact Or.inl hlt
  · right
    have h1 : t₁ * orient2D a b x = 0 := by nlinarith
    have h2 : t₂ * orient2D a b y = 0 := by nlinarith
    have htx : t₁ • x = t₁ • b := by
      rcases eq_or_lt_of_le ht₁ with rfl | hpos
      · simp
      · have h0x := (mul_eq_zero.mp h1).resolve_left hpos.ne'
        rcases hx with hlt' | rfl
        · linarith
        · rfl
    have hty : t₂ • y = t₂ • b := by
      rcases eq_or_lt_of_le ht₂ with rfl | hpos
      · simp
      · have h0y := (mul_eq_zero.mp h2).resolve_left hpos.ne'
        rcases hy with hlt' | rfl
        · linarith
        · rfl
    rw [htx, hty, ← add_smul, hsum, one_smul]

/-- Helper: in general position, removing one endpoint of the bridge strictly separates it from
the new bridge half-plane. -/
private lemma orient2D_new_bridge_pos_of_gp
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → orient2D a b c ≠ 0)
    {p b : EuclideanSpace ℝ (Fin 2)} (hpb : p ≠ b) {s : ℝ}
    {u v u' v' : EuclideanSpace ℝ (Fin 2)}
    (huS : u ∈ S) (_hvS : v ∈ S) (hu'S : u' ∈ S) (hv'S : v' ∈ S)
    (huc : cutFunc p b p s u < 0) (hvc : 0 < cutFunc p b p s v)
    (hu'c : cutFunc p b p s u' < 0) (hv'c : 0 < cutFunc p b p s v')
    (hh_le : bridgeHeight p b s u' v' ≤ bridgeHeight p b s u v)
    (hv_le : orient2D u' v' v ≤ 0) (hu_ne : u ≠ u') :
    0 < orient2D u' v' u := by
  by_contra hle; push Not at hle
  have hD : 0 < (b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2 := by
    by_contra h0; push Not at h0
    exact hpb (eq_of_coord_eq (by nlinarith [sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])
      (by nlinarith [sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])).symm
  have hcr := bridgeCross_props huc hvc
  obtain ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ := hcr.1
  have hor_cr_le : orient2D u' v' (bridgeCross p b s u v) ≤ 0 := by
    rw [← hcomb, orient2D_combo u' v' u v hsum]; nlinarith
  have heq := orient2D_bridgeCross_eq huc hvc hu'c hv'c
  have hden : 0 < cutFunc p b p s v' - cutFunc p b p s u' := by linarith
  have hor_cr_ge : 0 ≤ orient2D u' v' (bridgeCross p b s u v) := by nlinarith
  have hor_cr_0 : orient2D u' v' (bridgeCross p b s u v) = 0 := le_antisymm hor_cr_le hor_cr_ge
  rw [← hcomb, orient2D_combo u' v' u v hsum] at hor_cr_0
  have hu_0 : orient2D u' v' u = 0 := by nlinarith
  have hu'v' : u' ≠ v' := fun h ↦ by linarith [h ▸ hv'c]
  have hv'u : v' ≠ u := fun h ↦ by linarith [h ▸ huc]
  exact hgp u' hu'S v' hv'S u huS hu'v' hv'u hu_ne.symm hu_0

/-- Inductive realization of binary sequences `σ` by maximal visible-vertex paths in general
position (`lem:distinct-paths`). -/
private lemma exists_vvPath_of_bitseq
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → orient2D a b c ≠ 0)
    {p b : EuclideanSpace ℝ (Fin 2)} (hpb : p ≠ b) (hpS : p ∈ S) (hp_hv : p ∈ hullVertices S)
    (s : ℝ) {B_all : Finset (EuclideanSpace ℝ (Fin 2))}
    (hB_all_cut : ∀ v ∈ B_all, 0 < cutFunc p b p s v) :
    ∀ (σ : List Bool) (A' B' : Finset (EuclideanSpace ℝ (Fin 2)))
      (a_b b_b : EuclideanSpace ℝ (Fin 2)),
      A' ⊆ S.erase p → B' ⊆ S.erase p → B' ⊆ B_all →
      (∀ u ∈ A', 0 < orient2D p b u ∧ cutFunc p b p s u < 0) →
      (∀ v ∈ B', 0 < orient2D p b v ∧ 0 < cutFunc p b p s v) →
      a_b ∈ A' → b_b ∈ B' →
      (∀ w ∈ insert p (A' ∪ B'), orient2D a_b b_b w ≤ 0) →
      a_b ∈ hullVertices (insert p (A' ∪ B')) →
      b_b ∈ hullVertices (insert p (A' ∪ B')) →
      (∀ u ∈ A', ∀ v ∈ B', bridgeHeight p b s u v ≤ bridgeHeight p b s a_b b_b) →
      σ.count false = A'.card → σ.count true = B'.card →
      ∃ l : List (EuclideanSpace ℝ (Fin 2)),
        IsMaximalVisibleVertexPath (insert p (A' ∪ B')) l ∧
        l.getLast? = some p ∧
        (l.dropLast).map (fun x ↦ decide (x ∈ B_all)) = σ ∧
        (∀ h : σ ≠ [], l.head? = some (if σ.head h = false then a_b else b_b)) := by
  classical
  intro σ
  induction σ with
  | nil =>
      intro A' _ a_b _ _ _ _ _ _ ha_b _ _ _ _ _ hcf _
      have : 0 < A'.card := Finset.card_pos.mpr ⟨a_b, ha_b⟩
      simp at hcf; omega
  | cons bit σ' ih =>
      intro A' B' a_b b_b hAS hBS hBB hA hB ha_b hb_b hsupp ha_hv hb_hv hmax hcf hct
      let R := insert p (A' ∪ B')
      have hR_sub : R ⊆ S := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hpS
        · rcases Finset.mem_union.mp hx' with h | h
          · exact Finset.mem_of_mem_erase (hAS h)
          · exact Finset.mem_of_mem_erase (hBS h)
      have hp_notAB : p ∉ A' ∪ B' := fun h ↦ by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact (Finset.mem_erase.mp (hAS h1)).1 rfl
        · exact (Finset.mem_erase.mp (hBS h2)).1 rfl
      have hAB_disj : Disjoint A' B' := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        linarith [(hA x h1).2, (hB x h2).2]
      have ha_ne_b : a_b ≠ b_b := fun h ↦ by
        have h1 := (hA a_b ha_b).2; have h2 := (hB b_b hb_b).2; rw [h] at h1; linarith
      cases bit with
      | false =>
          -- Choose `a_b ∈ A'`.
          let A'' := A'.erase a_b
          let R' := insert p (A'' ∪ B')
          have hR'_eq : R' = R.erase a_b := by
            ext x; simp only [R', R, A'', Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨hne, hxA⟩ | hxB)
              · exact ⟨(Finset.mem_erase.mp (hAS ha_b)).1.symm, Or.inl rfl⟩
              · exact ⟨hne, Or.inr (Or.inl hxA)⟩
              · exact ⟨fun h ↦ Finset.disjoint_left.mp hAB_disj ha_b (h ▸ hxB), Or.inr (Or.inr hxB)⟩
            · rintro ⟨hne, rfl | hxA | hxB⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl ⟨hne, hxA⟩)
              · exact Or.inr (Or.inr hxB)
          have ha_not_ch : a_b ∉ convexHull ℝ (R' : Set (EuclideanSpace ℝ (Fin 2))) := by
            rw [hR'_eq]; exact notMem_convexHull_erase_of_mem_hullVertices ha_hv
          have hp_hvR' : p ∈ hullVertices R' := mem_hullVertices_of_subset
            (by rw [hR'_eq]; exact (Finset.erase_subset _ _).trans hR_sub)
            (Finset.mem_insert_self p _) hp_hv
          have hcf' : σ'.count false = A''.card := by
            rw [Finset.card_erase_of_mem ha_b]
            simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcf; omega
          have hct' : σ'.count true = B'.card := by
            have hft : (false == true) = false := rfl
            simp only [List.count_cons, hft, Bool.false_eq_true, ↓reduceIte] at hct; exact hct
          -- Helper to prepend `a_b` to any `l'` on `R'` starting at a visible vertex `v'`.
          have hprepend : ∀ (v' : EuclideanSpace ℝ (Fin 2)) (l' : List (EuclideanSpace ℝ (Fin 2))),
              IsMaximalVisibleVertexPath R' l' → l'.head? = some v' → l'.getLast? = some p →
              IsVisibleVertex R' a_b v' →
              (l'.dropLast).map (fun x ↦ decide (x ∈ B_all)) = σ' →
              ∃ l, IsMaximalVisibleVertexPath R l ∧ l.getLast? = some p ∧
                (l.dropLast).map (fun x ↦ decide (x ∈ B_all)) = false :: σ' ∧
                (∀ h : false :: σ' ≠ [], l.head? = some a_b) := by
            intro v' l' hl'_max hl'_head hl'_last hvis hl'_map
            rcases isMaximalVisibleVertexPath_iff.mp hl'_max with ⟨hl'_vis, hl'_len⟩
            cases l' with
            | nil => simp at hl'_head
            | cons w tail =>
                simp only [List.head?_cons, Option.some.injEq] at hl'_head; subst w
                refine ⟨a_b :: v' :: tail, isMaximalVisibleVertexPath_iff.mpr
                  ⟨isVisibleVertexPath_cons_cons_iff.mpr ⟨ha_hv, hR'_eq ▸ hvis, hR'_eq ▸ hl'_vis⟩,
                    ?_⟩, ?_, ?_, fun _ ↦ rfl⟩
                · rw [List.length_cons, hl'_len, hR'_eq,
                    Finset.card_erase_of_mem
                      (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha_b))]
                  have : 1 ≤ (insert p (A' ∪ B')).card :=
                    Finset.card_pos.mpr ⟨p, Finset.mem_insert_self p _⟩
                  dsimp only [R]; omega
                · simpa using hl'_last
                · rw [List.dropLast_cons_of_ne_nil (by simp), List.map_cons, hl'_map]
                  have ha_notB : a_b ∉ B_all :=
                    fun h ↦ by linarith [(hA a_b ha_b).2, hB_all_cut a_b h]
                  simp [ha_notB]
          by_cases hA''_ne : A''.Nonempty
          · obtain ⟨a'_far, _, _, b'_far, hafA, _, _, hbfB, _, _, _, _, hsupp', haf_hv', hbf_hv',
                _, _, hmax'⟩ := exists_bridge_edge hpb s hA''_ne ⟨b_b, hb_b⟩
              (fun u hu ↦ (hA u (Finset.mem_of_mem_erase hu)).1) (fun v hv ↦ (hB v hv).1)
              (fun u hu ↦ (hA u (Finset.mem_of_mem_erase hu)).2) (fun v hv ↦ (hB v hv).2)
            obtain ⟨l', hl'_max, hl'_last, hl'_map, hl'_head⟩ := ih A'' B' a'_far b'_far
              ((Finset.erase_subset _ _).trans hAS) hBS hBB
              (fun u hu ↦ hA u (Finset.mem_of_mem_erase hu)) hB hafA hbfB hsupp' haf_hv' hbf_hv'
              hmax' hcf' hct'
            have hσ'_ne : σ' ≠ [] := by
              intro hnil; subst hnil; simp at hcf'
              exact hA''_ne.ne_empty (Finset.card_eq_zero.mp hcf'.symm)
            let v' := if σ'.head hσ'_ne = false then a'_far else b'_far
            have hv'_hv : v' ∈ hullVertices R' := by
              dsimp only [v']; split_ifs <;> assumption
            have hv'_or0 : orient2D a'_far b'_far v' = 0 := by
              dsimp only [v']; split_ifs
              · exact orient2D_self_outer a'_far b'_far
              · exact orient2D_self_right a'_far b'_far
            have ha_pos : 0 < orient2D a'_far b'_far a_b :=
              orient2D_new_bridge_pos_of_gp hgp hpb (Finset.mem_of_mem_erase (hAS ha_b))
                (Finset.mem_of_mem_erase (hBS hb_b))
                (Finset.mem_of_mem_erase (hAS (Finset.mem_of_mem_erase hafA)))
                (Finset.mem_of_mem_erase (hBS hbfB))
                (hA a_b ha_b).2 (hB b_b hb_b).2 (hA a'_far (Finset.mem_of_mem_erase hafA)).2
                (hB b'_far hbfB).2 (hmax a'_far (Finset.mem_of_mem_erase hafA) b'_far hbfB)
                (hsupp' b_b (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb_b)))
                (Finset.mem_erase.mp hafA).1.symm
            have hvis : IsVisibleVertex R' a_b v' := by
              rw [isVisibleVertex_iff]
              refine ⟨ha_not_ch, hv'_hv, Set.disjoint_left.mpr fun z hz_op hz_ch ↦ ?_⟩
              have hz_le : orient2D a'_far b'_far z ≤ 0 :=
                convexHull_min (fun x hx ↦ hsupp' x (Finset.mem_coe.mp hx))
                  (convex_orient2D_nonpos a'_far b'_far) hz_ch
              obtain ⟨t₁, t₂, ht₁, _, hsum, hcomb⟩ := hz_op
              rw [← hcomb, orient2D_combo a'_far b'_far a_b v' hsum, hv'_or0] at hz_le
              nlinarith
            exact hprepend v' l' hl'_max (hl'_head hσ'_ne) hl'_last hvis hl'_map
          · rw [Finset.not_nonempty_iff_eq_empty] at hA''_ne
            have hR'_B : R' = insert p B' := by simp [R', hA''_ne]
            have hb_hvR' : b_b ∈ hullVertices R' := mem_hullVertices_of_subset
              (by rw [hR'_eq]; exact Finset.erase_subset _ _)
              (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb_b)) hb_hv
            have hbp_ne : b_b ≠ p := (Finset.mem_erase.mp (hBS hb_b)).1
            obtain ⟨l', hl'_max, hl'_head, hl'_last⟩ :=
              exists_hamiltonianPath_endpoints_of_mem_hullVertices hb_hvR' hp_hvR' hbp_ne
            have hvis : IsVisibleVertex R' a_b b_b := by
              rw [isVisibleVertex_iff]
              refine ⟨ha_not_ch, hb_hvR', Set.disjoint_left.mpr fun z hz_op hz_ch ↦ ?_⟩
              have hz_prop : orient2D a_b b_b z < 0 ∨ z = b_b :=
                convexHull_min (fun x hx ↦ by
                  have hxR' : x ∈ R' := Finset.mem_coe.mp hx
                  by_cases hxb : x = b_b
                  · exact Or.inr hxb
                  · left
                    have hxR : x ∈ R := Finset.mem_of_mem_erase (hR'_eq ▸ hxR')
                    have hxa : x ≠ a_b := (Finset.mem_erase.mp (hR'_eq ▸ hxR')).1
                    exact lt_of_le_of_ne (hsupp x hxR) (hgp a_b (hR_sub (Finset.mem_insert_of_mem
                      (Finset.mem_union_left _ ha_b))) b_b (hR_sub (Finset.mem_insert_of_mem
                      (Finset.mem_union_right _ hb_b))) x (hR_sub hxR) ha_ne_b (Ne.symm hxb)
                      hxa.symm))
                  (convex_orient2D_neg_or_eq a_b b_b) hz_ch
              obtain ⟨t₁, t₂, _, _, hsum, hcomb⟩ := hz_op
              have hor0 : orient2D a_b b_b z = 0 := by
                rw [← hcomb, orient2D_combo a_b b_b a_b b_b hsum, orient2D_self_outer,
                  orient2D_self_right]; ring
              rcases hz_prop with hlt | rfl
              · linarith
              · exact right_notMem_openSegment_of_ne ha_ne_b ⟨t₁, t₂, by assumption, by assumption,
                  hsum, hcomb⟩
            have hl'_map : (l'.dropLast).map (fun x ↦ decide (x ∈ B_all)) = σ' := by
              have hσ'_rep : σ' = List.replicate B'.card true := by
                have hmem_bs : σ' ∈ bitSeqs 0 B'.card :=
                  mem_bitSeqs_iff.mpr ⟨by rw [hcf', hA''_ne, Finset.card_empty], hct'⟩
                simpa [bitSeqs] using hmem_bs
              rw [hσ'_rep]
              have hl'_ham := hl'_max.isHamiltonianPathSeq ⟨p, Finset.mem_insert_self p _⟩
              have hne' : l' ≠ [] := (isHamiltonianPathSeq_iff.mp hl'_ham).1
              have hlen_l' : l'.length = B'.card + 1 := by
                rw [(isHamiltonianPathSeq_iff.mp hl'_ham).2.2, hA''_ne, Finset.empty_union,
                  Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_erase.mp (hBS h)).1 rfl)]
              refine List.ext_getElem (by simp [hlen_l']) fun i hi1 hi2 ↦ ?_
              rw [List.getElem_map, List.getElem_replicate]
              have hsp := List.dropLast_append_getLast hne'
              have hnd' := (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hl'_ham).2.1).1
              have hlast_eq : l'.getLast hne' = p := by
                have h := List.getLast?_eq_some_getLast hne'
                rw [hl'_last, Option.some.injEq] at h; exact h.symm
              rw [← hsp, hlast_eq, List.nodup_append] at hnd'
              have hx_mem_dl : l'.dropLast[i]'(by simpa using hi1) ∈ l'.dropLast :=
                List.getElem_mem _
              have hx_in_R' : l'.dropLast[i]'(by simpa using hi1) ∈ R' :=
                (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hl'_ham).2.1).2.1 _
                  (List.mem_of_mem_dropLast hx_mem_dl)
              have hx_nep : l'.dropLast[i]'(by simpa using hi1) ≠ p := fun h ↦
                hnd'.2.2 _ hx_mem_dl p (by simp) h
              rw [hR'_B] at hx_in_R'
              exact decide_eq_true (hBB ((Finset.mem_insert.mp hx_in_R').resolve_left hx_nep))
            exact hprepend b_b l' hl'_max hl'_head hl'_last hvis hl'_map
      | true =>
          -- Symmetric case: choose `b_b ∈ B'`.
          let B'' := B'.erase b_b
          let R' := insert p (A' ∪ B'')
          have hR'_eq : R' = R.erase b_b := by
            ext x; simp only [R', R, B'', Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
            constructor
            · rintro (rfl | hxA | ⟨hne, hxB⟩)
              · exact ⟨(Finset.mem_erase.mp (hBS hb_b)).1.symm, Or.inl rfl⟩
              · exact ⟨fun h ↦ Finset.disjoint_left.mp hAB_disj (h ▸ hxA) hb_b, Or.inr (Or.inl hxA)⟩
              · exact ⟨hne, Or.inr (Or.inr hxB)⟩
            · rintro ⟨hne, rfl | hxA | hxB⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl hxA)
              · exact Or.inr (Or.inr ⟨hne, hxB⟩)
          have hb_not_ch : b_b ∉ convexHull ℝ (R' : Set (EuclideanSpace ℝ (Fin 2))) := by
            rw [hR'_eq]; exact notMem_convexHull_erase_of_mem_hullVertices hb_hv
          have hp_hvR' : p ∈ hullVertices R' := mem_hullVertices_of_subset
            (by rw [hR'_eq]; exact (Finset.erase_subset _ _).trans hR_sub)
            (Finset.mem_insert_self p _) hp_hv
          have hcf' : σ'.count false = A'.card := by
            have htf : (true == false) = false := rfl
            simp only [List.count_cons, htf, Bool.false_eq_true, ↓reduceIte] at hcf; exact hcf
          have hct' : σ'.count true = B''.card := by
            rw [Finset.card_erase_of_mem hb_b]
            simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hct; omega
          have hprepend : ∀ (v' : EuclideanSpace ℝ (Fin 2)) (l' : List (EuclideanSpace ℝ (Fin 2))),
              IsMaximalVisibleVertexPath R' l' → l'.head? = some v' → l'.getLast? = some p →
              IsVisibleVertex R' b_b v' →
              (l'.dropLast).map (fun x ↦ decide (x ∈ B_all)) = σ' →
              ∃ l, IsMaximalVisibleVertexPath R l ∧ l.getLast? = some p ∧
                (l.dropLast).map (fun x ↦ decide (x ∈ B_all)) = true :: σ' ∧
                (∀ h : true :: σ' ≠ [], l.head? = some b_b) := by
            intro v' l' hl'_max hl'_head hl'_last hvis hl'_map
            rcases isMaximalVisibleVertexPath_iff.mp hl'_max with ⟨hl'_vis, hl'_len⟩
            cases l' with
            | nil => simp at hl'_head
            | cons w tail =>
                simp only [List.head?_cons, Option.some.injEq] at hl'_head; subst w
                refine ⟨b_b :: v' :: tail, isMaximalVisibleVertexPath_iff.mpr
                  ⟨isVisibleVertexPath_cons_cons_iff.mpr ⟨hb_hv, hR'_eq ▸ hvis, hR'_eq ▸ hl'_vis⟩,
                    ?_⟩, ?_, ?_, fun _ ↦ rfl⟩
                · rw [List.length_cons, hl'_len, hR'_eq,
                    Finset.card_erase_of_mem
                      (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb_b))]
                  have : 1 ≤ (insert p (A' ∪ B')).card :=
                    Finset.card_pos.mpr ⟨p, Finset.mem_insert_self p _⟩
                  dsimp only [R]; omega
                · simpa using hl'_last
                · rw [List.dropLast_cons_of_ne_nil (by simp), List.map_cons, hl'_map]
                  simp [hBB hb_b]
          by_cases hB''_ne : B''.Nonempty
          · obtain ⟨a'_far, _, _, b'_far, hafA, _, _, hbfB, _, _, _, _, hsupp', haf_hv', hbf_hv',
                _, _, hmax'⟩ := exists_bridge_edge hpb s ⟨a_b, ha_b⟩ hB''_ne
              (fun u hu ↦ (hA u hu).1) (fun v hv ↦ (hB v (Finset.mem_of_mem_erase hv)).1)
              (fun u hu ↦ (hA u hu).2) (fun v hv ↦ (hB v (Finset.mem_of_mem_erase hv)).2)
            obtain ⟨l', hl'_max, hl'_last, hl'_map, hl'_head⟩ := ih A' B'' a'_far b'_far
              hAS ((Finset.erase_subset _ _).trans hBS) ((Finset.erase_subset _ _).trans hBB)
              hA (fun v hv ↦ hB v (Finset.mem_of_mem_erase hv)) hafA hbfB hsupp' haf_hv' hbf_hv'
              hmax' hcf' hct'
            have hσ'_ne : σ' ≠ [] := by
              intro hnil; subst hnil; simp at hct'
              exact hB''_ne.ne_empty (Finset.card_eq_zero.mp hct'.symm)
            let v' := if σ'.head hσ'_ne = false then a'_far else b'_far
            have hv'_hv : v' ∈ hullVertices R' := by
              dsimp only [v']; split_ifs <;> assumption
            have hv'_or0 : orient2D a'_far b'_far v' = 0 := by
              dsimp only [v']; split_ifs
              · exact orient2D_self_outer a'_far b'_far
              · exact orient2D_self_right a'_far b'_far
            have hb_pos : 0 < orient2D a'_far b'_far b_b := by
              -- Apply `orient2D_new_bridge_pos_of_gp` under `reflX`!
              have hgpR : ∀ x ∈ S.image reflX, ∀ y ∈ S.image reflX, ∀ z ∈ S.image reflX,
                  x ≠ y → y ≠ z → x ≠ z → orient2D x y z ≠ 0 := by
                intro x hx y hy z hz hxy hyz hxz hor
                obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
                obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
                obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
                rw [orient2D_reflX, neg_eq_zero] at hor
                exact hgp x₀ hx₀ y₀ hy₀ z₀ hz₀ (fun h ↦ hxy (congrArg reflX h))
                  (fun h ↦ hyz (congrArg reflX h)) (fun h ↦ hxz (congrArg reflX h)) hor
              have hpbR : reflX p ≠ reflDir p b := fun h ↦ by
                have h2 := reflX_injective h
                have h0 : p 0 = b 0 := by
                  have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h2
                  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
                have h1 : p 1 = b 1 := by
                  have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h2
                  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
                exact hpb (eq_of_coord_eq h0 h1)
              have hposR := orient2D_new_bridge_pos_of_gp (S := S.image reflX) hgpR hpbR (s := -s)
                (Finset.mem_image_of_mem reflX (Finset.mem_of_mem_erase (hBS hb_b)))
                (Finset.mem_image_of_mem reflX (Finset.mem_of_mem_erase (hAS ha_b)))
                (Finset.mem_image_of_mem reflX
                  (Finset.mem_of_mem_erase (hBS (Finset.mem_of_mem_erase hbfB))))
                (Finset.mem_image_of_mem reflX (Finset.mem_of_mem_erase (hAS hafA)))
                (by rw [cutFunc_reflX_reflDir]; linarith [(hB b_b hb_b).2])
                (by rw [cutFunc_reflX_reflDir]; linarith [(hA a_b ha_b).2])
                (by rw [cutFunc_reflX_reflDir]
                    linarith [(hB b'_far (Finset.mem_of_mem_erase hbfB)).2])
                (by rw [cutFunc_reflX_reflDir]; linarith [(hA a'_far hafA).2])
                (by rw [bridgeHeight_reflX_reflDir, bridgeHeight_reflX_reflDir]
                    exact hmax a'_far hafA b'_far (Finset.mem_of_mem_erase hbfB))
                (by rw [orient2D_reflX, orient2D_swap_ab, neg_neg]
                    exact hsupp' a_b (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha_b)))
                (fun h ↦ (Finset.mem_erase.mp hbfB).1 (reflX_injective h).symm)
              rw [orient2D_reflX, orient2D_swap_ab, neg_neg] at hposR; exact hposR
            have hvis : IsVisibleVertex R' b_b v' := by
              rw [isVisibleVertex_iff]
              refine ⟨hb_not_ch, hv'_hv, Set.disjoint_left.mpr fun z hz_op hz_ch ↦ ?_⟩
              have hz_le : orient2D a'_far b'_far z ≤ 0 :=
                convexHull_min (fun x hx ↦ hsupp' x (Finset.mem_coe.mp hx))
                  (convex_orient2D_nonpos a'_far b'_far) hz_ch
              obtain ⟨t₁, t₂, ht₁, _, hsum, hcomb⟩ := hz_op
              rw [← hcomb, orient2D_combo a'_far b'_far b_b v' hsum, hv'_or0] at hz_le
              nlinarith
            exact hprepend v' l' hl'_max (hl'_head hσ'_ne) hl'_last hvis hl'_map
          · rw [Finset.not_nonempty_iff_eq_empty] at hB''_ne
            have hR'_A : R' = insert p A' := by simp [R', hB''_ne]
            have ha_hvR' : a_b ∈ hullVertices R' := mem_hullVertices_of_subset
              (by rw [hR'_eq]; exact Finset.erase_subset _ _)
              (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha_b)) ha_hv
            have hap_ne : a_b ≠ p := (Finset.mem_erase.mp (hAS ha_b)).1
            obtain ⟨l', hl'_max, hl'_head, hl'_last⟩ :=
              exists_hamiltonianPath_endpoints_of_mem_hullVertices ha_hvR' hp_hvR' hap_ne
            have hvis : IsVisibleVertex R' b_b a_b := by
              rw [isVisibleVertex_iff]
              refine ⟨hb_not_ch, ha_hvR', Set.disjoint_left.mpr fun z hz_op hz_ch ↦ ?_⟩
              have hconv : Convex ℝ {w | orient2D a_b b_b w < 0 ∨ w = a_b} := by
                have h := convex_orient2D_neg_or_eq (reflX b_b) (reflX a_b)
                intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
                have hres := h (x := reflX x) (by
                    rcases hx with h1 | rfl
                    · exact Or.inl (by rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact h1)
                    · exact Or.inr rfl)
                  (y := reflX y) (by
                    rcases hy with h1 | rfl
                    · exact Or.inl (by rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact h1)
                    · exact Or.inr rfl) ht₁ ht₂ hsum
                rw [← reflX_combo] at hres
                rcases hres with h1 | h2
                · rw [orient2D_reflX, orient2D_swap_ab, neg_neg] at h1; exact Or.inl h1
                · exact Or.inr (reflX_injective h2)
              have hz_prop : orient2D a_b b_b z < 0 ∨ z = a_b :=
                convexHull_min (fun x hx ↦ by
                  have hxR' : x ∈ R' := Finset.mem_coe.mp hx
                  by_cases hxa : x = a_b
                  · exact Or.inr hxa
                  · left
                    have hxR : x ∈ R := Finset.mem_of_mem_erase (hR'_eq ▸ hxR')
                    have hxb : x ≠ b_b := (Finset.mem_erase.mp (hR'_eq ▸ hxR')).1
                    exact lt_of_le_of_ne (hsupp x hxR) (hgp a_b (hR_sub (Finset.mem_insert_of_mem
                      (Finset.mem_union_left _ ha_b))) b_b (hR_sub (Finset.mem_insert_of_mem
                      (Finset.mem_union_right _ hb_b))) x (hR_sub hxR) ha_ne_b hxb.symm
                      (Ne.symm hxa)))
                  hconv hz_ch
              obtain ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ := hz_op
              have hor0 : orient2D a_b b_b z = 0 := by
                rw [← hcomb, orient2D_combo a_b b_b b_b a_b hsum, orient2D_self_right,
                  orient2D_self_outer]; ring
              rcases hz_prop with hlt | rfl
              · linarith
              · exact right_notMem_openSegment_of_ne ha_ne_b.symm ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩
            have hl'_map : (l'.dropLast).map (fun x ↦ decide (x ∈ B_all)) = σ' := by
              have hσ'_rep : σ' = List.replicate A'.card false := by
                have hmem_bs : σ' ∈ bitSeqs A'.card 0 :=
                  mem_bitSeqs_iff.mpr ⟨hcf', by rw [hct', hB''_ne, Finset.card_empty]⟩
                have hA'_pos : 1 ≤ A'.card := Finset.card_pos.mpr ⟨a_b, ha_b⟩
                cases hA'_c : A'.card with
                | zero => omega
                | succ k => rw [hA'_c] at hmem_bs; simpa [bitSeqs] using hmem_bs
              rw [hσ'_rep]
              have hl'_ham := hl'_max.isHamiltonianPathSeq ⟨p, Finset.mem_insert_self p _⟩
              have hne' : l' ≠ [] := (isHamiltonianPathSeq_iff.mp hl'_ham).1
              have hlen_l' : l'.length = A'.card + 1 := by
                rw [(isHamiltonianPathSeq_iff.mp hl'_ham).2.2, hB''_ne, Finset.union_empty,
                  Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_erase.mp (hAS h)).1 rfl)]
              refine List.ext_getElem (by simp [hlen_l']) fun i hi1 hi2 ↦ ?_
              rw [List.getElem_map, List.getElem_replicate]
              have hsp := List.dropLast_append_getLast hne'
              have hnd' := (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hl'_ham).2.1).1
              have hlast_eq : l'.getLast hne' = p := by
                have h := List.getLast?_eq_some_getLast hne'
                rw [hl'_last, Option.some.injEq] at h; exact h.symm
              rw [← hsp, hlast_eq, List.nodup_append] at hnd'
              have hx_mem_dl : l'.dropLast[i]'(by simpa using hi1) ∈ l'.dropLast :=
                List.getElem_mem _
              have hx_in_R' : l'.dropLast[i]'(by simpa using hi1) ∈ R' :=
                (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hl'_ham).2.1).2.1 _
                  (List.mem_of_mem_dropLast hx_mem_dl)
              have hx_nep : l'.dropLast[i]'(by simpa using hi1) ≠ p := fun h ↦
                hnd'.2.2 _ hx_mem_dl p (by simp) h
              rw [hR'_A] at hx_in_R'
              have hxA : l'.dropLast[i]'(by simpa using hi1) ∈ A' :=
                (Finset.mem_insert.mp hx_in_R').resolve_left hx_nep
              exact decide_eq_false fun hB_mem ↦ by linarith [(hA _ hxA).2, hB_all_cut _ hB_mem]
            exact hprepend a_b l' hl'_max hl'_head hl'_last hvis hl'_map

/-- **Lemma `lem:distinct-paths`** (Section 4.2, L437–450): Let `S` be a set of `n ≥ 2` points in
general position, and let `p` be any vertex of the convex hull of `S`. Then there are at least
`Nat.choose (n - 1) ((n - 1) / 2)` distinct maximal visible-vertex paths that start at other
vertices of the convex hull of `S` and end at `p`. -/
theorem choose_le_card_visibleVertexPaths_generalPosition
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS2 : 2 ≤ S.card)
    (hgp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → orient2D a b c ≠ 0)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ hullVertices S) :
    ∃ L : Finset (List (EuclideanSpace ℝ (Fin 2))),
      Nat.choose (S.card - 1) ((S.card - 1) / 2) ≤ L.card ∧
      ∀ l ∈ L, IsMaximalVisibleVertexPath S l ∧ l.getLast? = some p ∧
        ∃ q ∈ (hullVertices S).erase p, l.head? = some q := by
  classical
  have hpS : p ∈ S := (mem_hullVertices_iff.mp hp).1
  by_cases hS3 : S.card < 3
  · have hS_eq2 : S.card = 2 := by omega
    have her_card : (S.erase p).card = 1 := by rw [Finset.card_erase_of_mem hpS]; omega
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp her_card
    have hq_mem : q ∈ S.erase p := hq_eq ▸ Finset.mem_singleton_self q
    have hqp : q ≠ p := (Finset.mem_erase.mp hq_mem).1
    have hqS : q ∈ S := Finset.mem_of_mem_erase hq_mem
    have hS_pair : S = {p, q} := by
      ext x; by_cases hxp : x = p
      · subst hxp; simp [hpS]
      · have : x ∈ S.erase p ↔ x = q := by rw [hq_eq, Finset.mem_singleton]
        simp only [Finset.mem_insert, Finset.mem_singleton, hxp, false_or]
        rw [← this]; simp [hxp]
    have hq_hv : q ∈ hullVertices S := by
      refine mem_hullVertices_of_orient2D_min_lineProj_extreme hqp hqS
        (orient2D_self_outer q p) (fun x hx ↦ ?_) (Or.inl fun x hx _ ↦ ?_)
      · rw [hS_pair] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxp | hxq
        · rw [hxp]; exact (orient2D_self_right q p).ge
        · rw [hxq]; exact (orient2D_self_outer q p).ge
      · rw [hS_pair] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxp | hxq
        · rw [hxp, lineProj_eq, lineProj_eq]
          nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
        · rw [hxq]
    obtain ⟨l, hl_max, hl_head, hl_last⟩ :=
      exists_hamiltonianPath_endpoints_of_mem_hullVertices hq_hv hp hqp
    refine ⟨{l}, by rw [hS_eq2]; simp, fun l' hl' ↦ ?_⟩
    rw [Finset.mem_singleton.mp hl']
    exact ⟨hl_max, hl_last, q, Finset.mem_erase.mpr ⟨hqp, hq_hv⟩, hl_head⟩
  · push Not at hS3
    obtain ⟨b, s, A, B, hpb, hpos, hAB_un, hAB_disj, hA_card, hB_card, hAc, hBc⟩ :=
      exists_balanced_line_split_generalPosition hS2 hgp hp
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hS_eq : insert p (A ∪ B) = S := by
      rw [hAB_un, Finset.insert_erase hpS]
    obtain ⟨a_b, _, _, b_b, haA, _, _, hbB, _, _, _, _, hsupp, ha_hv, hb_hv, _, _, hmax⟩ :=
      exists_bridge_edge hpb s hA_ne hB_ne
        (fun u hu ↦ hpos u (hAB_un ▸ Finset.mem_union_left _ hu))
        (fun v hv ↦ hpos v (hAB_un ▸ Finset.mem_union_right _ hv)) hAc hBc
    have hex : ∀ σ ∈ bitSeqs A.card B.card,
        ∃ l : List (EuclideanSpace ℝ (Fin 2)),
          IsMaximalVisibleVertexPath S l ∧ l.getLast? = some p ∧
          (l.dropLast).map (fun x ↦ decide (x ∈ B)) = σ ∧
          ∃ q ∈ (hullVertices S).erase p, l.head? = some q := by
      intro σ hσ
      obtain ⟨hcf, hct⟩ := mem_bitSeqs_iff.mp hσ
      obtain ⟨l, hl_max, hl_last, hl_map, hl_head⟩ := exists_vvPath_of_bitseq hgp hpb hpS hp s hBc
        σ A B a_b b_b (hAB_un ▸ Finset.subset_union_left) (hAB_un ▸ Finset.subset_union_right)
        Finset.Subset.rfl
        (fun u hu ↦ ⟨hpos u (hAB_un ▸ Finset.mem_union_left _ hu), hAc u hu⟩)
        (fun v hv ↦ ⟨hpos v (hAB_un ▸ Finset.mem_union_right _ hv), hBc v hv⟩)
        haA hbB hsupp ha_hv hb_hv hmax hcf hct
      have hσ_ne : σ ≠ [] := by
        intro hnil; subst hnil; simp at hcf; omega
      refine ⟨l, hS_eq ▸ hl_max, hl_last, hl_map, ?_⟩
      by_cases hb0 : σ.head hσ_ne = false
      · refine ⟨a_b, Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp (hAB_un ▸ Finset.mem_union_left _ haA)).1, hS_eq ▸ ha_hv⟩, ?_⟩
        simpa [hb0] using hl_head hσ_ne
      · refine ⟨b_b, Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp (hAB_un ▸ Finset.mem_union_right _ hbB)).1, hS_eq ▸ hb_hv⟩, ?_⟩
        simpa [hb0] using hl_head hσ_ne
    let f : List Bool → List (EuclideanSpace ℝ (Fin 2)) := fun σ ↦
      if h : σ ∈ bitSeqs A.card B.card then (hex σ h).choose else []
    refine ⟨(bitSeqs A.card B.card).image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn]
      · rw [card_bitSeqs, hA_card, hB_card, show (S.card - 1) / 2 + (S.card - 1 - (S.card - 1) / 2)
          = S.card - 1 by omega]
      · intro σ₁ h1 σ₂ h2 heq
        have h1' : σ₁ ∈ bitSeqs A.card B.card := Finset.mem_coe.mp h1
        have h2' : σ₂ ∈ bitSeqs A.card B.card := Finset.mem_coe.mp h2
        simp only [f, h1', h2', ↓reduceDIte] at heq
        rw [← (hex σ₁ h1').choose_spec.2.2.1, ← (hex σ₂ h2').choose_spec.2.2.1, heq]
    · intro l hl
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hl
      simp only [f, hσ, ↓reduceDIte]
      exact ⟨(hex σ hσ).choose_spec.1, (hex σ hσ).choose_spec.2.1, (hex σ hσ).choose_spec.2.2.2⟩

end Papers.arxiv_2303_00147
