module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v1), https://arxiv.org/abs/2303.16700v1.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2303_16700.SegmentGraphs

/-!
# Geometric Thrackles, Independence Number, and Connectivity Lower Bound

Geometric thrackles, independence numbers, and the vertex-connectivity lower bound function and
minimum-degree bound for the edge disjointness graph $D(P)$, adapted from Section 2 of J. Leaños,
Christophe Ndjatchi, and L. M. Ríos-Castro, *Disjointness graphs of segments in $\mathbb{R}^2$ are
almost all hamiltonian* (`arXiv:2303.16700v1`).

## Main declarations

- **Geometric segment thrackles and independence number**:
  - `IsSegmentThrackle`, `isSegmentThrackle_def`,
    `isIndepSet_segmentDisjointnessGraph_iff_isSegmentThrackle`.
  - `card_le_of_isSegmentThrackle`, `exists_isSegmentThrackle_card_eq_sub_one`,
    `maxThrackleCard`, `maxThrackleCard_def`, `maxThrackleCard_eq_sub_one_or_eq`.
  - `maxThrackleCard_eq_indepNum`, `indepNum_segmentDisjointnessGraph_eq_sub_one_or_eq`.
- **Connectivity lower bound and segment-subset API**:
  - `connectivityLowerBound`, `connectivityLowerBound_def`, `connectivityLowerBound_eq_floor_ceil`,
    `two_mul_choose_two_int`, `connectivityLowerBound_add_two`,
    `connectivityLowerBound_le_add_choose_two`.
  - `disjoint_segment_of_orientDet_pos`, `disjoint_segments_of_orientDet_nonpos_pos`,
    `segsWithin`, `card_segsWithin`, `mem_segsWithin_iff`, `disjoint_segsWithin`,
    `connectivityLowerBound_le_ncard_neighborSet`.

## Source correspondence

- Section 2 (`Hamiltonicity.tex`, lines 310–352):
  - `\label{p:max-track}`: `IsSegmentThrackle`, `card_le_of_isSegmentThrackle`,
    `exists_isSegmentThrackle_card_eq_sub_one`, `maxThrackleCard`,
    `maxThrackleCard_eq_sub_one_or_eq`.
  - `\label{o:thrack}`: `isIndepSet_segmentDisjointnessGraph_iff_isSegmentThrackle`.
  - `\label{p:independence}`: `maxThrackleCard_eq_indepNum`,
    `indepNum_segmentDisjointnessGraph_eq_sub_one_or_eq`.
  - `\label{t:upconec}` (connectivity lower bound and minimum-degree step):
    `connectivityLowerBound`, `connectivityLowerBound_eq_floor_ceil`,
    `connectivityLowerBound_le_ncard_neighborSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16700

/-! ### 1. Geometric Segment Thrackles and Independence Number -/

section Thrackles

/-- A set `T` of segments of `P` is a segment thrackle if every pair of distinct segments in `T`
either shares an endpoint in `P` or crosses properly. -/
def IsSegmentThrackle (P : Finset (EuclideanSpace ℝ (Fin 2))) (T : Set (SegmentOf P)) : Prop :=
  ∀ ⦃s t : SegmentOf P⦄, s ∈ T → t ∈ T → s ≠ t →
    (∃ p ∈ P, p ∈ s.1 ∧ p ∈ t.1) ∨
      (∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P,
        s.1 = segment ℝ a b ∧ t.1 = segment ℝ c d ∧ SegmentsCrossProperly a b c d)

/-- Definitional unfolding of `IsSegmentThrackle`. -/
theorem isSegmentThrackle_def (P : Finset (EuclideanSpace ℝ (Fin 2))) (T : Set (SegmentOf P)) :
    IsSegmentThrackle P T =
      ∀ ⦃s t : SegmentOf P⦄, s ∈ T → t ∈ T → s ≠ t →
        (∃ p ∈ P, p ∈ s.1 ∧ p ∈ t.1) ∨
          (∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P,
            s.1 = segment ℝ a b ∧ t.1 = segment ℝ c d ∧ SegmentsCrossProperly a b c d) := by
  rfl

/-- For a planar point set `P` in general position, a set `T` of vertices in
`segmentDisjointnessGraph P` is independent if and only if `T` is a segment thrackle. -/
theorem isIndepSet_segmentDisjointnessGraph_iff_isSegmentThrackle
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (T : Set (SegmentOf P)) :
    (segmentDisjointnessGraph P).IsIndepSet T ↔ IsSegmentThrackle P T := by
  constructor
  · intro hInd s t hs ht hst
    have hnd : ¬ Disjoint s.1 t.1 := by rw [← segmentDisjointnessGraph_adj]; exact hInd hs ht hst
    obtain ⟨a, ha, b, hb, hab, hs_eq⟩ := mem_pointSegments_iff.mp s.2
    obtain ⟨c, hc, d, hd, hcd, ht_eq⟩ := mem_pointSegments_iff.mp t.2
    by_cases hac : a = c
    · exact .inl ⟨a, ha, hs_eq ▸ left_mem_segment ℝ a b, ht_eq ▸ hac ▸ left_mem_segment ℝ c d⟩
    · by_cases had : a = d
      · exact .inl ⟨a, ha, hs_eq ▸ left_mem_segment ℝ a b, ht_eq ▸ had ▸ right_mem_segment ℝ c d⟩
      · by_cases hbc : b = c
        · exact .inl ⟨b, hb, hs_eq ▸ right_mem_segment ℝ a b,
            ht_eq ▸ hbc ▸ left_mem_segment ℝ c d⟩
        · by_cases hbd : b = d
          · exact .inl ⟨b, hb, hs_eq ▸ right_mem_segment ℝ a b,
              ht_eq ▸ hbd ▸ right_mem_segment ℝ c d⟩
          · rw [hs_eq, ht_eq,
              not_disjoint_segment_iff_cross hP ha hb hc hd hab hcd hac had hbc hbd] at hnd
            exact .inr ⟨a, ha, b, hb, c, hc, d, hd, hs_eq, ht_eq, hnd⟩
  · intro hThrack s hs t ht hst hadj
    rw [segmentDisjointnessGraph_adj] at hadj
    rcases hThrack hs ht hst with ⟨p, _, hps, hpt⟩ | ⟨a, _, b, _, c, _, d, _, hs_eq, ht_eq, hcr⟩
    · exact Set.disjoint_left.mp hadj hps hpt
    · exact hcr.not_disjoint_segment (hs_eq ▸ ht_eq ▸ hadj)

/-- An ordered pair `(a, b)` of distinct points in `P` spanning an edge of `T` is left-exposed in
`T` if every other edge `ac ∈ T` incident to `a` lies strictly to the right of the directed line
`ab` (`orientDet a b c < 0`). -/
private def IsLeftExposed (P : Finset (EuclideanSpace ℝ (Fin 2))) (T : Finset (SegmentOf P))
    (a b : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b), mkSegmentOf ha hb hab ∈ T ∧
    ∀ ⦃c : EuclideanSpace ℝ (Fin 2)⦄ (hc : c ∈ P) (hca : a ≠ c),
      c ≠ b → mkSegmentOf ha hc hca ∈ T → orientDet a b c < 0

private lemma isLeftExposed_unique {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (SegmentOf P)} {a b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : IsLeftExposed P T a b₁) (h₂ : IsLeftExposed P T a b₂) :
    b₁ = b₂ := by
  by_contra hne
  have hne' : b₂ ≠ b₁ := fun h ↦ hne h.symm
  rcases h₁ with ⟨ha, hb₁, hab₁, hmem₁, hall₁⟩
  rcases h₂ with ⟨_, hb₂, hab₂, hmem₂, hall₂⟩
  have hlt₁ : orientDet a b₁ b₂ < 0 := hall₁ hb₂ hab₂ hne' hmem₂
  have hlt₂ : orientDet a b₂ b₁ < 0 := hall₂ hb₁ hab₁ hne hmem₁
  rw [orientDet_swap_right a b₁ b₂] at hlt₂
  linarith

private lemma isLeftExposed_or_symm_of_mem_thrackle {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) {T : Finset (SegmentOf P)}
    (hT : IsSegmentThrackle P (T : Set (SegmentOf P)))
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v)
    (hmem : mkSegmentOf hu hv huv ∈ T) :
    IsLeftExposed P T u v ∨ IsLeftExposed P T v u := by
  by_cases hexp : IsLeftExposed P T u v
  · exact .inl hexp
  · right
    unfold IsLeftExposed at hexp
    push Not at hexp
    obtain ⟨c, hc, huc, hcv, huc_mem, hnot_lt⟩ := hexp hu hv huv hmem
    have hgp := isInGeneralPosition_iff_orientDet_ne_zero.mp hP
    have huvc_pos : 0 < orientDet u v c :=
      lt_of_le_of_ne hnot_lt (hgp hu hv hc huv hcv.symm huc).symm
    refine ⟨hv, hu, huv.symm, mkSegmentOf_comm hu hv huv ▸ hmem, fun w hw hvw hwu hvw_mem ↦ ?_⟩
    by_cases hwc : w = c
    · rw [hwc, orientDet_swap_left u v c]; linarith
    · have hcw : c ≠ w := fun h ↦ hwc h.symm
      have hind := (isIndepSet_segmentDisjointnessGraph_iff_isSegmentThrackle hP
        (T : Set (SegmentOf P))).mpr hT
      have hs_ne : mkSegmentOf hu hc huc ≠ mkSegmentOf hv hw hvw := fun heq ↦ by
        rw [mkSegmentOf_eq_iff] at heq
        rcases Set.mem_insert_iff.mp (heq ▸ Set.mem_insert u {c}) with rfl | huw
        · exact huv rfl
        · exact hwu (Set.mem_singleton_iff.mp huw).symm
      have hnd : ¬ Disjoint (segment ℝ u c) (segment ℝ v w) := by
        have hadj : ¬ (segmentDisjointnessGraph P).Adj
            (mkSegmentOf hu hc huc) (mkSegmentOf hv hw hvw) :=
          hind (Finset.mem_coe.mpr huc_mem) (Finset.mem_coe.mpr hvw_mem) hs_ne
        rwa [segmentDisjointnessGraph_adj, mkSegmentOf_val, mkSegmentOf_val] at hadj
      have hcr :=
        (not_disjoint_segment_iff_cross hP hu hc hv hw huc hvw huv hwu.symm hcv hcw).mp hnd
      rw [segmentsCrossProperly_def] at hcr
      rcases hcr with ⟨_, _, _, _, _, _, q, hquc, hqvw⟩
      rw [openSegment_eq_image] at hquc hqvw
      rcases hquc with ⟨α, ⟨hα0, _⟩, hqα⟩; rcases hqvw with ⟨β, ⟨hβ0, _⟩, hqβ⟩
      dsimp only at hqα hqβ
      have hq_det₁ : orientDet u v q = α * orientDet u v c := by
        rw [← hqα, orientDet_affineComb_right, orientDet_self_mid]; ring
      have hq_det₂ : orientDet u v q = β * orientDet u v w := by
        rw [← hqβ, orientDet_affineComb_right, orientDet_self_right]; ring
      have huvw_pos : 0 < orientDet u v w := by nlinarith
      rw [orientDet_swap_left u v w]; linarith

/-- Every finite segment thrackle on a general-position planar point set `P` has cardinality at most
`P.card`. -/
theorem card_le_of_isSegmentThrackle {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) {T : Finset (SegmentOf P)}
    (hT : IsSegmentThrackle P (T : Set (SegmentOf P))) : T.card ≤ P.card := by
  have hexists : ∀ s : ↥T, ∃ (a b : EuclideanSpace ℝ (Fin 2)) (ha : a ∈ P) (hb : b ∈ P)
      (hab : a ≠ b), s.1 = mkSegmentOf ha hb hab ∧ IsLeftExposed P T a b := fun ⟨s, hsT⟩ ↦ by
    obtain ⟨u, hu, v, hv, huv, hs_eq⟩ := mem_pointSegments_iff.mp s.2
    have hs_mk : s = mkSegmentOf hu hv huv :=
      SegmentOf.ext (hs_eq.trans (mkSegmentOf_val _ _ _).symm)
    rcases isLeftExposed_or_symm_of_mem_thrackle hP hT hu hv huv (hs_mk ▸ hsT) with
      hexp_uv | hexp_vu
    · exact ⟨u, v, hu, hv, huv, hs_mk, hexp_uv⟩
    · exact ⟨v, u, hv, hu, huv.symm, hs_mk.trans (mkSegmentOf_comm hu hv huv), hexp_vu⟩
  choose a b ha hb hab hs_eq hexp using hexists
  let f : ↥T → ↥P := fun s ↦ ⟨a s, ha s⟩
  have hf_inj : Function.Injective f := fun s₁ s₂ hf ↦ by
    have ha_eq : a s₁ = a s₂ := congrArg Subtype.val hf
    have hb_eq : b s₁ = b s₂ := isLeftExposed_unique (hexp s₁) (ha_eq ▸ hexp s₂)
    exact Subtype.ext (hs_eq s₁ ▸ hs_eq s₂ ▸ SegmentOf.ext
      (by rw [mkSegmentOf_val, mkSegmentOf_val, ha_eq, hb_eq]))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj

/-- Every planar point set `P` with `2 ≤ P.card` admits a star segment thrackle of cardinality
`P.card - 1` consisting of all segments incident to a single point `p₀ ∈ P`. -/
theorem exists_isSegmentThrackle_card_eq_sub_one {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : 2 ≤ P.card) :
    ∃ T : Finset (SegmentOf P),
      IsSegmentThrackle P (T : Set (SegmentOf P)) ∧ T.card = P.card - 1 := by
  classical
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  let g : ↥(P.erase p₀) ↪ SegmentOf P :=
    { toFun := fun q ↦ mkSegmentOf hp₀ (Finset.mem_of_mem_erase q.2)
        (Finset.ne_of_mem_erase q.2).symm
      inj' := fun q₁ q₂ hq ↦ by
        rw [mkSegmentOf_eq_iff] at hq
        rcases Set.mem_insert_iff.mp
            (hq ▸ Set.mem_insert_of_mem p₀ (Set.mem_singleton q₁.1)) with hq₁p | hq₁₂
        · exact False.elim ((Finset.ne_of_mem_erase q₁.2) hq₁p)
        · exact Subtype.ext (Set.mem_singleton_iff.mp hq₁₂) }
  let T : Finset (SegmentOf P) := (P.erase p₀).attach.map g
  have hg_val : ∀ q : ↥(P.erase p₀), (g q).1 = segment ℝ p₀ q.1 := fun _ ↦ rfl
  refine ⟨T, fun s t hs ht _ ↦ ?_, by
    simp only [T, Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem hp₀]⟩
  simp only [T, Finset.mem_coe, Finset.mem_map] at hs ht
  rcases hs with ⟨q₁, _, rfl⟩; rcases ht with ⟨q₂, _, rfl⟩
  exact .inl ⟨p₀, hp₀, hg_val q₁ ▸ left_mem_segment ℝ p₀ q₁.1,
    hg_val q₂ ▸ left_mem_segment ℝ p₀ q₂.1⟩

/-- Maximum cardinality of a segment thrackle among the segments of a finite planar point set `P`.
-/
noncomputable def maxThrackleCard (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  sSup {k : ℕ | ∃ T : Finset (SegmentOf P),
    IsSegmentThrackle P (T : Set (SegmentOf P)) ∧ T.card = k}

/-- Definitional unfolding of `maxThrackleCard`. -/
theorem maxThrackleCard_def (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    maxThrackleCard P =
      sSup {k : ℕ | ∃ T : Finset (SegmentOf P),
        IsSegmentThrackle P (T : Set (SegmentOf P)) ∧ T.card = k} := by
  rfl

private lemma thrackleCards_nonempty (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    {k : ℕ | ∃ T : Finset (SegmentOf P),
      IsSegmentThrackle P (T : Set (SegmentOf P)) ∧ T.card = k}.Nonempty :=
  ⟨0, ∅, fun _ _ hs ↦ False.elim (Finset.notMem_empty _ hs), Finset.card_empty⟩

private lemma thrackleCards_bddAbove (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    BddAbove {k : ℕ | ∃ T : Finset (SegmentOf P),
      IsSegmentThrackle P (T : Set (SegmentOf P)) ∧ T.card = k} :=
  ⟨Fintype.card (SegmentOf P), fun _ ⟨T, _, hk⟩ ↦ hk ▸ Finset.card_le_univ T⟩

/-- For any planar point set `P` in general position with `2 ≤ P.card`, the maximum cardinality of a
segment thrackle of `P` is either `P.card - 1` or `P.card`. -/
theorem maxThrackleCard_eq_sub_one_or_eq {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hcard : 2 ≤ P.card) :
    maxThrackleCard P = P.card - 1 ∨ maxThrackleCard P = P.card := by
  have hle : maxThrackleCard P ≤ P.card :=
    csSup_le (thrackleCards_nonempty P) fun _ ⟨T, hT, hk⟩ ↦
      hk ▸ card_le_of_isSegmentThrackle hP hT
  obtain ⟨T₀, hT₀, hcard₀⟩ := exists_isSegmentThrackle_card_eq_sub_one hcard
  have hge : P.card - 1 ≤ maxThrackleCard P :=
    le_csSup (thrackleCards_bddAbove P) ⟨T₀, hT₀, hcard₀⟩
  omega

/-- For any planar point set `P` in general position, the maximum thrackle cardinality equals the
independence number of `segmentDisjointnessGraph P`. -/
theorem maxThrackleCard_eq_indepNum {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) :
    maxThrackleCard P = (segmentDisjointnessGraph P).indepNum := by
  rw [maxThrackleCard_def, SimpleGraph.indepNum]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, SimpleGraph.isNIndepSet_iff,
    isIndepSet_segmentDisjointnessGraph_iff_isSegmentThrackle hP]

/-- For any planar point set `P` in general position with `2 ≤ P.card`, the independence number of
`segmentDisjointnessGraph P` is either `P.card - 1` or `P.card`. -/
theorem indepNum_segmentDisjointnessGraph_eq_sub_one_or_eq {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hcard : 2 ≤ P.card) :
    (segmentDisjointnessGraph P).indepNum = P.card - 1 ∨
      (segmentDisjointnessGraph P).indepNum = P.card := by
  rw [← maxThrackleCard_eq_indepNum hP]
  exact maxThrackleCard_eq_sub_one_or_eq hP hcard

end Thrackles

/-! ### 2. Connectivity Lower Bound and Segment-Subset API -/

section ConnectivityBound

/-- Combinatorial lower bound `((n - 2) / 2).choose 2 + ((n - 1) / 2).choose 2` for the vertex
connectivity of `segmentDisjointnessGraph P` on `n = P.card` planar points in general position. -/
def connectivityLowerBound (n : ℕ) : ℕ :=
  ((n - 2) / 2).choose 2 + ((n - 1) / 2).choose 2

/-- Definitional unfolding of `connectivityLowerBound`. -/
theorem connectivityLowerBound_def (n : ℕ) :
    connectivityLowerBound n = ((n - 2) / 2).choose 2 + ((n - 1) / 2).choose 2 := by
  rfl

/-- For `2 ≤ n`, `connectivityLowerBound n` coincides with the real floor-and-ceiling expression
`⌊((n : ℝ) - 2) / 2⌋₊.choose 2 + ⌈((n : ℝ) - 2) / 2⌉₊.choose 2`. -/
theorem connectivityLowerBound_eq_floor_ceil {n : ℕ} (hn : 2 ≤ n) :
    connectivityLowerBound n =
      (⌊((n : ℝ) - 2) / 2⌋₊).choose 2 + (⌈((n : ℝ) - 2) / 2⌉₊).choose 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : ((m + 2 : ℕ) : ℝ) - 2 = (m : ℝ) := by push_cast; ring
  have hfl : ⌊(m : ℝ) / 2⌋₊ = m / 2 := by
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · have hq : ((2 * q : ℕ) : ℝ) / 2 = (q : ℝ) := by push_cast; ring
      rw [hq, Nat.floor_natCast]; omega
    · have hfloor : ⌊((2 * q + 1 : ℕ) : ℝ) / 2⌋₊ = q := by
        rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
      rw [hfloor]; omega
  have hcl : ⌈(m : ℝ) / 2⌉₊ = (m + 1) / 2 := by
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · have hq : ((2 * q : ℕ) : ℝ) / 2 = (q : ℝ) := by push_cast; ring
      rw [hq, Nat.ceil_natCast]; omega
    · have hceil : ⌈((2 * q + 1 : ℕ) : ℝ) / 2⌉₊ = q + 1 := by
        rw [Nat.ceil_eq_iff (by omega)]; push_cast; constructor <;> linarith
      rw [hceil]; omega
  rw [connectivityLowerBound_def, show m + 2 - 2 = m by omega,
    show m + 2 - 1 = m + 1 by omega, hsub, hfl, hcl]

private lemma two_mul_choose_two_nat (x : ℕ) : 2 * x.choose 2 = x * (x - 1) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [show (x + 1).choose 2 = x + x.choose 2 by
        simpa only [Nat.choose_one_right] using Nat.choose_succ_succ x 1,
      mul_add, ih, Nat.add_sub_cancel]
    rcases x with _ | x
    · rfl
    · rw [Nat.add_sub_cancel]; ring

/-- Twice `x.choose 2` in `ℤ` equals `(x : ℤ) * ((x : ℤ) - 1)`. -/
theorem two_mul_choose_two_int (x : ℕ) :
    (2 * (x.choose 2 : ℤ)) = (x : ℤ) * ((x : ℤ) - 1) := by
  have h := congrArg (Nat.cast (R := ℤ)) (two_mul_choose_two_nat x)
  rcases x with _ | x
  · simp
  · rw [Nat.add_sub_cancel] at h; push_cast at h ⊢; linarith

/-- Step recurrence for `connectivityLowerBound` when incrementing `n ≥ 2` by `2`. -/
theorem connectivityLowerBound_add_two {n : ℕ} (hn : 2 ≤ n) :
    connectivityLowerBound (n + 2) = connectivityLowerBound n + (n - 2) := by
  have hc1 : ((n - 2) / 2 + 1).choose 2 = (n - 2) / 2 + ((n - 2) / 2).choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ ((n - 2) / 2) 1
  have hc2 : ((n - 1) / 2 + 1).choose 2 = (n - 1) / 2 + ((n - 1) / 2).choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ ((n - 1) / 2) 1
  rw [connectivityLowerBound_def, connectivityLowerBound_def,
    show (n + 2 - 2) / 2 = (n - 2) / 2 + 1 by omega,
    show (n + 2 - 1) / 2 = (n - 1) / 2 + 1 by omega, hc1, hc2]
  omega

/-- Convexity lower bound `connectivityLowerBound (u + v + 2) ≤ u.choose 2 + v.choose 2`. -/
theorem connectivityLowerBound_le_add_choose_two (u v : ℕ) :
    connectivityLowerBound (u + v + 2) ≤ u.choose 2 + v.choose 2 := by
  suffices h : 2 * (connectivityLowerBound (u + v + 2) : ℤ) ≤
      2 * ((u.choose 2 + v.choose 2 : ℕ) : ℤ) by
    have hnat : 2 * connectivityLowerBound (u + v + 2) ≤ 2 * (u.choose 2 + v.choose 2) := by
      exact_mod_cast h
    omega
  have hm1 : (u + v + 2 - 2) / 2 = (u + v) / 2 := by omega
  have hm2 : (u + v + 2 - 1) / 2 = (u + v + 1) / 2 := by omega
  rw [connectivityLowerBound_def, hm1, hm2, Nat.cast_add, Nat.cast_add, mul_add, mul_add,
    two_mul_choose_two_int, two_mul_choose_two_int, two_mul_choose_two_int, two_mul_choose_two_int]
  rcases Nat.even_or_odd' (u + v) with ⟨k, hsum | hsum⟩
  · have hd1 : (u + v) / 2 = k := by omega
    have hd2 : (u + v + 1) / 2 = k := by omega
    rw [hd1, hd2]
    have hv_eq : (v : ℤ) = 2 * (k : ℤ) - (u : ℤ) := by omega
    rw [hv_eq]
    nlinarith [sq_nonneg ((u : ℤ) - (k : ℤ))]
  · have hd1 : (u + v) / 2 = k := by omega
    have hd2 : (u + v + 1) / 2 = k + 1 := by omega
    rw [hd1, hd2]
    have hv_eq : (v : ℤ) = 2 * (k : ℤ) + 1 - (u : ℤ) := by omega
    rw [hv_eq]
    push_cast
    rcases le_or_gt u k with huk | hku
    · have h1 : (u : ℤ) ≤ (k : ℤ) := by exact_mod_cast huk
      nlinarith
    · have h1 : (k : ℤ) + 1 ≤ (u : ℤ) := by exact_mod_cast hku
      nlinarith

private lemma orientDet_pos_of_mem_segment {a b u v z : EuclideanSpace ℝ (Fin 2)}
    (hu : 0 < orientDet a b u) (hv : 0 < orientDet a b v) (hz : z ∈ segment ℝ u v) :
    0 < orientDet a b z := by
  rw [segment_eq_image] at hz; rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [orientDet_affineComb_right]; rcases eq_or_lt_of_le ht0 with rfl | _ <;> nlinarith

private lemma orientDet_nonpos_of_mem_segment {a b u v z : EuclideanSpace ℝ (Fin 2)}
    (hu : orientDet a b u ≤ 0) (hv : orientDet a b v ≤ 0) (hz : z ∈ segment ℝ u v) :
    orientDet a b z ≤ 0 := by
  rw [segment_eq_image] at hz; rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [orientDet_affineComb_right]; nlinarith

/-- A closed segment `ab` is disjoint from `uv` when `u` and `v` lie strictly on the positive side
of the directed line `ab`. -/
theorem disjoint_segment_of_orientDet_pos {a b u v : EuclideanSpace ℝ (Fin 2)}
    (hu : 0 < orientDet a b u) (hv : 0 < orientDet a b v) :
    Disjoint (segment ℝ a b) (segment ℝ u v) :=
  Set.disjoint_left.mpr fun _ hzab hzuv ↦ by
    linarith [orientDet_eq_zero_of_mem_segment hzab, orientDet_pos_of_mem_segment hu hv hzuv]

/-- Two closed segments `pq` and `uv` are disjoint when `p, q` lie on the nonpositive side and
`u, v` lie on the strictly positive side of the directed line `ab`. -/
theorem disjoint_segments_of_orientDet_nonpos_pos {a b p q u v : EuclideanSpace ℝ (Fin 2)}
    (hp : orientDet a b p ≤ 0) (hq : orientDet a b q ≤ 0)
    (hu : 0 < orientDet a b u) (hv : 0 < orientDet a b v) :
    Disjoint (segment ℝ p q) (segment ℝ u v) :=
  Set.disjoint_left.mpr fun _ hzpq hzuv ↦ by
    linarith [orientDet_nonpos_of_mem_segment hp hq hzpq, orientDet_pos_of_mem_segment hu hv hzuv]

private def embedSegmentOf {U P : Finset (EuclideanSpace ℝ (Fin 2))} (hUP : U ⊆ P) :
    SegmentOf U ↪ SegmentOf P where
  toFun s := ⟨s.1, let ⟨u, hu, v, hv, huv, hs⟩ := mem_pointSegments_iff.mp s.2
    mem_pointSegments_iff.mpr ⟨u, hUP hu, v, hUP hv, huv, hs⟩⟩
  inj' _ _ h := SegmentOf.ext (Subtype.mk.inj h)

/-- Finset of segments of `P` with both endpoints in a subset `U ⊆ P`. -/
noncomputable def segsWithin {U P : Finset (EuclideanSpace ℝ (Fin 2))} (hUP : U ⊆ P) :
    Finset (SegmentOf P) := Finset.univ.map (embedSegmentOf hUP)

/-- Cardinality of `segsWithin hUP` equals `U.card.choose 2`. -/
theorem card_segsWithin {U P : Finset (EuclideanSpace ℝ (Fin 2))} (hUP : U ⊆ P) :
    (segsWithin hUP).card = U.card.choose 2 := by
  rw [segsWithin, Finset.card_map, Finset.card_univ, card_segmentOf]

/-- Membership characterization for `segsWithin hUP`. -/
theorem mem_segsWithin_iff {U P : Finset (EuclideanSpace ℝ (Fin 2))} (hUP : U ⊆ P)
    {t : SegmentOf P} : t ∈ segsWithin hUP ↔ ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ t.1 = segment ℝ u v := by
  rw [segsWithin, Finset.mem_map]
  constructor
  · rintro ⟨s, _, rfl⟩; exact mem_pointSegments_iff.mp s.2
  · rintro ⟨u, hu, v, hv, huv, ht⟩
    exact ⟨mkSegmentOf hu hv huv, Finset.mem_univ _,
      SegmentOf.ext ((mkSegmentOf_val hu hv huv).trans ht.symm)⟩

/-- Disjoint subsets `U₁, U₂ ⊆ P` induce disjoint segment subsets `segsWithin hU₁` and
`segsWithin hU₂`. -/
theorem disjoint_segsWithin {U₁ U₂ P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hU₁ : U₁ ⊆ P) (hU₂ : U₂ ⊆ P) (hdisj : Disjoint U₁ U₂) :
    Disjoint (segsWithin hU₁) (segsWithin hU₂) := by
  refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
  obtain ⟨u₁, hu₁, v₁, _, huv₁, heq₁⟩ := (mem_segsWithin_iff hU₁).mp ht₁
  obtain ⟨u₂, hu₂, v₂, hv₂, huv₂, heq₂⟩ := (mem_segsWithin_iff hU₂).mp ht₂
  have hseg := (segment_eq_segment_iff huv₁ huv₂).mp (heq₁.symm.trans heq₂)
  rcases Set.mem_insert_iff.mp (hseg ▸ Set.mem_insert u₁ {v₁}) with rfl | hu₁v₂
  · exact Finset.disjoint_left.mp hdisj hu₁ hu₂
  · exact Finset.disjoint_left.mp hdisj hu₁ (Set.mem_singleton_iff.mp hu₁v₂ ▸ hv₂)

/-- Every vertex `e` of `segmentDisjointnessGraph P` on a general-position planar point set `P` has
at least `connectivityLowerBound P.card` neighbors. -/
theorem connectivityLowerBound_le_ncard_neighborSet {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (e : SegmentOf P) :
    connectivityLowerBound P.card ≤ ((segmentDisjointnessGraph P).neighborSet e).ncard := by
  classical
  obtain ⟨x, hx, y, hy, hxy, he_eq⟩ := mem_pointSegments_iff.mp e.2
  have hcard2 : 2 ≤ P.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
  let R : Finset (EuclideanSpace ℝ (Fin 2)) := (P.erase x).erase y
  have hR_card : R.card = P.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩), Finset.card_erase_of_mem hx]
    omega
  have hRP : R ⊆ P := (Finset.erase_subset y _).trans (Finset.erase_subset x P)
  let Ppos : Finset (EuclideanSpace ℝ (Fin 2)) := R.filter (fun z ↦ 0 < orientDet x y z)
  let Pneg : Finset (EuclideanSpace ℝ (Fin 2)) := R.filter (fun z ↦ ¬ 0 < orientDet x y z)
  have hpos_sub : Ppos ⊆ P := (Finset.filter_subset _ R).trans hRP
  have hneg_sub : Pneg ⊆ P := (Finset.filter_subset _ R).trans hRP
  have hdisj_pn : Disjoint Ppos Pneg := Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp
  have hsum_pn : Ppos.card + Pneg.card = P.card - 2 :=
    (Finset.card_filter_add_card_filter_not _).trans hR_card
  have hgp := isInGeneralPosition_iff_orientDet_ne_zero.mp hP
  have hneg_lt : ∀ z ∈ Pneg, orientDet x y z < 0 := fun z hz ↦ by
    have hzR : z ∈ R := (Finset.mem_filter.mp hz).1
    exact lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hz).2)
      (hgp hx hy (hRP hzR) hxy (Finset.ne_of_mem_erase hzR).symm
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hzR)).symm)
  let N₀ : Finset (SegmentOf P) := segsWithin hpos_sub ∪ segsWithin hneg_sub
  have hN₀_sub : (N₀ : Set (SegmentOf P)) ⊆ (segmentDisjointnessGraph P).neighborSet e := by
    intro t ht; rw [SimpleGraph.mem_neighborSet, segmentDisjointnessGraph_adj, he_eq]
    rcases Finset.mem_union.mp (Finset.mem_coe.mp ht) with hpos | hneg
    · obtain ⟨u, hu, v, hv, _, ht_eq⟩ := (mem_segsWithin_iff hpos_sub).mp hpos
      exact ht_eq ▸ disjoint_segment_of_orientDet_pos (Finset.mem_filter.mp hu).2
        (Finset.mem_filter.mp hv).2
    · obtain ⟨u, hu, v, hv, _, ht_eq⟩ := (mem_segsWithin_iff hneg_sub).mp hneg
      rw [ht_eq, segment_symm ℝ x y]
      exact disjoint_segment_of_orientDet_pos (by rw [orientDet_swap_left]; linarith [hneg_lt u hu])
        (by rw [orientDet_swap_left]; linarith [hneg_lt v hv])
  have hN₀_card : N₀.card = Ppos.card.choose 2 + Pneg.card.choose 2 := by
    rw [Finset.card_union_of_disjoint (disjoint_segsWithin hpos_sub hneg_sub hdisj_pn),
      card_segsWithin, card_segsWithin]
  have hbound : connectivityLowerBound P.card ≤ N₀.card := by
    have h1 := connectivityLowerBound_le_add_choose_two Ppos.card Pneg.card
    have h2 : Ppos.card + Pneg.card + 2 = P.card := by omega
    rwa [h2, ← hN₀_card] at h1
  exact hbound.trans ((Set.ncard_coe_finset N₀).symm.le.trans
    (Set.ncard_le_ncard hN₀_sub (Set.toFinite _)))

end ConnectivityBound

end Papers.arxiv_2303_16700
