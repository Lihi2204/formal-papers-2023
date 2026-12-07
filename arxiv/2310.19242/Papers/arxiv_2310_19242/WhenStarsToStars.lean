module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Asthana, Shreev Goyal, "Rainbow Stars
   and Rota's Basis Conjecture for Graphic Matroids", arXiv:2310.19242,
   https://arxiv.org/abs/2310.19242v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19242.DistinctCenters
public import Papers.arxiv_2310_19242.SameCenterStars

/-!
# Classification of When Stars-to-Stars Holds

Formalization of Section 3.6 of Asthana and Goyal (`arXiv:2310.19242v2`,
*"Rainbow Stars and Rota's Basis Conjecture for Graphic Matroids"*): for any connected finite-vertex
multigraph `G` edge-colored with `V(G).ncard - 1` colors so that every color class is a spanning
star (`IsMonoSpanningStarColoring G c`), `StarsToStars G c` holds if and only if all monochromatic
spanning stars share a common center or all have pairwise distinct centers.

## Main declarations

* `Papers.arxiv_2310_19242.degree_eq_card_filter_mono_isSpanningStarAt`: degree formula
  `G.degree v = s_v * (n - 2) + (n - 1)` in terms of the number `s_v` of monochromatic stars
  centered at `v`.
* `Papers.arxiv_2310_19242.card_filter_rainbow_eq_mono`: equality `r_v = s_v` between the counts
  of rainbow stars and monochromatic stars centered at `v` when `3 ≤ V(G).ncard`.
* `Papers.arxiv_2310_19242.card_filter_rainbow_le_one_of_ne_center`: color-edge-disjointness
  bound showing `r_v ≤ 1` whenever some monochromatic star is not centered at `v`.
* `Papers.arxiv_2310_19242.card_filter_mono_eq_zero_or_one_or_card`: trichotomy
  `s_v = 0 ∨ s_v = 1 ∨ s_v = Fintype.card ι` for every `v ∈ V(G)` when `3 ≤ V(G).ncard`.
* `Papers.arxiv_2310_19242.starsToStars_iff_same_center_or_distinct_centers`,
  `Papers.arxiv_2310_19242.starsToStars_iff_same_star_center_or_distinct_star_centers`:
  complete if-and-only-if classification for all `n ≥ 1`.

## Source correspondence

Source paper: Anant Asthana and Shreev Goyal, `arXiv:2310.19242v2` (`main.tex`):

* Section 3.6 (`\label{thm:main}`, lines 2128–2145):
  `degree_eq_card_filter_mono_isSpanningStarAt`, `card_filter_rainbow_eq_mono`,
  `card_filter_rainbow_le_one_of_ne_center`, `card_filter_mono_eq_zero_or_one_or_card`,
  `starsToStars_iff_same_center_or_distinct_centers`,
  `starsToStars_iff_same_star_center_or_distinct_star_centers`.

## Formalization Notes

None.
-/

public section

open Set Function Finset Graph
open scoped Graph

universe u v w

namespace Papers.arxiv_2310_19242

section WhenStarsToStars

variable {α : Type u} {β : Type v} {ι : Type w} {G : Graph α β} {c : β → ι} {D : Set (Graph α β)}

/-- In a finite-vertex multigraph with `2 ≤ V(G).ncard` and `Fintype.card ι = V(G).ncard - 1`,
if each color class `k : ι` is a spanning star centered at `mcenter k`, then the degree of every
`v ∈ V(G)` equals `s_v * (V(G).ncard - 2) + (V(G).ncard - 1)`, where `s_v` is the number of
monochromatic spanning stars centered at `v`. -/
theorem degree_eq_card_filter_mono_isSpanningStarAt [Finite V(G)] [Fintype ι] [DecidableEq α]
    (hcard : Fintype.card ι = V(G).ncard - 1) (h2 : 2 ≤ V(G).ncard)
    {mcenter : ι → α} (hmc : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (mcenter k))
    {v : α} (hv : v ∈ V(G)) :
    G.degree v = (Finset.univ.filter fun k : ι ↦ mcenter k = v).card * (V(G).ncard - 2) +
      (V(G).ncard - 1) := by
  have hmono : IsMonoSpanningTreeColoring G c :=
    (isMonoSpanningTreeColoring_def G c).mpr fun k ↦ (hmc k).isSpanningTree
  let C₁ := Finset.univ.filter fun k : ι ↦ mcenter k = v
  let C₂ := Finset.univ.filter fun k : ι ↦ ¬ mcenter k = v
  have hdeg_sum := hmono.degree_eq_sum v
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
    (fun k ↦ mcenter k = v) (fun k ↦ (colorClass G c k).degree v)
  have hcard_part : C₁.card + C₂.card = (Finset.univ : Finset ι).card := by
    have hs := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
      (fun k ↦ mcenter k = v) (fun _ ↦ (1 : ℕ))
    simpa [C₁, C₂] using hs
  have hC₁_sum : ∑ k ∈ C₁, (colorClass G c k).degree v = C₁.card * (V(G).ncard - 1) := by
    have h1 : ∀ k ∈ C₁, (colorClass G c k).degree v = V(G).ncard - 1 := by
      intro k hk
      have hkv : mcenter k = v := (Finset.mem_filter.mp hk).2
      exact hkv ▸ (hmc k).degree_center
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  have hC₂_sum : ∑ k ∈ C₂, (colorClass G c k).degree v = C₂.card := by
    have h1 : ∀ k ∈ C₂, (colorClass G c k).degree v = 1 := by
      intro k hk
      have hne : mcenter k ≠ v := (Finset.mem_filter.mp hk).2
      exact (hmc k).degree_of_ne hv hne.symm
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  change G.degree v = C₁.card * (V(G).ncard - 2) + (V(G).ncard - 1)
  rw [hdeg_sum, ← hpart, hC₁_sum, hC₂_sum]
  have hsplit : V(G).ncard - 1 = (V(G).ncard - 2) + 1 := by omega
  rw [hsplit, Nat.mul_add, mul_one, add_assoc, add_left_cancel_iff]
  rw [← hsplit, ← hcard, ← Finset.card_univ, ← hcard_part]

/-- When `3 ≤ V(G).ncard` and `Fintype.card ι = V(G).ncard - 1`, in any rainbow spanning star
decomposition `D`, the number `r_v` of rainbow spanning stars centered at `v ∈ V(G)` equals the
number `s_v` of monochromatic spanning stars centered at `v`. -/
theorem card_filter_rainbow_eq_mono [Finite V(G)] [Fintype ι] [DecidableEq α]
    (hcard : Fintype.card ι = V(G).ncard - 1) (h3 : 3 ≤ V(G).ncard)
    {mcenter : ι → α} (hmc : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (mcenter k))
    (hD : IsRainbowSpanningStarDecomp G c D) {v : α} (hv : v ∈ V(G))
    [DecidablePred fun S : Graph α β ↦ IsSpanningStarAt S G v] :
    (hD.isRainbowSpanningTreeDecomp.finite.toFinset.filter
        fun S ↦ IsSpanningStarAt S G v).card =
      (Finset.univ.filter fun k : ι ↦ mcenter k = v).card := by
  have hrb := degree_eq_card_filter_isSpanningStarAt hcard (by omega) hD hv
  have hmo := degree_eq_card_filter_mono_isSpanningStarAt hcard (by omega) hmc hv
  have hmul : (hD.isRainbowSpanningTreeDecomp.finite.toFinset.filter
        fun S ↦ IsSpanningStarAt S G v).card * (V(G).ncard - 2) =
      (Finset.univ.filter fun k : ι ↦ mcenter k = v).card * (V(G).ncard - 2) := by
    have heq := hrb.symm.trans hmo
    omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

/-- If some monochromatic spanning star `colorClass G c j` is centered at `mcenter j ≠ v`, then
any rainbow spanning star decomposition `D` contains at most one star centered at `v` (since
`colorClass G c j` has only a single edge incident with `v`, and every rainbow star centered at `v`
must use a color-`j` edge incident with `v`). -/
theorem card_filter_rainbow_le_one_of_ne_center [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    {mcenter : ι → α} (hmc : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (mcenter k))
    (hD : IsRainbowSpanningStarDecomp G c D) {v : α} (hv : v ∈ V(G))
    (hne : ∃ j : ι, mcenter j ≠ v)
    [DecidablePred fun S : Graph α β ↦ IsSpanningStarAt S G v] :
    (hD.isRainbowSpanningTreeDecomp.finite.toFinset.filter
        fun S ↦ IsSpanningStarAt S G v).card ≤ 1 := by
  obtain ⟨j, hj⟩ := hne
  have hDt := hD.isRainbowSpanningTreeDecomp
  refine Finset.card_le_one.mpr fun S₁ hS₁ S₂ hS₂ ↦ ?_
  obtain ⟨hS₁fin, hS₁at⟩ := Finset.mem_filter.mp hS₁
  obtain ⟨hS₂fin, hS₂at⟩ := Finset.mem_filter.mp hS₂
  have hS₁D : S₁ ∈ D := hDt.finite.mem_toFinset.mp hS₁fin
  have hS₂D : S₂ ∈ D := hDt.finite.mem_toFinset.mp hS₂fin
  have hT₁ : S₁.IsRainbowSpanningTree G c :=
    (hD.isRainbowSpanningStar_of_mem hS₁D).isRainbowSpanningTree
  have hT₂ : S₂.IsRainbowSpanningTree G c :=
    (hD.isRainbowSpanningStar_of_mem hS₂D).isRainbowSpanningTree
  obtain ⟨e₁, ⟨he₁S, hce₁⟩, -⟩ :=
    isRainbowSpanningTree_existsUnique_mem_edgeSet_color hcard hT₁ j
  obtain ⟨e₂, ⟨he₂S, hce₂⟩, -⟩ :=
    isRainbowSpanningTree_existsUnique_mem_edgeSet_color hcard hT₂ j
  have hlink₁ : (colorClass G c j).IsLink e₁ (mcenter j) v :=
    ((hmc j).isStarAt.inc_iff_isLink_center hj.symm).mp
      (colorClass_inc_iff.mpr ⟨(hS₁at.isStarAt.inc_center he₁S).mono hS₁at.le, hce₁⟩)
  have hlink₂ : (colorClass G c j).IsLink e₂ (mcenter j) v :=
    ((hmc j).isStarAt.inc_iff_isLink_center hj.symm).mp
      (colorClass_inc_iff.mpr ⟨(hS₂at.isStarAt.inc_center he₂S).mono hS₂at.le, hce₂⟩)
  have heq : e₁ = e₂ := ((hmc j).existsUnique_isLink hv hj.symm).unique hlink₁ hlink₂
  by_contra hSneq
  exact Set.disjoint_left.mp (hD.pairwise_disjoint hS₁D hS₂D hSneq) he₁S (heq ▸ he₂S)

/-- Under `3 ≤ V(G).ncard` and a rainbow spanning star decomposition `D`, the number `s_v` of
monochromatic spanning stars centered at `v ∈ V(G)` must equal `0`, `1`, or `Fintype.card ι`. -/
theorem card_filter_mono_eq_zero_or_one_or_card [Finite V(G)] [Fintype ι] [DecidableEq α]
    (hcard : Fintype.card ι = V(G).ncard - 1) (h3 : 3 ≤ V(G).ncard)
    {mcenter : ι → α} (hmc : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (mcenter k))
    (hD : IsRainbowSpanningStarDecomp G c D) {v : α} (hv : v ∈ V(G)) :
    let s := (Finset.univ.filter fun k : ι ↦ mcenter k = v).card
    s = 0 ∨ s = 1 ∨ s = Fintype.card ι := by
  classical
  by_cases hall : ∀ k : ι, mcenter k = v
  · right; right
    rw [Finset.filter_true_of_mem (fun k _ ↦ hall k), Finset.card_univ]
  · push Not at hall
    have hle := card_filter_rainbow_le_one_of_ne_center hcard hmc hD hv hall
    have heq := card_filter_rainbow_eq_mono hcard h3 hmc hD hv
    rw [heq] at hle
    omega

/-- **Main Classification Theorem**: for a connected finite-vertex multigraph
`G` edge-colored with `Fintype.card ι = V(G).ncard - 1` colors so that every color class is a
spanning star, `StarsToStars G c` holds if and only if all monochromatic spanning stars share a
common center or all have pairwise distinct centers. -/
theorem starsToStars_iff_same_center_or_distinct_centers [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningStarColoring G c) :
    StarsToStars G c ↔
      (∃ r : α, ∀ k : ι, IsSpanningStarAt (colorClass G c k) G r) ∨
        (∃ center : ι → α, Injective center ∧
          ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (center k)) := by
  classical
  constructor
  · intro hstars
    have hVpos : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hG.nonempty
    by_cases h1 : V(G).ncard = 1
    · have hzero : Fintype.card ι = 0 := by omega
      have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hzero
      obtain ⟨r, _⟩ := hG.nonempty
      exact Or.inl ⟨r, fun k ↦ hempty.elim k⟩
    · by_cases h2 : V(G).ncard = 2
      · have hone : Fintype.card ι = 1 := by omega
        obtain ⟨k₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
        have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        obtain ⟨r, hr⟩ := isSpanningStar_iff_exists_isSpanningStarAt.mp (hmono.isSpanningStar k₀)
        exact Or.inl ⟨r, fun k ↦ (Subsingleton.elim k k₀) ▸ hr⟩
      · have h3 : 3 ≤ V(G).ncard := by omega
        obtain ⟨D, hD⟩ := (starsToStars_def G c).mp hstars
        have hex : ∀ k : ι, ∃ r : α, IsSpanningStarAt (colorClass G c k) G r := fun k ↦
          isSpanningStar_iff_exists_isSpanningStarAt.mp (hmono.isSpanningStar k)
        let mcenter : ι → α := fun k ↦ (hex k).choose
        have hmc : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (mcenter k) := fun k ↦
          (hex k).choose_spec
        by_cases hsame : ∃ v ∈ V(G), ∀ k : ι, mcenter k = v
        · obtain ⟨r, _, hr⟩ := hsame
          exact Or.inl ⟨r, fun k ↦ hr k ▸ hmc k⟩
        · push Not at hsame
          refine Or.inr ⟨mcenter, fun j₁ j₂ heq ↦ ?_, hmc⟩
          have hv : mcenter j₁ ∈ V(G) := (hmc j₁).center_mem
          have hle := card_filter_rainbow_le_one_of_ne_center hcard hmc hD hv (hsame _ hv)
          rw [card_filter_rainbow_eq_mono hcard h3 hmc hD hv] at hle
          exact Finset.card_le_one.mp hle j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, rfl⟩)
            j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, heq.symm⟩)
  · rintro (hsame | hdist)
    · exact starsToStars_of_exists_same_center hG hcard hsame
    · exact starsToStars_of_distinct_centers hG hcard hdist

/-- Variant of `starsToStars_iff_same_center_or_distinct_centers` expressed directly in terms of
the unspanning star-center predicate `IsStarAt (colorClass G c k) r`. -/
theorem starsToStars_iff_same_star_center_or_distinct_star_centers [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningStarColoring G c) :
    StarsToStars G c ↔
      (∃ r : α, ∀ k : ι, IsStarAt (colorClass G c k) r) ∨
        (∃ center : ι → α, Injective center ∧
          ∀ k : ι, IsStarAt (colorClass G c k) (center k)) := by
  rw [starsToStars_iff_same_center_or_distinct_centers hG hcard hmono]
  refine or_congr ?_ ?_
  · exact exists_congr fun r ↦ forall_congr' fun k ↦
      isSpanningStarAt_iff_isStarAt_of_isSpanningStar (hmono.isSpanningStar k)
  · exact exists_congr fun center ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦
      isSpanningStarAt_iff_isStarAt_of_isSpanningStar (hmono.isSpanningStar k)

end WhenStarsToStars

end Papers.arxiv_2310_19242
