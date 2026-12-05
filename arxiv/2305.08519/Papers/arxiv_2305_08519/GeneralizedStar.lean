module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Beretta, A. Torcinovich, M. Pelillo, "On
   generalized KKT points for the Motzkin-Straus program", arXiv:2305.08519 (v2),
   https://arxiv.org/abs/2305.08519, DOI: https://doi.org/10.1007/s10898-024-01457-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2305_08519.TwoPartSegment

/-!
# Generalized Stars and Shared-Core Cliques

Formalizes the generalized-star and shared-core clique results in Section 8 (`\label{sec:binary}`,
lines 896–996) of `arXiv:2305.08519v2` (*On Generalized KKT Points for the Motzkin-Straus
Program* by Beretta, Torcinovich, and Pelillo) in `0_main.tex`
under standard Lean axioms:

1. **Generalized stars and support realizability outside `[1, b]` (`Papers.arxiv_2305_08519`)**:
   four-clause generalized-star predicate `IsGeneralizedStar` (`(GS1)–(GS4)`), star-graph
   characterization `isGeneralizedStar_starGraph_of_three_le_card` (with `Fin 3` specialization
   `isGeneralizedStar_starGraph_fin_three`), explicit two-part interior generalized-KKT theorem
   `twoPartInteriorVec_mem_gkktSet_of_isGeneralizedStar`, existential
   degree and integer-bound corollaries
   `exists_degree_twoPartInteriorVec_mem_gkktSet_of_isGeneralizedStar` and
   `exists_int_gt_one_forall_notMem_Icc_exists_mem_gkktSet_of_isGeneralizedStar`, and cherry
   support witness `genstar_starGraph_fin_three_support_witness`.
2. **Shared-core clique configurations (`Papers.arxiv_2305_08519`)**:
   shared-core configuration theorem `exists_gkktSet_sdiff_convexHull_of_pairwise_inter_eq` under
   `∀ ℓ, C ℓ ≠ Finset.univ.inf C`, exact equal-cardinality Corollary 3
   `exists_gkktSet_sdiff_convexHull_of_equal_card`, cardinality
   equality variant `exists_gkktSet_sdiff_convexHull_of_card_eq`, and concrete intended-domain
   witness `flowerCliquesFin4` (`exists_gkktSet_sdiff_convexHull_flowerCliquesFin4`).

## Main declarations

* `Papers.arxiv_2305_08519.IsGeneralizedStar`,
  `Papers.arxiv_2305_08519.isGeneralizedStar_def`,
  `Papers.arxiv_2305_08519.isGeneralizedStar_iff`,
  `Papers.arxiv_2305_08519.isGeneralizedStar_starGraph_of_three_le_card`,
  `Papers.arxiv_2305_08519.isGeneralizedStar_starGraph_fin_three`.
* Generalized star support realizability (`Papers.arxiv_2305_08519`):
  `twoPartInteriorVec_mem_gkktSet_of_isGeneralizedStar`,
  `exists_degree_twoPartInteriorVec_mem_gkktSet_of_isGeneralizedStar`,
  `exists_int_gt_one_forall_notMem_Icc_exists_mem_gkktSet_of_isGeneralizedStar`,
  `genstar_starGraph_fin_three_support_witness`.
* `Papers.arxiv_2305_08519.exists_gkktSet_sdiff_convexHull_of_pairwise_inter_eq`,
  `Papers.arxiv_2305_08519.exists_gkktSet_sdiff_convexHull_of_equal_card`,
  `Papers.arxiv_2305_08519.exists_gkktSet_sdiff_convexHull_of_card_eq`,
  `Papers.arxiv_2305_08519.flowerCliquesFin4`,
  `Papers.arxiv_2305_08519.exists_gkktSet_sdiff_convexHull_flowerCliquesFin4`.

## Source correspondence

Corresponds to `0_main.tex` (Section 8,
lines 896–996):
* `\label{def:gen_star}` (`(GS1)–(GS4)`, lines 897–907): `IsGeneralizedStar`,
  `isGeneralizedStar_def`, `isGeneralizedStar_iff`.
* Star proposition (lines 908–913): `isGeneralizedStar_starGraph_of_three_le_card`,
  `isGeneralizedStar_starGraph_fin_three`.
* `\label{thm:genstar}`, `\label{eq:gen-star-y}` (lines 915–945):
  `twoPartInteriorVec_mem_gkktSet_of_isGeneralizedStar`,
  `exists_degree_twoPartInteriorVec_mem_gkktSet_of_isGeneralizedStar`,
  `exists_int_gt_one_forall_notMem_Icc_exists_mem_gkktSet_of_isGeneralizedStar`,
  `genstar_starGraph_fin_three_support_witness`.
* `\label{fig:flower}`, `\label{eq:ratio-II}`
  (lines 951–996): `exists_gkktSet_sdiff_convexHull_of_pairwise_inter_eq`,
  `exists_gkktSet_sdiff_convexHull_of_equal_card`,
  `exists_gkktSet_sdiff_convexHull_of_card_eq`, `flowerCliquesFin4`,
  `exists_gkktSet_sdiff_convexHull_flowerCliquesFin4`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2305_08519

open SimpleGraph Function
open scoped Finset Matrix

/-! ### 1. Generalized Stars and Support Realizability Outside `[1, b]` -/

section GeneralizedStarDefs

/-- A graph `Γ` is a **generalized star** with core `H : Set W` if:
`(GS1)` `H` is nonempty and proper (`H ≠ Set.univ`), `(GS2)` every vertex of `H` is adjacent to
every vertex of `Hᶜ`, `(GS3)` `Γ.induce H` is complete whereas `Γ` is not complete, and `(GS4)`
`Γ.induce Hᶜ` is regular of some degree `d` and not complete. -/
def IsGeneralizedStar {W : Type u} (Γ : SimpleGraph W)
    (H : Set W) [(Γ.induce Hᶜ).LocallyFinite] : Prop :=
  (H.Nonempty ∧ H ≠ Set.univ) ∧
  (∀ u ∈ H, ∀ v ∈ Hᶜ, Γ.Adj u v) ∧
  (Γ.induce H = ⊤ ∧ Γ ≠ ⊤) ∧
  ((∃ d : ℕ, (Γ.induce Hᶜ).IsRegularOfDegree d) ∧ Γ.induce Hᶜ ≠ ⊤)

theorem isGeneralizedStar_def {W : Type u} (Γ : SimpleGraph W)
    (H : Set W) [(Γ.induce Hᶜ).LocallyFinite] :
    IsGeneralizedStar Γ H ↔
      (H.Nonempty ∧ H ≠ Set.univ) ∧
      (∀ u ∈ H, ∀ v ∈ Hᶜ, Γ.Adj u v) ∧
      (Γ.induce H = ⊤ ∧ Γ ≠ ⊤) ∧
      ((∃ d : ℕ, (Γ.induce Hᶜ).IsRegularOfDegree d) ∧ Γ.induce Hᶜ ≠ ⊤) := Iff.rfl

@[simp, grind =]
theorem isGeneralizedStar_iff {W : Type u} {Γ : SimpleGraph W}
    {H : Set W} [(Γ.induce Hᶜ).LocallyFinite] :
    IsGeneralizedStar Γ H ↔
      (H.Nonempty ∧ H ≠ Set.univ) ∧
      (∀ u ∈ H, ∀ v ∈ Hᶜ, Γ.Adj u v) ∧
      (Γ.induce H = ⊤ ∧ Γ ≠ ⊤) ∧
      ((∃ d : ℕ, (Γ.induce Hᶜ).IsRegularOfDegree d) ∧ Γ.induce Hᶜ ≠ ⊤) := Iff.rfl

/-- **Star graph proposition** (`0_main.tex:908–913`): any star graph `starGraph u` on a finite
vertex set `W` of cardinality at least `3` is a generalized star with core `{u}`. -/
theorem isGeneralizedStar_starGraph_of_three_le_card {W : Type u} [Fintype W] (u : W)
    (hcard : 3 ≤ Fintype.card W) [((starGraph u).induce ({u}ᶜ : Set W)).LocallyFinite] :
    IsGeneralizedStar (starGraph u) {u} := by
  classical
  have hcompl_card : 2 ≤ Fintype.card {w : W // w ≠ u} := by
    have hsum := Fintype.card_subtype_compl (p := fun w : W ↦ w = u)
    have h1 : Fintype.card {w : W // w = u} = 1 := Fintype.card_unique
    simp only [ne_eq, h1] at hsum ⊢
    omega
  have hex_pair : ∃ v₁ v₂ : W, v₁ ≠ u ∧ v₂ ≠ u ∧ v₁ ≠ v₂ := by
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card {w : W // w ≠ u})
    exact ⟨a.1, b.1, a.2, b.2, fun h ↦ hab (Subtype.ext h)⟩
  obtain ⟨v₁, v₂, hv₁, hv₂, hv₁₂⟩ := hex_pair
  rw [isGeneralizedStar_iff]
  refine ⟨⟨Set.singleton_nonempty u, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨⟨0, fun x ↦ ?_⟩, ?_⟩⟩
  · intro huniv
    have hv₁_mem : v₁ ∈ ({u} : Set W) := huniv ▸ Set.mem_univ v₁
    exact hv₁ (Set.mem_singleton_iff.mp hv₁_mem)
  · intro a ha b hb
    rw [Set.mem_singleton_iff.mp ha]
    exact starGraph_center_adj (Ne.symm hb)
  · ext ⟨a, ha⟩ ⟨b, hb⟩
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    simp
  · intro htop
    have hadj : (starGraph u).Adj v₁ v₂ := by rw [htop]; exact hv₁₂
    rw [starGraph_adj] at hadj
    exact hadj.2.elim hv₁ hv₂
  · rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [SimpleGraph.mem_neighborFinset, induce_adj, starGraph_adj] at hy
    exact hy.2.elim x.2 y.2
  · intro htop
    let x₁ : ↥(({u} : Set W)ᶜ) := ⟨v₁, hv₁⟩
    let x₂ : ↥(({u} : Set W)ᶜ) := ⟨v₂, hv₂⟩
    have hadj : ((starGraph u).induce ({u}ᶜ : Set W)).Adj x₁ x₂ := by
      rw [htop]; exact fun h ↦ hv₁₂ (congrArg Subtype.val h)
    rw [induce_adj, starGraph_adj] at hadj
    exact hadj.2.elim hv₁ hv₂

/-- The 3-vertex cherry graph `starGraph (2 : Fin 3)` is a generalized star with core `{2}`. -/
theorem isGeneralizedStar_starGraph_fin_three :
    IsGeneralizedStar (starGraph (2 : Fin 3)) {(2 : Fin 3)} :=
  isGeneralizedStar_starGraph_of_three_le_card (2 : Fin 3) (by decide)

end GeneralizedStarDefs

section GeneralizedStarTheorem

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Generalized star support realizability**: if `H` and `P` are
disjoint subsets of `V` such that `G.induce (H ∪ P)` is a generalized star with core `H` and
`G.induce P` is `d`-regular, then `1 < |P| - d`, and for every `c ∉ [1, |P| - d]`,
`twoPartInteriorVec P H 1 (|P| - d) c` belongs to `gkktSet G c` and has support `H ∪ P`. -/
theorem twoPartInteriorVec_mem_gkktSet_of_isGeneralizedStar
    {H P : Finset V} (hHP : Disjoint H P)
    (hstar : IsGeneralizedStar (G.induce ((H ∪ P : Finset V) : Set V))
      {u : ↥((H ∪ P : Finset V) : Set V) | (u : V) ∈ H})
    {d : ℕ} (hd : (G.induce (P : Set V)).IsRegularOfDegree d) :
    (1 : ℤ) < (P.card : ℤ) - (d : ℤ) ∧
      ∀ c ∉ Set.Icc (1 : ℝ) ((P.card : ℝ) - (d : ℝ)),
        twoPartInteriorVec P H 1 ((P.card : ℝ) - (d : ℝ)) c ∈ gkktSet G c ∧
          suppFinset (twoPartInteriorVec P H 1 ((P.card : ℝ) - (d : ℝ)) c) = H ∪ P := by
  let Hsub : Set ↥((H ∪ P : Finset V) : Set V) :=
    {u : ↥((H ∪ P : Finset V) : Set V) | (u : V) ∈ H}
  obtain ⟨⟨hHsub_ne, _⟩, hadj_sub, ⟨hHtop, hΓne⟩, _⟩ := isGeneralizedStar_iff.mp hstar
  have hHne : H.Nonempty := by
    obtain ⟨u, hu⟩ := hHsub_ne
    exact ⟨u.1, hu⟩
  have hmem_compl : ∀ u : ↥((H ∪ P : Finset V) : Set V), u ∈ Hsubᶜ ↔ u.1 ∈ P := by
    intro u
    change u.1 ∉ H ↔ u.1 ∈ P
    exact ⟨fun hnH ↦ (Finset.mem_union.mp u.2).resolve_left hnH,
      fun hP ↦ Finset.disjoint_right.mp hHP hP⟩
  have hadjHP : ∀ i ∈ H, ∀ j ∈ P, G.Adj i j := by
    intro i hi j hj
    let ui : ↥((H ∪ P : Finset V) : Set V) := ⟨i, Finset.mem_union_left _ hi⟩
    let uj : ↥((H ∪ P : Finset V) : Set V) := ⟨j, Finset.mem_union_right _ hj⟩
    exact hadj_sub ui hi uj ((hmem_compl uj).mpr hj)
  have hHcliq : G.IsClique (H : Set V) := by
    intro i₁ hi₁ i₂ hi₂ hne
    let u₁ : ↥Hsub := ⟨⟨i₁, Finset.mem_union_left _ hi₁⟩, hi₁⟩
    let u₂ : ↥Hsub := ⟨⟨i₂, Finset.mem_union_left _ hi₂⟩, hi₂⟩
    have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (congrArg (fun z : ↥Hsub ↦ z.1.1) h)
    have hadj' : ((G.induce ((H ∪ P : Finset V) : Set V)).induce Hsub).Adj u₁ u₂ := by
      rw [hHtop]; exact hu_ne
    exact hadj'
  have hex_nonadj : ∃ j₁ ∈ P, ∃ j₂ ∈ P, j₁ ≠ j₂ ∧ ¬ G.Adj j₁ j₂ := by
    by_contra! hall
    apply hΓne
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
    refine ⟨G.ne_of_adj, fun huv ↦ ?_⟩
    rcases Finset.mem_union.mp hu with huH | huP <;> rcases Finset.mem_union.mp hv with hvH | hvP
    · exact hHcliq huH hvH huv
    · exact hadjHP u huH v hvP
    · exact (hadjHP v hvH u huP).symm
    · exact hall u huP v hvP huv
  obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂, hnotadj⟩ := hex_nonadj
  have hPne : P.Nonempty := ⟨j₁, hj₁⟩
  have hcardP_ge2 : 2 ≤ P.card := Finset.one_lt_card.mpr ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩
  have hd_bound : d + 2 ≤ P.card := by
    have hd_j₁ : d = (P.filter (G.Adj j₁)).card := by
      rw [← hd ⟨j₁, hj₁⟩, degree_induce_eq_card_filter_adj G]
    have hsub_erase : P.filter (G.Adj j₁) ⊆ (P.erase j₁).erase j₂ := by
      intro w hw
      obtain ⟨hwP, hadjw⟩ := Finset.mem_filter.mp hw
      have hw_ne_j₁ : w ≠ j₁ := (G.ne_of_adj hadjw).symm
      have hw_ne_j₂ : w ≠ j₂ := fun h ↦ hnotadj (h ▸ hadjw)
      exact Finset.mem_erase.mpr ⟨hw_ne_j₂, Finset.mem_erase.mpr ⟨hw_ne_j₁, hwP⟩⟩
    have hj₂_mem : j₂ ∈ P.erase j₁ := Finset.mem_erase.mpr ⟨hj₁₂.symm, hj₂⟩
    have hcard_er : ((P.erase j₁).erase j₂).card = P.card - 2 := by
      rw [Finset.card_erase_of_mem hj₂_mem, Finset.card_erase_of_mem hj₁]
      omega
    have hd_le : d ≤ P.card - 2 := by
      rw [hd_j₁, ← hcard_er]
      exact Finset.card_le_card hsub_erase
    omega
  have hHreg : ∃ dH : ℕ, (G.induce (H : Set V)).IsRegularOfDegree dH :=
    (isRegularOfDegree_induce_iff_isEquitableFamily_unit G hHne).mpr
      (IsClique.isEquitableFamily hHcliq (fun _ ↦ hHne)
        (fun a b hab ↦ absurd (Subsingleton.elim a b) hab) (fun _ ↦ Finset.Subset.rfl))
  have hhr : IsEquitableFamily G ![P, H] := by
    rw [isEquitableFamily_iff_isRegularOfDegree_and_neighbor_card_eq G]
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      exact ⟨⟨hPne, ⟨d, hd⟩⟩, ⟨hHne, hHreg⟩⟩
    · intro ℓ m hne
      fin_cases ℓ <;> fin_cases m
      · exact absurd rfl hne
      · exact hHP.symm
      · exact hHP
      · exact absurd rfl hne
    · intro ℓ m hne
      fin_cases ℓ <;> fin_cases m
      · exact absurd rfl hne
      · refine ⟨H.card, fun j hj ↦ ?_⟩
        have hEq : H ∩ G.neighborFinset j = H :=
          Finset.inter_eq_left.mpr fun i hi ↦
            (G.mem_neighborFinset j i).mpr (hadjHP i hi j hj).symm
        exact congrArg Finset.card hEq
      · refine ⟨P.card, fun i hi ↦ ?_⟩
        have hEq : P ∩ G.neighborFinset i = P :=
          Finset.inter_eq_left.mpr fun j hj ↦ (G.mem_neighborFinset i j).mpr (hadjHP i hi j hj)
        exact congrArg Finset.card hEq
      · exact absurd rfl hne
  obtain ⟨i₀, hi₀⟩ := hHne
  have hα₁ : twoPartAlpha₁ G P H = 1 := by
    rw [twoPartAlpha₁_apply]
    have he01 : (G.edgeDensity P H : ℝ) = (G.edgeDensity {j₁} H : ℝ) := hhr.edgeDensity_eq 0 1 hj₁
    have he11 : (G.edgeDensity H H : ℝ) = (G.edgeDensity {i₀} H : ℝ) := hhr.edgeDensity_eq 1 1 hi₀
    have hPH : (H.card : ℝ) * (G.edgeDensity P H : ℝ) = (H.card : ℝ) := by
      rw [he01, ← card_filter_adj_real_eq_card_mul_edgeDensity G]
      have hfilt : H.filter (G.Adj j₁) = H :=
        Finset.filter_eq_self.mpr fun i hi ↦ (hadjHP i hi j₁ hj₁).symm
      rw [hfilt]
    have hHH : (H.card : ℝ) * (G.edgeDensity H H : ℝ) = (H.card : ℝ) - 1 := by
      rw [he11, ← card_filter_adj_real_eq_card_mul_edgeDensity G]
      have hfilt : H.filter (G.Adj i₀) = H.erase i₀ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hi, hadj⟩ ↦ ⟨(G.ne_of_adj hadj).symm, hi⟩,
          fun ⟨hne, hi⟩ ↦ ⟨hi, hHcliq hi₀ hi hne.symm⟩⟩
      rw [hfilt, Finset.card_erase_of_mem hi₀, Nat.cast_sub (Finset.card_pos.mpr ⟨i₀, hi₀⟩),
        Nat.cast_one]
    linarith
  have hα₂ : twoPartAlpha₂ G P H = (P.card : ℝ) - (d : ℝ) := by
    rw [twoPartAlpha₂_apply]
    have he10 : (G.edgeDensity H P : ℝ) = (G.edgeDensity {i₀} P : ℝ) := hhr.edgeDensity_eq 1 0 hi₀
    have he00 : (G.edgeDensity P P : ℝ) = (G.edgeDensity {j₁} P : ℝ) := hhr.edgeDensity_eq 0 0 hj₁
    have hHP_d : (P.card : ℝ) * (G.edgeDensity H P : ℝ) = (P.card : ℝ) := by
      rw [he10, ← card_filter_adj_real_eq_card_mul_edgeDensity G]
      have hfilt : P.filter (G.Adj i₀) = P :=
        Finset.filter_eq_self.mpr fun j hj ↦ hadjHP i₀ hi₀ j hj
      rw [hfilt]
    have hPP_d : (P.card : ℝ) * (G.edgeDensity P P : ℝ) = (d : ℝ) := by
      rw [he00, ← card_filter_adj_real_eq_card_mul_edgeDensity G,
        ← degree_induce_eq_card_filter_adj G ⟨j₁, hj₁⟩, hd ⟨j₁, hj₁⟩]
    linarith
  have hle_1b : (1 : ℝ) ≤ (P.card : ℝ) - (d : ℝ) := by
    have hle_nat : (d : ℝ) + 2 ≤ (P.card : ℝ) := mod_cast hd_bound
    linarith
  refine ⟨by omega, fun c hc ↦ ?_⟩
  have hc_minmax : c ∉ Set.Icc (min (twoPartAlpha₁ G P H) (twoPartAlpha₂ G P H))
      (max (twoPartAlpha₁ G P H) (twoPartAlpha₂ G P H)) := by
    rwa [hα₁, hα₂, min_eq_left hle_1b, max_eq_right hle_1b]
  have hgkkt := twoPartInteriorVec_mem_gkktSet G hhr hc_minmax
  rw [hα₁, hα₂] at hgkkt
  have hc_minmax' : c ∉ Set.Icc (min (1 : ℝ) ((P.card : ℝ) - (d : ℝ)))
      (max (1 : ℝ) ((P.card : ℝ) - (d : ℝ))) := by
    rwa [min_eq_left hle_1b, max_eq_right hle_1b]
  have hsupp := suppFinset_twoPartInteriorVec_eq hPne ⟨i₀, hi₀⟩ hc_minmax'
  rw [Finset.union_comm P H] at hsupp
  exact ⟨hgkkt, hsupp⟩

/-- **Explicit two-part interior generalized KKT witness on a generalized star**: if `H` and `P`
are disjoint and `G.induce (H ∪ P)` is a generalized star with core `H`, then `G.induce P` is
`d`-regular for some `d` with `d + 2 ≤ P.card`, and for every
`c ∉ [1, (P.card : ℝ) - (d : ℝ)]` the explicit vector
`twoPartInteriorVec P H 1 ((P.card : ℝ) - (d : ℝ)) c` belongs to `gkktSet G c` and has support
`H ∪ P`. -/
theorem exists_degree_twoPartInteriorVec_mem_gkktSet_of_isGeneralizedStar
    {H P : Finset V} (hHP : Disjoint H P)
    (hstar : IsGeneralizedStar (G.induce ((H ∪ P : Finset V) : Set V))
      {u : ↥((H ∪ P : Finset V) : Set V) | (u : V) ∈ H}) :
    ∃ d : ℕ, d + 2 ≤ P.card ∧ (G.induce (P : Set V)).IsRegularOfDegree d ∧
      ∀ c ∉ Set.Icc (1 : ℝ) ((P.card : ℝ) - (d : ℝ)),
        twoPartInteriorVec P H 1 ((P.card : ℝ) - (d : ℝ)) c ∈ gkktSet G c ∧
          suppFinset (twoPartInteriorVec P H 1 ((P.card : ℝ) - (d : ℝ)) c) = H ∪ P := by
  let Hsub : Set ↥((H ∪ P : Finset V) : Set V) :=
    {u : ↥((H ∪ P : Finset V) : Set V) | (u : V) ∈ H}
  obtain ⟨_, _, _, ⟨⟨d₀, hd₀⟩, _⟩⟩ := isGeneralizedStar_iff.mp hstar
  have hmem_compl : ∀ u : ↥((H ∪ P : Finset V) : Set V), u ∈ Hsubᶜ ↔ u.1 ∈ P := fun u ↦
    ⟨fun hnH ↦ (Finset.mem_union.mp u.2).resolve_left hnH,
      fun hP ↦ Finset.disjoint_right.mp hHP hP⟩
  have hisoP : (G.induce ((H ∪ P : Finset V) : Set V)).induce Hsubᶜ ≃g G.induce (P : Set V) :=
    { toFun := fun w ↦ ⟨w.1.1, (hmem_compl w.1).mp w.2⟩
      invFun := fun v ↦ ⟨⟨v.1, Finset.mem_union_right _ v.2⟩,
        (hmem_compl ⟨v.1, Finset.mem_union_right _ v.2⟩).mpr v.2⟩
      left_inv := fun w ↦ by ext; rfl
      right_inv := fun v ↦ by ext; rfl
      map_rel_iff' := Iff.rfl }
  have hd : (G.induce (P : Set V)).IsRegularOfDegree d₀ :=
    (iso_isRegularOfDegree_iff hisoP).mp hd₀
  obtain ⟨hgt, hmem⟩ := twoPartInteriorVec_mem_gkktSet_of_isGeneralizedStar G hHP hstar hd
  exact ⟨d₀, by omega, hd, hmem⟩

/-- **Support realizability on generalized stars**: if `H` and `P` are disjoint finite subsets of
`V` and `G.induce (H ∪ P)` is a generalized star with core `H`, then there exists an integer
`b > 1` such that for every `c ∉ [1, b]`, `gkktSet G c` contains a vector with support `H ∪ P`. -/
theorem exists_int_gt_one_forall_notMem_Icc_exists_mem_gkktSet_of_isGeneralizedStar
    {H P : Finset V} (hHP : Disjoint H P)
    (hstar : IsGeneralizedStar (G.induce ((H ∪ P : Finset V) : Set V))
      {u : ↥((H ∪ P : Finset V) : Set V) | (u : V) ∈ H}) :
    ∃ b : ℤ, 1 < b ∧ ∀ c ∉ Set.Icc (1 : ℝ) (b : ℝ),
      ∃ x ∈ gkktSet G c, suppFinset x = H ∪ P := by
  obtain ⟨d, hd_bound, _, hmem⟩ :=
    exists_degree_twoPartInteriorVec_mem_gkktSet_of_isGeneralizedStar G hHP hstar
  refine ⟨(P.card : ℤ) - (d : ℤ), by omega, fun c hc ↦ ?_⟩
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hc
  obtain ⟨hgkkt, hsupp⟩ := hmem c hc
  exact ⟨twoPartInteriorVec P H 1 ((P.card : ℝ) - (d : ℝ)) c, hgkkt, hsupp⟩

end GeneralizedStarTheorem

/-! ### 2. Shared-Core Clique Configurations -/

section SharedCoreCliques

private lemma exists_weights_of_mem_convexHull_range {ι E : Type*} [Fintype ι] [AddCommGroup E]
    [Module ℝ E] {g : ι → E} {x : E} (hx : x ∈ convexHull ℝ (Set.range g)) :
    ∃ w : ι → ℝ, x = ∑ ℓ : ι, w ℓ • g ℓ := by
  classical
  have hsub : convexHull ℝ (Set.range g) ⊆ {z : E | ∃ w : ι → ℝ, z = ∑ ℓ : ι, w ℓ • g ℓ} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨ℓ₀, rfl⟩
      exact ⟨Pi.single ℓ₀ 1, by simp⟩
    · rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ a b _ _ _
      refine ⟨a • w₁ + b • w₂, ?_⟩
      simp_rw [Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc, Finset.sum_add_distrib,
        ← Finset.smul_sum]
  exact hsub hx

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma exists_gkktSet_sdiff_convexHull_aux
    {q : ℕ} (hq : 2 ≤ q) {C : Fin q → Finset V}
    (hclique : ∀ ℓ, G.IsClique (C ℓ : Set V))
    (hH : (Finset.univ.inf C).Nonempty)
    (hinter : ∀ ⦃ℓ m⦄, ℓ ≠ m → C ℓ ∩ C m = Finset.univ.inf C)
    (hPne_init : ((Finset.univ.biUnion C) \ Finset.univ.inf C).Nonempty)
    (hPreg : ∃ d : ℕ,
      (G.induce (((Finset.univ.biUnion C) \ Finset.univ.inf C : Finset V) :
        Set V)).IsRegularOfDegree d)
    (hPncomp :
      G.induce (((Finset.univ.biUnion C) \ Finset.univ.inf C : Finset V) : Set V) ≠ ⊤)
    (hproper : ∀ ℓ, C ℓ ≠ Finset.univ.inf C) :
    ∃ c₀ b : ℝ, c₀ < 1 ∧ 1 < b ∧
      b ≤ (((Finset.univ.biUnion C) \ Finset.univ.inf C).card : ℝ) ∧
      ∀ c : ℝ, c ∉ ({c₀} : Set ℝ) ∪ Set.Icc 1 b →
        ∃ x ∈ gkktSet G c \ convexHull ℝ (Set.range fun ℓ ↦ charVec (C ℓ)),
          suppFinset x = Finset.univ.biUnion C := by
  let U : Finset V := Finset.univ.biUnion C
  let H : Finset V := Finset.univ.inf C
  let P : Finset V := U \ H
  let ℓ₀ : Fin q := ⟨0, by omega⟩
  have hH_sub_C : ∀ ℓ : Fin q, H ⊆ C ℓ := fun ℓ ↦ Finset.inf_le (Finset.mem_univ ℓ)
  have hH_sub_U : H ⊆ U :=
    (hH_sub_C ℓ₀).trans (Finset.subset_biUnion_of_mem C (Finset.mem_univ ℓ₀))
  have hHP_disj : Disjoint H P := Finset.disjoint_sdiff
  have hHP_union : H ∪ P = U := Finset.union_sdiff_of_subset hH_sub_U
  have hstar : IsGeneralizedStar (G.induce ((H ∪ P : Finset V) : Set V))
      {u : ↥((H ∪ P : Finset V) : Set V) | (u : V) ∈ H} := by
    let Hsub : Set ↥((H ∪ P : Finset V) : Set V) :=
      {u : ↥((H ∪ P : Finset V) : Set V) | (u : V) ∈ H}
    have hiso : (G.induce (P : Set V)) ≃g
        (G.induce ((H ∪ P : Finset V) : Set V)).induce Hsubᶜ :=
      { toFun := fun v ↦ ⟨⟨v.1, Finset.mem_union_right _ v.2⟩,
          Finset.disjoint_right.mp hHP_disj v.2⟩
        invFun := fun w ↦ ⟨w.1.1, (Finset.mem_union.mp w.1.2).resolve_left w.2⟩
        left_inv := fun v ↦ by ext; rfl
        right_inv := fun w ↦ by ext; rfl
        map_rel_iff' := Iff.rfl }
    have hPncomp_sub : (G.induce ((H ∪ P : Finset V) : Set V)).induce Hsubᶜ ≠ ⊤ := by
      intro htop
      apply hPncomp
      ext ⟨u, huP⟩ ⟨v, hvP⟩
      simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
      refine ⟨G.ne_of_adj, fun huv ↦ ?_⟩
      let u' : ↥Hsubᶜ := ⟨⟨u, Finset.mem_union_right _ huP⟩,
        Finset.disjoint_right.mp hHP_disj huP⟩
      let v' : ↥Hsubᶜ := ⟨⟨v, Finset.mem_union_right _ hvP⟩,
        Finset.disjoint_right.mp hHP_disj hvP⟩
      have hne : u' ≠ v' := fun h ↦ huv (congrArg (fun z : ↥Hsubᶜ ↦ z.1.1) h)
      have hadj' : ((G.induce ((H ∪ P : Finset V) : Set V)).induce Hsubᶜ).Adj u' v' := by
        rw [htop]; exact hne
      exact hadj'
    rw [isGeneralizedStar_iff]
    obtain ⟨u₀, hu₀⟩ := hH
    obtain ⟨p₀, hp₀⟩ := hPne_init
    refine ⟨⟨⟨⟨u₀, Finset.mem_union_left _ hu₀⟩, hu₀⟩, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, hPncomp_sub⟩⟩
    · intro huniv
      have hp₀_mem : (⟨p₀, Finset.mem_union_right _ hp₀⟩ :
          ↥((H ∪ P : Finset V) : Set V)) ∈ Hsub := by
        dsimp only [Hsub]
        rw [huniv]
        exact Set.mem_univ _
      exact Finset.disjoint_right.mp hHP_disj hp₀ hp₀_mem
    · intro u hu v hv
      have hvP : v.1 ∈ P := (Finset.mem_union.mp v.2).resolve_left hv
      obtain ⟨hvU, hvnH⟩ := Finset.mem_sdiff.mp hvP
      obtain ⟨ℓ, _, hvℓ⟩ := Finset.mem_biUnion.mp hvU
      have huv_ne : u.1 ≠ v.1 := fun h ↦ hvnH (h ▸ hu)
      exact hclique ℓ (hH_sub_C ℓ hu) hvℓ huv_ne
    · ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
      exact ⟨fun hadj h ↦ G.ne_of_adj hadj (congrArg Subtype.val h),
        fun hne ↦ hclique ℓ₀ (hH_sub_C ℓ₀ hu) (hH_sub_C ℓ₀ hv)
          (fun h ↦ hne (Subtype.ext h))⟩
    · intro htop
      apply hPncomp_sub
      ext ⟨⟨u, huHP⟩, hu⟩ ⟨⟨v, hvHP⟩, hv⟩
      simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
      refine ⟨G.ne_of_adj, fun huv ↦ ?_⟩
      have hne : (⟨u, huHP⟩ : ↥((H ∪ P : Finset V) : Set V)) ≠ ⟨v, hvHP⟩ :=
        fun h ↦ huv (congrArg Subtype.val h)
      have hadj' : (G.induce ((H ∪ P : Finset V) : Set V)).Adj ⟨u, huHP⟩ ⟨v, hvHP⟩ := by
        rw [htop]; exact hne
      exact hadj'
    · obtain ⟨d, hd⟩ := hPreg
      exact ⟨d, (iso_isRegularOfDegree_iff hiso).mp hd⟩
  obtain ⟨d, hd_bound, _, hmem⟩ :=
    exists_degree_twoPartInteriorVec_mem_gkktSet_of_isGeneralizedStar G hHP_disj hstar
  set b : ℝ := (P.card : ℝ) - (d : ℝ)
  have hb_gt1 : 1 < b := by
    have hnat : (d : ℝ) + 2 ≤ (P.card : ℝ) := mod_cast hd_bound
    linarith
  have hb_le_P : b ≤ (P.card : ℝ) := by
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  set c₀ : ℝ := ((q : ℝ) - b) / ((q : ℝ) - 1)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by
    have h2 : (2 : ℝ) ≤ (q : ℝ) := mod_cast hq
    linarith
  have hc₀_lt1 : c₀ < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨c₀, b, hc₀_lt1, hb_gt1, hb_le_P, fun c hc ↦ ?_⟩
  have hc_ne_c₀ : c ≠ c₀ := fun h ↦ hc (Or.inl (Set.mem_singleton_iff.mpr h))
  have hc_not_Icc_b : c ∉ Set.Icc 1 b := fun h ↦ hc (Or.inr h)
  obtain ⟨hgkkt, hsupp⟩ := hmem c hc_not_Icc_b
  rw [hHP_union] at hsupp
  set x : V → ℝ := twoPartInteriorVec P H 1 b c
  refine ⟨x, ⟨hgkkt, ?_⟩, hsupp⟩
  intro hx_conv
  obtain ⟨w, hx_sum⟩ := exists_weights_of_mem_convexHull_range hx_conv
  have hPne : P.Nonempty := hPne_init
  have hc_minmax : c ∉ Set.Icc (min 1 b) (max 1 b) := by
    rwa [min_eq_left (by linarith), max_eq_right (by linarith)]
  obtain ⟨hw₁, _, _⟩ := weights_pos_and_sum_of_notMem_Icc hPne hH hc_minmax
  have hden_ne : (c - 1) * (P.card : ℝ) + (c - b) * (H.card : ℝ) ≠ 0 := by
    intro h0; rw [h0, div_zero] at hw₁; exact lt_irrefl 0 hw₁
  have hPcard_ne : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPne.card_pos.ne'
  have hHcard_ne : (H.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.card_pos.ne'
  have hw_term : ∀ ℓ : Fin q,
      w ℓ * (((C ℓ).card : ℝ))⁻¹ =
        (c - 1) / ((c - 1) * (P.card : ℝ) + (c - b) * (H.card : ℝ)) := by
    intro ℓ
    have hdiff_ne : (C ℓ \ H).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      exact fun hsub ↦ hproper ℓ (Finset.Subset.antisymm hsub (hH_sub_C ℓ))
    obtain ⟨iℓ, hiℓ⟩ := hdiff_ne
    obtain ⟨hiℓC, hiℓ_notH⟩ := Finset.mem_sdiff.mp hiℓ
    have hiℓP : iℓ ∈ P :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, hiℓC⟩, hiℓ_notH⟩
    have hx_iℓ_1 : x iℓ = (c - 1) / ((c - 1) * (P.card : ℝ) + (c - b) * (H.card : ℝ)) := by
      dsimp only [x]
      rw [twoPartInteriorVec_apply, charVec_of_mem hiℓP, charVec_of_notMem hiℓ_notH,
        mul_zero, add_zero, div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ hPcard_ne, mul_one]
    have hx_iℓ_2 : x iℓ = w ℓ * (((C ℓ).card : ℝ))⁻¹ := by
      rw [hx_sum, Finset.sum_apply, Finset.sum_eq_single ℓ]
      · rw [Pi.smul_apply, smul_eq_mul, charVec_of_mem hiℓC]
      · intro m _ hm
        have hiℓ_notCm : iℓ ∉ C m := fun him ↦ by
          have hiH : iℓ ∈ Finset.univ.inf C := hinter hm.symm ▸ Finset.mem_inter.mpr ⟨hiℓC, him⟩
          exact hiℓ_notH hiH
        rw [Pi.smul_apply, smul_eq_mul, charVec_of_notMem hiℓ_notCm, mul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_univ ℓ) hnot
    exact hx_iℓ_2.symm.trans hx_iℓ_1
  obtain ⟨u₀, hu₀⟩ := hH
  have hx_u₀_1 : x u₀ = (c - b) / ((c - 1) * (P.card : ℝ) + (c - b) * (H.card : ℝ)) := by
    dsimp only [x]
    rw [twoPartInteriorVec_apply, charVec_of_notMem (Finset.disjoint_left.mp hHP_disj hu₀),
      charVec_of_mem hu₀, mul_zero, zero_add, div_mul_eq_mul_div, mul_assoc,
      mul_inv_cancel₀ hHcard_ne, mul_one]
  have hx_u₀_2 : x u₀ =
      (q : ℝ) * ((c - 1) / ((c - 1) * (P.card : ℝ) + (c - b) * (H.card : ℝ))) := by
    rw [hx_sum, Finset.sum_apply]
    calc
      ∑ ℓ : Fin q, (w ℓ • charVec (C ℓ)) u₀
          = ∑ ℓ : Fin q, w ℓ * (((C ℓ).card : ℝ))⁻¹ :=
            Finset.sum_congr rfl fun ℓ _ ↦ by
              rw [Pi.smul_apply, smul_eq_mul, charVec_of_mem (hH_sub_C ℓ hu₀)]
      _ = ∑ _ℓ : Fin q, ((c - 1) / ((c - 1) * (P.card : ℝ) + (c - b) * (H.card : ℝ))) :=
            Finset.sum_congr rfl fun ℓ _ ↦ hw_term ℓ
      _ = (q : ℝ) * ((c - 1) / ((c - 1) * (P.card : ℝ) + (c - b) * (H.card : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnum_eq : c - b = (q : ℝ) * (c - 1) := by
    have hdiv_eq := hx_u₀_1.symm.trans hx_u₀_2
    rw [← mul_div_assoc, div_left_inj₀ hden_ne] at hdiv_eq
    exact hdiv_eq
  have hc_eq_c₀ : c = c₀ := by
    dsimp only [c₀]
    rw [eq_div_iff (by linarith : (q : ℝ) - 1 ≠ 0)]
    linarith
  exact hc_ne_c₀ hc_eq_c₀

/-- **Shared-core clique configuration theorem**: given `q ≥ 2` cliques `C : Fin q → Finset V` with
nonempty shared intersection `H = Finset.univ.inf C`, pairwise intersections `C ℓ ∩ C m = H` for
`ℓ ≠ m`, regular non-complete induced periphery `G[(⋃ ℓ, C ℓ) \ H]`, and proper containment
`∀ ℓ, C ℓ ≠ H`, there exist `c₀ < 1` and `1 < b ≤ |(⋃ ℓ, C ℓ) \ H|` such that for every
`c ∉ {c₀} ∪ [1, b]`, `gkktSet G c \ convexHull ℝ {charVec (C ℓ) | ℓ}` contains a vector with
support `⋃ ℓ, C ℓ`. -/
theorem exists_gkktSet_sdiff_convexHull_of_pairwise_inter_eq
    {q : ℕ} (hq : 2 ≤ q) {C : Fin q → Finset V}
    (hclique : ∀ ℓ, G.IsClique (C ℓ : Set V))
    (hH : (Finset.univ.inf C).Nonempty)
    (hinter : ∀ ⦃ℓ m⦄, ℓ ≠ m → C ℓ ∩ C m = Finset.univ.inf C)
    (hPreg : ∃ d : ℕ,
      (G.induce (((Finset.univ.biUnion C) \ Finset.univ.inf C : Finset V) :
        Set V)).IsRegularOfDegree d)
    (hPncomp :
      G.induce (((Finset.univ.biUnion C) \ Finset.univ.inf C : Finset V) : Set V) ≠ ⊤)
    (hproper : ∀ ℓ, C ℓ ≠ Finset.univ.inf C) :
    ∃ c₀ b : ℝ, c₀ < 1 ∧ 1 < b ∧
      b ≤ (((Finset.univ.biUnion C) \ Finset.univ.inf C).card : ℝ) ∧
      ∀ c : ℝ, c ∉ ({c₀} : Set ℝ) ∪ Set.Icc 1 b →
        ∃ x ∈ gkktSet G c \ convexHull ℝ (Set.range fun ℓ ↦ charVec (C ℓ)),
          suppFinset x = Finset.univ.biUnion C := by
  let ℓ₀ : Fin q := ⟨0, by omega⟩
  have hPne_init : ((Finset.univ.biUnion C) \ Finset.univ.inf C).Nonempty := by
    have hH_sub : Finset.univ.inf C ⊆ C ℓ₀ := Finset.inf_le (Finset.mem_univ ℓ₀)
    have hdiff : (C ℓ₀ \ Finset.univ.inf C).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      exact fun hsub ↦ hproper ℓ₀ (Finset.Subset.antisymm hsub hH_sub)
    obtain ⟨p₀, hp₀⟩ := hdiff
    obtain ⟨hp₀C, hp₀nH⟩ := Finset.mem_sdiff.mp hp₀
    exact ⟨p₀, Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨ℓ₀, Finset.mem_univ ℓ₀, hp₀C⟩, hp₀nH⟩⟩
  exact exists_gkktSet_sdiff_convexHull_aux G hq hclique hH hinter hPne_init hPreg hPncomp hproper

/-- **Shared-core equal-cardinality clique configuration theorem**:
given `q ≥ 2` distinct cliques `C : Fin q → Finset V` of equal cardinality `s ≥ 2` with nonempty
shared core `H = Finset.univ.inf C`, pairwise intersections `C ℓ ∩ C m = H` for `ℓ ≠ m`, and
nonempty regular non-complete induced periphery `G[(⋃ ℓ, C ℓ) \ H]`, there exist `c₀ < 1` and
`1 < b ≤ |(⋃ ℓ, C ℓ) \ H|` such that for every `c ∉ {c₀} ∪ [1, b]`,
`gkktSet G c \ convexHull ℝ {charVec (C ℓ) | ℓ}` contains a vector with support `⋃ ℓ, C ℓ`. -/
theorem exists_gkktSet_sdiff_convexHull_of_equal_card
    {q : ℕ} (hq : 2 ≤ q) {C : Fin q → Finset V}
    (hinj : Function.Injective C)
    (hclique : ∀ ℓ, G.IsClique (C ℓ : Set V))
    (hs : ∃ s : ℕ, 2 ≤ s ∧ ∀ ℓ, (C ℓ).card = s)
    (hH : (Finset.univ.inf C).Nonempty)
    (hinter : ∀ ⦃ℓ m⦄, ℓ ≠ m → C ℓ ∩ C m = Finset.univ.inf C)
    (hPne : ((Finset.univ.biUnion C) \ Finset.univ.inf C).Nonempty)
    (hPreg : ∃ d : ℕ,
      (G.induce (((Finset.univ.biUnion C) \ Finset.univ.inf C : Finset V) :
        Set V)).IsRegularOfDegree d)
    (hPncomp :
      G.induce (((Finset.univ.biUnion C) \ Finset.univ.inf C : Finset V) : Set V) ≠ ⊤) :
    ∃ c₀ b : ℝ, c₀ < 1 ∧ 1 < b ∧
      b ≤ (((Finset.univ.biUnion C) \ Finset.univ.inf C).card : ℝ) ∧
      ∀ c : ℝ, c ∉ ({c₀} : Set ℝ) ∪ Set.Icc 1 b →
        ∃ x ∈ gkktSet G c \ convexHull ℝ (Set.range fun ℓ ↦ charVec (C ℓ)),
          suppFinset x = Finset.univ.biUnion C := by
  obtain ⟨_, _, hcard⟩ := hs
  refine exists_gkktSet_sdiff_convexHull_aux G hq hclique hH hinter hPne hPreg hPncomp
    fun ℓ hEq ↦ ?_
  let m : Fin q := if ℓ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hm_ne : ℓ ≠ m := by
    dsimp only [m]
    split_ifs with h0
    · rw [h0]; exact Fin.ne_of_val_ne (by simp)
    · exact h0
  have hsub : C ℓ ⊆ C m := hEq ▸ Finset.inf_le (Finset.mem_univ m)
  have hEq_m : C ℓ = C m := Finset.eq_of_subset_of_card_le hsub (by rw [hcard ℓ, hcard m])
  exact hm_ne (hinj hEq_m)

/-- **Equal-cardinality shared-core clique configuration theorem**: specialization of
`exists_gkktSet_sdiff_convexHull_of_pairwise_inter_eq` to `q ≥ 2` pairwise distinct cliques of equal
cardinality sharing a nonempty core `Finset.univ.inf C`. -/
theorem exists_gkktSet_sdiff_convexHull_of_card_eq
    {q : ℕ} (hq : 2 ≤ q) {C : Fin q → Finset V}
    (hinj : Function.Injective C)
    (hclique : ∀ ℓ, G.IsClique (C ℓ : Set V))
    (hH : (Finset.univ.inf C).Nonempty)
    (hinter : ∀ ⦃ℓ m⦄, ℓ ≠ m → C ℓ ∩ C m = Finset.univ.inf C)
    (hPreg : ∃ d : ℕ,
      (G.induce (((Finset.univ.biUnion C) \ Finset.univ.inf C : Finset V) :
        Set V)).IsRegularOfDegree d)
    (hPncomp :
      G.induce (((Finset.univ.biUnion C) \ Finset.univ.inf C : Finset V) : Set V) ≠ ⊤)
    (hcard : ∀ ℓ m, (C ℓ).card = (C m).card) :
    ∃ c₀ b : ℝ, c₀ < 1 ∧ 1 < b ∧
      b ≤ (((Finset.univ.biUnion C) \ Finset.univ.inf C).card : ℝ) ∧
      ∀ c : ℝ, c ∉ ({c₀} : Set ℝ) ∪ Set.Icc 1 b →
        ∃ x ∈ gkktSet G c \ convexHull ℝ (Set.range fun ℓ ↦ charVec (C ℓ)),
          suppFinset x = Finset.univ.biUnion C := by
  refine exists_gkktSet_sdiff_convexHull_of_pairwise_inter_eq G hq hclique hH hinter hPreg hPncomp
    fun ℓ hEq ↦ ?_
  let m : Fin q := if ℓ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hm_ne : ℓ ≠ m := by
    dsimp only [m]
    split_ifs with h0
    · rw [h0]; exact Fin.ne_of_val_ne (by simp)
    · exact h0
  have hsub : C ℓ ⊆ C m := hEq ▸ Finset.inf_le (Finset.mem_univ m)
  have hEq_m : C ℓ = C m := Finset.eq_of_subset_of_card_le hsub (hcard ℓ m).symm.le
  exact hm_ne (hinj hEq_m)

end SharedCoreCliques

section FlowerWitness

/-- Three 2-cliques `![{0, 3}, {1, 3}, {2, 3}]` of `starGraph (3 : Fin 4)` sharing the center `{3}`
as a concrete witness for `exists_gkktSet_sdiff_convexHull_of_equal_card`. -/
@[expose] def flowerCliquesFin4 : Fin 3 → Finset (Fin 4) := ![{0, 3}, {1, 3}, {2, 3}]

theorem flowerCliquesFin4_def :
    flowerCliquesFin4 = ![({0, 3} : Finset (Fin 4)), {1, 3}, {2, 3}] := rfl

@[simp] theorem flowerCliquesFin4_zero : flowerCliquesFin4 0 = {0, 3} := rfl

@[simp] theorem flowerCliquesFin4_one : flowerCliquesFin4 1 = {1, 3} := rfl

@[simp] theorem flowerCliquesFin4_two : flowerCliquesFin4 2 = {2, 3} := rfl

/-- Joint non-vacuity and conclusion of `exists_gkktSet_sdiff_convexHull_of_equal_card` on
`starGraph (3 : Fin 4)` with `flowerCliquesFin4`. -/
theorem exists_gkktSet_sdiff_convexHull_flowerCliquesFin4 :
    Function.Injective flowerCliquesFin4 ∧
    (∀ ℓ, (starGraph (3 : Fin 4)).IsClique (flowerCliquesFin4 ℓ : Set (Fin 4))) ∧
    (∃ s : ℕ, 2 ≤ s ∧ ∀ ℓ, (flowerCliquesFin4 ℓ).card = s) ∧
    (Finset.univ.inf flowerCliquesFin4).Nonempty ∧
    (∀ ⦃ℓ m⦄, ℓ ≠ m → flowerCliquesFin4 ℓ ∩ flowerCliquesFin4 m =
      Finset.univ.inf flowerCliquesFin4) ∧
    ((Finset.univ.biUnion flowerCliquesFin4) \ Finset.univ.inf flowerCliquesFin4).Nonempty ∧
    (∃ d : ℕ, ((starGraph (3 : Fin 4)).induce (((Finset.univ.biUnion flowerCliquesFin4) \
      Finset.univ.inf flowerCliquesFin4 : Finset (Fin 4)) : Set (Fin 4))).IsRegularOfDegree d) ∧
    (starGraph (3 : Fin 4)).induce (((Finset.univ.biUnion flowerCliquesFin4) \
      Finset.univ.inf flowerCliquesFin4 : Finset (Fin 4)) : Set (Fin 4)) ≠ ⊤ ∧
    ∃ c₀ b : ℝ, c₀ < 1 ∧ 1 < b ∧
      b ≤ (((Finset.univ.biUnion flowerCliquesFin4) \
        Finset.univ.inf flowerCliquesFin4).card : ℝ) ∧
      ∀ c : ℝ, c ∉ ({c₀} : Set ℝ) ∪ Set.Icc 1 b →
        ∃ x ∈ gkktSet (starGraph (3 : Fin 4)) c \ convexHull ℝ (Set.range fun ℓ ↦
          charVec (flowerCliquesFin4 ℓ)), suppFinset x = Finset.univ.biUnion flowerCliquesFin4 := by
  have hinj : Function.Injective flowerCliquesFin4 := by
    intro ℓ m h
    fin_cases ℓ <;> fin_cases m <;> first | rfl | (revert h; decide)
  have hclique : ∀ ℓ, (starGraph (3 : Fin 4)).IsClique (flowerCliquesFin4 ℓ : Set (Fin 4)) := by
    intro ℓ; fin_cases ℓ <;> decide
  have hs : ∃ s : ℕ, 2 ≤ s ∧ ∀ ℓ, (flowerCliquesFin4 ℓ).card = s :=
    ⟨2, le_rfl, fun ℓ ↦ by fin_cases ℓ <;> decide⟩
  have hH : (Finset.univ.inf flowerCliquesFin4).Nonempty := by decide
  have hinter : ∀ ⦃ℓ m : Fin 3⦄, ℓ ≠ m → flowerCliquesFin4 ℓ ∩ flowerCliquesFin4 m =
      Finset.univ.inf flowerCliquesFin4 := fun ℓ m hne ↦ by
    fin_cases ℓ <;> fin_cases m <;> first | exact absurd rfl hne | decide
  have hperiph_eq : (Finset.univ.biUnion flowerCliquesFin4) \ Finset.univ.inf flowerCliquesFin4 =
      {0, 1, 2} := by decide
  have hPne : ((Finset.univ.biUnion flowerCliquesFin4) \
      Finset.univ.inf flowerCliquesFin4).Nonempty := by decide
  have hPreg : ∃ d : ℕ, ((starGraph (3 : Fin 4)).induce (((Finset.univ.biUnion flowerCliquesFin4) \
      Finset.univ.inf flowerCliquesFin4 : Finset (Fin 4)) : Set (Fin 4))).IsRegularOfDegree d := by
    rw [hperiph_eq]
    refine ⟨0, fun u ↦ ?_⟩
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro v hv
    rw [SimpleGraph.mem_neighborFinset, induce_adj, starGraph_adj] at hv
    exact hv.2.elim (by have m := u.2; revert m; generalize u.1 = z; fin_cases z <;> decide)
      (by have m := v.2; revert m; generalize v.1 = z; fin_cases z <;> decide)
  have hPncomp : (starGraph (3 : Fin 4)).induce (((Finset.univ.biUnion flowerCliquesFin4) \
      Finset.univ.inf flowerCliquesFin4 : Finset (Fin 4)) : Set (Fin 4)) ≠ ⊤ := by
    rw [hperiph_eq]; intro htop
    have hadj : ((starGraph (3 : Fin 4)).induce (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))).Adj
      ⟨0, by decide⟩ ⟨1, by decide⟩ := by rw [htop]; decide
    revert hadj; decide
  exact ⟨hinj, hclique, hs, hH, hinter, hPne, hPreg, hPncomp,
    exists_gkktSet_sdiff_convexHull_of_equal_card (starGraph (3 : Fin 4))
      (by decide : 2 ≤ 3) hinj hclique hs hH hinter hPne hPreg hPncomp⟩

/-- Joint witness on `starGraph (2 : Fin 3)` for the generalized-star support theorem. -/
theorem genstar_starGraph_fin_three_support_witness : let G := starGraph (2 : Fin 3)
    let H : Finset (Fin 3) := {2}; let P : Finset _ := {0, 1}; Disjoint H P ∧ IsGeneralizedStar
    (G.induce ↑(H ∪ P)) {u | (u : Fin 3) ∈ H} ∧ ∃ b : ℤ, 1 < b ∧ ∀ c ∉ Set.Icc 1 (b : ℝ),
    ∃ x ∈ gkktSet G c, suppFinset x = H ∪ P := by
  intro G H P; have hp : Disjoint H P := by dsimp [H, P]; decide
  have h : IsGeneralizedStar (G.induce ↑(H ∪ P)) {u | (u : Fin 3) ∈ H} := by
    rw [isGeneralizedStar_iff]; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, H,
      Finset.mem_singleton]
    refine ⟨⟨⟨⟨2, by simp⟩, rfl⟩, fun huniv ↦ ?_⟩,
      fun u hu v hv ↦ induce_adj.mpr (hu.symm ▸ starGraph_center_adj (Ne.symm hv)),
      ⟨?_, fun ht ↦ ?_⟩, ⟨⟨0, fun u ↦ ?_⟩, fun ht ↦ ?_⟩⟩
    · have h0 : (⟨0, by simp [P]⟩ : ↥(H ∪ P : Finset (Fin 3))) ∈
          {u : ↥(H ∪ P : Finset (Fin 3)) | (u : Fin 3) = 2} := huniv ▸ Set.mem_univ _
      revert h0; simp
    · ext ⟨u, hu⟩ ⟨v, hv⟩; simp only [Set.mem_ofPred_eq, Finset.mem_singleton] at hu hv
      simp [Subtype.ext (hu.trans hv.symm)]
    · have e : (G.induce ↑(H ∪ P)).Adj ⟨0, by simp [P]⟩ ⟨1, by simp [P]⟩ := by
        rw [ht, top_adj]; simp [Subtype.ext_iff]
      dsimp [G, H, P] at e; revert e; simp
    · rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro v hv
      rw [SimpleGraph.mem_neighborFinset, induce_adj, induce_adj, starGraph_adj] at hv
      have hu2 : (u.1 : Fin 3) ≠ 2 := fun h2 ↦ u.2 (Finset.mem_singleton.mpr h2)
      have hv2 : (v.1 : Fin 3) ≠ 2 := fun h2 ↦ v.2 (Finset.mem_singleton.mpr h2)
      exact hv.2.elim hu2 hv2
    · have hu0 : (⟨0, by simp [P]⟩ : ↥((({2} : Finset (Fin 3)) ∪ P : Finset (Fin 3)) :
          Set (Fin 3))) ∈
          ({u : ↥((({2} : Finset (Fin 3)) ∪ P : Finset (Fin 3)) : Set (Fin 3)) |
            (u : Fin 3) ∈ ({2} : Finset (Fin 3))}ᶜ) := by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_singleton]; decide
      have hu1 : (⟨1, by simp [P]⟩ : ↥((({2} : Finset (Fin 3)) ∪ P : Finset (Fin 3)) :
          Set (Fin 3))) ∈
          ({u : ↥((({2} : Finset (Fin 3)) ∪ P : Finset (Fin 3)) : Set (Fin 3)) |
            (u : Fin 3) ∈ ({2} : Finset (Fin 3))}ᶜ) := by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_singleton]; decide
      have e : ((G.induce ↑(({2} : Finset (Fin 3)) ∪ P)).induce
          ({u : ↥((({2} : Finset (Fin 3)) ∪ P : Finset (Fin 3)) : Set (Fin 3)) |
            (u : Fin 3) ∈ ({2} : Finset (Fin 3))}ᶜ)).Adj
          ⟨⟨0, by simp [P]⟩, hu0⟩ ⟨⟨1, by simp [P]⟩, hu1⟩ := by
        rw [ht, top_adj]; simp [Subtype.ext_iff]
      dsimp [G, P] at e; revert e; simp
  exact ⟨hp, h, exists_int_gt_one_forall_notMem_Icc_exists_mem_gkktSet_of_isGeneralizedStar G hp h⟩

end FlowerWitness

end Papers.arxiv_2305_08519
