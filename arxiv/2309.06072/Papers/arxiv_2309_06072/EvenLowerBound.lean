module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lech Duraj, Ross J. Kang, Hoang La, Jonathan Narboni, Filip Pokrývka, Clément Rambaud, and
Amadeus Reinald, "The χ-binding function of d-directional segment graphs", arXiv:2309.06072,
https://arxiv.org/abs/2309.06072v1 (published in Discrete & Computational Geometry, 2025,
https://doi.org/10.1007/s00454-025-00737-2). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2309_06072.LayerStep

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Even-$\omega$ Lower Bound Construction

This module proves the main inductive lower-bound construction for triangle-free $d$-directional
segment configurations (`exists_triangleFree_config_tFold_lower_bound`) and derives the
even-$\omega$ blowup corollary (`exists_even_cliqueNum_dir_segment_graph`).

## Main declarations

* `Papers.arxiv_2309_06072.exists_index_subset_left_and_right`: pigeonhole lemma showing that if
  $4t + 1$
  finite sets $\Phi_0, \dots, \Phi_{4t}$ have union of size strictly less than $|\Phi_0| + 2t$ and
  strictly less than $|\Phi_{4t}| + 2t$, then some interior index $j_0 \in \{1, \dots, 4t - 1\}$
  satisfies $\Phi_{j_0} \subseteq \bigcup_{j' < j_0} \Phi_{j'}$ and
  $\Phi_{j_0} \subseteq \bigcup_{j' > j_0} \Phi_{j'}$.
* `Papers.arxiv_2309_06072.layerStepConfig_coloring_step`: one-step colour-count recurrence
  showing that if
  every $t$-fold colouring of $\mathcal{H}_{i-1}$ puts at least $a$ colours on some probe, and
  every $t$-fold colouring of $\mathcal{H}$ puts at least $2t(d-1)$ colours on every pillar of some
  probe, then every $t$-fold colouring of $\mathcal{H}_i$ puts at least
  $\min(b, \lceil (2td + a) / 2 \rceil)$ colours on some probe (in rational form,
  $2t(d-1) + 2t(1 - 2^{-i})$).
* `Papers.arxiv_2309_06072.exists_triangleFree_config_tFold_lower_bound`: for all $t \ge 1$ and $d
  \ge 0$,
  there exists a triangle-free segment configuration $\mathcal{C}_{t,d}$ with slope number at most
  $d$ such that every $t$-fold colouring of $G(\mathcal{C}_{t,d})$ uses at least $2td$ colours on
  some probe.
* `Papers.arxiv_2309_06072.exists_even_cliqueNum_dir_segment_graph`: for all $t \ge 1$ and $d \ge
  1$, there
  exists a finite $d$-directional segment graph (realized by a $t$-blowup of $\mathcal{C}_{t,d}$
  inside the unit square) with clique number $2t$ and chromatic number at least $2td$.

## Source correspondence

Formalizes Section 3 (, , and its
even-$\omega$ corollary) of Duraj, Kang, La, Narboni, Pokrývka, Rambaud, and Reinald, *The
$\chi$-binding function of $d$-directional segment graphs* (`arXiv:2309.06072`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06072

open SimpleGraph

/-! ### Combinatorial pigeonhole lemma for pillar colour sets -/

section Pigeonhole

private lemma sum_card_sdiff_prefix {α : Type*} [DecidableEq α] (Φ : ℕ → Finset α) (n : ℕ) :
    ((Finset.range (n + 1)).biUnion Φ).card =
      (Φ 0).card + ∑ j ∈ Finset.Ico 1 (n + 1), (Φ j \ (Finset.range j).biUnion Φ).card := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hEq : (Finset.range (m + 2)).biUnion Φ =
        Φ (m + 1) ∪ (Finset.range (m + 1)).biUnion Φ := by
      rw [Finset.range_add_one, Finset.biUnion_insert]
    have hCard : ((Finset.range (m + 2)).biUnion Φ).card =
        ((Finset.range (m + 1)).biUnion Φ).card +
          (Φ (m + 1) \ (Finset.range (m + 1)).biUnion Φ).card := by
      rw [hEq, ← Finset.card_sdiff_add_card, add_comm]
    have hIco : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
    rw [hCard, ih, hIco, Finset.sum_insert hnot]
    omega

private lemma card_filter_not_subset_prefix_lt {α : Type*} [DecidableEq α]
    (Φ : ℕ → Finset α) {n B : ℕ}
    (hB : ((Finset.range (n + 1)).biUnion Φ).card < (Φ 0).card + B) :
    ((Finset.Ico 1 (n + 1)).filter fun j ↦ ¬ Φ j ⊆ (Finset.range j).biUnion Φ).card < B := by
  set bad := (Finset.Ico 1 (n + 1)).filter fun j ↦ ¬ Φ j ⊆ (Finset.range j).biUnion Φ
  have h1 : bad.card ≤ ∑ j ∈ bad, (Φ j \ (Finset.range j).biUnion Φ).card := by
    calc bad.card = ∑ _ ∈ bad, 1 := by simp
      _ ≤ ∑ j ∈ bad, (Φ j \ (Finset.range j).biUnion Φ).card := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hnot : ¬ Φ j ⊆ (Finset.range j).biUnion Φ := (Finset.mem_filter.mp hj).2
          have hne : (Φ j \ (Finset.range j).biUnion Φ).Nonempty := by
            rw [Finset.sdiff_nonempty]; exact hnot
          exact Finset.one_le_card.mpr hne
  have h2 : ∑ j ∈ bad, (Φ j \ (Finset.range j).biUnion Φ).card ≤
      ∑ j ∈ Finset.Ico 1 (n + 1), (Φ j \ (Finset.range j).biUnion Φ).card :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h3 := sum_card_sdiff_prefix Φ n
  omega

/-- If `Φ : Fin (4 * t + 1) → Finset α` satisfies `|(⋃ j, Φ j)| < |Φ 0| + 2 * t` and
`|(⋃ j, Φ j)| < |Φ (4 * t)| + 2 * t` (with `t ≥ 1`), then there exists an interior index
`j₀ ∈ {1, ..., 4 * t - 1}` whose set `Φ j₀` is contained both in the union of earlier sets
`j' < j₀` and in the union of later sets `j' > j₀`. -/
theorem exists_index_subset_left_and_right {α : Type*} [DecidableEq α] {t : ℕ} (ht : 1 ≤ t)
    (Φ : Fin (4 * t + 1) → Finset α)
    (h0 : ((Finset.univ : Finset (Fin (4 * t + 1))).biUnion Φ).card <
      (Φ ⟨0, by omega⟩).card + 2 * t)
    (hlast : ((Finset.univ : Finset (Fin (4 * t + 1))).biUnion Φ).card <
      (Φ ⟨4 * t, by omega⟩).card + 2 * t) :
    ∃ j₀ : Fin (4 * t), 1 ≤ j₀.val ∧
      (∀ c ∈ Φ ⟨j₀.val, by omega⟩, ∃ j' : Fin (4 * t + 1), j'.val < j₀.val ∧ c ∈ Φ j') ∧
      (∀ c ∈ Φ ⟨j₀.val, by omega⟩, ∃ j' : Fin (4 * t + 1), j₀.val < j'.val ∧ c ∈ Φ j') := by
  let Φfwd : ℕ → Finset α := fun k ↦ if hk : k < 4 * t + 1 then Φ ⟨k, hk⟩ else ∅
  let Φrev : ℕ → Finset α := fun k ↦ if hk : k < 4 * t + 1 then Φ ⟨4 * t - k, by omega⟩ else ∅
  have hU_fwd : (Finset.range (4 * t + 1)).biUnion Φfwd = Finset.univ.biUnion Φ := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and, Φfwd]
    constructor
    · rintro ⟨k, hk, hc⟩; simp only [hk, ↓reduceDIte] at hc; exact ⟨⟨k, hk⟩, hc⟩
    · rintro ⟨j, hc⟩; exact ⟨j.val, j.isLt, by simp only [j.isLt, ↓reduceDIte]; exact hc⟩
  have hU_rev : (Finset.range (4 * t + 1)).biUnion Φrev = Finset.univ.biUnion Φ := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and, Φrev]
    constructor
    · rintro ⟨k, hk, hc⟩; simp only [hk, ↓reduceDIte] at hc; exact ⟨⟨4 * t - k, by omega⟩, hc⟩
    · rintro ⟨j, hc⟩
      have hlt : 4 * t - j.val < 4 * t + 1 := by omega
      refine ⟨4 * t - j.val, hlt, ?_⟩
      simp only [hlt, ↓reduceDIte]
      have heq : (⟨4 * t - (4 * t - j.val), by omega⟩ : Fin (4 * t + 1)) = j :=
        Fin.ext (by dsimp; omega)
      rwa [heq]
  have hbad_fwd := card_filter_not_subset_prefix_lt Φfwd (n := 4 * t) (B := 2 * t) (by
    rw [hU_fwd]; simpa [Φfwd] using h0)
  have hbad_rev := card_filter_not_subset_prefix_lt Φrev (n := 4 * t) (B := 2 * t) (by
    rw [hU_rev]; simpa [Φrev] using hlast)
  set I := Finset.Ico 1 (4 * t)
  set badL := I.filter fun j ↦ ¬ Φfwd j ⊆ (Finset.range j).biUnion Φfwd
  set badR := I.filter fun j ↦ ¬ Φrev (4 * t - j) ⊆ (Finset.range (4 * t - j)).biUnion Φrev
  have hbadL_le : badL.card ≤ 2 * t - 1 := by
    have hsub : badL ⊆ (Finset.Ico 1 (4 * t + 1)).filter
        fun j ↦ ¬ Φfwd j ⊆ (Finset.range j).biUnion Φfwd := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩
    have := (Finset.card_le_card hsub).trans_lt hbad_fwd
    omega
  have hbadR_le : badR.card ≤ 2 * t - 1 := by
    have hinj : Set.InjOn (fun j ↦ 4 * t - j) (badR : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    have hsub : badR.image (fun j ↦ 4 * t - j) ⊆ (Finset.Ico 1 (4 * t + 1)).filter
        fun k ↦ ¬ Φrev k ⊆ (Finset.range k).biUnion Φrev := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      exact ⟨⟨by omega, by omega⟩, hj.2⟩
    have hcard := (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)
    omega
  have hI_card : I.card = 4 * t - 1 := by simp [I]
  have hUnion_lt : (badL ∪ badR).card < I.card := by
    have := Finset.card_union_le badL badR
    omega
  have hne : (I \ (badL ∪ badR)).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨k, hk⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hk
  have hkI : 1 ≤ k ∧ k < 4 * t := Finset.mem_Ico.mp hk.1
  have hL : Φfwd k ⊆ (Finset.range k).biUnion Φfwd := by
    by_contra hnot
    exact hk.2.1 (Finset.mem_filter.mpr ⟨hk.1, hnot⟩)
  have hR : Φrev (4 * t - k) ⊆ (Finset.range (4 * t - k)).biUnion Φrev := by
    by_contra hnot
    exact hk.2.2 (Finset.mem_filter.mpr ⟨hk.1, hnot⟩)
  refine ⟨⟨k, hkI.2⟩, hkI.1, ?_, ?_⟩
  · intro c hc
    have hc' : c ∈ Φfwd k := by
      have hklt : k < 4 * t + 1 := by omega
      simp only [Φfwd, hklt, ↓reduceDIte]
      exact hc
    obtain ⟨m, hm, hcm⟩ := Finset.mem_biUnion.mp (hL hc')
    rw [Finset.mem_range] at hm
    have hmlt : m < 4 * t + 1 := by omega
    simp only [Φfwd, hmlt, ↓reduceDIte] at hcm
    exact ⟨⟨m, hmlt⟩, hm, hcm⟩
  · intro c hc
    have hc' : c ∈ Φrev (4 * t - k) := by
      have hklt : 4 * t - k < 4 * t + 1 := by omega
      simp only [Φrev, hklt, ↓reduceDIte]
      have heq : (⟨4 * t - (4 * t - k), by omega⟩ : Fin (4 * t + 1)) = ⟨k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [heq]
    obtain ⟨m, hm, hcm⟩ := Finset.mem_biUnion.mp (hR hc')
    rw [Finset.mem_range] at hm
    have hmlt : m < 4 * t + 1 := by omega
    simp only [Φrev, hmlt, ↓reduceDIte] at hcm
    exact ⟨⟨4 * t - m, by omega⟩, by dsimp; omega, hcm⟩

end Pigeonhole

/-! ### Colouring recurrence for the layered extension step -/

section ColoringStep

private lemma two_mul_sdiff_bound {α : Type*} [DecidableEq α] (U₁ U₂ A Z : Finset α)
    (h12 : Disjoint U₁ U₂) (h1A : Disjoint U₁ A) (h2A : Disjoint U₂ A) :
    (U₁.card + U₂.card + A.card) + Z.card ≤
      (U₁ ∪ A ∪ Z).card + (U₂ ∪ A ∪ Z).card := by
  have hcard1 : (U₁ ∪ A ∪ Z).card = ((U₁ ∪ A) \ Z).card + Z.card :=
    (Finset.card_sdiff_add_card (U₁ ∪ A) Z).symm
  have hcard2 : (U₂ ∪ A ∪ Z).card = ((U₂ ∪ A) \ Z).card + Z.card :=
    (Finset.card_sdiff_add_card (U₂ ∪ A) Z).symm
  have hsub : (U₁ ∪ U₂ ∪ A) \ Z ⊆ ((U₁ ∪ A) \ Z) ∪ ((U₂ ∪ A) \ Z) := by
    intro c hc
    simp only [Finset.mem_sdiff, Finset.mem_union] at hc ⊢
    rcases hc.1 with (h | h) | h
    · exact Or.inl ⟨Or.inl h, hc.2⟩
    · exact Or.inr ⟨Or.inl h, hc.2⟩
    · exact Or.inl ⟨Or.inr h, hc.2⟩
  have hU_card : (U₁ ∪ U₂ ∪ A).card = U₁.card + U₂.card + A.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h1A, h2A⟩),
      Finset.card_union_of_disjoint h12]
  have hdiff : (U₁ ∪ U₂ ∪ A).card ≤ ((U₁ ∪ U₂ ∪ A) \ Z).card + Z.card :=
    Finset.card_le_card_sdiff_add_card
  have hunion : ((U₁ ∪ U₂ ∪ A) \ Z).card ≤ ((U₁ ∪ A) \ Z).card + ((U₂ ∪ A) \ Z).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- Colouring lower-bound step for `layerStepConfig`: if every $t$-fold colouring of `Hprev`
uses at least `prevBound` colours (in `ℝ`) on some probe, and every $t$-fold colouring of `H`
uses at least `2 * t * (d - 1)` colours on every pillar of some probe, then every $t$-fold
colouring of `layerStepConfig ... Hprev` uses at least `min nextBound ((2 * t * d + prevBound) / 2)`
colours on some probe — in particular, for `prevBound = 2*t*(d-1) + 2*t*(1 - 2^{-(i-1)})` and
`nextBound = 2*t*(d-1) + 2*t*(1 - 2^{-i})`, it achieves `nextBound`. -/
theorem layerStepConfig_coloring_step {t d i : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) (hi : 1 ≤ i)
    (H : PillaredConfig (4 * t + 1)) (hHcov : H.PillarsCover) (hHne : H.config.probes.Nonempty)
    (Hprev : SegmentConfig) (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    {α : Type*}
    (hHcol : ∀ ψ : TFoldColoring H.config.graph t α,
      ∃ (Q : Rect2D) (hQ : Q ∈ H.config.probes),
        ∀ m : Fin (4 * t + 1),
          2 * t * (d - 1) ≤ (ψ.colorsOn (H.config.hittingSub (H.pillars Q hQ m))).card)
    (hPrevCol : ∀ ψ : TFoldColoring Hprev.graph t α,
      ∃ P ∈ Hprev.probes,
        (2 * t * (d - 1) : ℝ) + (2 * t : ℝ) * (1 - 1 / (2 : ℝ) ^ (i - 1)) ≤
          ((ψ.colorsOn (Hprev.hittingSub P)).card : ℝ))
    (φ : TFoldColoring (layerStepConfig ht H hHcov hHne Hprev hprevRoot).graph t α) :
    ∃ P' ∈ (layerStepConfig ht H hHcov hHne Hprev hprevRoot).probes,
      (2 * t * (d - 1) : ℝ) + (2 * t : ℝ) * (1 - 1 / (2 : ℝ) ^ i) ≤
        ((φ.colorsOn
          ((layerStepConfig ht H hHcov hHne Hprev hprevRoot).hittingSub P')).card : ℝ) := by
  classical
  let Cnext := layerStepConfig ht H hHcov hHne Hprev hprevRoot
  let incPrev : Hprev.graph →g Cnext.graph :=
    { toFun := fun v ↦ ⟨v.1, mem_layerStepSegments.mpr (Or.inl v.2)⟩
      map_rel' := fun {u v} huv ↦ by
        rw [SegmentConfig.graph_adj] at huv ⊢
        exact ⟨fun h ↦ huv.1 (Subtype.ext (Subtype.mk.inj h)), huv.2⟩ }
  obtain ⟨P, hP, hPbound⟩ := hPrevCol (φ.comap incPrev)
  let HP := layerStepBranch H Hprev hprevRoot P hP
  let R := layerStepSquare Hprev hprevRoot P hP
  let incHP : HP.config.graph →g Cnext.graph :=
    { toFun := fun v ↦ ⟨v.1, mem_layerStepSegments.mpr (Or.inr ⟨P, hP, Or.inl v.2⟩)⟩
      map_rel' := fun {u v} huv ↦ by
        rw [SegmentConfig.graph_adj] at huv ⊢
        exact ⟨fun h ↦ huv.1 (Subtype.ext (Subtype.mk.inj h)), huv.2⟩ }
  obtain ⟨Q, hQ_sc, hQpillars⟩ :=
    H.exists_probe_forall_pillar_card_colorsOn_ge_scaledCopy R
      (layerStepSquare_isSquare Hprev hprevRoot P hP)
      (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) hHcol (φ.comap incHP)
  have hQ : Q ∈ HP.config.probes := hQ_sc
  -- Colour sets of each pillar inside `HP` (embedded in `Cnext`).
  let Φ : Fin (4 * t + 1) → Finset α := fun m ↦
    (φ.comap incHP).colorsOn (HP.config.hittingSub (HP.pillars Q hQ m))
  have hΦ_ge : ∀ m : Fin (4 * t + 1), 2 * t * (d - 1) ≤ (Φ m).card := hQpillars
  set L0 := layerRect Q ht ⟨0, by omega⟩
  have hL0_mem : L0 ∈ Cnext.probes :=
    mem_layerStepProbes.mpr ⟨P, hP, Q, hQ, Or.inl rfl⟩
  -- Every colour in `Φ m` appears on the top layer `L0`.
  have hΦ_sub_L0 : ∀ m : Fin (4 * t + 1), Φ m ⊆ φ.colorsOn (Cnext.hittingSub L0) := by
    intro m c hc
    rw [TFoldColoring.mem_colorsOn] at hc ⊢
    obtain ⟨v, hv, hcv⟩ := hc
    rw [SegmentConfig.mem_hittingSub] at hv
    refine ⟨incHP v, ?_, hcv⟩
    rw [SegmentConfig.mem_hittingSub]
    have hcvM := HP.pillars_crossVertically Q hQ m v.1 (mem_hittingSegments.mpr ⟨v.2, hv⟩)
    have hcvL : v.1.CrossesVertically L0 :=
      hcvM.of_x_wide_y_narrow
        (by rw [layerRect_xMin]; exact ((HP.rootRight_gt_xMin Q hQ).trans
          (HP.rootRight_lt_pillars_xMin Q hQ m)).le)
        (by rw [layerRect_xMax, (HP.config.probes_isProbe Q hQ).1]; exact HP.pillars_xMax_le Q hQ m)
        ((HP.pillars_yMin Q hQ m).le.trans (layerRect_yMin_ge Q ht _))
        ((layerRect_yMax_le Q ht _).trans (HP.pillars_yMax Q hQ m).symm.le)
    exact hcvL.inter_nonempty
  set target : ℝ := (2 * t * (d - 1) : ℝ) + (2 * t : ℝ) * (1 - 1 / (2 : ℝ) ^ i)
  by_cases hL0_ok : target ≤ ((φ.colorsOn (Cnext.hittingSub L0)).card : ℝ)
  · exact ⟨L0, hL0_mem, hL0_ok⟩
  · push Not at hL0_ok
    have hUnion_sub : (Finset.univ : Finset (Fin (4 * t + 1))).biUnion Φ ⊆
        φ.colorsOn (Cnext.hittingSub L0) := by
      intro c hc
      obtain ⟨m, _, hcm⟩ := Finset.mem_biUnion.mp hc
      exact hΦ_sub_L0 m hcm
    have hUnion_lt_nat : ((Finset.univ : Finset (Fin (4 * t + 1))).biUnion Φ).card <
        2 * t * (d - 1) + 2 * t := by
      have hcard_le : (((Finset.univ : Finset (Fin (4 * t + 1))).biUnion Φ).card : ℝ) ≤
          ((φ.colorsOn (Cnext.hittingSub L0)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hUnion_sub
      have hd1R : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd, Nat.cast_one]
      have hltR : (((Finset.univ : Finset (Fin (4 * t + 1))).biUnion Φ).card : ℝ) <
          ((2 * t * (d - 1) + 2 * t : ℕ) : ℝ) := by
        push_cast
        rw [hd1R]
        have htgt : target < (2 * t : ℝ) * ((d : ℝ) - 1) + 2 * t := by
          dsimp only [target]
          have : (0 : ℝ) < 1 / (2 : ℝ) ^ i := by positivity
          have : (0 : ℝ) < (2 * t : ℝ) := by positivity
          nlinarith
        linarith
      exact_mod_cast hltR
    have h0_lt : ((Finset.univ : Finset (Fin (4 * t + 1))).biUnion Φ).card <
        (Φ ⟨0, by omega⟩).card + 2 * t := by
      have := hΦ_ge ⟨0, by omega⟩
      omega
    have hlast_lt : ((Finset.univ : Finset (Fin (4 * t + 1))).biUnion Φ).card <
        (Φ ⟨4 * t, by omega⟩).card + 2 * t := by
      have := hΦ_ge ⟨4 * t, by omega⟩
      omega
    obtain ⟨j₀, hj₀, hsubL, hsubR⟩ := exists_index_subset_left_and_right ht Φ h0_lt hlast_lt
    let G := layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j₀ hj₀
    have hRsq := layerStepSquare_isSquare Hprev hprevRoot P hP
    have hRsub := layerStepSquare_subset_unitSquare Hprev hprevRoot P hP
    have hg := mkLayerGadget_probes_geom ht H hHne R hRsq hRsub Q hQ j₀ hj₀
    have hc := mkLayerGadget_coords ht H hHne R hRsq hRsub Q hQ j₀ hj₀
    have hcross := mkLayerGadget_crossesHorizontally ht H hHne R hRsq hRsub Q hQ j₀ hj₀
    have hseg1_mem : G.seg1 ∈ Cnext.segments :=
      mem_layerStepSegments.mpr (Or.inr ⟨P, hP, Or.inr ⟨Q, hQ, j₀, hj₀, Or.inl rfl⟩⟩)
    have hseg2_mem : G.seg2 ∈ Cnext.segments :=
      mem_layerStepSegments.mpr (Or.inr ⟨P, hP, Or.inr ⟨Q, hQ, j₀, hj₀, Or.inr rfl⟩⟩)
    let v1 : Cnext.segments := ⟨G.seg1, hseg1_mem⟩
    let v2 : Cnext.segments := ⟨G.seg2, hseg2_mem⟩
    have hv12_adj : Cnext.graph.Adj v1 v2 := by
      have hni := mkLayerGadget_segs_ne_and_inter ht H hHne R hRsq hRsub Q hQ j₀ hj₀
      exact ⟨fun h ↦ hni.1 (congrArg Subtype.val h), hni.2⟩
    have hdisj12 : Disjoint (φ v1) (φ v2) := φ.disjoint_of_adj hv12_adj
    let A := Φ ⟨j₀.val, by omega⟩
    have hdisj1A : Disjoint (φ v1) A := by
      rw [Finset.disjoint_left]
      intro c hc1 hcA
      obtain ⟨m, hjm, hcm⟩ := hsubR c hcA
      rw [TFoldColoring.mem_colorsOn] at hcm
      obtain ⟨w, hw, hcw⟩ := hcm
      rw [SegmentConfig.mem_hittingSub] at hw
      have hcvW := HP.pillars_crossVertically Q hQ m w.1 (mem_hittingSegments.mpr ⟨w.2, hw⟩)
      have hinter := PlaneSegment.inter_nonempty_of_crossesVertically_of_crossesHorizontally
        hcvW (hcross.1 m hjm)
      have hne_vw : v1 ≠ incHP w := by
        intro heq
        have hslope_eq : G.seg1 = w.1 := congrArg Subtype.val heq
        have hcovHP : HP.PillarsCover := hHcov.scaledCopy R hRsq hRsub
        have hint := mkLayerGadget_segs_interior ht H hHne R hRsq hRsub Q hQ j₀ hj₀
        have hp_mem : G.seg1.snd ∈ G.seg1.toSet := PlaneSegment.snd_mem_toSet _
        have hpQ : G.seg1.snd ∈ Q.toSet := layerRect_subset Q ht j₀ (hint.2.2.1 hp_mem)
        have hpx : G.seg1.snd.1 = G.xSplit := rfl
        exact hcovHP.no_segment_between hQ (a := ⟨j₀.val, by omega⟩) (b := ⟨j₀.val + 1, by omega⟩)
          rfl hpQ (hpx ▸ hc.2.2.2.1) (hpx ▸ hc.2.2.2.2.1) w.1 w.2 (hslope_eq ▸ hp_mem)
      have hadj : Cnext.graph.Adj v1 (incHP w) := ⟨hne_vw, Set.inter_comm _ _ ▸ hinter⟩
      exact Finset.disjoint_left.mp (φ.disjoint_of_adj hadj) hc1 hcw
    have hdisj2A : Disjoint (φ v2) A := by
      rw [Finset.disjoint_left]
      intro c hc2 hcA
      rw [TFoldColoring.mem_colorsOn] at hcA
      obtain ⟨w, hw, hcw⟩ := hcA
      rw [SegmentConfig.mem_hittingSub] at hw
      have hcvW := HP.pillars_crossVertically Q hQ ⟨j₀.val, by omega⟩ w.1
        (mem_hittingSegments.mpr ⟨w.2, hw⟩)
      have hinter := PlaneSegment.inter_nonempty_of_crossesVertically_of_crossesHorizontally
        hcvW hcross.2
      have hne_vw : v2 ≠ incHP w := by
        intro heq
        have hslope_eq : G.seg2 = w.1 := congrArg Subtype.val heq
        have hcovHP : HP.PillarsCover := hHcov.scaledCopy R hRsq hRsub
        have hint := mkLayerGadget_segs_interior ht H hHne R hRsq hRsub Q hQ j₀ hj₀
        have hp_mem : G.seg2.fst ∈ G.seg2.toSet := PlaneSegment.fst_mem_toSet _
        have hpQ : G.seg2.fst ∈ Q.toSet := layerRect_subset Q ht j₀ (hint.2.2.2.1 hp_mem)
        have hpx : G.seg2.fst.1 = G.xSplit := rfl
        exact hcovHP.no_segment_between hQ (a := ⟨j₀.val, by omega⟩) (b := ⟨j₀.val + 1, by omega⟩)
          rfl hpQ (hpx ▸ hc.2.2.2.1) (hpx ▸ hc.2.2.2.2.1) w.1 w.2 (hslope_eq ▸ hp_mem)
      have hadj : Cnext.graph.Adj v2 (incHP w) := ⟨hne_vw, Set.inter_comm _ _ ▸ hinter⟩
      exact Finset.disjoint_left.mp (φ.disjoint_of_adj hadj) hc2 hcw
    let Z := (φ.comap incPrev).colorsOn (Hprev.hittingSub P)
    have hsum_bound := two_mul_sdiff_bound (φ v1) (φ v2) A Z hdisj12 hdisj1A hdisj2A
    have hv1_card : (φ v1).card = t := φ.card_eq v1
    have hv2_card : (φ v2).card = t := φ.card_eq v2
    have hA_card : 2 * t * (d - 1) ≤ A.card := hΦ_ge ⟨j₀.val, by omega⟩
    have h2td : 2 * t * d ≤ (φ v1).card + (φ v2).card + A.card := by
      rw [hv1_card, hv2_card]
      have hmul_eq : 2 * t * d = 2 * t * (d - 1) + 2 * t := by
        cases d with
        | zero => omega
        | succ d' => simp only [Nat.add_sub_cancel]; ring
      omega
    -- Both `probe1` and `probe2` contain `Z` and `B = ⋃_{j' < j₀} Φ j' ⊇ A`, plus `φ v1` / `φ v2`.
    have hZ_sub : ∀ {P' : Rect2D}, P'.toSet ⊆ P.toSet → P'.xMax = 1 →
        P'.xMin < layerStepRoot Hprev hprevRoot P hP →
        Z ⊆ φ.colorsOn (Cnext.hittingSub P') := by
      intro P' hP'subP hP'x hP'min c hc
      rw [TFoldColoring.mem_colorsOn] at hc ⊢
      obtain ⟨w, hw, hcw⟩ := hc
      rw [SegmentConfig.mem_hittingSub] at hw
      refine ⟨incPrev w, ?_, hcw⟩
      rw [SegmentConfig.mem_hittingSub]
      have hcvP := (Hprev.probes_isProbe P hP).2.1 w.1 (mem_hittingSegments.mpr ⟨w.2, hw⟩)
      have hsp := baseRootCut_spec Hprev hprevRoot P hP
      have hP'_y : P.yMin ≤ P'.yMin ∧ P'.yMax ≤ P.yMax := by
        have h1 := ((Rect2D.mem_toSet_iff P _).mp
          (hP'subP ((Rect2D.mem_toSet_iff P' (P'.xMin, P'.yMin)).mpr
            ⟨le_rfl, P'.hx.le, le_rfl, P'.hy.le⟩))).2.2.1
        have h2 := ((Rect2D.mem_toSet_iff P _).mp
          (hP'subP ((Rect2D.mem_toSet_iff P' (P'.xMin, P'.yMax)).mpr
            ⟨le_rfl, P'.hx.le, P'.hy.le, le_rfl⟩))).2.2.2
        exact ⟨h1, h2⟩
      let Pmid : Rect2D :=
        { xMin := P'.xMin
          xMax := 1
          yMin := P.yMin
          yMax := P.yMax
          hx := hP'x ▸ P'.hx
          hy := P.hy }
      have hcv_mid : w.1.CrossesVertically Pmid := by
        refine hcvP.of_inter_subset rfl rfl fun q ⟨hqS, hqP⟩ ↦ ?_
        rw [Rect2D.mem_toSet_iff] at hqP ⊢
        have hdisj := Set.disjoint_left.mp (hsp.2.2.2.2 w.1 w.2) hqS
        have hlt_r : layerStepRoot Hprev hprevRoot P hP < q.1 := by
          by_contra hle
          exact hdisj ⟨⟨hqP.1, not_lt.mp hle⟩, ⟨hqP.2.2.1, hqP.2.2.2⟩⟩
        exact ⟨hP'min.le.trans hlt_r.le,
          hqP.2.1.trans (Hprev.probes_isProbe P hP).1.le, hqP.2.2.1, hqP.2.2.2⟩
      exact (hcv_mid.of_x_wide_y_narrow (R' := P') le_rfl hP'x.ge hP'_y.1 hP'_y.2).inter_nonempty
    have hRx_lt_r : R.xMax < layerStepRoot Hprev hprevRoot P hP :=
      squareInStrip_xMax_lt _ _ _ _ _ _
    have hA_sub_probe : ∀ {P' : Rect2D}, P'.xMax = 1 →
        P'.xMin ≤ (HP.pillars Q hQ ⟨j₀.val - 1, by omega⟩).xMin →
        Q.yMin ≤ P'.yMin → P'.yMax ≤ Q.yMax →
        A ⊆ φ.colorsOn (Cnext.hittingSub P') := by
      intro P' hP'x hP'xmin hy1 hy2 c hcA
      obtain ⟨m, hmj, hcm⟩ := hsubL c hcA
      rw [TFoldColoring.mem_colorsOn] at hcm ⊢
      obtain ⟨w, hw, hcw⟩ := hcm
      rw [SegmentConfig.mem_hittingSub] at hw
      refine ⟨incHP w, ?_, hcw⟩
      rw [SegmentConfig.mem_hittingSub]
      have hcvM := HP.pillars_crossVertically Q hQ m w.1 (mem_hittingSegments.mpr ⟨w.2, hw⟩)
      have hle : m ≤ ⟨j₀.val - 1, by omega⟩ := by simp [Fin.le_iff_val_le_val]; omega
      exact (hcvM.of_x_wide_y_narrow (R' := P')
        (hP'xmin.trans (HP.pillars_xMin_antitone hQ hle))
        ((HP.pillars_xMax_le Q hQ m).trans hP'x.ge)
        ((HP.pillars_yMin Q hQ m).le.trans hy1)
        (hy2.trans (HP.pillars_yMax Q hQ m).symm.le)).inter_nonempty
    have hsub1 : φ v1 ∪ A ∪ Z ⊆ φ.colorsOn (Cnext.hittingSub G.probe1) := by
      intro c hc_mem
      rcases Finset.mem_union.mp hc_mem with hc1A | hcZ
      · rcases Finset.mem_union.mp hc1A with hc1 | hcA
        · exact TFoldColoring.mem_colorsOn.mpr ⟨v1,
            SegmentConfig.mem_hittingSub.mpr
              hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1.inter_nonempty, hc1⟩
        · have hle_prev : (⟨j₀.val - 1, by omega⟩ : Fin (4 * t + 1)) ≤ ⟨j₀.val, by omega⟩ := by
            simp [Fin.le_iff_val_le_val]
          exact hA_sub_probe hg.1
            (((hg.2.2.2.2.2.2.1.trans hg.2.2.2.2.2.2.2.1).trans hc.2.2.2.2.1).le.trans
              (HP.pillars_xMin_antitone hQ hle_prev))
            ((layerRect_yMin_ge Q ht j₀).trans hg.2.2.1.le)
            ((hg.2.2.2.1.trans (G.probe2.hy.trans hg.2.2.2.2.1)).le.trans
              (layerRect_yMax_le Q ht j₀)) hcA
      · exact hZ_sub
          ((hg.2.2.2.2.2.2.2.2.2.2.2.1.trans (layerRect_subset Q ht j₀)).trans
            (branch_probe_subset_P hQ))
          hg.1
          (((hg.2.2.2.2.2.2.1.trans hg.2.2.2.2.2.2.2.1).trans
            (hc.2.2.2.2.2.2.2.2.2.1.trans hc.2.2.2.2.2.2.2.1)).trans hRx_lt_r) hcZ
    have hsub2 : φ v2 ∪ A ∪ Z ⊆ φ.colorsOn (Cnext.hittingSub G.probe2) := by
      intro c hc_mem
      rcases Finset.mem_union.mp hc_mem with hc2A | hcZ
      · rcases Finset.mem_union.mp hc2A with hc2 | hcA
        · exact TFoldColoring.mem_colorsOn.mpr ⟨v2,
            SegmentConfig.mem_hittingSub.mpr
              hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.inter_nonempty, hc2⟩
        · exact hA_sub_probe hg.2.1
            ((hg.2.2.2.2.2.2.2.2.2.1.trans hg.2.2.2.2.2.2.2.2.2.2.1).trans hc.2.2.2.2.2.2.1).le
            ((layerRect_yMin_ge Q ht j₀).trans
              (hg.2.2.1.trans (G.probe1.hy.trans hg.2.2.2.1)).le)
            (hg.2.2.2.2.1.le.trans (layerRect_yMax_le Q ht j₀)) hcA
      · exact hZ_sub
          ((hg.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (layerRect_subset Q ht j₀)).trans
            (branch_probe_subset_P hQ))
          hg.2.1
          (((hg.2.2.2.2.2.2.2.2.2.1.trans hg.2.2.2.2.2.2.2.2.2.2.1).trans
            hc.2.2.2.2.2.2.2.1).trans hRx_lt_r) hcZ
    have hcomb : 2 * t * d + Z.card ≤
        (φ.colorsOn (Cnext.hittingSub G.probe1)).card +
        (φ.colorsOn (Cnext.hittingSub G.probe2)).card := by
      have h1 := Finset.card_le_card hsub1
      have h2 := Finset.card_le_card hsub2
      omega
    have hcombR : (2 * t * d : ℝ) + (Z.card : ℝ) ≤
        ((φ.colorsOn (Cnext.hittingSub G.probe1)).card : ℝ) +
        ((φ.colorsOn (Cnext.hittingSub G.probe2)).card : ℝ) := by
      exact_mod_cast hcomb
    have havg : 2 * target ≤ (2 * t * d : ℝ) + (Z.card : ℝ) := by
      have hpow : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
        cases i with
        | zero => omega
        | succ i' => simp [pow_succ, mul_comm]
      have hhalf : 2 * (1 / (2 : ℝ) ^ i) = 1 / (2 : ℝ) ^ (i - 1) := by
        rw [hpow, one_div, one_div, mul_inv_rev]
        have h2 : (2 : ℝ) * 2⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
        calc 2 * (((2 : ℝ) ^ (i - 1))⁻¹ * 2⁻¹)
            = ((2 : ℝ) * 2⁻¹) * ((2 : ℝ) ^ (i - 1))⁻¹ := by ring
          _ = ((2 : ℝ) ^ (i - 1))⁻¹ := by rw [h2, one_mul]
      have hid : 2 * target =
          (2 * t * d : ℝ) +
            ((2 * t * (d - 1) : ℝ) + (2 * t : ℝ) * (1 - 2 * (1 / (2 : ℝ) ^ i))) := by
        dsimp only [target]
        ring
      rw [hid, hhalf]
      exact add_le_add le_rfl hPbound
    rcases le_or_gt target ((φ.colorsOn (Cnext.hittingSub G.probe1)).card : ℝ) with h1 | h1
    · exact ⟨G.probe1, mem_layerStepProbes.mpr ⟨P, hP, Q, hQ, Or.inr ⟨j₀, hj₀, Or.inl rfl⟩⟩, h1⟩
    · refine ⟨G.probe2, mem_layerStepProbes.mpr ⟨P, hP, Q, hQ, Or.inr ⟨j₀, hj₀, Or.inr rfl⟩⟩, ?_⟩
      linarith

end ColoringStep

/-! ### Main even-$\omega$ configuration theorem and blowup corollary -/

section MainEven

private lemma exists_config_strong (t : ℕ) (ht : 1 ≤ t) :
    ∀ d : ℕ, ∃ C : SegmentConfig,
      C.graph.CliqueFree 3 ∧
      C.slopeNumber ≤ d ∧
      C.probes.Nonempty ∧
      (∀ P ∈ C.probes, HasRoot C.segments P) ∧
      ∀ (α : Type) (φ : TFoldColoring C.graph t α),
        ∃ P ∈ C.probes, 2 * t * d ≤ (φ.colorsOn (C.hittingSub P)).card := by
  intro d
  induction d with
  | zero =>
    refine ⟨SegmentConfig.emptyConfig, SegmentConfig.emptyConfig_cliqueFree_three,
      by rw [SegmentConfig.emptyConfig_slopeNumber], SegmentConfig.emptyConfig_probes_nonempty,
      SegmentConfig.emptyConfig_hasRoot, fun α φ ↦ ⟨unitSquare, by simp, Nat.zero_le _⟩⟩
  | succ d' ih =>
    obtain ⟨Cprev, hcf, hsl, hne, hroot, hcol⟩ := ih
    classical
    let Γ : Finset (Option ℝ) := Cprev.segments.image PlaneSegment.slope
    have hΓ_card : Γ.card ≤ d' := hsl
    let H : PillaredConfig (4 * t + 1) := Cprev.copyPillared hroot (4 * t)
    have hHcov : H.PillarsCover := copyPillared_pillarsCover Cprev hroot (4 * t)
    have hHne : H.config.probes.Nonempty := Cprev.copyConfig_probes_nonempty hroot (4 * t + 1) hne
    have hHcf : H.config.graph.CliqueFree 3 :=
      Cprev.copyConfig_cliqueFree_three hroot (4 * t + 1) hcf
    have hHsl : ∀ S ∈ H.config.segments, S.slope ∈ Γ := by
      intro S hS
      obtain ⟨S₀, hS₀, heq⟩ := Cprev.copyConfig_slopes_subset hroot (4 * t + 1) S hS
      exact heq ▸ Finset.mem_image_of_mem _ hS₀
    have hHcol : ∀ (α : Type) (ψ : TFoldColoring H.config.graph t α),
        ∃ (Q : Rect2D) (hQ : Q ∈ H.config.probes),
          ∀ m : Fin (4 * t + 1),
            2 * t * d' ≤ (ψ.colorsOn (H.config.hittingSub (H.pillars Q hQ m))).card := fun α ψ ↦
      Cprev.exists_probe_forall_pillar_card_colorsOn_ge (k := 4 * t + 1) hroot (by omega)
        (hcol α) ψ
    let γ := layerSlope H.config hHne t
    -- Inner induction on `i` building `H_i`
    have hinner : ∀ i : ℕ, ∃ Hi : SegmentConfig,
        Hi.graph.CliqueFree 3 ∧
        (∀ S ∈ Hi.segments, S.slope ∈ insert (some γ) Γ) ∧
        Hi.probes.Nonempty ∧
        (∀ P ∈ Hi.probes, HasRoot Hi.segments P) ∧
        ∀ (α : Type) (φ : TFoldColoring Hi.graph t α),
          ∃ P ∈ Hi.probes,
            (2 * t * d' : ℝ) + (2 * t : ℝ) * (1 - 1 / (2 : ℝ) ^ i) ≤
              ((φ.colorsOn (Hi.hittingSub P)).card : ℝ) := by
      intro i
      induction i with
      | zero =>
        refine ⟨Cprev, hcf, fun S hS ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hS),
          hne, hroot, fun α φ ↦ ?_⟩
        obtain ⟨P, hP, hc⟩ := hcol α φ
        refine ⟨P, hP, ?_⟩
        have hcR : (2 * t * d' : ℝ) ≤ ((φ.colorsOn (Cprev.hittingSub P)).card : ℝ) := by
          exact_mod_cast hc
        simpa using hcR
      | succ i' ihi =>
        obtain ⟨Hprev, hPcf, hPsl, hPne, hProot, hPcol⟩ := ihi
        refine ⟨layerStepConfig ht H hHcov hHne Hprev hProot,
          layerStepConfig_cliqueFree_three ht H hHcov hHne Hprev hProot hHcf hPcf,
          layerStepConfig_slopes_subset ht H hHcov hHne Hprev hProot hHsl hPsl,
          layerStepConfig_probes_nonempty ht H hHcov hHne Hprev hProot hPne,
          layerStepConfig_hasRoot ht H hHcov hHne Hprev hProot,
          fun α φ ↦ ?_⟩
        have hPcol' : ∀ ψ : TFoldColoring Hprev.graph t α,
            ∃ P ∈ Hprev.probes,
              (2 * t * ((d' + 1 : ℕ) - 1) : ℝ) +
                (2 * t : ℝ) * (1 - 1 / (2 : ℝ) ^ ((i' + 1) - 1)) ≤
                ((ψ.colorsOn (Hprev.hittingSub P)).card : ℝ) := by
          intro ψ
          obtain ⟨P, hP, hPb⟩ := hPcol α ψ
          refine ⟨P, hP, ?_⟩
          have hd_eq : ((d' + 1 : ℕ) : ℝ) - 1 = (d' : ℝ) := by push_cast; ring
          simp only [Nat.add_sub_cancel]
          rw [hd_eq]
          exact hPb
        obtain ⟨P', hP', hP'b⟩ :=
          layerStepConfig_coloring_step (d := d' + 1) (i := i' + 1) ht (Nat.succ_pos _)
            (Nat.succ_pos _) H hHcov hHne Hprev hProot (hHcol α) hPcol' φ
        refine ⟨P', hP', ?_⟩
        have hd_eq : ((d' + 1 : ℕ) : ℝ) - 1 = (d' : ℝ) := by push_cast; ring
        rw [hd_eq] at hP'b
        exact hP'b
    -- Choose `i = 2 * t + 1` so `2 * t < 2 ^ i` and any integer `≥ 2 * t * (d' + 1) - 2*t / 2^i`
    -- is `≥ 2 * t * (d' + 1)`.
    obtain ⟨Cfin, hCcf, hCsl, hCne, hCroot, hCcol⟩ := hinner (2 * t + 1)
    refine ⟨Cfin, hCcf, ?_, hCne, hCroot, fun α φ ↦ ?_⟩
    · have hsub : Cfin.segments.image PlaneSegment.slope ⊆ insert (some γ) Γ := by
        intro s hs
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
        exact hCsl S hS
      calc Cfin.slopeNumber
          ≤ (insert (some γ) Γ).card := Finset.card_le_card hsub
        _ ≤ Γ.card + 1 := Finset.card_insert_le _ _
        _ ≤ d' + 1 := Nat.add_le_add_right hΓ_card 1
    · obtain ⟨P, hP, hbound⟩ := hCcol α φ
      refine ⟨P, hP, ?_⟩
      have hpow_gt : (2 * t : ℕ) < 2 ^ (2 * t + 1) := by
        calc 2 * t < 2 * t + 1 := Nat.lt_succ_self _
          _ < 2 ^ (2 * t + 1) := Nat.lt_two_pow_self
      have hpow_gtR : (2 * t : ℝ) < (2 : ℝ) ^ (2 * t + 1) := by exact_mod_cast hpow_gt
      have hfrac_lt : (2 * t : ℝ) / (2 : ℝ) ^ (2 * t + 1) < 1 :=
        (div_lt_one (by positivity)).mpr hpow_gtR
      have hlt_card : (2 * t * (d' + 1) : ℝ) - 1 < ((φ.colorsOn (Cfin.hittingSub P)).card : ℝ) := by
        have hrew : (2 * t * d' : ℝ) + (2 * t : ℝ) * (1 - 1 / (2 : ℝ) ^ (2 * t + 1)) =
            (2 * t * (d' + 1) : ℝ) - (2 * t : ℝ) / (2 : ℝ) ^ (2 * t + 1) := by ring
        linarith
      have hlt_nat : 2 * t * (d' + 1) - 1 < (φ.colorsOn (Cfin.hittingSub P)).card := by
        have hcast : ((2 * t * (d' + 1) - 1 : ℕ) : ℝ) <
            ((φ.colorsOn (Cfin.hittingSub P)).card : ℝ) := by
          have h1le : 1 ≤ 2 * t * (d' + 1) := by
            have : 1 ≤ d' + 1 := Nat.succ_pos _
            nlinarith
          rw [Nat.cast_sub h1le, Nat.cast_one]
          push_cast
          exact hlt_card
        exact_mod_cast hcast
      omega

/-- Universe-polymorphic pullback of a `t`-fold colouring on a finite graph into `Fin a` colors
when the colour set is bounded, or via `Fintype` / `Finset` indexing. -/
private lemma colorsOn_ge_of_type0 {C : SegmentConfig} {t b : ℕ}
    (h0 : ∀ (α : Type) (φ : TFoldColoring C.graph t α),
      ∃ P ∈ C.probes, b ≤ (φ.colorsOn (C.hittingSub P)).card)
    {β : Type*} (φ : TFoldColoring C.graph t β) :
    ∃ P ∈ C.probes, b ≤ (φ.colorsOn (C.hittingSub P)).card := by
  classical
  let used : Finset β := Finset.univ.biUnion φ
  let e : used ≃ Fin (Fintype.card used) := Fintype.equivFin used
  let φ' : TFoldColoring C.graph t (Fin (Fintype.card used)) :=
    { toFun := fun v ↦ (φ v).attach.image fun c ↦
        e ⟨c.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, c.2⟩⟩
      card_eq := fun v ↦ by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach, φ.card_apply]
        · intro a b hab
          exact Subtype.ext (Subtype.mk.inj (e.injective hab))
      disjoint_of_adj := fun u v huv ↦ by
        rw [Finset.disjoint_left]
        intro k hku hkv
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hku
        obtain ⟨b, _, hba⟩ := Finset.mem_image.mp hkv
        have hab : a.1 = b.1 := Subtype.mk.inj (e.injective hba.symm)
        exact Finset.disjoint_left.mp (φ.disjoint_of_adj huv) a.2 (hab ▸ b.2) }
  obtain ⟨P, hP, hcard⟩ := h0 (Fin (Fintype.card used)) φ'
  refine ⟨P, hP, hcard.trans ?_⟩
  have hsub : φ'.colorsOn (C.hittingSub P) ⊆
      (φ.colorsOn (C.hittingSub P)).attach.image fun c ↦
        e ⟨c.1, by
          obtain ⟨v, _, hcv⟩ := TFoldColoring.mem_colorsOn.mp c.2
          exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hcv⟩⟩ := by
    intro k hk
    obtain ⟨v, hv, hkv⟩ := TFoldColoring.mem_colorsOn.mp hk
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hkv
    have hcm : c.1 ∈ φ.colorsOn (C.hittingSub P) := TFoldColoring.mem_colorsOn.mpr ⟨v, hv, c.2⟩
    exact Finset.mem_image.mpr ⟨⟨c.1, hcm⟩, Finset.mem_attach _ _, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Main construction for even clique numbers: for all positive integers `t` and `d` (in fact
for all `d : ℕ`), there exists a triangle-free configuration `C` with slope number at most `d`
such that every `t`-fold colouring of `C.graph` uses at least `2 * t * d` colours on some probe
of `C`. -/
theorem exists_triangleFree_config_tFold_lower_bound {t d : ℕ} (ht : 1 ≤ t) :
    ∃ C : SegmentConfig,
      C.graph.CliqueFree 3 ∧
      C.slopeNumber ≤ d ∧
      ∀ {α : Type*} (φ : TFoldColoring C.graph t α),
        ∃ P ∈ C.probes, 2 * t * d ≤ (φ.colorsOn (C.hittingSub P)).card := by
  obtain ⟨C, hcf, hsl, _, _, hcol⟩ := exists_config_strong t ht d
  exact ⟨C, hcf, hsl, fun φ ↦ colorsOn_ge_of_type0 hcol φ⟩

/-- Even-$\omega$ blowup corollary: for all positive integers `t` and `d`, there exists a finite
$d$-directional segment graph (realized by a $t$-blowup of segments in the unit square) with
clique number `2 * t` and chromatic number at least `2 * t * d`. -/
theorem exists_even_cliqueNum_dir_segment_graph {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (f : V → PlaneSegment),
      (∀ v, (f v).toSet ⊆ unitSquare.toSet) ∧
      slopeNumber f ≤ d ∧
      (segmentIntersectionGraph f).cliqueNum = 2 * t ∧
      ((2 * t * d : ℕ) : ℕ∞) ≤ (segmentIntersectionGraph f).chromaticNumber := by
  classical
  obtain ⟨C, hcf, hsl, hcol⟩ := exists_triangleFree_config_tFold_lower_bound (t := t) (d := d) ht
  let f : C.segments × Fin t → PlaneSegment := fun x ↦ x.1.1
  have hGeq : segmentIntersectionGraph f = uniformBlowup C.graph t := by
    ext ⟨u, i⟩ ⟨v, j⟩
    simp only [segmentIntersectionGraph_adj, uniformBlowup_adj, f, SegmentConfig.graph_adj]
    constructor
    · rintro ⟨hne, hinter⟩
      refine ⟨hne, ?_⟩
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ⟨huv, hinter⟩
    · rintro ⟨hne, rfl | ⟨_, hinter⟩⟩
      · exact ⟨hne, by simpa using u.1.nonempty_toSet⟩
      · exact ⟨hne, hinter⟩
  have hno_t : TFoldColoring C.graph t (Fin t) → False := by
    intro ψ
    obtain ⟨P, _, hcard⟩ := hcol ψ
    have hle : (ψ.colorsOn (C.hittingSub P)).card ≤ t := by
      simpa using ψ.card_colorsOn_le_fintype_card (C.hittingSub P)
    have : 2 * t ≤ 2 * t * d := Nat.le_mul_of_pos_right _ hd
    omega
  obtain ⟨u, v, huv⟩ := exists_adj_of_forall_tFoldColoring_false hno_t
  have hω : (segmentIntersectionGraph f).cliqueNum = 2 * t := by
    rw [hGeq]
    exact le_antisymm (cliqueNum_uniformBlowup_le_of_cliqueFree_three hcf t)
      (two_mul_le_cliqueNum_uniformBlowup_of_adj huv t)
  have hsl_f : slopeNumber f ≤ d := by
    have hsub : Finset.univ.image (fun x : C.segments × Fin t ↦ (f x).slope) ⊆
        C.segments.image PlaneSegment.slope := by
      intro s hs
      obtain ⟨⟨S, _⟩, _, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image_of_mem _ S.2
    exact (Finset.card_le_card hsub).trans hsl
  have hchi : ((2 * t * d : ℕ) : ℕ∞) ≤ (segmentIntersectionGraph f).chromaticNumber := by
    rw [le_chromaticNumber_iff_colorable]
    intro k hk
    rw [hGeq] at hk
    obtain ⟨φ⟩ := hk
    let φt := TFoldColoring.ofUniformBlowupColoring φ
    obtain ⟨P, _, hcard⟩ := hcol φt
    have hle : (φt.colorsOn (C.hittingSub P)).card ≤ k := by
      simpa using φt.card_colorsOn_le_fintype_card (C.hittingSub P)
    omega
  exact ⟨C.segments × Fin t, inferInstance, f, fun x ↦ C.segments_subset x.1.1 x.1.2,
    hsl_f, hω, hchi⟩

end MainEven

end Papers.arxiv_2309_06072
