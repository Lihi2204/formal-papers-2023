module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge,
   "Reconstruction of Sequences Distorted by Two Insertions", arXiv:2302.09798v1,
   https://arxiv.org/abs/2302.09798v1, DOI: https://doi.org/10.1109/tit.2023.3260872. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09798.ClassificationAppB
public import Papers.arxiv_2302_09798.TwoBalls

/-!
# Section 4 Structural Reduction and Classification (`N ∈ {n + 4, n + 5}`)

This module formalizes Section 4 (`\label{lem_reduced}`–`\label{thm_classification1}`) and
Appendix A (`\label{appendix1}`) of Ye, Liu, Zhang, and Ge (`arXiv:2302.09798`): the structural
reduction lemma `lem_reduced`, its cardinality reduction for `n + 4` and `n + 5`, Case (i) of
Theorem `\ref{thm_classification1}`, and the combined classification theorem combining Case (i)
with `ClassificationAppB.thm_classification1_part2`, all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2302.09798».lem_reduced`: Disjoint decomposition of `I₂(x) ∩ I₂(y)` into
  `I₁(z)` and the `(u ++ · ++ w)`-image of `I₂(a ā v b) ∩ I₂(ā v b b̄) \ I₁(a ā v b b̄)`
  (`L607–616`, `\label{appendix1}`).
* `Papers.«arxiv-2302.09798».lem_reduced_card`, `lem_reduced_card_iff`: Cardinality reduction
  relating `|I₂(x) ∩ I₂(y)|` to `|I₂(a ā v b) ∩ I₂(ā v b b̄)|` for `n + 4` and `n + 5`
  (`L618–628`).
* `Papers.«arxiv-2302.09798».typeAConfusable_shift_iff`, `thm_classification1_part1`: Case (i)
  characterization of `|I₂(a ā v b) ∩ I₂(ā v b b̄)| = n' + 5` (`L660–664`, `L681–761`).
* `Papers.«arxiv-2302.09798».thm_classification1`, `thm_classification1_bounds`,
  `thm_classification1_witness`: Combined Theorem `\ref{thm_classification1}` (`L657–668`),
  bounds (`L623`), and joint non-vacuity witnesses (`n' + 5`, `n' + 4`, `n' + 3`).

## Source correspondence

* `RC_2insertion.tex`: L593–605 (`\label{eq_rsv}`),
  L607–616 (`\label{lem_reduced}`), L618–628 (cardinality reduction), L657–668
  (`\label{thm_classification1}`), L681–761 (proof of Case (i)), L1114–1178 (`\label{appendix1}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_09798

/-! ### 1. Prefix/suffix reduction steps and `lem_reduced` (`L607–628`, Appendix A) -/

private lemma card_insertionBall_one_zmod2 (x : List (ZMod 2)) :
    (List.insertionBall x 1).card = x.length + 2 := by
  rw [card_insertionBall_eq_formula, ballCardFormula_def,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp
  omega

private lemma prefix_step_reduced (c : ZMod 2) {x y z : List (ZMod 2)}
    {J : Finset (List (ZMod 2))} (hlen_xy : x.length = y.length)
    (h1 : List.insertionBall x 1 ∩ List.insertionBall y 1 = {z})
    (h2 : List.insertionBall x 2 ∩ List.insertionBall y 2 = List.insertionBall z 1 ∪ J)
    (hdisj : Disjoint (List.insertionBall z 1) J) :
    List.insertionBall (c :: x) 1 ∩ List.insertionBall (c :: y) 1 = {c :: z} ∧
      List.insertionBall (c :: x) 2 ∩ List.insertionBall (c :: y) 2 =
        List.insertionBall (c :: z) 1 ∪ consSet c J ∧
      Disjoint (List.insertionBall (c :: z) 1) (consSet c J) := by
  have hne_xy : x ≠ y := by
    rintro rfl; rw [Finset.inter_self] at h1
    have hc := congrArg Finset.card h1
    rw [card_insertionBall_one_zmod2, Finset.card_singleton] at hc
    omega
  have h1' : List.insertionBall (c :: x) 1 ∩ List.insertionBall (c :: y) 1 = {c :: z} := by
    rw [show c :: x = [c] ++ x from rfl, show c :: y = [c] ++ y from rfl,
      inter_insertionBall_one_append_left [c] hlen_xy hne_xy, h1, Finset.image_singleton]
    rfl
  have hS_ne : ∀ s ∈ List.insertionBall (c :: x) 2 ∩ List.insertionBall (c :: y) 2, s ≠ [] := by
    intro s hs heq; subst heq
    have hl := (List.mem_insertionBall_iff.mp (Finset.mem_inter.mp hs).1).1
    simp at hl
  have hI_ne : ∀ s ∈ List.insertionBall (c :: z) 1, s ≠ [] := by
    intro s hs heq; subst heq
    have hl := (List.mem_insertionBall_iff.mp hs).1
    simp at hl
  have hpart_S := startsWithSet_union_compBit
    (List.insertionBall (c :: x) 2 ∩ List.insertionBall (c :: y) 2) c hS_ne
  have hpart_I := startsWithSet_union_compBit (List.insertionBall (c :: z) 1) c hI_ne
  have hs_c : startsWithSet (List.insertionBall (c :: x) 2 ∩ List.insertionBall (c :: y) 2) c =
      consSet c (List.insertionBall z 1) ∪ consSet c J := by
    ext s; simp only [mem_startsWithSet, Finset.mem_inter, Finset.mem_union, mem_consSet]
    constructor
    · rintro ⟨⟨hx, hy⟩, hh⟩
      have hx' := startsWithSet_insertionBall_same c x 2 ▸ mem_startsWithSet.mpr ⟨hx, hh⟩
      have hy' := startsWithSet_insertionBall_same c y 2 ▸ mem_startsWithSet.mpr ⟨hy, hh⟩
      rcases mem_consSet.mp hx' with ⟨s₁, hs₁, rfl⟩
      rcases mem_consSet.mp hy' with ⟨s₂, hs₂, hs_eq⟩
      obtain rfl : s₁ = s₂ := (List.cons.inj hs_eq).2.symm
      have hmem : s₁ ∈ List.insertionBall z 1 ∪ J := h2 ▸ Finset.mem_inter.mpr ⟨hs₁, hs₂⟩
      rcases Finset.mem_union.mp hmem with h | h
      · left; exact ⟨s₁, h, rfl⟩
      · right; exact ⟨s₁, h, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · have hw2 : w ∈ List.insertionBall x 2 ∩ List.insertionBall y 2 :=
          h2 ▸ Finset.mem_union_left J hw
        rw [Finset.mem_inter] at hw2
        exact ⟨⟨insertionBall_cons_sub c x 2 (mem_consSet_cons.mpr hw2.1),
          insertionBall_cons_sub c y 2 (mem_consSet_cons.mpr hw2.2)⟩, rfl⟩
      · have hw2 : w ∈ List.insertionBall x 2 ∩ List.insertionBall y 2 :=
          h2 ▸ Finset.mem_union_right _ hw
        rw [Finset.mem_inter] at hw2
        exact ⟨⟨insertionBall_cons_sub c x 2 (mem_consSet_cons.mpr hw2.1),
          insertionBall_cons_sub c y 2 (mem_consSet_cons.mpr hw2.2)⟩, rfl⟩
  have hs_cc : startsWithSet (List.insertionBall (c :: x) 2 ∩ List.insertionBall (c :: y) 2)
      (compBit c) = {compBit c :: c :: z} := by
    ext s; simp only [mem_startsWithSet, Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx, hy⟩, hh⟩
      have hx' := startsWithSet_insertionBall_ne_succ (compBit_ne c) x 1 ▸
        mem_startsWithSet.mpr ⟨hx, hh⟩
      have hy' := startsWithSet_insertionBall_ne_succ (compBit_ne c) y 1 ▸
        mem_startsWithSet.mpr ⟨hy, hh⟩
      rcases mem_consSet.mp hx' with ⟨s₁, hs₁, rfl⟩
      rcases mem_consSet.mp hy' with ⟨s₂, hs₂, hs_eq⟩
      obtain rfl : s₁ = s₂ := (List.cons.inj hs_eq).2.symm
      have hs_in : s₁ ∈ List.insertionBall (c :: x) 1 ∩ List.insertionBall (c :: y) 1 :=
        Finset.mem_inter.mpr ⟨hs₁, hs₂⟩
      rw [h1', Finset.mem_singleton] at hs_in
      rw [hs_in]
    · rintro rfl
      have hc_sub : c :: z ∈ List.insertionBall (c :: x) 1 ∩ List.insertionBall (c :: y) 1 := by
        rw [h1', Finset.mem_singleton]
      rw [Finset.mem_inter] at hc_sub
      exact ⟨⟨insertionBall_cons_ne_sub (compBit c) (c :: x) 1 (mem_consSet_cons.mpr hc_sub.1),
        insertionBall_cons_ne_sub (compBit c) (c :: y) 1 (mem_consSet_cons.mpr hc_sub.2)⟩, rfl⟩
  have hi_c : startsWithSet (List.insertionBall (c :: z) 1) c =
      consSet c (List.insertionBall z 1) :=
    startsWithSet_insertionBall_same c z 1
  have hi_cc : startsWithSet (List.insertionBall (c :: z) 1) (compBit c) =
      {compBit c :: c :: z} := by
    rw [startsWithSet_insertionBall_ne_succ (compBit_ne c) z 0, List.insertionBall_zero,
      consSet_eq_image, Finset.image_singleton]
  have h2' : List.insertionBall (c :: x) 2 ∩ List.insertionBall (c :: y) 2 =
      List.insertionBall (c :: z) 1 ∪ consSet c J := by
    rw [← hpart_S, hs_c, hs_cc, ← hpart_I, hi_c, hi_cc]
    exact Finset.union_right_comm _ _ _
  have hdisj' : Disjoint (List.insertionBall (c :: z) 1) (consSet c J) := by
    rw [← hpart_I, hi_c, hi_cc, Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro s hs1 hs2
      rcases mem_consSet.mp hs1 with ⟨w₁, hw₁, rfl⟩
      rcases mem_consSet.mp hs2 with ⟨w₂, hw₂, hw_eq⟩
      obtain rfl : w₁ = w₂ := (List.cons.inj hw_eq).2.symm
      exact Finset.disjoint_left.mp hdisj hw₁ hw₂
    · rw [Finset.disjoint_singleton_left]; intro hcJ
      rcases mem_consSet.mp hcJ with ⟨_, _, hce⟩
      exact (compBit_ne c) (List.cons.inj hce).1.symm
  exact ⟨h1', h2', hdisj'⟩

private lemma snocSet_eq_image_consSet_reverse (J : Finset (List (ZMod 2))) (c : ZMod 2) :
    snocSet J c = (consSet c (J.image List.reverse)).image List.reverse := by
  ext s; simp only [mem_snocSet, Finset.mem_image, mem_consSet]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨c :: w.reverse, ⟨w.reverse, ⟨w, hw, rfl⟩, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    exact ⟨w, hw, by simp⟩

private lemma suffix_step_reduced (c : ZMod 2) {x y z : List (ZMod 2)}
    {J : Finset (List (ZMod 2))} (hlen_xy : x.length = y.length)
    (h1 : List.insertionBall x 1 ∩ List.insertionBall y 1 = {z})
    (h2 : List.insertionBall x 2 ∩ List.insertionBall y 2 = List.insertionBall z 1 ∪ J)
    (hdisj : Disjoint (List.insertionBall z 1) J) :
    List.insertionBall (x ++ [c]) 1 ∩ List.insertionBall (y ++ [c]) 1 = {z ++ [c]} ∧
      List.insertionBall (x ++ [c]) 2 ∩ List.insertionBall (y ++ [c]) 2 =
        List.insertionBall (z ++ [c]) 1 ∪ snocSet J c ∧
      Disjoint (List.insertionBall (z ++ [c]) 1) (snocSet J c) := by
  have hinv_ball : ∀ (w : List (ZMod 2)) (t : ℕ),
      List.insertionBall w t = (List.insertionBall w.reverse t).image List.reverse := by
    intro w t; rw [insertionBall_reverse]
    ext s; simp only [Finset.mem_image]
    constructor
    · intro hs; exact ⟨s.reverse, ⟨s, hs, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; simpa using ht
  have h1r : List.insertionBall x.reverse 1 ∩ List.insertionBall y.reverse 1 = {z.reverse} := by
    rw [insertionBall_reverse, insertionBall_reverse,
      ← Finset.image_inter _ _ List.reverse_injective, h1, Finset.image_singleton]
  have h2r : List.insertionBall x.reverse 2 ∩ List.insertionBall y.reverse 2 =
      List.insertionBall z.reverse 1 ∪ J.image List.reverse := by
    rw [insertionBall_reverse, insertionBall_reverse,
      ← Finset.image_inter _ _ List.reverse_injective, h2, Finset.image_union,
      insertionBall_reverse]
  have hdisjr : Disjoint (List.insertionBall z.reverse 1) (J.image List.reverse) := by
    rw [insertionBall_reverse, Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨b, hb, hab⟩
    obtain rfl := List.reverse_injective hab
    exact Finset.disjoint_left.mp hdisj ha hb
  obtain ⟨h1', h2', hdisj'⟩ :=
    prefix_step_reduced c (by simpa using hlen_xy) h1r h2r hdisjr
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv_ball (x ++ [c]) 1, hinv_ball (y ++ [c]) 1]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    rw [← Finset.image_inter _ _ List.reverse_injective, h1', Finset.image_singleton]
    simp
  · rw [hinv_ball (x ++ [c]) 2, hinv_ball (y ++ [c]) 2]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    rw [← Finset.image_inter _ _ List.reverse_injective, h2', Finset.image_union,
      snocSet_eq_image_consSet_reverse]
    congr 1
    rw [hinv_ball (z ++ [c]) 1]
    simp
  · rw [hinv_ball (z ++ [c]) 1, snocSet_eq_image_consSet_reverse, Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨b, hb, hab⟩
    obtain rfl := List.reverse_injective hab
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append] at ha
    exact Finset.disjoint_left.mp hdisj' ha hb

private lemma typeB_and_not_typeA_base (v : List (ZMod 2)) (a b : ZMod 2)
    (hrsv : ¬ rsvCondition a b v) :
    let x' := [a, compBit a] ++ v ++ [b]
    let y' := [compBit a] ++ v ++ [b, compBit b]
    x'.length = y'.length ∧ x' ≠ y' ∧ TypeBConfusable x' y' ∧ ¬ List.TypeAConfusable x' y' ∧
      (List.insertionBall x' 1 ∩ List.insertionBall y' 1).card = 1 := by
  intro x' y'
  have hx'y' : x'.length = y'.length := by simp [x', y']
  have hx'ne : x' ≠ y' := by
    intro h; have h0 := congrArg (·[0]?) h; simp [x', y', ne_compBit a] at h0
  have hB' : TypeBConfusable x' y' := by
    rw [typeBConfusable_def]
    exact ⟨hx'ne, hx'y', by simp [x'], [], v, [], a, b, Or.inl ⟨by simp [x'], by simp [y']⟩⟩
  have hnA' : ¬ List.TypeAConfusable x' y' := by
    intro hA; apply hrsv
    rw [← prop_summary_two [] v [] a b]
    simpa [x', y', List.append_assoc] using hA
  have h1' : (List.insertionBall x' 1 ∩ List.insertionBall y' 1).card = 1 :=
    (cor_summary rfl hx'y'.symm hx'ne).2.1.mpr ⟨hB', hnA'⟩
  exact ⟨hx'y', hx'ne, hB', hnA', h1'⟩

private lemma insertionBall_z'_subset (a b : ZMod 2) (v : List (ZMod 2)) :
    List.insertionBall ([a, compBit a] ++ v ++ [b, compBit b]) 1 ⊆
      List.insertionBall ([a, compBit a] ++ v ++ [b]) 2 ∩
        List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) 2 := by
  intro s hs
  rw [List.mem_insertionBall_iff] at hs
  rw [Finset.mem_inter, List.mem_insertionBall_iff, List.mem_insertionBall_iff]
  have hx'z' : ([a, compBit a] ++ v ++ [b]).Sublist ([a, compBit a] ++ v ++ [b, compBit b]) := by
    simp
  have hy'z' : ([compBit a] ++ v ++ [b, compBit b]).Sublist
      ([a, compBit a] ++ v ++ [b, compBit b]) := by
    simp
  exact ⟨⟨by simp at hs ⊢; omega, hx'z'.trans hs.2⟩,
    ⟨by simp at hs ⊢; omega, hy'z'.trans hs.2⟩⟩

/-- Lemma `\ref{lem_reduced}` (`L607–616`, Appendix `\ref{appendix1}` `L1114–1178`): for
non-Type-A confusable `x = u a ā v b w` and `y = u ā v b b̄ w`, `I₂(x) ∩ I₂(y)` decomposes
disjointly as `I₁(u a ā v b b̄ w) ∪ u (I₂(a ā v b) ∩ I₂(ā v b b̄) \ I₁(a ā v b b̄)) w`. -/
theorem lem_reduced (u v w : List (ZMod 2)) (a b : ZMod 2)
    (hnA : ¬ List.TypeAConfusable (u ++ [a, compBit a] ++ v ++ [b] ++ w)
      (u ++ [compBit a] ++ v ++ [b, compBit b] ++ w)) :
    let x := u ++ [a, compBit a] ++ v ++ [b] ++ w
    let y := u ++ [compBit a] ++ v ++ [b, compBit b] ++ w
    let z := u ++ [a, compBit a] ++ v ++ [b, compBit b] ++ w
    let x' := [a, compBit a] ++ v ++ [b]
    let y' := [compBit a] ++ v ++ [b, compBit b]
    let z' := [a, compBit a] ++ v ++ [b, compBit b]
    let T := (List.insertionBall x' 2 ∩ List.insertionBall y' 2) \ List.insertionBall z' 1
    List.insertionBall x 2 ∩ List.insertionBall y 2 =
        List.insertionBall z 1 ∪ T.image (u ++ · ++ w) ∧
      Disjoint (List.insertionBall z 1) (T.image (u ++ · ++ w)) := by
  intro x y z x' y' z' T
  have hrsv : ¬ rsvCondition a b v := by
    intro h; apply hnA; exact (prop_summary_two u v w a b).mpr h
  obtain ⟨hx'y', _, _, _, h1'_card⟩ := typeB_and_not_typeA_base v a b hrsv
  have hz'_in : z' ∈ List.insertionBall x' 1 ∩ List.insertionBall y' 1 := by
    rw [Finset.mem_inter, List.mem_insertionBall_iff, List.mem_insertionBall_iff]
    refine ⟨⟨by simp [x', z'], ?_⟩, ⟨by simp [y', z'], ?_⟩⟩
    · simp [x', z', List.append_assoc]
    · simp [y', z', List.append_assoc]
  have h1' : List.insertionBall x' 1 ∩ List.insertionBall y' 1 = {z'} := by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1'_card
    have hsz : z' = s := Finset.mem_singleton.mp (hs ▸ hz'_in)
    rwa [← hsz] at hs
  have hz'_sub : List.insertionBall z' 1 ⊆ List.insertionBall x' 2 ∩ List.insertionBall y' 2 :=
    insertionBall_z'_subset a b v
  have hdec₀' : List.insertionBall x' 2 ∩ List.insertionBall y' 2 =
      List.insertionBall z' 1 ∪ T :=
    (Finset.union_sdiff_of_subset hz'_sub).symm
  have hdisj₀' : Disjoint (List.insertionBall z' 1) T := by
    rw [Finset.disjoint_left]; intro s hs hT
    exact (Finset.mem_sdiff.mp hT).2 hs
  have hw_step : List.insertionBall (x' ++ w) 1 ∩ List.insertionBall (y' ++ w) 1 = {z' ++ w} ∧
      List.insertionBall (x' ++ w) 2 ∩ List.insertionBall (y' ++ w) 2 =
        List.insertionBall (z' ++ w) 1 ∪ T.image (· ++ w) ∧
      Disjoint (List.insertionBall (z' ++ w) 1) (T.image (· ++ w)) := by
    clear hnA
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨by simpa using h1', ?_, ?_⟩
      · simpa using hdec₀'
      · simpa using hdisj₀'
    | append_singleton w' c ih =>
      obtain ⟨h1_ih, h2_ih, hdisj_ih⟩ := ih
      obtain ⟨h1s, h2s, hdisjs⟩ :=
        suffix_step_reduced c (by simp [x', y']; omega) h1_ih h2_ih hdisj_ih
      have himg : snocSet (T.image (· ++ w')) c = T.image (· ++ (w' ++ [c])) := by
        rw [snocSet_eq_image, Finset.image_image]
        congr 1; ext s; simp [List.append_assoc]
      rw [himg] at h2s hdisjs
      exact ⟨by simpa [List.append_assoc] using h1s,
        by simpa [List.append_assoc] using h2s,
        by simpa [List.append_assoc] using hdisjs⟩
  have hu_step : List.insertionBall (u ++ (x' ++ w)) 1 ∩ List.insertionBall (u ++ (y' ++ w)) 1 =
        {u ++ (z' ++ w)} ∧
      List.insertionBall (u ++ (x' ++ w)) 2 ∩ List.insertionBall (u ++ (y' ++ w)) 2 =
        List.insertionBall (u ++ (z' ++ w)) 1 ∪ T.image (u ++ · ++ w) ∧
      Disjoint (List.insertionBall (u ++ (z' ++ w)) 1) (T.image (u ++ · ++ w)) := by
    clear hnA
    induction u with
    | nil =>
      simpa using hw_step
    | cons c u' ih =>
      obtain ⟨h1_ih, h2_ih, hdisj_ih⟩ := ih
      obtain ⟨h1p, h2p, hdisjp⟩ :=
        prefix_step_reduced c (by simp [x', y']; omega) h1_ih h2_ih hdisj_ih
      have himg : consSet c (T.image (u' ++ · ++ w)) = T.image ((c :: u') ++ · ++ w) := by
        rw [consSet_eq_image, Finset.image_image]
        congr 1
      rw [himg] at h2p hdisjp
      exact ⟨h1p, h2p, hdisjp⟩
  obtain ⟨_, h2u, hdisju⟩ := hu_step
  refine ⟨?_, ?_⟩
  · simpa [x, y, z, x', y', z', List.append_assoc] using h2u
  · simpa [z, z', List.append_assoc] using hdisju

/-- Exact cardinality identity from `lem_reduced` (`L618–621`):
`|I₂(x) ∩ I₂(y)| = n + 3 + (|I₂(x') ∩ I₂(y')| - (n' + 3))`. -/
theorem lem_reduced_card (u v w : List (ZMod 2)) (a b : ZMod 2)
    (hnA : ¬ List.TypeAConfusable (u ++ [a, compBit a] ++ v ++ [b] ++ w)
      (u ++ [compBit a] ++ v ++ [b, compBit b] ++ w)) :
    let x := u ++ [a, compBit a] ++ v ++ [b] ++ w
    let y := u ++ [compBit a] ++ v ++ [b, compBit b] ++ w
    let x' := [a, compBit a] ++ v ++ [b]
    let y' := [compBit a] ++ v ++ [b, compBit b]
    x'.length + 3 ≤ (List.insertionBall x' 2 ∩ List.insertionBall y' 2).card ∧
      (List.insertionBall x 2 ∩ List.insertionBall y 2).card =
        x.length + 3 +
          ((List.insertionBall x' 2 ∩ List.insertionBall y' 2).card - (x'.length + 3)) := by
  intro x y x' y'
  let z := u ++ [a, compBit a] ++ v ++ [b, compBit b] ++ w
  let z' := [a, compBit a] ++ v ++ [b, compBit b]
  let T := (List.insertionBall x' 2 ∩ List.insertionBall y' 2) \ List.insertionBall z' 1
  obtain ⟨hdec, hdisj⟩ := lem_reduced u v w a b hnA
  have hz'_sub : List.insertionBall z' 1 ⊆ List.insertionBall x' 2 ∩ List.insertionBall y' 2 :=
    insertionBall_z'_subset a b v
  have hcard_z' : (List.insertionBall z' 1).card = x'.length + 3 := by
    rw [card_insertionBall_one_zmod2]
    simp [x', z']
  have hcard_z : (List.insertionBall z 1).card = x.length + 3 := by
    rw [card_insertionBall_one_zmod2]
    simp [x, z]; omega
  have hcard_T : T.card = (List.insertionBall x' 2 ∩ List.insertionBall y' 2).card -
      (x'.length + 3) := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset hz'_sub, hcard_z']
  have hle : x'.length + 3 ≤ (List.insertionBall x' 2 ∩ List.insertionBall y' 2).card := by
    rw [← hcard_z']
    exact Finset.card_le_card hz'_sub
  refine ⟨hle, ?_⟩
  rw [hdec, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (injection_wrap_injective u w), hcard_z, hcard_T]

/-- Bounds `n' + 3 ≤ |I₂(x') ∩ I₂(y')| ≤ n' + 5` and
`n + 3 ≤ |I₂(x) ∩ I₂(y)| ≤ n + 5` (`L623`). -/
theorem lem_reduced_bounds (u v w : List (ZMod 2)) (a b : ZMod 2)
    (hnA : ¬ List.TypeAConfusable (u ++ [a, compBit a] ++ v ++ [b] ++ w)
      (u ++ [compBit a] ++ v ++ [b, compBit b] ++ w)) :
    let x := u ++ [a, compBit a] ++ v ++ [b] ++ w
    let y := u ++ [compBit a] ++ v ++ [b, compBit b] ++ w
    let x' := [a, compBit a] ++ v ++ [b]
    let y' := [compBit a] ++ v ++ [b, compBit b]
    (x'.length + 3 ≤ (List.insertionBall x' 2 ∩ List.insertionBall y' 2).card ∧
        (List.insertionBall x' 2 ∩ List.insertionBall y' 2).card ≤ x'.length + 5) ∧
      (x.length + 3 ≤ (List.insertionBall x 2 ∩ List.insertionBall y 2).card ∧
        (List.insertionBall x 2 ∩ List.insertionBall y 2).card ≤ x.length + 5) := by
  intro x y x' y'
  have hrsv : ¬ rsvCondition a b v := by
    intro h; apply hnA; exact (prop_summary_two u v w a b).mpr h
  obtain ⟨hx'y', _, _, _, h1'_card⟩ := typeB_and_not_typeA_base v a b hrsv
  have hb' : x'.length + 3 ≤ (List.insertionBall x' 2 ∩ List.insertionBall y' 2).card ∧
      (List.insertionBall x' 2 ∩ List.insertionBall y' 2).card ≤ x'.length + 5 :=
    lem_basecase2 (by simp [x']) rfl hx'y'.symm h1'_card
  obtain ⟨hle, heq⟩ := lem_reduced_card u v w a b hnA
  refine ⟨hb', ?_⟩
  dsimp only [x, y]
  dsimp only [x', y'] at hb'
  omega

/-- Cardinality bridge (`L624`): `|I₂(x) ∩ I₂(y)| = n + 4` (resp. `n + 5`) if and only if
`|I₂(x') ∩ I₂(y')| = n' + 4` (resp. `n' + 5`). -/
theorem lem_reduced_card_iff {n n' : ℕ} (u v w : List (ZMod 2)) (a b : ZMod 2)
    (hx : (u ++ [a, compBit a] ++ v ++ [b] ++ w).length = n)
    (hx' : ([a, compBit a] ++ v ++ [b]).length = n')
    (hnA : ¬ List.TypeAConfusable (u ++ [a, compBit a] ++ v ++ [b] ++ w)
      (u ++ [compBit a] ++ v ++ [b, compBit b] ++ w)) :
    ((List.insertionBall (u ++ [a, compBit a] ++ v ++ [b] ++ w) 2 ∩
        List.insertionBall (u ++ [compBit a] ++ v ++ [b, compBit b] ++ w) 2).card = n + 4 ↔
      (List.insertionBall ([a, compBit a] ++ v ++ [b]) 2 ∩
        List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) 2).card = n' + 4) ∧
    ((List.insertionBall (u ++ [a, compBit a] ++ v ++ [b] ++ w) 2 ∩
        List.insertionBall (u ++ [compBit a] ++ v ++ [b, compBit b] ++ w) 2).card = n + 5 ↔
      (List.insertionBall ([a, compBit a] ++ v ++ [b]) 2 ∩
        List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) 2).card = n' + 5) := by
  obtain ⟨hle, heq⟩ := lem_reduced_card u v w a b hnA
  rw [hx'] at hle
  rw [hx, hx'] at heq
  constructor <;> constructor <;> intro h <;> omega

/-! ### 2. Proof of Case (i) and combined `thm_classification1` (`L657–761`) -/

private lemma cons_wordPow_pair {α : Type*} (a b : α) :
    ∀ k : ℕ, [a] ++ wordPow [b, a] k = wordPow [a, b] k ++ [a]
  | 0 => by simp
  | k + 1 => by
    calc [a] ++ wordPow [b, a] (k + 1)
        = [a, b] ++ ([a] ++ wordPow [b, a] k) := by rw [wordPow_succ_left]; rfl
      _ = [a, b] ++ (wordPow [a, b] k ++ [a]) := by rw [cons_wordPow_pair a b k]
      _ = wordPow [a, b] (k + 1) ++ [a] := by rw [wordPow_succ_left, List.append_assoc]

private lemma pair_append_wordPow {α : Type*} (a b : α) (k : ℕ) :
    [a, b] ++ wordPow [a, b] k = wordPow [a, b] k ++ [a, b] := by
  rw [← wordPow_succ_left, wordPow_succ]

private lemma count_one_pair_comp (c : ZMod 2) :
    ([c, compBit c] : List (ZMod 2)).count 1 = 1 := by
  rcases zmod2_cases c with rfl | rfl <;> simp

private lemma shift_eq_pair (x : ZMod 2) :
    ∀ (u : List (ZMod 2)) (y : ZMod 2), [x, compBit x] ++ u = u ++ [y, compBit y] →
      (y = x ∧ ∃ i : ℕ, u = wordPow [x, compBit x] i) ∨
        (y = compBit x ∧ ∃ i : ℕ, u = wordPow [x, compBit x] i ++ [x])
  | [], y, h => by
    simp only [List.append_nil, List.nil_append, List.cons.injEq] at h
    exact Or.inl ⟨h.1.symm, 0, by simp⟩
  | [u₀], y, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, hy, _⟩
    exact Or.inr ⟨hy.symm, 0, by simp⟩
  | u₀ :: u₁ :: u', y, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, hrec⟩
    rcases shift_eq_pair x u' y (by simpa using hrec) with
      ⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩
    · refine Or.inl ⟨rfl, i + 1, ?_⟩
      rw [wordPow_succ_left]; rfl
    · refine Or.inr ⟨rfl, i + 1, ?_⟩
      rw [wordPow_succ_left]; rfl

/-- Exact equivalence between Type-A confusability of `a ā v` with `v b b̄` and the four explicit
word-power families of `thm_classification1` Case (i) (`L660–664`, `L681–761`). -/
theorem typeAConfusable_shift_iff (a b : ZMod 2) (v : List (ZMod 2)) :
    List.TypeAConfusable ([a, compBit a] ++ v) (v ++ [b, compBit b]) ↔
      (a = b ∧ ∃ i j : ℕ,
        v = wordPow [a, compBit a] i ++ [a] ++ wordPow [a, compBit a] j ∨
        v = wordPow [a, compBit a] i ++ wordPow [compBit a, a] j ++ [compBit a]) ∨
      (a = compBit b ∧ ∃ i j : ℕ,
        v = wordPow [a, compBit a] i ++ wordPow [compBit a, a] j ∨
        v = wordPow [a, compBit a] i ++ [a, a] ++ wordPow [compBit a, a] j) := by
  constructor
  · intro hA
    rw [List.typeAConfusable_iff] at hA
    rcases hA with ⟨u, w, c, d, t, hcd, ht, hx, hy⟩
    obtain rfl : d = compBit c := zmod2_ne_iff_eq_compBit.mp hcd
    have ht_ne_one : t ≠ 1 := by
      rintro rfl
      simp only [List.altWord_succ, List.altWord_zero] at hx hy
      have hcx := congrArg (List.count 1) hx
      have hcy := congrArg (List.count 1) hy
      simp only [List.count_append, count_one_pair_comp] at hcx hcy
      have hc1 : ([c] : List (ZMod 2)).count 1 = ([compBit c] : List (ZMod 2)).count 1 := by
        omega
      rcases zmod2_cases c with rfl | rfl <;> simp at hc1
    have ht_lt_three : t < 3 := by
      by_contra! ht3
      have hlen : v.length + 2 = u.length + t + w.length := by
        have h := congrArg List.length hx
        simp only [List.length_append, List.length_cons, List.length_nil,
          List.length_altWord] at h
        omega
      have hsu : u.length < v.length := by omega
      have hgx : ([a, compBit a] ++ v)[u.length + 2]? = some c := by
        rw [hx, List.append_assoc, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, List.getElem?_append_left (by simp; omega),
          List.getElem?_eq_getElem (by simp; omega), List.getElem_altWord]
        simp
      have hgy : (v ++ [b, compBit b])[u.length]? = some (compBit c) := by
        rw [hy, List.append_assoc, List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.getElem?_append_left (by simp; omega),
          List.getElem?_eq_getElem (by simp; omega), List.getElem_altWord]
        simp
      rw [List.getElem?_append_right (by simp),
        show u.length + 2 - ([a, compBit a] : List (ZMod 2)).length = u.length by simp] at hgx
      rw [List.getElem?_append_left hsu] at hgy
      exact (ne_compBit c) (Option.some.inj (hgx.symm.trans hgy))
    obtain rfl : t = 2 := by omega
    simp only [List.altWord_succ, List.altWord_zero] at hx hy
    have hlen : v.length + 2 = u.length + 2 + w.length := by
      have h := congrArg List.length hx
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hsu : u.length ≤ v.length := by omega
    have htake_len : (v.take u.length).length = u.length := List.length_take_of_le hsu
    have hx' : ([a, compBit a] ++ v.take u.length) ++ v.drop u.length =
        (u ++ [c, compBit c]) ++ w := by
      simpa only [List.append_assoc, List.take_append_drop] using hx
    obtain ⟨hxu, hw_eq⟩ := List.append_inj hx' (by simp [htake_len])
    have hy' : v.take u.length ++ (v.drop u.length ++ [b, compBit b]) =
        u ++ ([compBit c, c] ++ w) := by
      have h := hy
      conv_lhs at h => rw [← List.take_append_drop u.length v]
      simpa only [List.append_assoc] using h
    obtain ⟨htake_eq, hyw⟩ := List.append_inj hy' htake_len
    rw [htake_eq] at hxu
    rw [hw_eq] at hyw
    have hvuw : v = u ++ w := by
      rw [← htake_eq, ← hw_eq, List.take_append_drop]
    have hshift_w : [compBit c, compBit (compBit c)] ++ w = w ++ [b, compBit b] := by
      simpa [compBit_compBit] using hyw.symm
    rcases shift_eq_pair a u c hxu with ⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩ <;>
      rcases shift_eq_pair (compBit _) w b hshift_w with ⟨hb, j, rfl⟩ | ⟨hb, j, rfl⟩
    · right; refine ⟨compBit_eq_iff.mp hb.symm, i, j, Or.inl ?_⟩
      simpa using hvuw
    · left; rw [compBit_compBit] at hb
      refine ⟨hb.symm, i, j, Or.inr ?_⟩
      simpa [compBit_compBit, List.append_assoc] using hvuw
    · left; rw [compBit_compBit] at hb
      refine ⟨hb.symm, i, j, Or.inl ?_⟩
      simpa [compBit_compBit, List.append_assoc] using hvuw
    · right; rw [compBit_compBit] at hb
      refine ⟨compBit_eq_iff.mp hb.symm, i, j, Or.inr ?_⟩
      rw [hvuw, compBit_compBit, ← cons_wordPow_pair a (compBit a) j]
      simp [List.append_assoc]
  · rintro (⟨rfl, i, j, rfl | rfl⟩ | ⟨hab, i, j, rfl | rfl⟩)
    · refine (List.typeAConfusable_iff _ _).mpr
        ⟨wordPow [a, compBit a] i ++ [a], wordPow [a, compBit a] j, compBit a, a, 2,
          compBit_ne a, by omega, ?_, ?_⟩
      · simp only [List.altWord_succ, List.altWord_zero, List.append_assoc]
        rw [← List.append_assoc [a, compBit a], pair_append_wordPow]
        simp [List.append_assoc]
      · simp only [List.altWord_succ, List.altWord_zero, List.append_assoc]
        rw [pair_append_wordPow]
    · refine (List.typeAConfusable_iff _ _).mpr
        ⟨wordPow [a, compBit a] i, wordPow [compBit a, a] j ++ [compBit a], a, compBit a, 2,
          ne_compBit a, by omega, ?_, ?_⟩
      · simp only [List.altWord_succ, List.altWord_zero, List.append_assoc]
        rw [← List.append_assoc [a, compBit a], pair_append_wordPow]
        simp [List.append_assoc]
      · simp only [List.altWord_succ, List.altWord_zero, List.append_assoc]
        rw [← List.append_assoc [compBit a, a] (wordPow [compBit a, a] j) [compBit a],
          pair_append_wordPow, List.append_assoc]
        rfl
    · obtain rfl : b = compBit a := compBit_eq_iff.mp hab.symm
      refine (List.typeAConfusable_iff _ _).mpr
        ⟨wordPow [a, compBit a] i, wordPow [compBit a, a] j, a, compBit a, 2,
          ne_compBit a, by omega, ?_, ?_⟩
      · simp only [List.altWord_succ, List.altWord_zero, List.append_assoc]
        rw [← List.append_assoc [a, compBit a], pair_append_wordPow]
        simp [List.append_assoc]
      · simp only [List.altWord_succ, List.altWord_zero, compBit_compBit, List.append_assoc]
        rw [pair_append_wordPow]
    · obtain rfl : b = compBit a := compBit_eq_iff.mp hab.symm
      refine (List.typeAConfusable_iff _ _).mpr
        ⟨wordPow [a, compBit a] i ++ [a], [a] ++ wordPow [compBit a, a] j, compBit a, a, 2,
          compBit_ne a, by omega, ?_, ?_⟩
      · simp only [List.altWord_succ, List.altWord_zero, List.append_assoc]
        rw [← List.append_assoc [a, compBit a], pair_append_wordPow]
        simp [List.append_assoc]
      · simp only [List.altWord_succ, List.altWord_zero, compBit_compBit, List.append_assoc]
        rw [← pair_append_wordPow (compBit a) a j]
        rfl

/-- Case (i) of Theorem `\ref{thm_classification1}` (`L660–664`, `L681–761`): under
`¬ rsvCondition a b v`, `|I₂(a ā v b) ∩ I₂(ā v b b̄)| = n' + 5` iff `a, b, v` match one of
the four word-power forms. -/
theorem thm_classification1_part1 {n' : ℕ} (hn' : 3 ≤ n') (a b : ZMod 2) (v : List (ZMod 2))
    (hv : v.length = n' - 3) (hrsv : ¬ rsvCondition a b v) :
    let x := [a, compBit a] ++ v ++ [b]
    let y := [compBit a] ++ v ++ [b, compBit b]
    (List.insertionBall x 2 ∩ List.insertionBall y 2).card = n' + 5 ↔
      (a = b ∧ ∃ i j : ℕ,
        v = wordPow [a, compBit a] i ++ [a] ++ wordPow [a, compBit a] j ∨
        v = wordPow [a, compBit a] i ++ wordPow [compBit a, a] j ++ [compBit a]) ∨
      (a = compBit b ∧ ∃ i j : ℕ,
        v = wordPow [a, compBit a] i ++ wordPow [compBit a, a] j ∨
        v = wordPow [a, compBit a] i ++ [a, a] ++ wordPow [compBit a, a] j) := by
  intro x y
  obtain ⟨_, _, _, _, h1⟩ := typeB_and_not_typeA_base v a b hrsv
  have hx_len : x.length = n' := by
    simp only [x, List.length_append, List.length_cons, List.length_nil]
    omega
  rw [← hx_len, (lem_basecase2_base a b v h1).2.2.2.2.2]
  exact typeAConfusable_shift_iff a b v

/-- Combined Theorem `\ref{thm_classification1}` (`L657–668`): full structural classification
of `|I₂(a ā v b) ∩ I₂(ā v b b̄)| ∈ {n' + 4, n' + 5}` under `¬ rsvCondition a b v`. -/
theorem thm_classification1 {n' : ℕ} (hn' : 3 ≤ n') (a b : ZMod 2) (v : List (ZMod 2))
    (hv : v.length = n' - 3) (hrsv : ¬ rsvCondition a b v) :
    let x := [a, compBit a] ++ v ++ [b]
    let y := [compBit a] ++ v ++ [b, compBit b]
    ((List.insertionBall x 2 ∩ List.insertionBall y 2).card = n' + 5 ↔
      (a = b ∧ ∃ i j : ℕ,
        v = wordPow [a, compBit a] i ++ [a] ++ wordPow [a, compBit a] j ∨
        v = wordPow [a, compBit a] i ++ wordPow [compBit a, a] j ++ [compBit a]) ∨
      (a = compBit b ∧ ∃ i j : ℕ,
        v = wordPow [a, compBit a] i ++ wordPow [compBit a, a] j ∨
        v = wordPow [a, compBit a] i ++ [a, a] ++ wordPow [compBit a, a] j)) ∧
    ((List.insertionBall x 2 ∩ List.insertionBall y 2).card = n' + 4 ↔
      tableC1Pred a b v) := by
  intro x y
  have hx_len : x.length = n' := by
    simp only [x, List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨thm_classification1_part1 hn' a b v hv hrsv, ?_⟩
  have hpart2 := thm_classification1_part2 a b v hrsv
  dsimp only [x, y]
  rwa [hx_len] at hpart2

/-- Cardinality range `n' + 3 ≤ |I₂(a ā v b) ∩ I₂(ā v b b̄)| ≤ n' + 5` under `¬ rsvCondition`
(`L623`). -/
theorem thm_classification1_bounds {n' : ℕ} (hn' : 3 ≤ n') (a b : ZMod 2) (v : List (ZMod 2))
    (hv : v.length = n' - 3) (hrsv : ¬ rsvCondition a b v) :
    let x := [a, compBit a] ++ v ++ [b]
    let y := [compBit a] ++ v ++ [b, compBit b]
    n' + 3 ≤ (List.insertionBall x 2 ∩ List.insertionBall y 2).card ∧
      (List.insertionBall x 2 ∩ List.insertionBall y 2).card ≤ n' + 5 := by
  intro x y
  obtain ⟨hxy, _, _, _, h1⟩ := typeB_and_not_typeA_base v a b hrsv
  have hx_len : x.length = n' := by
    simp only [x, List.length_append, List.length_cons, List.length_nil]
    omega
  exact lem_basecase2 hn' hx_len (hx_len ▸ hxy.symm) h1

/-- Joint non-vacuity witnesses for `thm_classification1` and `lem_reduced_card_iff` at `n' = 5`:
the `n' + 5` regime (`a = 0, b = 1, v = [0, 0]`),
the `n' + 4` regime (`a = 0, b = 0, v = [1, 1]`),
the `n' + 3` regime (`a = 0, b = 0, v = [1, 0]`), and a wrapped `lem_reduced_card_iff` instance
(`n = 7, n' = 5`). -/
theorem thm_classification1_witness :
    (¬ rsvCondition 0 1 [0, 0] ∧
      (List.insertionBall ([0, compBit 0] ++ [0, 0] ++ [1]) 2 ∩
        List.insertionBall ([compBit 0] ++ [0, 0] ++ [1, compBit 1]) 2).card = 5 + 5) ∧
    (¬ rsvCondition 0 0 [1, 1] ∧
      (List.insertionBall ([0, compBit 0] ++ [1, 1] ++ [0]) 2 ∩
        List.insertionBall ([compBit 0] ++ [1, 1] ++ [0, compBit 0]) 2).card = 5 + 4) ∧
    (¬ rsvCondition 0 0 [1, 0] ∧
      (List.insertionBall ([0, compBit 0] ++ [1, 0] ++ [0]) 2 ∩
        List.insertionBall ([compBit 0] ++ [1, 0] ++ [0, compBit 0]) 2).card = 5 + 3) ∧
    (List.insertionBall ([0] ++ [0, compBit 0] ++ [1, 1] ++ [0] ++ [1]) 2 ∩
      List.insertionBall ([0] ++ [compBit 0] ++ [1, 1] ++ [0, compBit 0] ++ [1]) 2).card =
        7 + 4 := by
  have hrsv5 : ¬ rsvCondition 0 1 [0, 0] := by
    rw [rsvCondition_def]
    rintro (⟨h01, _⟩ | ⟨_, m, hm⟩)
    · exact zero_ne_one h01
    · have hl := congrArg List.length hm
      simp at hl
  have h5_rhs : (0 : ZMod 2) = compBit 1 ∧ ∃ i j : ℕ,
      ([0, 0] : List (ZMod 2)) = wordPow [0, compBit 0] i ++ wordPow [compBit 0, 0] j ∨
      ([0, 0] : List (ZMod 2)) =
        wordPow [0, compBit 0] i ++ [0, 0] ++ wordPow [compBit 0, 0] j :=
    ⟨by simp, 0, 0, Or.inr (by simp)⟩
  have hcard5 :=
    ((thm_classification1 (n' := 5) (by decide) 0 1 [0, 0] rfl hrsv5).1).mpr (Or.inr h5_rhs)
  have hw4 := thm_classification1_part2_witness
  have hrsv3 : ¬ rsvCondition 0 0 [1, 0] := by
    rw [rsvCondition_def]
    rintro (⟨_, m, hm⟩ | ⟨h01, _⟩)
    · rcases m with _ | _ | m
      · simp at hm
      · simp [wordPow_succ] at hm
      · have hl := congrArg List.length hm; simp at hl
    · simp at h01
  have hnot5 : ¬ ((0 : ZMod 2) = 0 ∧ ∃ i j : ℕ,
      ([1, 0] : List (ZMod 2)) = wordPow [0, compBit 0] i ++ [0] ++ wordPow [0, compBit 0] j ∨
      ([1, 0] : List (ZMod 2)) =
        wordPow [0, compBit 0] i ++ wordPow [compBit 0, 0] j ++ [compBit 0]) ∧
      ¬ ((0 : ZMod 2) = compBit 0 ∧ ∃ i j : ℕ,
      ([1, 0] : List (ZMod 2)) = wordPow [0, compBit 0] i ++ wordPow [compBit 0, 0] j ∨
      ([1, 0] : List (ZMod 2)) =
        wordPow [0, compBit 0] i ++ [0, 0] ++ wordPow [compBit 0, 0] j) := by
    constructor
    · rintro ⟨_, i, j, hm | hm⟩ <;>
        (have hl := congrArg List.length hm; simp at hl; omega)
    · rintro ⟨h01, _⟩
      exact (ne_compBit (0 : ZMod 2)) h01
  have hnot4 : ¬ tableC1Pred 0 0 [1, 0] := by
    rw [tableC1Pred_def]
    rintro (⟨_, i, j, k, ⟨hj, hm⟩ | ⟨hj, hm⟩ | ⟨hj, hm⟩ | ⟨hj, hm⟩⟩ | ⟨h01, _⟩)
    · have hl := congrArg List.length hm
      simp only [List.length_append, length_wordPow, List.length_replicate,
        List.length_cons, List.length_nil] at hl
      obtain rfl : i = 0 := by omega
      obtain rfl : k = 0 := by omega
      obtain rfl : j = 2 := by omega
      simp at hm
    · have hl := congrArg List.length hm
      simp only [List.length_append, length_wordPow, List.length_replicate,
        List.length_cons, List.length_nil] at hl
      obtain rfl : i = 0 := by omega
      obtain rfl : k = 0 := by omega
      obtain rfl : j = 2 := by omega
      simp at hm
    · have hl := congrArg List.length hm
      simp only [List.length_append, length_wordPow, List.length_cons, List.length_nil] at hl
      omega
    · have hl := congrArg List.length hm
      simp only [List.length_append, length_wordPow, List.length_cons, List.length_nil] at hl
      omega
    · simp at h01
  have hc3_iff := thm_classification1 (n' := 5) (by decide) 0 0 [1, 0] rfl hrsv3
  have hc3_ne5 :
      (List.insertionBall ([0, compBit 0] ++ [1, 0] ++ [0]) 2 ∩
        List.insertionBall ([compBit 0] ++ [1, 0] ++ [0, compBit 0]) 2).card ≠ 5 + 5 := by
    intro h; rcases hc3_iff.1.mp h with h1 | h2
    · exact hnot5.1 h1
    · exact hnot5.2 h2
  have hc3_ne4 :
      (List.insertionBall ([0, compBit 0] ++ [1, 0] ++ [0]) 2 ∩
        List.insertionBall ([compBit 0] ++ [1, 0] ++ [0, compBit 0]) 2).card ≠ 5 + 4 :=
    fun h ↦ hnot4 (hc3_iff.2.mp h)
  have hbd3 := thm_classification1_bounds (n' := 5) (by decide) 0 0 [1, 0] rfl hrsv3
  have hcard3 :
      (List.insertionBall ([0, compBit 0] ++ [1, 0] ++ [0]) 2 ∩
        List.insertionBall ([compBit 0] ++ [1, 0] ++ [0, compBit 0]) 2).card = 5 + 3 := by
    omega
  have hnA7 : ¬ List.TypeAConfusable ([0] ++ [0, compBit 0] ++ [1, 1] ++ [0] ++ [1])
      ([0] ++ [compBit 0] ++ [1, 1] ++ [0, compBit 0] ++ [1]) := by
    rw [prop_summary_two]
    exact hw4.1
  have hcard7 := (lem_reduced_card_iff (n := 7) (n' := 5) [0] [1, 1] [1] 0 0 rfl rfl hnA7).1.mpr
    hw4.2.2
  exact ⟨⟨hrsv5, hcard5⟩, ⟨hw4.1, hw4.2.2⟩, ⟨hrsv3, hcard3⟩, hcard7⟩

end Papers.arxiv_2302_09798
