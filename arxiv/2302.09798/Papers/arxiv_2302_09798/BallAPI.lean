module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge,
   "Reconstruction of Sequences Distorted by Two Insertions", arXiv:2302.09798v2,
   https://arxiv.org/abs/2302.09798v2, DOI: https://doi.org/10.1109/tit.2023.3260872. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09798.Defs

/-!
# Section 2 Results and Insertion-Ball Decomposition API

This module establishes the reusable prefix/suffix/reversal decomposition laws for insertion
balls and formalizes all definitions, formulas, examples, and Theorem `\ref{thm_1inser}` from
Section 2 (`\label{sec_preliminary}`) of Ye, Liu, Zhang, and Ge (`arXiv:2302.09798`).

## Main declarations

* `Papers.arxiv_2302_09798.startsWithSet_insertionBall_same`,
  `startsWithSet_insertionBall_ne_succ`, `endsWithSet_insertionBall_same`,
  `endsWithSet_insertionBall_ne_succ`, `startsEndsWithSet_insertionBall_ne_ne`,
  `inter_insertionBall_one_wrap`, `mem_insertionBall_reverse`: Prefix/suffix/reversal
  decomposition for insertion balls.
* `Papers.arxiv_2302_09798.card_insertionBall_eq_formula`, `insertionBallInterMax_eq_formula`,
  `insertionBallInterMax_two_eq`, `insertionBallInterDistMax_eq_formula`,
  `insertionBallInterDistMax_two_two_eq`, `optimalInsertionRedundancy_antitone_succ`,
  `vtCode_isInsertionReconstructionCode`, `thm_1inser_n1`, `thm_1inser_n2_upper`,
  `thm_1inser_n2_lower`, `thm_1inser_ge_three`, `example_L212_and_alternating`: Section 2
  equations `(\ref{Nl=0})`, `(\ref{Nl=1})`, `(\ref{comN})`, `(\ref{eq_VTcode})`,
  Theorem `\ref{thm_1inser}`, and Example L212.

## Source correspondence

* `RC_2insertion.tex`: L140 (`\label{Nl=0}`), L149 (`\label{Nl=1}`),
  L161 (`\label{comN}`), L172 (`\label{dfn_reconstructioncode}`), L185 (`\label{eq_VTcode}`),
  L196 (`\label{thm_1inser}`), L212–L219.
-/

public section

namespace Papers.arxiv_2302_09798

/-! ### 1. Set-slice algebra and insertion-ball prefix/suffix/reversal API -/

private lemma card_zmod2 : Fintype.card (ZMod 2) = 2 := by simp

theorem consSet_eq_image {α : Type*} [DecidableEq α] (a : α) (S : Finset (List α)) :
    consSet a S = S.image (a :: ·) := by
  ext z; simp

theorem snocSet_eq_image {α : Type*} [DecidableEq α] (S : Finset (List α)) (b : α) :
    snocSet S b = S.image (· ++ [b]) := by
  ext z; simp

theorem mem_consSet_cons {α : Type*} [DecidableEq α] {a : α} {S : Finset (List α)}
    {y : List α} : a :: y ∈ consSet a S ↔ y ∈ S := by
  simp [mem_consSet]

theorem mem_snocSet_snoc {α : Type*} [DecidableEq α] {b : α} {S : Finset (List α)}
    {y : List α} : y ++ [b] ∈ snocSet S b ↔ y ∈ S := by
  simp [mem_snocSet]

theorem card_consSet {α : Type*} [DecidableEq α] (a : α) (S : Finset (List α)) :
    (consSet a S).card = S.card := by
  rw [consSet_eq_image]
  exact Finset.card_image_of_injective S List.cons_injective

theorem card_snocSet {α : Type*} [DecidableEq α] (S : Finset (List α)) (b : α) :
    (snocSet S b).card = S.card := by
  rw [snocSet_eq_image]
  exact Finset.card_image_of_injective S fun _ _ h ↦ List.append_cancel_right h

theorem consSet_inter {α : Type*} [DecidableEq α] (a : α) (S₁ S₂ : Finset (List α)) :
    consSet a S₁ ∩ consSet a S₂ = consSet a (S₁ ∩ S₂) := by
  simp only [consSet_eq_image]
  exact (Finset.image_inter S₁ S₂ List.cons_injective).symm

theorem snocSet_inter {α : Type*} [DecidableEq α] (S₁ S₂ : Finset (List α)) (b : α) :
    snocSet S₁ b ∩ snocSet S₂ b = snocSet (S₁ ∩ S₂) b := by
  simp only [snocSet_eq_image]
  exact (Finset.image_inter S₁ S₂ fun _ _ h ↦ List.append_cancel_right h).symm

theorem disjoint_consSet {α : Type*} [DecidableEq α] {a₁ a₂ : α} (hne : a₁ ≠ a₂)
    (S₁ S₂ : Finset (List α)) : Disjoint (consSet a₁ S₁) (consSet a₂ S₂) := by
  rw [Finset.disjoint_left]; intro z hz₁ hz₂
  rcases mem_consSet.mp hz₁ with ⟨y₁, _, rfl⟩
  rcases mem_consSet.mp hz₂ with ⟨y₂, _, h⟩
  exact hne (List.cons.inj h).1.symm

theorem disjoint_snocSet {α : Type*} [DecidableEq α] {b₁ b₂ : α} (hne : b₁ ≠ b₂)
    (S₁ S₂ : Finset (List α)) : Disjoint (snocSet S₁ b₁) (snocSet S₂ b₂) := by
  rw [Finset.disjoint_left]; intro z hz₁ hz₂
  rcases mem_snocSet.mp hz₁ with ⟨y₁, _, rfl⟩
  rcases mem_snocSet.mp hz₂ with ⟨y₂, _, h⟩
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append] at hrev
  exact hne (List.cons.inj hrev).1.symm

theorem startsWithSet_union_compBit (S : Finset (List (ZMod 2))) (a : ZMod 2)
    (hne : ∀ z ∈ S, z ≠ []) :
    startsWithSet S a ∪ startsWithSet S (compBit a) = S := by
  ext z; simp only [Finset.mem_union, mem_startsWithSet]
  constructor
  · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  · intro hz; rcases z with _ | ⟨c, cs⟩
    · exact absurd rfl (hne [] hz)
    · rcases zmod2_eq_or_eq_compBit a c with rfl | rfl
      · left; exact ⟨hz, rfl⟩
      · right; exact ⟨hz, rfl⟩

theorem endsWithSet_union_compBit (S : Finset (List (ZMod 2))) (b : ZMod 2)
    (hne : ∀ z ∈ S, z ≠ []) :
    endsWithSet S b ∪ endsWithSet S (compBit b) = S := by
  ext z; simp only [Finset.mem_union, mem_endsWithSet]
  constructor
  · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  · intro hz; cases hrev : z.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) (hne z hz)
    | cons c cs =>
      have hlast : z.getLast? = some c := by
        rw [← List.head?_reverse, hrev, List.head?_cons]
      rcases zmod2_eq_or_eq_compBit b c with rfl | rfl
      · left; exact ⟨hz, hlast⟩
      · right; exact ⟨hz, hlast⟩

theorem disjoint_startsWithSet {α : Type*} [DecidableEq α] (S : Finset (List α))
    {a₁ a₂ : α} (hne : a₁ ≠ a₂) :
    Disjoint (startsWithSet S a₁) (startsWithSet S a₂) := by
  rw [Finset.disjoint_left]; intro z h₁ h₂
  simp only [mem_startsWithSet] at h₁ h₂
  exact hne (Option.some.inj (h₁.2.symm.trans h₂.2))

theorem disjoint_endsWithSet {α : Type*} [DecidableEq α] (S : Finset (List α))
    {b₁ b₂ : α} (hne : b₁ ≠ b₂) :
    Disjoint (endsWithSet S b₁) (endsWithSet S b₂) := by
  rw [Finset.disjoint_left]; intro z h₁ h₂
  simp only [mem_endsWithSet] at h₁ h₂
  exact hne (Option.some.inj (h₁.2.symm.trans h₂.2))

theorem disjoint_startsEndsWithSet {α : Type*} [DecidableEq α] (S : Finset (List α))
    {a₁ a₂ b₁ b₂ : α} (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    Disjoint (startsEndsWithSet S a₁ b₁) (startsEndsWithSet S a₂ b₂) := by
  rw [Finset.disjoint_left]; intro z h₁ h₂
  simp only [mem_startsEndsWithSet] at h₁ h₂
  rcases h with ha | hb
  · exact ha (Option.some.inj (h₁.2.1.symm.trans h₂.2.1))
  · exact hb (Option.some.inj (h₁.2.2.symm.trans h₂.2.2))

theorem startsWithSet_partition_endsWithSet (S : Finset (List (ZMod 2))) (a b : ZMod 2)
    (hne : ∀ z ∈ S, z ≠ []) :
    S = startsWithSet S a ∪ endsWithSet S b ∪
      startsEndsWithSet S (compBit a) (compBit b) := by
  ext z; simp only [Finset.mem_union, mem_startsWithSet, mem_endsWithSet, mem_startsEndsWithSet]
  constructor
  · intro hz
    have hhead : ∃ c, z.head? = some c := match z, hne z hz with | c :: _, _ => ⟨c, rfl⟩
    have hlast : ∃ d, z.getLast? = some d := by
      cases hrev : z.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) (hne z hz)
      | cons d _ => exact ⟨d, by rw [← List.head?_reverse, hrev, List.head?_cons]⟩
    rcases hhead with ⟨c, hc⟩; rcases hlast with ⟨d, hd⟩
    rcases zmod2_eq_or_eq_compBit a c with rfl | rfl
    · left; left; exact ⟨hz, hc⟩
    · rcases zmod2_eq_or_eq_compBit b d with rfl | rfl
      · left; right; exact ⟨hz, hd⟩
      · right; exact ⟨hz, hc, hd⟩
  · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz

theorem injection_wrap_injective {α : Type*} (u w : List α) :
    Function.Injective (fun s : List α ↦ u ++ s ++ w) :=
  fun _ _ h ↦ List.append_cancel_left (List.append_cancel_right h)

private lemma sublist_of_cons_sublist_ne {α : Type*} {a c : α} {x zs : List α}
    (hne : c ≠ a) (h : (a :: x).Sublist (c :: zs)) : (a :: x).Sublist zs := by
  rcases List.sublist_cons_iff.mp h with h' | ⟨_, hca, _⟩
  · exact h'
  · exact absurd (List.cons.inj hca).1.symm hne

theorem mem_insertionBall_reverse {α : Type*} [Fintype α] [DecidableEq α]
    {x z : List α} {t : ℕ} :
    z.reverse ∈ List.insertionBall x.reverse t ↔ z ∈ List.insertionBall x t := by
  simp [List.mem_insertionBall_iff, List.reverse_sublist]

theorem insertionBall_reverse {α : Type*} [Fintype α] [DecidableEq α]
    (x : List α) (t : ℕ) :
    List.insertionBall x.reverse t = (List.insertionBall x t).image List.reverse := by
  ext z; simp only [Finset.mem_image]
  constructor
  · intro hz; refine ⟨z.reverse, mem_insertionBall_reverse.mp (by simpa using hz), by simp⟩
  · rintro ⟨w, hw, rfl⟩; exact mem_insertionBall_reverse.mpr hw

theorem insertionBall_cons_sub {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (x : List α) (t : ℕ) :
    consSet a (List.insertionBall x t) ⊆ List.insertionBall (a :: x) t := by
  intro z hz; rcases mem_consSet.mp hz with ⟨y, hy, rfl⟩
  rw [List.mem_insertionBall_iff] at hy ⊢
  exact ⟨by simp [hy.1]; omega, hy.2.cons_cons a⟩

theorem insertionBall_snoc_sub {α : Type*} [Fintype α] [DecidableEq α]
    (x : List α) (b : α) (t : ℕ) :
    snocSet (List.insertionBall x t) b ⊆ List.insertionBall (x ++ [b]) t := by
  intro z hz; rcases mem_snocSet.mp hz with ⟨y, hy, rfl⟩
  rw [List.mem_insertionBall_iff] at hy ⊢
  exact ⟨by simp [hy.1]; omega, hy.2.append (List.Sublist.refl [b])⟩

theorem insertionBall_cons_ne_sub {α : Type*} [Fintype α] [DecidableEq α]
    (c : α) (x : List α) (t : ℕ) :
    consSet c (List.insertionBall x t) ⊆ List.insertionBall x (t + 1) := by
  intro z hz; rcases mem_consSet.mp hz with ⟨y, hy, rfl⟩
  rw [List.mem_insertionBall_iff] at hy ⊢
  exact ⟨by simp [hy.1]; omega, List.sublist_cons_of_sublist c hy.2⟩

theorem insertionBall_snoc_ne_sub {α : Type*} [Fintype α] [DecidableEq α]
    (x : List α) (c : α) (t : ℕ) :
    snocSet (List.insertionBall x t) c ⊆ List.insertionBall x (t + 1) := by
  intro z hz; rcases mem_snocSet.mp hz with ⟨y, hy, rfl⟩
  rw [List.mem_insertionBall_iff] at hy ⊢
  exact ⟨by simp [hy.1]; omega, hy.2.trans (List.sublist_append_left y [c])⟩

theorem insertionBall_wrap_sub {α : Type*} [Fintype α] [DecidableEq α]
    (u x w : List α) (t : ℕ) :
    (List.insertionBall x t).image (fun s ↦ u ++ s ++ w) ⊆
      List.insertionBall (u ++ x ++ w) t := by
  intro z hz; rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
  rw [List.mem_insertionBall_iff] at hs ⊢
  exact ⟨by simp [hs.1]; omega,
    ((List.Sublist.refl u).append hs.2).append (List.Sublist.refl w)⟩

theorem startsWithSet_insertionBall_same {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (x : List α) (t : ℕ) :
    startsWithSet (List.insertionBall (a :: x) t) a = consSet a (List.insertionBall x t) := by
  ext z; simp only [mem_startsWithSet, List.mem_insertionBall_iff, mem_consSet]
  constructor
  · rintro ⟨⟨hl, hs⟩, hh⟩
    rcases z with _ | ⟨c, zs⟩; · simp at hh
    obtain rfl : c = a := Option.some.inj hh
    exact ⟨zs, ⟨by simp at hl; omega, List.cons_sublist_cons.mp hs⟩, rfl⟩
  · rintro ⟨y, ⟨hl, hs⟩, rfl⟩
    exact ⟨⟨by simp [hl]; omega, hs.cons_cons a⟩, rfl⟩

theorem startsWithSet_insertionBall_ne_succ {α : Type*} [Fintype α] [DecidableEq α]
    {a c : α} (hne : c ≠ a) (x : List α) (t : ℕ) :
    startsWithSet (List.insertionBall (a :: x) (t + 1)) c =
      consSet c (List.insertionBall (a :: x) t) := by
  ext z; simp only [mem_startsWithSet, List.mem_insertionBall_iff, mem_consSet]
  constructor
  · rintro ⟨⟨hl, hs⟩, hh⟩
    rcases z with _ | ⟨d, zs⟩; · simp at hh
    obtain rfl : d = c := Option.some.inj hh
    exact ⟨zs, ⟨by simp only [List.length_cons] at hl ⊢; omega,
      sublist_of_cons_sublist_ne hne hs⟩, rfl⟩
  · rintro ⟨y, ⟨hl, hs⟩, rfl⟩
    exact ⟨⟨by simp [hl]; omega, List.sublist_cons_of_sublist c hs⟩, rfl⟩

theorem startsWithSet_insertionBall_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    {a c : α} (hne : c ≠ a) (x : List α) :
    startsWithSet (List.insertionBall (a :: x) 0) c = ∅ := by
  ext z; simp only [mem_startsWithSet, List.insertionBall_zero, Finset.mem_singleton,
    Finset.notMem_empty, iff_false]
  rintro ⟨rfl, hh⟩; exact hne (Option.some.inj hh).symm

theorem endsWithSet_insertionBall_same {α : Type*} [Fintype α] [DecidableEq α]
    (x : List α) (b : α) (t : ℕ) :
    endsWithSet (List.insertionBall (x ++ [b]) t) b = snocSet (List.insertionBall x t) b := by
  ext z; simp only [mem_endsWithSet, mem_snocSet]
  constructor
  · intro ⟨hz, hlast⟩
    have hz' : z.reverse ∈ List.insertionBall (b :: x.reverse) t := by
      simpa using mem_insertionBall_reverse.mpr hz
    have hhead : z.reverse.head? = some b := by rwa [List.head?_reverse]
    have hmem : z.reverse ∈ consSet b (List.insertionBall x.reverse t) := by
      rw [← startsWithSet_insertionBall_same b x.reverse t]
      exact mem_startsWithSet.mpr ⟨hz', hhead⟩
    rcases mem_consSet.mp hmem with ⟨y, hy, hyrev⟩
    refine ⟨y.reverse, mem_insertionBall_reverse.mp (by simpa using hy), ?_⟩
    have hrev := congrArg List.reverse hyrev
    simpa using hrev
  · rintro ⟨y, hy, rfl⟩
    refine ⟨insertionBall_snoc_sub x b t (mem_snocSet_snoc.mpr hy), by simp⟩

theorem endsWithSet_insertionBall_ne_succ {α : Type*} [Fintype α] [DecidableEq α]
    (x : List α) {b c : α} (hne : c ≠ b) (t : ℕ) :
    endsWithSet (List.insertionBall (x ++ [b]) (t + 1)) c =
      snocSet (List.insertionBall (x ++ [b]) t) c := by
  ext z; simp only [mem_endsWithSet, mem_snocSet]
  constructor
  · intro ⟨hz, hlast⟩
    have hz' : z.reverse ∈ List.insertionBall (b :: x.reverse) (t + 1) := by
      simpa using mem_insertionBall_reverse.mpr hz
    have hhead : z.reverse.head? = some c := by rwa [List.head?_reverse]
    have hmem : z.reverse ∈ consSet c (List.insertionBall (b :: x.reverse) t) := by
      rw [← startsWithSet_insertionBall_ne_succ hne x.reverse t]
      exact mem_startsWithSet.mpr ⟨hz', hhead⟩
    rcases mem_consSet.mp hmem with ⟨y, hy, hyrev⟩
    refine ⟨y.reverse, mem_insertionBall_reverse.mp (by simpa using hy), ?_⟩
    have hrev := congrArg List.reverse hyrev
    simpa using hrev
  · rintro ⟨y, hy, rfl⟩
    refine ⟨insertionBall_snoc_ne_sub (x ++ [b]) c t (mem_snocSet_snoc.mpr hy), by simp⟩

theorem endsWithSet_insertionBall_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    (x : List α) {b c : α} (hne : c ≠ b) :
    endsWithSet (List.insertionBall (x ++ [b]) 0) c = ∅ := by
  ext z; simp only [mem_endsWithSet, List.insertionBall_zero, Finset.mem_singleton,
    Finset.notMem_empty, iff_false]
  rintro ⟨rfl, hh⟩; simp at hh; exact hne hh.symm

theorem startsEndsWithSet_insertionBall_ne_ne {α : Type*} [Fintype α] [DecidableEq α]
    {a b c d : α} (hc : c ≠ a) (hd : d ≠ b) (v : List α) (t : ℕ) :
    startsEndsWithSet (List.insertionBall ([a] ++ v ++ [b]) (t + 2)) c d =
      ((List.insertionBall ([a] ++ v ++ [b]) t).image fun w ↦ [c] ++ w ++ [d]) := by
  ext z; simp only [mem_startsEndsWithSet, Finset.mem_image]
  constructor
  · rintro ⟨hz, hhead, hlast⟩
    have hz_end : z ∈ endsWithSet (List.insertionBall (([a] ++ v) ++ [b]) (t + 1 + 1)) d :=
      mem_endsWithSet.mpr ⟨by simpa [List.append_assoc] using hz, hlast⟩
    rw [endsWithSet_insertionBall_ne_succ ([a] ++ v) hd (t + 1)] at hz_end
    rcases mem_snocSet.mp hz_end with ⟨y, hy, rfl⟩
    have hyne : y ≠ [] := by
      intro hy0; subst hy0
      have hl := (List.mem_insertionBall_iff.mp hy).1
      simp at hl
    have hyhead : y.head? = some c := by
      rcases y with _ | ⟨e, es⟩; · exact absurd rfl hyne
      simpa using hhead
    have hy_start : y ∈ startsWithSet (List.insertionBall (a :: (v ++ [b])) (t + 1)) c :=
      mem_startsWithSet.mpr ⟨by simpa [List.append_assoc] using hy, hyhead⟩
    rw [startsWithSet_insertionBall_ne_succ hc (v ++ [b]) t] at hy_start
    rcases mem_consSet.mp hy_start with ⟨w, hw, rfl⟩
    exact ⟨w, by simpa using hw, by simp⟩
  · rintro ⟨w, hw, rfl⟩
    rw [List.mem_insertionBall_iff] at hw
    have hw_sub : ([a] ++ v ++ [b]).Sublist ([c] ++ w ++ [d]) :=
      List.sublist_cons_of_sublist c (hw.2.trans (List.sublist_append_left w [d]))
    refine ⟨List.mem_insertionBall_iff.mpr ⟨by simp [hw.1]; omega, hw_sub⟩, rfl, ?_⟩
    simpa [List.append_assoc] using List.getLast?_append_of_ne_nil (c :: w) (by simp : [d] ≠ [])

theorem inter_insertionBall_cons_ne_subset {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) (x y : List α) (hlen : x.length = y.length) :
    List.insertionBall (a :: x) 1 ∩ List.insertionBall (b :: y) 1 ⊆
      consSet a (List.insertionBall (b :: y) 0) ∪
        consSet b (List.insertionBall (a :: x) 0) := by
  intro z hz
  simp only [Finset.mem_inter, Finset.mem_union, mem_consSet, List.mem_insertionBall_iff,
    List.insertionBall_zero, Finset.mem_singleton] at hz ⊢
  rcases hz with ⟨⟨hlx, hsx⟩, ⟨hly, hsy⟩⟩
  rcases z with _ | ⟨c, zs⟩; · simp at hlx
  by_cases hca : c = a
  · subst hca; left; refine ⟨b :: y, rfl, ?_⟩
    congr 1; exact (sublist_of_cons_sublist_ne hab hsy).eq_of_length
      (by simp only [List.length_cons] at hly ⊢; omega)
  · have hzs : a :: x = zs := (sublist_of_cons_sublist_ne hca hsx).eq_of_length
      (by simp only [List.length_cons] at hlx ⊢; omega)
    subst hzs
    rcases List.sublist_cons_iff.mp hsy with h | ⟨_, hbc, _⟩
    · exact absurd (List.cons.inj (h.eq_of_length
        (by simp only [List.length_cons] at hly ⊢; omega))).1.symm hab
    · right; exact ⟨a :: x, rfl, congrArg (· :: a :: x) (List.cons.inj hbc).1⟩

theorem inter_insertionBall_one_append_left {α : Type*} [Fintype α] [DecidableEq α]
    (u : List α) {x y : List α} (hlen : x.length = y.length) (hne : x ≠ y) :
    List.insertionBall (u ++ x) 1 ∩ List.insertionBall (u ++ y) 1 =
      (List.insertionBall x 1 ∩ List.insertionBall y 1).image (u ++ ·) := by
  induction u with
  | nil => simp
  | cons c u' ih =>
    ext z; simp only [Finset.mem_inter, Finset.mem_image, List.mem_insertionBall_iff]
    constructor
    · rintro ⟨⟨hlx, hsx⟩, ⟨hly, hsy⟩⟩
      rcases z with _ | ⟨d, zs⟩; · simp at hlx
      simp only [List.cons_append, List.length_cons, List.length_append] at hlx hly
      by_cases hdc : d = c
      · subst hdc
        have hzs : zs ∈ List.insertionBall (u' ++ x) 1 ∩ List.insertionBall (u' ++ y) 1 := by
          simp only [Finset.mem_inter, List.mem_insertionBall_iff]
          exact ⟨⟨by simp; omega, List.cons_sublist_cons.mp hsx⟩,
            ⟨by simp; omega, List.cons_sublist_cons.mp hsy⟩⟩
        rw [ih] at hzs
        rcases Finset.mem_image.mp hzs with ⟨s, hs, rfl⟩
        exact ⟨s, by simpa only [Finset.mem_inter, List.mem_insertionBall_iff] using hs, rfl⟩
      · have hx : c :: (u' ++ x) = zs :=
          (sublist_of_cons_sublist_ne hdc hsx).eq_of_length (by simp; omega)
        have hy : c :: (u' ++ y) = zs :=
          (sublist_of_cons_sublist_ne hdc hsy).eq_of_length (by simp; omega)
        exact absurd (List.append_cancel_left (List.cons.inj (hx.trans hy.symm)).2) hne
    · rintro ⟨s, ⟨⟨hlx, hsx⟩, ⟨hly, hsy⟩⟩, rfl⟩
      exact ⟨⟨by simp [hlx]; omega, (List.Sublist.refl (c :: u')).append hsx⟩,
        ⟨by simp [hly]; omega, (List.Sublist.refl (c :: u')).append hsy⟩⟩

theorem inter_insertionBall_one_append_right {α : Type*} [Fintype α] [DecidableEq α]
    {x y : List α} (w : List α) (hlen : x.length = y.length) (hne : x ≠ y) :
    List.insertionBall (x ++ w) 1 ∩ List.insertionBall (y ++ w) 1 =
      (List.insertionBall x 1 ∩ List.insertionBall y 1).image (· ++ w) := by
  have hrev : List.insertionBall (w.reverse ++ x.reverse) 1 ∩
      List.insertionBall (w.reverse ++ y.reverse) 1 =
      (List.insertionBall x.reverse 1 ∩ List.insertionBall y.reverse 1).image (w.reverse ++ ·) :=
    inter_insertionBall_one_append_left w.reverse (by simpa using hlen)
      (fun h ↦ hne (List.reverse_inj.mp h))
  ext z; simp only [Finset.mem_inter, Finset.mem_image]
  constructor
  · intro ⟨hx, hy⟩
    have hzr : z.reverse ∈ List.insertionBall (w.reverse ++ x.reverse) 1 ∩
        List.insertionBall (w.reverse ++ y.reverse) 1 := by
      simp only [Finset.mem_inter]
      exact ⟨by simpa [List.reverse_append] using mem_insertionBall_reverse.mpr hx,
        by simpa [List.reverse_append] using mem_insertionBall_reverse.mpr hy⟩
    rw [hrev] at hzr
    rcases Finset.mem_image.mp hzr with ⟨s, hs, hrev_eq⟩
    refine ⟨s.reverse, ?_, ?_⟩
    · simp only [Finset.mem_inter] at hs ⊢
      exact ⟨mem_insertionBall_reverse.mp (by simpa using hs.1),
        mem_insertionBall_reverse.mp (by simpa using hs.2)⟩
    · have := congrArg List.reverse hrev_eq
      simpa [List.reverse_append] using this
  · rintro ⟨s, ⟨hsx, hsy⟩, rfl⟩
    simp only [List.mem_insertionBall_iff] at hsx hsy ⊢
    exact ⟨⟨by simp [hsx.1]; omega, hsx.2.append (List.Sublist.refl w)⟩,
      ⟨by simp [hsy.1]; omega, hsy.2.append (List.Sublist.refl w)⟩⟩

theorem inter_insertionBall_one_wrap {α : Type*} [Fintype α] [DecidableEq α]
    (u w : List α) {x y : List α} (hlen : x.length = y.length) (hne : x ≠ y) :
    List.insertionBall (u ++ x ++ w) 1 ∩ List.insertionBall (u ++ y ++ w) 1 =
      (List.insertionBall x 1 ∩ List.insertionBall y 1).image (fun s ↦ u ++ s ++ w) := by
  rw [List.append_assoc u x w, List.append_assoc u y w,
    inter_insertionBall_one_append_left u (by simp [hlen])
      (fun h ↦ hne (List.append_cancel_right h)),
    inter_insertionBall_one_append_right w hlen hne]
  ext z; simp [Finset.mem_image, List.append_assoc]

/-! ### 2. Section 2 equations, reconstruction codes, Theorem `\ref{thm_1inser}` & Ex. L212 -/

/-- Equation `(\ref{Nl=0})` (`L140`): binary `t`-insertion ball cardinality `I(n, t)`. -/
theorem card_insertionBall_eq_formula (x : List (ZMod 2)) (t : ℕ) :
    (List.insertionBall x t).card = ballCardFormula x.length t := by
  rw [List.card_insertionBall_bool card_zmod2 x t, ballCardFormula_def]

/-- Equation `(\ref{Nl=1})` (`L149`): exact maximum intersection size `N⁺(n, t)` over `ZMod 2`. -/
theorem insertionBallInterMax_eq_formula {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (List.insertionBallInterMax (ZMod 2) n t : ℤ) =
      ∑ i ∈ Finset.range t, ((n + t).choose i : ℤ) * (1 - (-1 : ℤ) ^ (t - i)) :=
  List.insertionBallInterMax_eq card_zmod2 hn

/-- `N⁺(n, 2) = 2n + 4` for `n ≥ 1` (`L149`, `L368`). -/
theorem insertionBallInterMax_two_eq {n : ℕ} (hn : 1 ≤ n) :
    List.insertionBallInterMax (ZMod 2) n 2 = 2 * n + 4 :=
  List.insertionBallInterMax_two card_zmod2 hn

/-- Equation `(\ref{comN})` (`L161`): Levenshtein-distance-constrained maximum intersection
`N⁺(n, t, l)` over `ZMod 2`. -/
theorem insertionBallInterDistMax_eq_formula {n t l : ℕ} (hln : l ≤ n) (hlt : l ≤ t) :
    (List.insertionBallInterDistMax (ZMod 2) n t l : ℤ) =
      ∑ j ∈ Finset.Icc l t, ∑ i ∈ Finset.range (t - j + 1),
        (((2 * j).choose j * (t + j - i).choose (2 * j) * (n + t).choose i : ℕ) : ℤ) *
          (-1 : ℤ) ^ (t + j - i) :=
  List.insertionBallInterDistMax_eq card_zmod2 hln hlt

/-- `N⁺(n, 2, 2) = 6` for `n ≥ 2` (`L161`, `L496`). -/
theorem insertionBallInterDistMax_two_two_eq {n : ℕ} (hn : 2 ≤ n) :
    List.insertionBallInterDistMax (ZMod 2) n 2 2 = 6 :=
  List.insertionBallInterDistMax_two_two card_zmod2 hn

/-- Monotonicity of `(n, N; B^{I(t)})`-reconstruction codes (`L181`). -/
theorem isInsertionReconstructionCode_mono {n t N₁ N₂ : ℕ} {C : Set (Fin n → ZMod 2)}
    (hN : N₁ ≤ N₂) (h : Set.IsInsertionReconstructionCode C t N₁) :
    Set.IsInsertionReconstructionCode C t N₂ :=
  h.mono_reads hN

/-- Antitonicity of optimal insertion redundancy `ρ(n, N; B^{I(t)})` in `N` (`L181`). -/
theorem optimalInsertionRedundancy_antitone_succ (n t N : ℕ) :
    Set.optimalInsertionRedundancy (ZMod 2) n t (N + 1) ≤
      Set.optimalInsertionRedundancy (ZMod 2) n t N :=
  Set.optimalInsertionRedundancy_antitone (ZMod 2) n t (Nat.le_succ N)

/-- Equation `(\ref{eq_VTcode})` (`L185`): every binary VT code `VT_n(a)` is an
`(n, 1; B^{I(1)})`-insertion reconstruction code. -/
theorem vtCode_isInsertionReconstructionCode (n : ℕ) (a : ZMod (n + 1)) :
    Set.IsInsertionReconstructionCode (TauCeti.vtCode n a) 1 1 :=
  (Set.isInsertionReconstructionCode_one_iff_isDeletionCode _ 1).mpr
    (PaperLib.isDeletionCode_vtCode n a)

/-- Theorem `\ref{thm_1inser}` (`L196`, `q = 2` case of `[2, Theorem 24]`): optimal redundancy
bounds for `(n, 1; B^{I(1)})`-insertion reconstruction codes (`log₂ n + Θ(1)`). -/
theorem thm_1inser_n1 {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤
        Set.optimalInsertionRedundancy (ZMod 2) n 1 1 ∧
      Set.optimalInsertionRedundancy (ZMod 2) n 1 1 ≤ Real.logb 2 ((n : ℝ) + 1) :=
  ⟨Set.optimalInsertionRedundancy_one_lower card_zmod2 hn,
   Set.optimalInsertionRedundancy_one_upper card_zmod2 n⟩

/-- Theorem `\ref{thm_1inser}` (`L196`, `N = 2` upper bound):
`ρ(n, 2; B^{I(1)}) ≤ log₂(log₂ n + 5) + 2`. -/
theorem thm_1inser_n2_upper (n : ℕ) :
    Set.optimalInsertionRedundancy (ZMod 2) n 1 2 ≤
      Real.logb 2 (Real.logb 2 (max n 2) + 5) + 2 :=
  Set.optimalInsertionRedundancy_two_upper card_zmod2 n

/-- Theorem `\ref{thm_1inser}` (`L196`, `N = 2` lower bound):
`log₂ ⌊log₂ n / 4⌋ - 1 ≤ ρ(n, 2; B^{I(1)})`. -/
theorem thm_1inser_n2_lower {n : ℕ} (hn : 16 ≤ n) :
    Real.logb 2 ((max 1 (Nat.log 2 n / 4) : ℕ) : ℝ) - 1 ≤
      Set.optimalInsertionRedundancy (ZMod 2) n 1 2 :=
  Set.optimalInsertionRedundancy_two_lower card_zmod2 hn

/-- Theorem `\ref{thm_1inser}` (`L196`, `N ≥ 3`): `ρ(n, N; B^{I(1)}) = 0`. -/
theorem thm_1inser_ge_three (n : ℕ) {N : ℕ} (hN : 3 ≤ N) :
    Set.optimalInsertionRedundancy (ZMod 2) n 1 N = 0 :=
  Set.optimalInsertionRedundancy_one_eq_zero_of_ge_three (by rw [card_zmod2]; decide) n hN

/-- Example `L212` and alternating examples `L219`: explicit verification of concatenation,
power, complement, set-slice operations, and alternating words. -/
theorem example_L212_and_alternating :
    let x : List (ZMod 2) := [1, 0]
    let y : List (ZMod 2) := [1, 0, 1]
    let u : List (ZMod 2) := [1, 0, 1, 1, 0, 1]
    let S : Finset (List (ZMod 2)) := {[1, 0, 1, 0, 1], [0, 1, 0, 1], [0, 1, 0, 1, 0]}
    x ++ y = [1, 0, 1, 0, 1] ∧
      wordPow x 2 = [1, 0, 1, 0] ∧
      compWord u = [0, 1, 0, 0, 1, 0] ∧
      startsWithSet S 0 = {[0, 1, 0, 1], [0, 1, 0, 1, 0]} ∧
      endsWithSet S 1 = {[1, 0, 1, 0, 1], [0, 1, 0, 1]} ∧
      startsEndsWithSet S 0 1 = {[0, 1, 0, 1]} ∧
      consSet 0 S = {[0, 1, 0, 1, 0, 1], [0, 0, 1, 0, 1], [0, 0, 1, 0, 1, 0]} ∧
      snocSet S 1 = {[1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 1]} ∧
      IsAlternating [] ∧ IsAlternating [1] ∧ IsAlternating [0] ∧
      IsAlternating [1, 0] ∧ IsAlternating [0, 1] ∧ IsAlternating [1, 0, 1] := by
  refine ⟨rfl, by simp [wordPow_succ], by simp [compWord_def], ?_, ?_, ?_, ?_, ?_,
    isAlternating_nil, isAlternating_singleton 1, isAlternating_singleton 0,
    (isAlternating_def _).mpr ⟨1, by simp [List.altWord_succ]⟩,
    (isAlternating_def _).mpr ⟨0, by simp [List.altWord_succ]⟩,
    (isAlternating_def _).mpr ⟨1, by simp [List.altWord_succ]⟩⟩
  · ext z; simp only [mem_startsWithSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩ <;> simp at h ⊢
    · rintro (rfl | rfl) <;> simp
  · ext z; simp only [mem_endsWithSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩ <;> simp at h ⊢
    · rintro (rfl | rfl) <;> simp
  · ext z; simp only [mem_startsEndsWithSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h1, h2⟩ <;> simp at h1 h2 ⊢
    · rintro rfl; simp
  · ext z; simp only [mem_consSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨[1, 0, 1, 0, 1], by simp, rfl⟩
      · exact ⟨[0, 1, 0, 1], by simp, rfl⟩
      · exact ⟨[0, 1, 0, 1, 0], by simp, rfl⟩
  · ext z; simp only [mem_snocSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨[1, 0, 1, 0, 1], by simp, rfl⟩
      · exact ⟨[0, 1, 0, 1], by simp, rfl⟩
      · exact ⟨[0, 1, 0, 1, 0], by simp, rfl⟩

end Papers.arxiv_2302_09798
