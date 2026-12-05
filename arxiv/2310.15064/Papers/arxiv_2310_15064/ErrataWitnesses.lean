module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Arseny M. Shur, Stefan
   Zorcic, "Power-free complementary binary morphisms", arXiv:2310.15064,
   https://arxiv.org/abs/2310.15064v3, DOI: https://doi.org/10.1016/j.jcta.2024.105910. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15064.Defs

/-!
# Errata Witnesses and Sharp Necessary Conditions for Power-Free Binary Morphisms

This module formalizes explicit counterexamples to Observation `o:necessary` and the `k = 1`
boundary of Lemma `l:intersection` from *Power-free complementary binary morphisms*, together with
the sharp necessary condition for `2⁺`-free binary morphisms, inside
`namespace Papers.arxiv_2310_15064`:

1. `morphNonUnif` (`0 ↦ 0010, 1 ↦ 1`): a non-uniform binary morphism that is `3⁺`-free
   (`isExtPowerFreeMorphism_three_plus_morphNonUnif`, `not_isUniform_morphNonUnif`), refuting the
   uniformity conclusion of Observation `o:necessary` for non-integer `α = 3⁺`.
2. `morphSameFirst` (`0 ↦ 001, 1 ↦ 010`): a `3`-uniform `(7/2)`-free binary morphism whose letter
   images share the same first letter `0` (`isUniform_morphSameFirst`,
   `same_first_letter_morphSameFirst`, `isExtPowerFreeMorphism_seven_halves_morphSameFirst`),
   refuting the distinct-first-letters conclusion of Observation `o:necessary` for non-integer
   `α = 7/2`.
3. `not_exists_intersection_eq_one`: witnesses that at `k = 1 = 2 ^ 0`, no binary word `u`
   satisfies `1 < |u|` and `2 * |u| = 3 * 1`, showing the equality clause of Lemma
   `l:intersection` only holds for `k = 2 ^ n` with `n ≥ 1`.
4. `two_plus_free_nontrivial_ends`: the sharp repair of Observation `o:necessary` for `α = 2⁺`,
   proving that any nontrivial `2⁺`-free binary morphism is non-erasing with distinct first
   letters and distinct last letters.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_15064

open PaperLib

/-! ### 1. Arithmetic and Power-Freeness Helpers -/

section Helpers

/-- `ExtReal.plus 3` is not an integer real value in `ExtReal`. -/
theorem three_plus_not_int :
    ¬ ∃ n : ℤ, ExtReal.plus 3 = ExtReal.ofReal (n : ℝ) := by
  rintro ⟨_, h⟩
  cases h

/-- `ExtReal.ofReal (7 / 2)` is not an integer real value in `ExtReal`. -/
theorem seven_halves_not_int :
    ¬ ∃ n : ℤ, ExtReal.ofReal (7 / 2 : ℝ) = ExtReal.ofReal (n : ℝ) := by
  rintro ⟨n, h⟩
  have hr : (7 / 2 : ℝ) = (n : ℝ) := ExtReal.ofReal.inj h
  have h2 : (7 : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast; linarith
  have hZ : (7 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

private lemma isExtPowerFreeWord_three_plus_iff {β : Type*} {w : List β} :
    IsExtPowerFreeWord (ExtReal.plus 3) w ↔
      ∀ u : List β, u <:+: w → ∀ p : ℕ, List.HasBoundedPeriod u p → u.length ≤ 3 * p := by
  rw [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod]
  refine ⟨fun h u hu p hp ↦ ?_, fun h u hu p hp hlt ↦ ?_⟩
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    by_contra hgt
    have hlt' : 3 * p < u.length := by omega
    apply h u hu p hp
    rw [lt_div_iff₀ hp_pos]
    exact_mod_cast hlt'
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [lt_div_iff₀ hp_pos] at hlt
    have hlt' : 3 * p < u.length := by exact_mod_cast hlt
    exact absurd (h u hu p hp) (by omega)

private lemma isExtPowerFreeWord_seven_halves_iff {β : Type*} {w : List β} :
    IsExtPowerFreeWord (ExtReal.ofReal (7 / 2)) w ↔
      ∀ u : List β, u <:+: w → ∀ p : ℕ, List.HasBoundedPeriod u p →
        2 * u.length < 7 * p := by
  rw [isExtPowerFreeWord_ofReal_iff, List.isPowerFreeWord_iff_hasBoundedPeriod]
  refine ⟨fun h u hu p hp ↦ ?_, fun h u hu p hp hle ↦ ?_⟩
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    by_contra hge
    have hle' : 7 * p ≤ u.length * 2 := by omega
    apply h u hu p hp
    rw [div_le_div_iff₀ (by norm_num) hp_pos]
    exact_mod_cast hle'
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [div_le_div_iff₀ (by norm_num) hp_pos] at hle
    have hle' : 7 * p ≤ u.length * 2 := by exact_mod_cast hle
    exact absurd (h u hu p hp) (by omega)

private lemma hasBoundedPeriod_three_cons {α : Type*} (c : α) (r : List α) :
    List.HasBoundedPeriod ((c :: r) ++ (c :: r) ++ (c :: r) ++ [c]) (c :: r).length := by
  let z : List α := c :: r
  have hz_pos : 1 ≤ z.length := by simp [z]
  have hlen : (z ++ z ++ z ++ [c]).length = 3 * z.length + 1 := by
    simp only [z, List.length_append, List.length_cons, List.length_nil]
    omega
  rw [List.hasBoundedPeriod_iff_take_eq_drop]
  refine ⟨hz_pos, by simp only [List.length_append, List.length_cons]; omega, ?_⟩
  rw [hlen, show 3 * z.length + 1 - z.length = 2 * z.length + 1 by omega]
  have htake : (z ++ z ++ z ++ [c]).take (2 * z.length + 1) = z ++ z ++ [c] := by
    have hlen2 : (z ++ z ++ [c]).length = 2 * z.length + 1 := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hsplit : z ++ z ++ z ++ [c] = (z ++ z ++ [c]) ++ (r ++ [c]) := by
      simp [z, List.append_assoc]
    rw [hsplit, ← hlen2, List.take_left]
  have hdrop : (z ++ z ++ z ++ [c]).drop z.length = z ++ z ++ [c] := by
    have hsplit : z ++ z ++ z ++ [c] = z ++ (z ++ z ++ [c]) := by
      simp [List.append_assoc]
    rw [hsplit, List.drop_left]
  exact htake.trans hdrop.symm

private lemma exists_append_singleton_of_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ (init : List α) (last : α), l = init ++ [last] := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton init last _ => exact ⟨init, last, rfl⟩

end Helpers

/-! ### 2. Counterexample 1: Non-Uniform `3⁺`-Free Binary Morphism (`0 ↦ 0010, 1 ↦ 1`) -/

section MorphNonUnif

/-- Non-uniform binary morphism `0 ↦ 0010, 1 ↦ 1`. -/
@[expose] def morphNonUnif : WordMorphism Bool :=
  ⟨fun b ↦ if b then [true] else [false, false, true, false]⟩

lemma morphNonUnif_def :
    morphNonUnif = ⟨fun b ↦ if b then [true] else [false, false, true, false]⟩ := rfl

lemma morphNonUnif_false :
    morphNonUnif.mapLetter false = [false, false, true, false] := rfl

lemma morphNonUnif_true : morphNonUnif.mapLetter true = [true] := rfl

@[simp] lemma morphNonUnif_mapLetter (b : Bool) :
    morphNonUnif.mapLetter b = if b then [true] else [false, false, true, false] := rfl

/-- `morphNonUnif` is not uniform (`|h(0)| = 4 ≠ 1 = |h(1)|`). -/
theorem not_isUniform_morphNonUnif : ¬ ∃ k : ℕ, IsUniformMorphism k morphNonUnif := by
  rintro ⟨k, hk⟩
  have h0 := hk false
  have h1 := hk true
  simp only [morphNonUnif_false, List.length_cons, List.length_nil] at h0
  simp only [morphNonUnif_true, List.length_singleton] at h1
  omega

private lemma morphNonUnif_head? (b : Bool) :
    (morphNonUnif.mapLetter b).head? = some b := by
  cases b <;> rfl

private lemma morphNonUnif_getLast? (b : Bool) :
    (morphNonUnif.mapLetter b).getLast? = some b := by
  cases b <;> rfl

private lemma morphNonUnif_mapLetter_ne_nil (b : Bool) :
    morphNonUnif.mapLetter b ≠ [] := by
  cases b <;> simp

private lemma morphNonUnif_expand_prefix_iff {x y : List Bool} :
    morphNonUnif.expand x <+: morphNonUnif.expand y ↔ x <+: y := by
  refine ⟨fun h ↦ ?_, morphNonUnif.expand_prefix_of_prefix⟩
  induction x generalizing y with
  | nil => exact List.nil_prefix
  | cons a x' ih =>
    cases y with
    | nil =>
      rcases h with ⟨t, ht⟩
      have hlen := congrArg List.length ht
      simp only [WordMorphism.expand_nil, WordMorphism.expand_cons, List.length_append,
        List.length_nil] at hlen
      have hpos := List.length_pos_of_ne_nil (morphNonUnif_mapLetter_ne_nil a)
      omega
    | cons b y' =>
      rcases h with ⟨t, ht⟩
      simp only [WordMorphism.expand_cons, List.append_assoc] at ht
      have hhead := congrArg List.head? ht
      rw [List.head?_append_of_ne_nil _ (morphNonUnif_mapLetter_ne_nil a),
        List.head?_append_of_ne_nil _ (morphNonUnif_mapLetter_ne_nil b),
        morphNonUnif_head?, morphNonUnif_head?, Option.some.injEq] at hhead
      subst hhead
      have hrest := List.append_cancel_left ht
      exact List.cons_prefix_cons.mpr ⟨rfl, ih ⟨t, hrest⟩⟩

private lemma morphNonUnif_expand_suffix_iff {x y : List Bool} :
    morphNonUnif.expand x <:+ morphNonUnif.expand y ↔ x <:+ y := by
  refine ⟨fun h ↦ ?_, morphNonUnif.expand_suffix_of_suffix⟩
  induction x using List.reverseRecOn generalizing y with
  | nil => exact List.nil_suffix
  | append_singleton x' a ih =>
    cases y using List.reverseRecOn with
    | nil =>
      rcases h with ⟨s, hs⟩
      have hlen := congrArg List.length hs
      simp only [WordMorphism.expand_nil, WordMorphism.expand_append,
        WordMorphism.expand_singleton, List.length_append, List.length_nil] at hlen
      have hpos := List.length_pos_of_ne_nil (morphNonUnif_mapLetter_ne_nil a)
      omega
    | append_singleton y' b =>
      rcases h with ⟨s, hs⟩
      simp only [WordMorphism.expand_append, WordMorphism.expand_singleton,
        ← List.append_assoc] at hs
      have hlast := congrArg List.getLast? hs
      rw [List.getLast?_append_of_ne_nil _ (morphNonUnif_mapLetter_ne_nil a),
        List.getLast?_append_of_ne_nil _ (morphNonUnif_mapLetter_ne_nil b),
        morphNonUnif_getLast?, morphNonUnif_getLast?, Option.some.injEq] at hlast
      subst hlast
      have hrest := List.append_cancel_right hs
      rcases ih ⟨s, hrest⟩ with ⟨p, hp⟩
      exact ⟨p, by simp only [← hp, List.append_assoc]⟩

private lemma morphNonUnif_not_prefix_000 (w : List Bool) :
    ¬ ([false, false, false] <+: morphNonUnif.expand w) := by
  cases w with
  | nil => simp
  | cons b w' =>
    cases b <;> rintro ⟨t, ht⟩ <;>
      simp only [WordMorphism.expand_cons, morphNonUnif_false, morphNonUnif_true,
        List.cons_append, List.nil_append, List.cons.injEq] at ht <;>
      simp_all

private lemma morphNonUnif_not_infix_0000 (w : List Bool) :
    ¬ ([false, false, false, false] <:+: morphNonUnif.expand w) := by
  induction w with
  | nil => simp
  | cons b w' ih =>
    rintro ⟨L, R, hLR⟩
    cases b
    · rcases L with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, L'⟩⟩⟩⟩
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.nil_append,
          List.cons_append, List.cons.injEq] at hLR
        simp_all
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.nil_append, List.cons.injEq] at hLR
        simp_all
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.nil_append, List.cons.injEq] at hLR
        simp_all
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.nil_append, List.cons.injEq] at hLR
        exact morphNonUnif_not_prefix_000 w' ⟨R, hLR.2.2.2.2⟩
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.cons.injEq] at hLR
        exact ih ⟨L', R, hLR.2.2.2.2⟩
    · cases L with
      | nil =>
        simp only [WordMorphism.expand_cons, morphNonUnif_true, List.nil_append,
          List.cons_append, List.cons.injEq] at hLR
        simp_all
      | cons _ L' =>
        simp only [WordMorphism.expand_cons, morphNonUnif_true, List.cons_append,
          List.cons.injEq] at hLR
        exact ih ⟨L', R, hLR.2⟩

private lemma morphNonUnif_not_prefix_01 (w : List Bool) :
    ¬ ([false, true] <+: morphNonUnif.expand w) := by
  cases w with
  | nil => simp
  | cons b w' =>
    cases b <;> rintro ⟨t, ht⟩ <;>
      simp only [WordMorphism.expand_cons, morphNonUnif_false, morphNonUnif_true,
        List.cons_append, List.nil_append, List.cons.injEq] at ht <;>
      simp_all

private lemma morphNonUnif_not_prefix_101 (w : List Bool) :
    ¬ ([true, false, true] <+: morphNonUnif.expand w) := by
  cases w with
  | nil => simp
  | cons b w' =>
    cases b
    · rintro ⟨t, ht⟩
      simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
        List.nil_append, List.cons.injEq] at ht
      simp_all
    · rintro ⟨t, ht⟩
      simp only [WordMorphism.expand_cons, morphNonUnif_true, List.cons_append,
        List.nil_append, List.cons.injEq] at ht
      exact morphNonUnif_not_prefix_01 w' ⟨t, ht.2⟩

private lemma morphNonUnif_not_prefix_0101 (w : List Bool) :
    ¬ ([false, true, false, true] <+: morphNonUnif.expand w) := by
  cases w with
  | nil => simp
  | cons b w' =>
    cases b <;> rintro ⟨t, ht⟩ <;>
      simp only [WordMorphism.expand_cons, morphNonUnif_false, morphNonUnif_true,
        List.cons_append, List.nil_append, List.cons.injEq] at ht <;>
      simp_all

private lemma morphNonUnif_not_infix_10101 (w : List Bool) :
    ¬ ([true, false, true, false, true] <:+: morphNonUnif.expand w) := by
  induction w with
  | nil => simp
  | cons b w' ih =>
    rintro ⟨L, R, hLR⟩
    cases b
    · rcases L with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, L'⟩⟩⟩⟩
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.nil_append,
          List.cons_append, List.cons.injEq] at hLR
        simp_all
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.nil_append, List.cons.injEq] at hLR
        exact Bool.noConfusion hLR.2.1
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.nil_append, List.cons.injEq] at hLR
        exact morphNonUnif_not_prefix_101 w' ⟨R, hLR.2.2.2.2⟩
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.nil_append, List.cons.injEq] at hLR
        simp_all
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.cons.injEq] at hLR
        exact ih ⟨L', R, hLR.2.2.2.2⟩
    · cases L with
      | nil =>
        simp only [WordMorphism.expand_cons, morphNonUnif_true, List.nil_append,
          List.cons_append, List.cons.injEq] at hLR
        exact morphNonUnif_not_prefix_0101 w' ⟨R, hLR.2⟩
      | cons _ L' =>
        simp only [WordMorphism.expand_cons, morphNonUnif_true, List.cons_append,
          List.cons.injEq] at hLR
        exact ih ⟨L', R, hLR.2⟩

private lemma morphNonUnif_replicate_true_prefix {n : ℕ} {w : List Bool}
    (h : List.replicate n true <+: morphNonUnif.expand w) :
    List.replicate n true <+: w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    cases w with
    | nil => simp at h
    | cons b w' =>
      cases b
      · rcases h with ⟨t, ht⟩
        simp only [List.replicate_succ, WordMorphism.expand_cons, morphNonUnif_false,
          List.cons_append, List.cons.injEq] at ht
        simp_all
      · rcases h with ⟨t, ht⟩
        simp only [List.replicate_succ, WordMorphism.expand_cons, morphNonUnif_true,
          List.cons_append, List.cons.injEq] at ht
        exact List.cons_prefix_cons.mpr ⟨rfl, ih ⟨t, ht.2⟩⟩

private lemma morphNonUnif_replicate_true_infix {n : ℕ} (hn : 2 ≤ n) {w : List Bool}
    (h : List.replicate n true <:+: morphNonUnif.expand w) :
    List.replicate n true <:+: w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction w with
  | nil => simp at h
  | cons b w' ih =>
    rcases h with ⟨L, R, hLR⟩
    cases b
    · rcases L with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, L'⟩⟩⟩⟩
      · simp only [List.replicate_succ, WordMorphism.expand_cons, morphNonUnif_false,
          List.nil_append, List.cons_append, List.cons.injEq] at hLR
        simp_all
      · simp only [List.replicate_succ, WordMorphism.expand_cons, morphNonUnif_false,
          List.cons_append, List.nil_append, List.cons.injEq] at hLR
        simp_all
      · simp only [List.replicate_succ, WordMorphism.expand_cons, morphNonUnif_false,
          List.cons_append, List.nil_append, List.cons.injEq] at hLR
        simp_all
      · simp only [List.replicate_succ, WordMorphism.expand_cons, morphNonUnif_false,
          List.cons_append, List.nil_append, List.cons.injEq] at hLR
        simp_all
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.cons.injEq] at hLR
        exact (ih ⟨L', R, hLR.2.2.2.2⟩).trans (List.suffix_cons false w').isInfix
    · cases L with
      | nil =>
        simp only [List.nil_append, WordMorphism.expand_cons, morphNonUnif_true,
          List.singleton_append] at hLR
        exact (morphNonUnif_replicate_true_prefix ⟨R, hLR⟩).isInfix
      | cons _ L' =>
        simp only [WordMorphism.expand_cons, morphNonUnif_true, List.cons_append,
          List.cons.injEq] at hLR
        exact (ih ⟨L', R, hLR.2⟩).trans (List.suffix_cons true w').isInfix

private lemma morphNonUnif_prefix_no_001_cons_false {w' P : List Bool}
    (hP : P <+: morphNonUnif.expand (false :: w')) (hno : ¬ ([false, false, true] <:+: P)) :
    P.length ≤ 2 := by
  by_contra hlt
  have hge : 3 ≤ P.length := by omega
  rcases hP with ⟨Q, hQ⟩
  have htake := congrArg (List.take 3) hQ
  rw [List.take_append_of_le_length hge] at htake
  simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append] at htake
  have h3 : P.take 3 = [false, false, true] := by rw [htake]; rfl
  exact hno (h3 ▸ (List.take_prefix 3 P).isInfix)

private lemma morphNonUnif_prefix_no_001_cons_true {L P : List Bool}
    (hP : P <+: true :: L) (hno : ¬ ([false, false, true] <:+: P)) :
    P = [] ∨ ∃ P', P = true :: P' ∧ P' <+: L ∧ ¬ ([false, false, true] <:+: P') := by
  cases P with
  | nil => exact Or.inl rfl
  | cons x P' =>
    rcases hP with ⟨Q, hQ⟩
    simp only [List.cons_append, List.cons.injEq] at hQ
    refine Or.inr ⟨P', hQ.1 ▸ rfl, ⟨Q, hQ.2⟩, fun hinf ↦ hno ?_⟩
    exact hinf.trans (List.suffix_cons x P').isInfix

private lemma length_le_zero_of_prefix_nil {P : List Bool}
    (h : P <+: morphNonUnif.expand []) : P.length = 0 := by
  have hlen := h.length_le
  simp only [WordMorphism.expand_nil, List.length_nil] at hlen
  omega

private lemma morphNonUnif_prefix_no_001_length_le {w P : List Bool}
    (hw : ¬ List.replicate 4 true <:+: w) (hP : P <+: morphNonUnif.expand w)
    (hno : ¬ ([false, false, true] <:+: P)) :
    P.length ≤ 5 := by
  cases w with
  | nil => exact (length_le_zero_of_prefix_nil hP).le.trans (by omega)
  | cons b₀ w₀ =>
    cases b₀
    · exact (morphNonUnif_prefix_no_001_cons_false hP hno).trans (by omega)
    · rcases morphNonUnif_prefix_no_001_cons_true hP hno with rfl | ⟨P₁, rfl, hP₁, hno₁⟩
      · simp
      · cases w₀ with
        | nil => have := length_le_zero_of_prefix_nil hP₁; simp; omega
        | cons b₁ w₁ =>
          cases b₁
          · have := morphNonUnif_prefix_no_001_cons_false hP₁ hno₁; simp; omega
          · rcases morphNonUnif_prefix_no_001_cons_true hP₁ hno₁ with
              rfl | ⟨P₂, rfl, hP₂, hno₂⟩
            · simp
            · cases w₁ with
              | nil => have := length_le_zero_of_prefix_nil hP₂; simp; omega
              | cons b₂ w₂ =>
                cases b₂
                · have := morphNonUnif_prefix_no_001_cons_false hP₂ hno₂; simp; omega
                · rcases morphNonUnif_prefix_no_001_cons_true hP₂ hno₂ with
                    rfl | ⟨P₃, rfl, hP₃, hno₃⟩
                  · simp
                  · cases w₂ with
                    | nil => have := length_le_zero_of_prefix_nil hP₃; simp; omega
                    | cons b₃ w₃ =>
                      cases b₃
                      · have := morphNonUnif_prefix_no_001_cons_false hP₃ hno₃; simp; omega
                      · exact absurd ⟨[], w₃, rfl⟩ hw

private lemma morphNonUnif_infix_no_001_length_le {w U : List Bool}
    (hw : ¬ List.replicate 4 true <:+: w) (hU : U <:+: morphNonUnif.expand w)
    (hno : ¬ ([false, false, true] <:+: U)) :
    U.length ≤ 8 := by
  induction w with
  | nil => simp only [WordMorphism.expand_nil, List.infix_nil] at hU; simp [hU]
  | cons a w' ih =>
    have hw' : ¬ List.replicate 4 true <:+: w' := fun h ↦
      hw (h.trans (List.suffix_cons a w').isInfix)
    rcases hU with ⟨L, R, hLR⟩
    cases a
    · rcases L with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, L'⟩⟩⟩⟩
      · rw [List.nil_append] at hLR
        exact (morphNonUnif_prefix_no_001_cons_false ⟨R, hLR⟩ hno).trans (by omega)
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.nil_append, List.cons.injEq] at hLR
        rcases U with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨u₂, U'⟩⟩⟩
        · simp
        · simp
        · simp
        · simp only [List.cons_append, List.cons.injEq] at hLR
          have hP : U' <+: morphNonUnif.expand w' := ⟨R, hLR.2.2.2.2⟩
          have hno' : ¬ ([false, false, true] <:+: U') := fun h ↦
            hno (h.trans (List.IsSuffix.trans (List.suffix_cons _ _)
              (List.IsSuffix.trans (List.suffix_cons _ _) (List.suffix_cons _ _))).isInfix)
          have := morphNonUnif_prefix_no_001_length_le hw' hP hno'
          simp; omega
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.nil_append, List.cons.injEq] at hLR
        rcases U with _ | ⟨u₀, _ | ⟨u₁, U'⟩⟩
        · simp
        · simp
        · simp only [List.cons_append, List.cons.injEq] at hLR
          have hP : U' <+: morphNonUnif.expand w' := ⟨R, hLR.2.2.2.2⟩
          have hno' : ¬ ([false, false, true] <:+: U') := fun h ↦
            hno (h.trans (List.IsSuffix.trans (List.suffix_cons _ _)
              (List.suffix_cons _ _)).isInfix)
          have := morphNonUnif_prefix_no_001_length_le hw' hP hno'
          simp; omega
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.nil_append, List.cons.injEq] at hLR
        rcases U with _ | ⟨u₀, U'⟩
        · simp
        · simp only [List.cons_append, List.cons.injEq] at hLR
          have hP : U' <+: morphNonUnif.expand w' := ⟨R, hLR.2.2.2.2⟩
          have hno' : ¬ ([false, false, true] <:+: U') := fun h ↦
            hno (h.trans (List.suffix_cons _ _).isInfix)
          have := morphNonUnif_prefix_no_001_length_le hw' hP hno'
          simp; omega
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.cons.injEq] at hLR
        exact ih hw' ⟨L', R, hLR.2.2.2.2⟩
    · cases L with
      | nil =>
        rw [List.nil_append] at hLR
        exact (morphNonUnif_prefix_no_001_length_le hw ⟨R, hLR⟩ hno).trans (by omega)
      | cons _ L' =>
        simp only [WordMorphism.expand_cons, morphNonUnif_true, List.cons_append,
          List.cons.injEq] at hLR
        exact ih hw' ⟨L', R, hLR.2⟩

private lemma morphNonUnif_split_of_001 {w P Q : List Bool}
    (h : morphNonUnif.expand w = P ++ [false, false, true] ++ Q) :
    ∃ w₁ w₂ : List Bool, w = w₁ ++ w₂ ∧
      morphNonUnif.expand w₁ = P ∧
      morphNonUnif.expand w₂ = [false, false, true] ++ Q := by
  induction w generalizing P with
  | nil => simp at h
  | cons b w' ih =>
    cases b
    · rcases P with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, P'⟩⟩⟩⟩
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.nil_append] at h
        exact ⟨[], false :: w', rfl, rfl, h⟩
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.nil_append, List.cons.injEq] at h
        exact Bool.noConfusion h.2.2.1
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.nil_append, List.cons.injEq] at h
        exact Bool.noConfusion h.2.2.1
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.nil_append, List.cons.injEq] at h
        exact absurd ⟨Q, h.2.2.2.2.symm⟩ (morphNonUnif_not_prefix_01 w')
      · simp only [WordMorphism.expand_cons, morphNonUnif_false, List.cons_append,
          List.cons.injEq] at h
        obtain ⟨w₁, w₂, hw', h1, h2⟩ := ih h.2.2.2.2
        refine ⟨false :: w₁, w₂, by simp [hw'], ?_, h2⟩
        rw [← h.1, ← h.2.1, ← h.2.2.1, ← h.2.2.2.1]
        simp only [WordMorphism.expand_cons, morphNonUnif_false, h1, List.cons_append,
          List.nil_append]
    · cases P with
      | nil =>
        simp only [WordMorphism.expand_cons, morphNonUnif_true, List.nil_append,
          List.cons_append, List.cons.injEq] at h
        exact Bool.noConfusion h.1
      | cons _ P' =>
        simp only [WordMorphism.expand_cons, morphNonUnif_true, List.cons_append,
          List.cons.injEq] at h
        obtain ⟨w₁, w₂, hw', h1, h2⟩ := ih h.2
        refine ⟨true :: w₁, w₂, by simp [hw'], ?_, h2⟩
        rw [← h.1]
        simp only [WordMorphism.expand_cons, morphNonUnif_true, h1, List.singleton_append]

private lemma morphNonUnif_split_append {v B A : List Bool} (hA : A ≠ [])
    (h : morphNonUnif.expand v = B ++ A) :
    ∃ (v₁ v₂ : List Bool) (c : Bool) (b₀ a₀ : List Bool),
      v = v₁ ++ [c] ++ v₂ ∧
      B = morphNonUnif.expand v₁ ++ b₀ ∧
      A = a₀ ++ morphNonUnif.expand v₂ ∧
      morphNonUnif.mapLetter c = b₀ ++ a₀ ∧
      a₀ ≠ [] := by
  induction v generalizing B with
  | nil =>
    simp only [WordMorphism.expand_nil, List.nil_eq_append_iff] at h
    exact absurd h.2 hA
  | cons x v' ih =>
    rw [WordMorphism.expand_cons] at h
    by_cases hlt : B.length < (morphNonUnif.mapLetter x).length
    · have htake := congrArg (List.take B.length) h
      rw [List.take_append_of_le_length hlt.le, List.take_left] at htake
      have hsplit : morphNonUnif.mapLetter x = B ++ (morphNonUnif.mapLetter x).drop B.length := by
        conv_lhs => rw [← List.take_append_drop B.length (morphNonUnif.mapLetter x), htake]
      rw [hsplit, List.append_assoc] at h
      have hA_eq := List.append_cancel_left h
      have ha₀_ne : (morphNonUnif.mapLetter x).drop B.length ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
      exact ⟨[], v', x, B, (morphNonUnif.mapLetter x).drop B.length,
        rfl, by simp, hA_eq.symm, hsplit, ha₀_ne⟩
    · have hle : (morphNonUnif.mapLetter x).length ≤ B.length := Nat.le_of_not_lt hlt
      have htake := congrArg (List.take (morphNonUnif.mapLetter x).length) h
      rw [List.take_left, List.take_append_of_le_length hle] at htake
      have hB_split :
          B = morphNonUnif.mapLetter x ++ B.drop (morphNonUnif.mapLetter x).length := by
        conv_lhs => rw [← List.take_append_drop (morphNonUnif.mapLetter x).length B, ← htake]
      rw [hB_split, List.append_assoc] at h
      obtain ⟨v₁, v₂, c, b₀, a₀, hv', hB', hA', hc, ha₀⟩ :=
        ih (List.append_cancel_left h)
      exact ⟨x :: v₁, v₂, c, b₀, a₀, by simp [hv'],
        by rw [hB_split, hB', WordMorphism.expand_cons, List.append_assoc],
        hA', hc, ha₀⟩

private lemma exists_001_of_infix_of_not_four_true {w U : List Bool}
    (hw : ¬ List.replicate 4 true <:+: w) (hU : U <:+: morphNonUnif.expand w)
    (hlen : 9 ≤ U.length) :
    ∃ j : ℕ, j + 3 ≤ U.length ∧
      (U.drop j).take 3 = [false, false, true] := by
  by_contra hnone
  have hno : ¬ ([false, false, true] <:+: U) := by
    rintro ⟨L, R, hLR⟩
    apply hnone
    refine ⟨L.length, by rw [← hLR]; simp, ?_⟩
    rw [← hLR, List.append_assoc, List.drop_left, List.take_append_of_le_length (by simp)]
    rfl
  have hle := morphNonUnif_infix_no_001_length_le hw hU hno
  omega

private lemma morphNonUnif_length_le_three_of_period_one {w V : List Bool}
    (hw : ¬ List.replicate 4 true <:+: w) (hV : V <:+: morphNonUnif.expand w)
    (hp : List.HasBoundedPeriod V 1) :
    V.length ≤ 3 := by
  by_contra hgt
  have hV4 : 4 ≤ V.length := by omega
  have htake : (V.take 4).length = 4 := List.length_take_of_le hV4
  have hp4 : List.HasBoundedPeriod (V.take 4) 1 := hp.take (by omega)
  have h0_lt : 0 < (V.take 4).length := by omega
  have hall : ∀ i (hi : i < (V.take 4).length), (V.take 4)[i] = (V.take 4)[0] := fun i hi ↦
    hp4.getElem_eq_of_mod_eq hi h0_lt (by omega)
  have hinf4 : V.take 4 <:+: morphNonUnif.expand w := (List.take_prefix 4 V).isInfix.trans hV
  cases h0 : (V.take 4)[0]
  · have heq : V.take 4 = [false, false, false, false] := List.ext_getElem (by simp [htake])
      fun i hi _ ↦ by
        rw [hall i hi, h0]
        rw [htake] at hi
        rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
    exact morphNonUnif_not_infix_0000 w (heq ▸ hinf4)
  · have heq : V.take 4 = List.replicate 4 true := List.ext_getElem (by simp [htake])
      fun i hi _ ↦ by rw [hall i hi, h0, List.getElem_replicate]
    exact hw (morphNonUnif_replicate_true_infix (by decide) (heq ▸ hinf4))

/-- `morphNonUnif` (`0 ↦ 0010, 1 ↦ 1`) is `3⁺`-free. -/
theorem isExtPowerFreeMorphism_three_plus_morphNonUnif :
    IsExtPowerFreeMorphism (ExtReal.plus 3) morphNonUnif := by
  intro w hw
  rw [isExtPowerFreeWord_three_plus_iff] at hw ⊢
  have hw_no_true4 : ¬ List.replicate 4 true <:+: w := by
    intro h4
    have hper : List.HasBoundedPeriod (List.replicate 4 true) 1 := by
      rw [List.hasBoundedPeriod_iff_getElem]
      exact ⟨by decide, by decide, fun i hi ↦ by simp only [List.getElem_replicate]⟩
    have hle := hw _ h4 1 hper
    simp only [List.length_replicate] at hle
    omega
  intro U hU p hp
  by_contra hgt
  have hlen_gt : 3 * p < U.length := by omega
  have hp_pos : 0 < p := hp.pos
  rcases Nat.lt_trichotomy p 2 with hp1 | rfl | hp3
  · obtain rfl : p = 1 := by omega
    exact absurd (morphNonUnif_length_le_three_of_period_one hw_no_true4 hU hp) (by omega)
  · have hU7 : 7 ≤ U.length := by omega
    have htake : (U.take 7).length = 7 := List.length_take_of_le hU7
    have hp7 : List.HasBoundedPeriod (U.take 7) 2 := hp.take (by omega)
    have hinf7 : U.take 7 <:+: morphNonUnif.expand w := (List.take_prefix 7 U).isInfix.trans hU
    by_cases heq01 : (U.take 7)[0]'(by omega) = (U.take 7)[1]'(by omega)
    · have hper1 : List.HasBoundedPeriod (U.take 7) 1 := by
        rw [List.hasBoundedPeriod_iff_getElem]
        refine ⟨by omega, by omega, fun i hi ↦ ?_⟩
        rcases Nat.mod_two_eq_zero_or_one i with hm | hm
        · have h1 : (U.take 7)[i] = (U.take 7)[0]'(by omega) :=
            hp7.getElem_eq_of_mod_eq (by omega) (by omega) (by omega)
          have h2 : (U.take 7)[i + 1] = (U.take 7)[1]'(by omega) :=
            hp7.getElem_eq_of_mod_eq (by omega) (by omega) (by omega)
          rw [h1, h2, heq01]
        · have h1 : (U.take 7)[i] = (U.take 7)[1]'(by omega) :=
            hp7.getElem_eq_of_mod_eq (by omega) (by omega) (by omega)
          have h2 : (U.take 7)[i + 1] = (U.take 7)[0]'(by omega) :=
            hp7.getElem_eq_of_mod_eq (by omega) (by omega) (by omega)
          rw [h1, h2, heq01]
      have hle3 := morphNonUnif_length_le_three_of_period_one hw_no_true4 hinf7 hper1
      omega
    · have hmod2 : ∀ i (hi : i < (U.take 7).length),
          (U.take 7)[i] =
            (if i % 2 = 0 then (U.take 7)[0]'(by omega) else (U.take 7)[1]'(by omega)) := by
        intro i hi
        rcases Nat.mod_two_eq_zero_or_one i with hm | hm
        · simp only [hm, ↓reduceIte]
          exact hp7.getElem_eq_of_mod_eq hi (by omega) (by omega)
        · simp only [hm, Nat.one_ne_zero, ↓reduceIte]
          exact hp7.getElem_eq_of_mod_eq hi (by omega) (by omega)
      cases h0 : (U.take 7)[0]'(by omega) <;> cases h1 : (U.take 7)[1]'(by omega)
      · exact absurd (h0.trans h1.symm) heq01
      · have h5 : (U.take 7).drop 1 = [true, false, true, false, true, false] :=
          List.ext_getElem (by simp [htake]) fun i hi _ ↦ by
            rw [List.getElem_drop, hmod2 (1 + i) (by simp [htake] at hi; omega), h0, h1]
            simp only [htake, List.length_drop] at hi
            rcases i with _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega
        have h10101 : [true, false, true, false, true] <+: (U.take 7).drop 1 := by
          rw [h5]; exact ⟨[false], rfl⟩
        exact morphNonUnif_not_infix_10101 w
          (h10101.isInfix.trans (List.drop_suffix 1 (U.take 7)).isInfix |>.trans hinf7)
      · have h5 : (U.take 7).take 5 = [true, false, true, false, true] :=
          List.ext_getElem (by simp [htake]) fun i hi _ ↦ by
            rw [List.getElem_take, hmod2 i (by simp [htake] at hi; omega), h0, h1]
            simp only [htake, List.length_take] at hi
            rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega
        exact morphNonUnif_not_infix_10101 w
          (h5 ▸ (List.take_prefix 5 (U.take 7)).isInfix.trans hinf7)
      · exact absurd (h0.trans h1.symm) heq01
  · have hp3' : 3 ≤ p := hp3
    let U' := U.take (3 * p + 1)
    have hU'_len : U'.length = 3 * p + 1 := List.length_take_of_le (by omega)
    have hU'_inf : U' <:+: morphNonUnif.expand w :=
      (List.take_prefix (3 * p + 1) U).isInfix.trans hU
    have hpU' : List.HasBoundedPeriod U' p := hp.take (by omega)
    obtain ⟨j, hj_len, hj_eq⟩ :=
      exists_001_of_infix_of_not_four_true hw_no_true4 hU'_inf (by omega)
    obtain ⟨L, R, hLR⟩ := hU'_inf
    let i₀ := j % p
    have hi₀_lt : i₀ < p := Nat.mod_lt j hp_pos
    have h001_at : ∀ s : ℕ, s % p = i₀ → s + 3 ≤ U'.length →
        (U'.drop s).take 3 = [false, false, true] := by
      intro s hmod hs
      refine List.ext_getElem (by simp; omega) fun d hd _ ↦ ?_
      have hd3 : d < 3 := by
        simp only [List.length_take, List.length_drop] at hd; omega
      have hget_s : ((U'.drop s).take 3)[d] = U'[s + d]'(by omega) := by
        rw [List.getElem_take, List.getElem_drop]
      have hget_j :
          ((U'.drop j).take 3)[d]'(by rw [hj_eq]; simp; omega) = U'[j + d]'(by omega) := by
        rw [List.getElem_take, List.getElem_drop]
      have hper_eq : U'[s + d]'(by omega) = U'[j + d]'(by omega) :=
        hpU'.getElem_eq_of_mod_eq (by omega) (by omega) (by rw [Nat.add_mod, Nat.add_mod j, hmod])
      rw [hget_s, hper_eq, ← hget_j]
      simp only [hj_eq]
    have h001_i₀ : (U'.drop i₀).take 3 = [false, false, true] :=
      h001_at i₀ (Nat.mod_eq_of_lt hi₀_lt) (by omega)
    have h001_i₀p : (U'.drop (i₀ + p)).take 3 = [false, false, true] :=
      h001_at (i₀ + p) (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi₀_lt]) (by omega)
    let A := U'.take i₀
    let V := (U'.drop i₀).take p
    have hA_len : A.length = i₀ := List.length_take_of_le (by omega)
    have hV_len : V.length = p := by simp [V, hU'_len]; omega
    have hV_ne : V ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hV_head : V[0]'(by omega) = false := by
      have h0 : V[0]'(by omega) = ((U'.drop i₀).take 3)[0]'(by rw [h001_i₀]; decide) := by
        simp [V]
      rw [h0]
      simp [h001_i₀]
    have hV_second : (U'.drop (i₀ + p)).take p = V := by
      refine List.ext_getElem (by simp [hU'_len, hV_len]; omega) fun t ht _ ↦ ?_
      simp only [V, List.getElem_take, List.getElem_drop]
      exact (hpU'.getElem_eq_of_mod_eq (by omega) (by omega)
        (by rw [Nat.add_assoc, Nat.add_comm p t, ← Nat.add_assoc, Nat.add_mod_right])).symm
    have hdrop_i₀ : U'.drop i₀ = [false, false, true] ++ U'.drop (i₀ + 3) := by
      conv_lhs =>
        rw [← List.take_append_drop 3 (U'.drop i₀), h001_i₀, List.drop_drop]
    have hdrop_i₀p : U'.drop (i₀ + p) = [false, false, true] ++ U'.drop (i₀ + p + 3) := by
      conv_lhs =>
        rw [← List.take_append_drop 3 (U'.drop (i₀ + p)), h001_i₀p, List.drop_drop]
    have hsplit1 : morphNonUnif.expand w =
        (L ++ A) ++ [false, false, true] ++ ((U'.drop (i₀ + 3)) ++ R) := by
      have hU1 : U' = A ++ [false, false, true] ++ U'.drop (i₀ + 3) := by
        rw [List.append_assoc, ← hdrop_i₀, List.take_append_drop]
      conv_lhs => rw [← hLR, hU1]
      simp [List.append_assoc]
    have hsplit2 : morphNonUnif.expand w =
        (L ++ A ++ V) ++ [false, false, true] ++ ((U'.drop (i₀ + p + 3)) ++ R) := by
      have htake_ip : U'.take (i₀ + p) = A ++ V := by
        conv_lhs => rw [← List.take_append_drop i₀ U']
        rw [List.take_append, List.take_take, Nat.min_eq_right (by omega), hA_len,
          show i₀ + p - i₀ = p by omega]
      have hU2 : U' = A ++ V ++ [false, false, true] ++ U'.drop (i₀ + p + 3) := by
        rw [List.append_assoc, List.append_assoc, ← hdrop_i₀p, ← List.append_assoc,
          ← htake_ip, List.take_append_drop]
      conv_lhs => rw [← hLR, hU2]
      simp [List.append_assoc]
    obtain ⟨w₁, w₂, hw_12, hw₁_eq, hw₂_eq⟩ := morphNonUnif_split_of_001 hsplit1
    obtain ⟨w₁', w₂', hw_12', hw₁'_eq, hw₂'_eq⟩ := morphNonUnif_split_of_001 hsplit2
    have hpref_w : w₁ <+: w₁' := morphNonUnif_expand_prefix_iff.mp
      ⟨V, by rw [hw₁_eq, hw₁'_eq, List.append_assoc]⟩
    obtain ⟨v, hv_eq⟩ := hpref_w
    have hV_expand : morphNonUnif.expand v = V := by
      have h1 :
          morphNonUnif.expand w₁ ++ morphNonUnif.expand v = morphNonUnif.expand w₁ ++ V := by
        rw [← WordMorphism.expand_append, hv_eq, hw₁'_eq, hw₁_eq, List.append_assoc]
      exact List.append_cancel_left h1
    have hv_ne : v ≠ [] := by
      intro hnil
      rw [hnil, WordMorphism.expand_nil] at hV_expand
      exact hV_ne hV_expand.symm
    have hw₂'_tail : morphNonUnif.expand w₂' = V ++ U'.drop (i₀ + 2 * p) ++ R := by
      have hsplit_2p : U'.drop (i₀ + p) = V ++ U'.drop (i₀ + 2 * p) := by
        conv_lhs =>
          rw [← List.take_append_drop p (U'.drop (i₀ + p)), hV_second, List.drop_drop,
            show i₀ + p + p = i₀ + 2 * p by omega]
      rw [hw₂'_eq, ← List.append_assoc, ← hdrop_i₀p, hsplit_2p, List.append_assoc]
    have hw₃_pref : v <+: w₂' := morphNonUnif_expand_prefix_iff.mp
      ⟨U'.drop (i₀ + 2 * p) ++ R, by rw [hw₂'_tail, hV_expand, List.append_assoc]⟩
    obtain ⟨w₃, hw₃_eq⟩ := hw₃_pref
    have hw₃_expand : morphNonUnif.expand w₃ = U'.drop (i₀ + 2 * p) ++ R := by
      have h1 : morphNonUnif.expand v ++ morphNonUnif.expand w₃ =
          morphNonUnif.expand v ++ (U'.drop (i₀ + 2 * p) ++ R) := by
        rw [← WordMorphism.expand_append, hw₃_eq, hw₂'_tail, hV_expand, List.append_assoc]
      exact List.append_cancel_left h1
    have hw_decomp : w = w₁ ++ v ++ v ++ w₃ := by
      rw [hw_12', ← hv_eq, ← hw₃_eq]; simp [List.append_assoc]
    rcases Nat.eq_zero_or_pos i₀ with hi₀_zero | hi₀_pos
    · have hdrop_2p : U'.drop (i₀ + 2 * p) = V ++ [false] := by
        have hlen_rem : (U'.drop (i₀ + 2 * p)).length = p + 1 := by
          simp [hU'_len, hi₀_zero]; omega
        refine List.ext_getElem (by simp [hlen_rem, hV_len]) fun t ht _ ↦ ?_
        rw [List.getElem_drop]
        by_cases htp : t < p
        · rw [List.getElem_append_left (by omega)]
          simp only [V, List.getElem_take, List.getElem_drop]
          exact hpU'.getElem_eq_of_mod_eq (by omega) (by omega)
            (by rw [hi₀_zero]; simp)
        · have ht_eq : t = p := by omega
          subst ht_eq
          simp only [List.getElem_append, hV_len, lt_self_iff_false, ↓reduceDIte, Nat.sub_self,
            List.getElem_singleton, ← hV_head, V, List.getElem_take, List.getElem_drop]
          exact hpU'.getElem_eq_of_mod_eq (by omega) (by omega)
            (by rw [hi₀_zero]; simp)
      rw [hdrop_2p, List.append_assoc] at hw₃_expand
      have hw₄_pref : v <+: w₃ := morphNonUnif_expand_prefix_iff.mp
        ⟨[false] ++ R, by rw [hw₃_expand, hV_expand]⟩
      obtain ⟨w₄, hw₄_eq⟩ := hw₄_pref
      have hw₄_expand : morphNonUnif.expand w₄ = false :: R := by
        have h1 : morphNonUnif.expand v ++ morphNonUnif.expand w₄ =
            morphNonUnif.expand v ++ (false :: R) := by
          rw [← WordMorphism.expand_append, hw₄_eq, hw₃_expand, hV_expand]
          rfl
        exact List.append_cancel_left h1
      cases w₄ with
      | nil => simp at hw₄_expand
      | cons d w₅ =>
        have hd_false : d = false := by
          have hhead := congrArg List.head? hw₄_expand
          rw [WordMorphism.expand_cons,
            List.head?_append_of_ne_nil _ (morphNonUnif_mapLetter_ne_nil d),
            morphNonUnif_head?] at hhead
          exact Option.some.inj hhead
        subst hd_false
        obtain ⟨c₀, r₀, hv_cons⟩ := List.exists_cons_of_ne_nil hv_ne
        have hc₀ : c₀ = false := by
          obtain ⟨vh, vt, hV_cons⟩ := List.exists_cons_of_ne_nil hV_ne
          have hvh : vh = false := by
            have := hV_head
            simp only [hV_cons, List.getElem_cons_zero] at this
            exact this
          have hhead := congrArg List.head? hV_expand
          rw [hv_cons, WordMorphism.expand_cons,
            List.head?_append_of_ne_nil _ (morphNonUnif_mapLetter_ne_nil c₀),
            morphNonUnif_head?, hV_cons, hvh, List.head?_cons, Option.some.injEq] at hhead
          exact hhead
        subst hc₀
        have hinf_bad : v ++ v ++ v ++ [false] <:+: w := by
          refine ⟨w₁, w₅, ?_⟩
          rw [hw_decomp, ← hw₄_eq]; simp [List.append_assoc]
        have hper_bad := hv_cons ▸ hasBoundedPeriod_three_cons false r₀
        have hlen_bad := hw (v ++ v ++ v ++ [false]) hinf_bad v.length (hv_cons ▸ hper_bad)
        simp only [List.length_append, List.length_singleton] at hlen_bad
        have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv_ne
        omega
    · have hA_ne : A ≠ [] := List.ne_nil_of_length_pos (by omega)
      let B := V.take (p - i₀)
      have hB_len : B.length = p - i₀ := List.length_take_of_le (by omega)
      have hV_drop : V.drop (p - i₀) = A := by
        refine List.ext_getElem (by simp [hV_len, hA_len]; omega) fun t ht _ ↦ ?_
        simp only [List.length_drop, hV_len] at ht
        simp only [V, A, List.getElem_drop, List.getElem_take]
        exact hpU'.getElem_eq_of_mod_eq (by omega) (by omega) (by
          have h1 : i₀ + (p - i₀ + t) = p + t := by omega
          rw [h1, Nat.add_mod_left])
      have hV_BA : V = B ++ A := by rw [← hV_drop, List.take_append_drop]
      have hdrop_2p : U'.drop (i₀ + 2 * p) = B ++ [A[0]'(by omega)] := by
        have hlen_rem : (U'.drop (i₀ + 2 * p)).length = p - i₀ + 1 := by
          simp [hU'_len]; omega
        refine List.ext_getElem (by simp [hlen_rem, hB_len]) fun t ht _ ↦ ?_
        rw [List.getElem_drop]
        simp only [List.getElem_append, hB_len]
        split_ifs with hlt
        · simp only [B, V, List.getElem_take, List.getElem_drop]
          exact hpU'.getElem_eq_of_mod_eq (by omega) (by omega)
            (by rw [show i₀ + 2 * p + t = (i₀ + t) + 2 * p by omega,
              Nat.add_mul_mod_self_right])
        · have ht_eq : t = p - i₀ := by omega
          subst ht_eq
          simp only [Nat.sub_self, List.getElem_singleton, A, List.getElem_take]
          exact hpU'.getElem_eq_of_mod_eq (by omega) (by omega) (by
            rw [show i₀ + 2 * p + (p - i₀) = 3 * p by omega,
              Nat.mul_mod_left, Nat.zero_mod])
      obtain ⟨v₁, v₂, c, b₀, a₀, hv_eq', hB_eq', hA_eq', hc_eq, ha₀_ne⟩ :=
        morphNonUnif_split_append hA_ne (hV_expand.trans hV_BA)
      have hsuff_v₂ : v₂ <:+ w₁ := morphNonUnif_expand_suffix_iff.mp
        ⟨L ++ a₀, by rw [hw₁_eq, hA_eq', List.append_assoc]⟩
      obtain ⟨u₁, hu₁_eq⟩ := hsuff_v₂
      have hu₁_expand : morphNonUnif.expand u₁ = L ++ a₀ := by
        have h1 : morphNonUnif.expand u₁ ++ morphNonUnif.expand v₂ =
            (L ++ a₀) ++ morphNonUnif.expand v₂ := by
          rw [← WordMorphism.expand_append, hu₁_eq, hw₁_eq, hA_eq', ← List.append_assoc]
        exact List.append_cancel_right h1
      have hu₁_ne : u₁ ≠ [] := by
        intro hnil
        rw [hnil, WordMorphism.expand_nil] at hu₁_expand
        have := congrArg List.length hu₁_expand
        simp only [List.length_nil, List.length_append] at this
        have := List.length_pos_of_ne_nil ha₀_ne
        omega
      obtain ⟨u₁', d, rfl⟩ := exists_append_singleton_of_ne_nil hu₁_ne
      have hd_eq : d = c := by
        have h1 : morphNonUnif.expand u₁' ++ morphNonUnif.mapLetter d = L ++ a₀ := by
          simpa [WordMorphism.expand_append, WordMorphism.expand_singleton] using hu₁_expand
        have hlast := congrArg List.getLast? h1
        rw [List.getLast?_append_of_ne_nil _ (morphNonUnif_mapLetter_ne_nil d),
          List.getLast?_append_of_ne_nil _ ha₀_ne, morphNonUnif_getLast?] at hlast
        have hc_last : a₀.getLast? = some c := by
          rw [← morphNonUnif_getLast? c, hc_eq, List.getLast?_append_of_ne_nil _ ha₀_ne]
        rw [hc_last, Option.some.injEq] at hlast
        exact hlast
      rw [hd_eq] at hu₁_eq hu₁_expand
      have hpref_v₁ : v₁ <+: w₃ := morphNonUnif_expand_prefix_iff.mp
        ⟨b₀ ++ [A[0]'(by omega)] ++ R, by
          rw [hw₃_expand, hdrop_2p, hB_eq']; simp [List.append_assoc]⟩
      obtain ⟨u₃, hu₃_eq⟩ := hpref_v₁
      have hu₃_expand : morphNonUnif.expand u₃ = b₀ ++ [A[0]'(by omega)] ++ R := by
        have h1 : morphNonUnif.expand v₁ ++ morphNonUnif.expand u₃ =
            morphNonUnif.expand v₁ ++ (b₀ ++ [A[0]'(by omega)] ++ R) := by
          rw [← WordMorphism.expand_append, hu₃_eq, hw₃_expand, hdrop_2p, hB_eq']
          simp [List.append_assoc]
        exact List.append_cancel_left h1
      have hu₃_ne : u₃ ≠ [] := by
        intro hnil
        rw [hnil, WordMorphism.expand_nil] at hu₃_expand
        simp at hu₃_expand
      obtain ⟨d', u₃', rfl⟩ := List.exists_cons_of_ne_nil hu₃_ne
      have hd'_eq : d' = c := by
        have h1 : morphNonUnif.mapLetter d' ++ morphNonUnif.expand u₃' =
            b₀ ++ [A[0]'(by omega)] ++ R := by
          simpa [WordMorphism.expand_cons] using hu₃_expand
        have hhead := congrArg List.head? h1
        rw [List.head?_append_of_ne_nil _ (morphNonUnif_mapLetter_ne_nil d'),
          List.head?_append_of_ne_nil _ (by simp), morphNonUnif_head?] at hhead
        obtain ⟨a_hd, a_tl, ha₀_cons⟩ := List.exists_cons_of_ne_nil ha₀_ne
        have hA0 : A[0]'(by omega) = a_hd := by
          simp [hA_eq', ha₀_cons]
        have hhead_c : (b₀ ++ [A[0]'(by omega)]).head? = some c := by
          rw [hA0]
          cases b₀ with
          | nil =>
            have hbc : morphNonUnif.mapLetter c = a_hd :: a_tl := by
              simpa [ha₀_cons] using hc_eq
            rw [List.nil_append, List.head?_cons, ← List.head?_cons (a := a_hd) (l := a_tl),
              ← hbc, morphNonUnif_head?]
          | cons b_hd b_tl =>
            have hbc : morphNonUnif.mapLetter c = b_hd :: (b_tl ++ a₀) := by
              simpa [List.cons_append] using hc_eq
            rw [List.cons_append, List.head?_cons,
              ← List.head?_cons (a := b_hd) (l := b_tl ++ a₀), ← hbc, morphNonUnif_head?]
        rw [hhead_c, Option.some.injEq] at hhead
        exact hhead
      rw [hd'_eq] at hu₃_eq hu₃_expand
      let z : List Bool := c :: (v₂ ++ v₁)
      have hinf_bad : z ++ z ++ z ++ [c] <:+: w := by
        refine ⟨u₁', u₃', ?_⟩
        rw [hw_decomp, ← hu₁_eq, ← hu₃_eq, hv_eq']
        simp only [z, List.append_assoc, List.cons_append, List.nil_append]
      have hper_bad := hasBoundedPeriod_three_cons c (v₂ ++ v₁)
      have hlen_bad := hw (z ++ z ++ z ++ [c]) hinf_bad z.length hper_bad
      simp only [List.length_append, List.length_singleton] at hlen_bad
      have hz_pos : 0 < z.length := by simp [z]
      omega

end MorphNonUnif

/-! ### 3. Counterexample 2: Uniform Same-First-Letter `(7/2)`-Free Morphism -/

section MorphSameFirst

/-- `3`-uniform binary morphism `0 ↦ 001, 1 ↦ 010`, whose letter images share the same first
letter `0` while remaining `(7/2)`-free. -/
@[expose] def morphSameFirst : WordMorphism Bool :=
  ⟨fun b ↦ if b then [false, true, false] else [false, false, true]⟩

lemma morphSameFirst_def :
    morphSameFirst = ⟨fun b ↦ if b then [false, true, false] else [false, false, true]⟩ := rfl

lemma morphSameFirst_false : morphSameFirst.mapLetter false = [false, false, true] := rfl
lemma morphSameFirst_true : morphSameFirst.mapLetter true = [false, true, false] := rfl

@[simp] lemma morphSameFirst_mapLetter (b : Bool) :
    morphSameFirst.mapLetter b = if b then [false, true, false] else [false, false, true] := rfl

/-- `morphSameFirst` is `3`-uniform. -/
theorem isUniform_morphSameFirst : IsUniformMorphism 3 morphSameFirst := fun b ↦ by
  cases b <;> rfl

/-- Both letter images of `morphSameFirst` begin with the same letter `false`. -/
theorem same_first_letter_morphSameFirst :
    (morphSameFirst.mapLetter false).head? = (morphSameFirst.mapLetter true).head? := rfl

private lemma length_expand_morphSameFirst (w : List Bool) :
    (morphSameFirst.expand w).length = 3 * w.length :=
  isUniform_morphSameFirst.length_expand w

private lemma getElem_expand_morphSameFirst (w : List Bool) {j r : ℕ} (hr : r < 3)
    (hj : 3 * j + r < (morphSameFirst.expand w).length) :
    (morphSameFirst.expand w)[3 * j + r] =
      (morphSameFirst.mapLetter (w[j]'(by
        rw [length_expand_morphSameFirst] at hj; omega)))[r]'(by
        rw [isUniform_morphSameFirst]; exact hr) := by
  have hjw : j < w.length := by rw [length_expand_morphSameFirst] at hj; omega
  have hget := List.getElem_subst_of_isUniformSubst isUniform_morphSameFirst w hjw hr
  have hopt : (morphSameFirst.expand w)[3 * j + r]? =
      (List.subst morphSameFirst.mapLetter w)[j * 3 + r]? := by
    change (List.subst morphSameFirst.mapLetter w)[3 * j + r]? =
      (List.subst morphSameFirst.mapLetter w)[j * 3 + r]?
    rw [show 3 * j + r = j * 3 + r by omega]
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by
    rw [List.length_subst_of_isUniformSubst isUniform_morphSameFirst]; omega),
    Option.some.injEq] at hopt
  exact hopt.trans hget

private lemma getElem_expand_morphSameFirst_zero (w : List Bool) {j : ℕ}
    (hj : 3 * j < (morphSameFirst.expand w).length) :
    (morphSameFirst.expand w)[3 * j] = false := by
  have h := getElem_expand_morphSameFirst w (by decide : 0 < 3) hj
  have hjw : j < w.length := by rw [length_expand_morphSameFirst] at hj; omega
  by_cases hwj : w[j] = true
  · simpa only [Nat.add_zero, hwj, morphSameFirst_true, List.getElem_cons_zero] using h
  · have hfalse : w[j] = false := Bool.eq_false_iff.mpr hwj
    simpa only [Nat.add_zero, hfalse, morphSameFirst_false, List.getElem_cons_zero] using h

private lemma getElem_expand_morphSameFirst_one (w : List Bool) {j : ℕ}
    (hj : 3 * j + 1 < (morphSameFirst.expand w).length) :
    (morphSameFirst.expand w)[3 * j + 1] = w[j]'(by
      rw [length_expand_morphSameFirst] at hj; omega) := by
  have h := getElem_expand_morphSameFirst w (by decide : 1 < 3) hj
  have hjw : j < w.length := by rw [length_expand_morphSameFirst] at hj; omega
  by_cases hwj : w[j] = true
  · simp only [hwj, morphSameFirst_true] at h ⊢
    exact h.trans rfl
  · have hfalse : w[j] = false := Bool.eq_false_iff.mpr hwj
    simp only [hfalse, morphSameFirst_false] at h ⊢
    exact h.trans rfl

private lemma getElem_expand_morphSameFirst_two (w : List Bool) {j : ℕ}
    (hj : 3 * j + 2 < (morphSameFirst.expand w).length) :
    (morphSameFirst.expand w)[3 * j + 2] = !w[j]'(by
      rw [length_expand_morphSameFirst] at hj; omega) := by
  have h := getElem_expand_morphSameFirst w (by decide : 2 < 3) hj
  have hjw : j < w.length := by rw [length_expand_morphSameFirst] at hj; omega
  by_cases hwj : w[j] = true
  · simp only [hwj, morphSameFirst_true] at h ⊢
    exact h.trans rfl
  · have hfalse : w[j] = false := Bool.eq_false_iff.mpr hwj
    simp only [hfalse, morphSameFirst_false] at h ⊢
    exact h.trans rfl

private lemma exists_true_in_four_morphSameFirst (w : List Bool) {s : ℕ}
    (hs : s + 3 < (morphSameFirst.expand w).length) :
    ∃ r < 4, (morphSameFirst.expand w)[s + r]? = some true := by
  let k := (s + 1) / 3
  have hk1_lo : s ≤ 3 * k + 1 := by omega
  have hk1_hi : 3 * k + 1 ≤ s + 3 := by omega
  have hk2_lo : s ≤ 3 * k + 2 := by omega
  have hk2_hi : 3 * k + 2 ≤ s + 3 := by omega
  have hlen : 3 * k + 2 < (morphSameFirst.expand w).length := by omega
  have h1 := getElem_expand_morphSameFirst_one w (by omega : 3 * k + 1 < _)
  have h2 := getElem_expand_morphSameFirst_two w hlen
  cases hw : w[k]'(by rw [length_expand_morphSameFirst] at hlen; omega)
  · refine ⟨3 * k + 2 - s, by omega, ?_⟩
    rw [show s + (3 * k + 2 - s) = 3 * k + 2 by omega, List.getElem?_eq_getElem hlen, h2, hw]
    rfl
  · refine ⟨3 * k + 1 - s, by omega, ?_⟩
    rw [show s + (3 * k + 1 - s) = 3 * k + 1 by omega,
      List.getElem?_eq_getElem (by omega : 3 * k + 1 < _), h1, hw]

/-- `morphSameFirst` (`0 ↦ 001, 1 ↦ 010`) is `(7 / 2)`-free. -/
theorem isExtPowerFreeMorphism_seven_halves_morphSameFirst :
    IsExtPowerFreeMorphism (ExtReal.ofReal (7 / 2)) morphSameFirst := by
  intro w hw
  rw [isExtPowerFreeWord_seven_halves_iff] at hw ⊢
  intro U hU p hp
  by_contra hge
  have hlen_ge : 7 * p ≤ 2 * U.length := by omega
  have hp_pos : 0 < p := hp.pos
  have hU_ge_4 : 4 ≤ U.length := by omega
  have hU_ge_3p : 3 * p ≤ U.length := by omega
  rcases hU with ⟨L, R, hLR⟩
  let s := L.length
  have hs_end : s + U.length ≤ (morphSameFirst.expand w).length := by
    rw [← hLR]; simp [s]
  have hget_U : ∀ i (hi : i < U.length),
      U[i] = (morphSameFirst.expand w)[s + i]'(by omega) := by
    intro i hi
    have h1 := congrArg (·[s + i]?) hLR
    rw [List.append_assoc, List.getElem?_append_right (by simp [s]),
      show s + i - L.length = i by simp [s],
      List.getElem?_eq_getElem (by simp; omega), List.getElem_append_left hi,
      List.getElem?_eq_getElem (by omega), Option.some.injEq] at h1
    exact h1
  by_cases hp3 : 3 ∣ p
  · obtain ⟨q, rfl⟩ := hp3
    have hq_pos : 0 < q := by omega
    let j₀ := s / 3
    let j₁ := (s + U.length - 2) / 3
    have hj₀_le : 3 * j₀ ≤ s := by omega
    have hj₀_lt : s < 3 * j₀ + 3 := by omega
    have hj₁_le : 3 * j₁ + 2 ≤ s + U.length := by omega
    have hj₁_lt : s + U.length ≤ 3 * j₁ + 4 := by omega
    have hj₁_w : j₁ < w.length := by
      have hlen_w := length_expand_morphSameFirst w
      omega
    let v := (w.drop j₀).take (j₁ - j₀ + 1)
    have hv_len : v.length = j₁ - j₀ + 1 := List.length_take_of_le (by simp; omega)
    have hv_inf : v <:+: w := (List.take_prefix _ _).isInfix.trans (List.drop_suffix j₀ w).isInfix
    have hv_ge : 7 * q ≤ 2 * v.length := by
      have hU_ub : U.length ≤ 3 * v.length + 1 := by omega
      omega
    have hv_per : List.HasBoundedPeriod v q := by
      rw [List.hasBoundedPeriod_iff_getElem]
      refine ⟨hq_pos, by omega, fun k hk ↦ ?_⟩
      let j := j₀ + k
      have hj_lo : j₀ ≤ j := by omega
      have hj_hi : j + q ≤ j₁ := by omega
      have hget_v : ∀ t (ht : t < v.length),
          v[t] = w[j₀ + t]'(by rw [hv_len] at ht; omega) := by
        intro t ht
        rw [List.getElem_take, List.getElem_drop]
      have hvk : v[k] = w[j]'(by omega) := hget_v k (by omega)
      have hvkq : v[k + q] = w[j + q]'(by omega) := by
        rw [hget_v (k + q) (by omega)]; congr 1; omega
      rw [hvk, hvkq]
      by_cases hlast : 3 * (j + q) + 2 < s + U.length
      · have hj_in : s ≤ 3 * j + 2 := by omega
        have hj2_in : 3 * j + 2 < s + U.length := by omega
        let i := 3 * j + 2 - s
        have hi_lt : i + 3 * q < U.length := by omega
        have hper_U := hp.getElem_eq_add hi_lt
        rw [hget_U i (by omega), hget_U (i + 3 * q) hi_lt] at hper_U
        have hs1 : s + i = 3 * j + 2 := by omega
        have hs2 : s + (i + 3 * q) = 3 * (j + q) + 2 := by omega
        have hp1 : (morphSameFirst.expand w)[s + i]'(by omega) = !w[j]'(by omega) := by
          simp only [hs1]; exact getElem_expand_morphSameFirst_two w (by omega)
        have hp2 : (morphSameFirst.expand w)[s + (i + 3 * q)]'(by omega) =
            !w[j + q]'(by omega) := by
          simp only [hs2]; exact getElem_expand_morphSameFirst_two w (by omega)
        rw [hp1, hp2] at hper_U
        exact Bool.not_inj hper_U
      · have hj_gt_j₀ : j₀ < j := by omega
        have hj_in : s ≤ 3 * j + 1 := by omega
        have hjq_lt : 3 * (j + q) + 1 < s + U.length := by omega
        let i := 3 * j + 1 - s
        have hi_lt : i + 3 * q < U.length := by omega
        have hper_U := hp.getElem_eq_add hi_lt
        rw [hget_U i (by omega), hget_U (i + 3 * q) hi_lt] at hper_U
        have hs1 : s + i = 3 * j + 1 := by omega
        have hs2 : s + (i + 3 * q) = 3 * (j + q) + 1 := by omega
        have hp1 : (morphSameFirst.expand w)[s + i]'(by omega) = w[j]'(by omega) := by
          simp only [hs1]; exact getElem_expand_morphSameFirst_one w (by omega)
        have hp2 : (morphSameFirst.expand w)[s + (i + 3 * q)]'(by omega) =
            w[j + q]'(by omega) := by
          simp only [hs2]; exact getElem_expand_morphSameFirst_one w (by omega)
        rw [hp1, hp2] at hper_U
        exact hper_U
    exact absurd (hw v hv_inf q hv_per) (by omega)
  · obtain ⟨r, hr4, hr_true⟩ := exists_true_in_four_morphSameFirst w (by omega : s + 3 < _)
    have hrU : r < U.length := by omega
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hr_true
    let r₀ := r % p
    have hr₀_lt : r₀ < p := Nat.mod_lt r hp_pos
    have hnot_mod : ¬ (p % 3 = 0) := fun h ↦ hp3 (Nat.dvd_of_mod_eq_zero h)
    have hex_mul : ∃ m < 3, (s + r₀ + m * p) % 3 = 0 := by
      have hp_mod : p % 3 = 1 ∨ p % 3 = 2 := by omega
      have hs_mod : (s + r₀) % 3 = 0 ∨ (s + r₀) % 3 = 1 ∨ (s + r₀) % 3 = 2 := by omega
      rcases hp_mod with h1 | h2
      · rcases hs_mod with h0 | h1' | h2'
        · exact ⟨0, by decide, by omega⟩
        · exact ⟨2, by decide, by omega⟩
        · exact ⟨1, by decide, by omega⟩
      · rcases hs_mod with h0 | h1' | h2'
        · exact ⟨0, by decide, by omega⟩
        · exact ⟨1, by decide, by omega⟩
        · exact ⟨2, by decide, by omega⟩
    obtain ⟨m, hm3, hm_mod⟩ := hex_mul
    have hm_lt : r₀ + m * p < U.length := by
      have : m ≤ 2 := by omega
      nlinarith
    have hU_r_eq : U[r] = U[r₀ + m * p] :=
      hp.getElem_eq_of_mod_eq hrU hm_lt (by rw [Nat.add_mul_mod_self_right, Nat.mod_mod])
    rw [hget_U r hrU, hr_true, hget_U (r₀ + m * p) hm_lt] at hU_r_eq
    have hdiv3 : 3 ∣ s + (r₀ + m * p) := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨k, hk⟩ := hdiv3
    have hfalse := getElem_expand_morphSameFirst_zero w (j := k) (by omega)
    have hfalse' : (morphSameFirst.expand w)[s + (r₀ + m * p)]'(by omega) = false := by
      simp only [hk]; exact hfalse
    rw [hfalse'] at hU_r_eq
    exact Bool.noConfusion hU_r_eq

end MorphSameFirst

/-! ### 4. Boundary of Lemma `l:intersection` at `k = 1 = 2^0` -/

section IntersectionBoundary

/-- At `k = 1 = 2 ^ 0`, there is no word `u` with `1 < |u|` and `|u| = 3 * k / 2` (`2 * |u| = 3`).
Thus the equality clause of Lemma `l:intersection` holds strictly for `k = 2 ^ n` with `n ≥ 1`. -/
theorem not_exists_intersection_eq_one :
    ¬ ∃ u : List Bool, 1 < u.length ∧ 2 * u.length = 3 * 1 := by
  rintro ⟨u, h1, h2⟩
  omega

end IntersectionBoundary

/-! ### 5. Sharp Repair of Observation `o:necessary` -/

section SharpRepair

private lemma not_isOverlapFreeWord_four_mul {u : List Bool} (hu : u ≠ []) :
    ¬ List.IsOverlapFreeWord (u ++ u ++ u ++ u) := by
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hu
  intro hovf
  rw [List.isOverlapFreeWord_iff] at hovf
  have hinf : [c] ++ t ++ [c] ++ t ++ [c] <:+:
      (c :: t) ++ (c :: t) ++ (c :: t) ++ (c :: t) := by
    refine ⟨[], t ++ c :: t, ?_⟩
    simp [List.append_assoc]
  exact hovf _ hinf ⟨c, t, rfl⟩

/-- **Sharp repair of Observation `o:necessary` at `α = 2⁺`**: any nontrivial `2⁺`-free
(overlap-free) binary morphism `h` is non-erasing (`h(0) ≠ []` and `h(1) ≠ []`) and maps `0`
and `1` to words with distinct first letters and distinct last letters. -/
theorem two_plus_free_nontrivial_ends {h : WordMorphism Bool}
    (hne : h.mapLetter false ≠ [] ∨ h.mapLetter true ≠ [])
    (hfree : IsExtPowerFreeMorphism (ExtReal.plus 2) h) :
    h.mapLetter false ≠ [] ∧ h.mapLetter true ≠ [] ∧
      (h.mapLetter false).head? ≠ (h.mapLetter true).head? ∧
      (h.mapLetter false).getLast? ≠ (h.mapLetter true).getLast? := by
  have h0_ne : h.mapLetter false ≠ [] := by
    intro h0
    have h1 : h.mapLetter true ≠ [] := hne.resolve_left (not_not.mpr h0)
    have hw : IsExtPowerFreeWord (ExtReal.plus 2) [true, true, false, true, true] :=
      isExtPowerFreeWord_two_plus_iff.mpr (by decide)
    have hexp := isExtPowerFreeWord_two_plus_iff.mp (hfree _ hw)
    simp only [WordMorphism.expand_cons, WordMorphism.expand_nil, h0, List.nil_append,
      List.append_nil, ← List.append_assoc] at hexp
    exact not_isOverlapFreeWord_four_mul h1 hexp
  have h1_ne : h.mapLetter true ≠ [] := by
    intro h1
    have hw : IsExtPowerFreeWord (ExtReal.plus 2) [false, false, true, false, false] :=
      isExtPowerFreeWord_two_plus_iff.mpr (by decide)
    have hexp := isExtPowerFreeWord_two_plus_iff.mp (hfree _ hw)
    simp only [WordMorphism.expand_cons, WordMorphism.expand_nil, h1, List.nil_append,
      List.append_nil, ← List.append_assoc] at hexp
    exact not_isOverlapFreeWord_four_mul h0_ne hexp
  refine ⟨h0_ne, h1_ne, ?_, ?_⟩
  · intro heq
    obtain ⟨c, u, hc0⟩ := List.exists_cons_of_ne_nil h0_ne
    obtain ⟨d, v, hc1⟩ := List.exists_cons_of_ne_nil h1_ne
    rw [hc0, hc1, List.head?_cons, List.head?_cons, Option.some.injEq] at heq
    subst heq
    have hw : IsExtPowerFreeWord (ExtReal.plus 2) [false, false, true] :=
      isExtPowerFreeWord_two_plus_iff.mpr (by decide)
    have hexp := isExtPowerFreeWord_two_plus_iff.mp (hfree _ hw)
    have hinf : [c] ++ u ++ [c] ++ u ++ [c] <:+: h.expand [false, false, true] := by
      refine ⟨[], v, ?_⟩
      simp [WordMorphism.expand_cons, hc0, hc1, List.append_assoc]
    exact (List.isOverlapFreeWord_iff.mp hexp) _ hinf ⟨c, u, rfl⟩
  · intro heq
    obtain ⟨u, c, hc0⟩ := exists_append_singleton_of_ne_nil h0_ne
    obtain ⟨v, d, hc1⟩ := exists_append_singleton_of_ne_nil h1_ne
    rw [hc0, hc1, List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
      List.getLast?_singleton, Option.some.injEq] at heq
    subst heq
    have hw : IsExtPowerFreeWord (ExtReal.plus 2) [false, true, true] :=
      isExtPowerFreeWord_two_plus_iff.mpr (by decide)
    have hexp := isExtPowerFreeWord_two_plus_iff.mp (hfree _ hw)
    have hinf : [c] ++ v ++ [c] ++ v ++ [c] <:+: h.expand [false, true, true] := by
      refine ⟨u, [], ?_⟩
      simp [WordMorphism.expand_cons, hc0, hc1, List.append_assoc]
    exact (List.isOverlapFreeWord_iff.mp hexp) _ hinf ⟨c, v, rfl⟩

/-- Existential negation of Observation `o:necessary`'s uniformity claim: there exist a
non-integer `α > 1` in `ExtReal` and a non-erasing `α`-free binary morphism that is not
uniform. -/
theorem not_obs_necessary_uniform :
    ∃ (α : ExtReal) (h : WordMorphism Bool),
      ExtReal.ofReal 1 < α ∧ (¬ ∃ n : ℤ, α = ExtReal.ofReal (n : ℝ)) ∧
        IsExtPowerFreeMorphism α h ∧ h.mapLetter false ≠ [] ∧ h.mapLetter true ≠ [] ∧
        ¬ ∃ k : ℕ, IsUniformMorphism k h :=
  ⟨ExtReal.plus 3, morphNonUnif, by simp, three_plus_not_int,
    isExtPowerFreeMorphism_three_plus_morphNonUnif, by simp, by simp, not_isUniform_morphNonUnif⟩

/-- Negated universal form of Observation `o:necessary`'s uniformity claim. -/
theorem not_forall_obs_necessary_uniform :
    ¬ ∀ (α : ExtReal) (h : WordMorphism Bool),
      ExtReal.ofReal 1 < α → (¬ ∃ n : ℤ, α = ExtReal.ofReal (n : ℝ)) →
      IsExtPowerFreeMorphism α h → ∃ k : ℕ, IsUniformMorphism k h := by
  intro H
  obtain ⟨α, h, h1, hni, hpf, _, _, hnu⟩ := not_obs_necessary_uniform
  exact hnu (H α h h1 hni hpf)

/-- Existential negation of Observation `o:necessary`'s distinct-first-letters claim: there
exist a non-integer `α > 1` in `ExtReal` and a `3`-uniform `α`-free binary morphism whose letter
images share the same first letter. -/
theorem not_obs_necessary_distinct_heads :
    ∃ (α : ExtReal) (h : WordMorphism Bool),
      ExtReal.ofReal 1 < α ∧ (¬ ∃ n : ℤ, α = ExtReal.ofReal (n : ℝ)) ∧
        IsExtPowerFreeMorphism α h ∧ (∃ k : ℕ, 1 ≤ k ∧ IsUniformMorphism k h) ∧
        (h.mapLetter false).head? = (h.mapLetter true).head? :=
  ⟨ExtReal.ofReal (7 / 2), morphSameFirst, by norm_num, seven_halves_not_int,
    isExtPowerFreeMorphism_seven_halves_morphSameFirst, ⟨3, by omega, isUniform_morphSameFirst⟩,
    same_first_letter_morphSameFirst⟩

/-- Negated universal form of Observation `o:necessary`'s distinct-first-letters claim even among
uniform non-erasing binary morphisms. -/
theorem not_forall_obs_necessary_distinct_heads :
    ¬ ∀ (α : ExtReal) (h : WordMorphism Bool),
      ExtReal.ofReal 1 < α → (¬ ∃ n : ℤ, α = ExtReal.ofReal (n : ℝ)) →
      IsExtPowerFreeMorphism α h → (∃ k : ℕ, 1 ≤ k ∧ IsUniformMorphism k h) →
      (h.mapLetter false).head? ≠ (h.mapLetter true).head? := by
  intro H
  obtain ⟨α, h, h1, hni, hpf, hu, heq⟩ := not_obs_necessary_distinct_heads
  exact H α h h1 hni hpf hu heq

/-- Counterexample to the `arxiv3.tex:898` formula `h(w) = (h^R(w))^R` (missing inner word
reversal `w^R`): for `h = truncTM 3` (`0 ↦ 011, 1 ↦ 100`) and `w = 01`, `(truncTM 3).expand [0, 1]`
equals `011100` whereas `(((truncTM 3).reverse).expand [0, 1]).reverse` equals `100011`. -/
theorem not_reverse_identity_truncTM_three :
    (truncTM 3).expand [false, true] ≠
      (((truncTM 3).reverse).expand [false, true]).reverse := by
  have h3 : List.infPrefix TauCeti.thueMorse 3 = [false, true, true] := by
    have h := congrArg (List.take 3) ThueMorse.infPrefix_thueMorse_sixteen
    simpa [List.infPrefix_take] using h
  have hL : (truncTM 3).expand [false, true] = [false, true, true, true, false, false] := by
    rw [WordMorphism.expand_cons, WordMorphism.expand_singleton, truncTM_eq_clipTM, clipTM_def,
      List.infSlice_zero_left, clipFactorMorph_false, clipFactorMorph_true, h3]
    rfl
  have hR : (((truncTM 3).reverse).expand [false, true]).reverse =
      [true, false, false, false, true, true] := by
    rw [WordMorphism.expand_cons, WordMorphism.expand_singleton,
      WordMorphism.reverse_mapLetter, WordMorphism.reverse_mapLetter, truncTM_eq_clipTM,
      clipTM_def, List.infSlice_zero_left, clipFactorMorph_false, clipFactorMorph_true, h3]
    rfl
  rw [hL, hR]
  decide

/-- Witness that `truncTM k` is not invariant under morphism reversal (`(truncTM 3).reverse ≠
truncTM 3`), explaining why Section 3.2's reversal-symmetry reduction fails to reduce `0100` to
`0010` or `1000` to `0001`. -/
theorem not_truncTM_reverse_eq : (truncTM 3).reverse ≠ truncTM 3 := by
  have h3 : List.infPrefix TauCeti.thueMorse 3 = [false, true, true] := by
    have h := congrArg (List.take 3) ThueMorse.infPrefix_thueMorse_sixteen
    simpa [List.infPrefix_take] using h
  intro heq
  have h0 := congrArg (fun m ↦ m.mapLetter false) heq
  rw [WordMorphism.reverse_mapLetter, truncTM_eq_clipTM, clipTM_def, List.infSlice_zero_left,
    clipFactorMorph_false, h3] at h0
  revert h0; decide

end SharpRepair

end Papers.arxiv_2310_15064
