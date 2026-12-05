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

public import Papers.arxiv_2310_15064.MuAndKobayashi

/-!
# Characterization of `(7/3)`-Free Binary Morphisms (`t:73free`)

This module formalizes Theorem `t:73free` (`seven_thirds_free_morphisms`) and its uniform-length
corollary (`seven_thirds_uniform_lengths`) from Section 1 of `arxiv3.tex`, using standard Lean
axioms:
1. Restivo–Salemi factorization and uniqueness for `(7/3)`-free binary words
   (`exists_restivoSalemi_factorization_sevenThirds`,
   `restivoSalemi_factorization_unique_sevenThirds`).
2. Infinite `2⁺`-extendible binary words (`IsInfExtendible2Plus`), leading-letter parity
   preservation under `tmMorph`, and concrete `IsInfExtendible2Plus` witnesses built from
   `TauCeti.thueMorse`.
3. Full classification of `α`-free nontrivial binary morphisms for `2⁺ ≤ α ≤ 7/3`
   (`seven_thirds_free_morphisms`) and its `2 ^ n` uniform-length corollary
   (`seven_thirds_uniform_lengths`).
-/

public section

namespace Papers.arxiv_2310_15064

open PaperLib

/-! ### 1. `(7/3)`-Free Restivo–Salemi Factorization and Uniqueness -/

section SevenThirdsRestivoSalemi

private lemma bool_ne_not (b : Bool) : b ≠ !b := by cases b <;> decide

private lemma tmMorph_expand_cons (b : Bool) (x : List Bool) :
    tmMorph.expand (b :: x) = b :: (!b) :: tmMorph.expand x := rfl

private lemma tmMorph_expand_singleton (b : Bool) : tmMorph.expand [b] = [b, !b] := rfl

private lemma length_tmMorph_expand (x : List Bool) : (tmMorph.expand x).length = 2 * x.length :=
  isUniformMorphism_tmMorph.length_expand x

private lemma getElem_tmMorph_expand_even (x : List Bool) {j : ℕ} (hj : j < x.length) :
    (tmMorph.expand x)[2 * j]'(by rw [length_tmMorph_expand]; omega) = x[j] := by
  induction x generalizing j with
  | nil => simp at hj
  | cons b x ih => cases j with
    | zero => rfl
    | succ j => simpa [tmMorph_expand_cons, Nat.mul_succ] using ih (Nat.lt_of_succ_lt_succ hj)

private lemma getElem_tmMorph_expand_odd (x : List Bool) {j : ℕ} (hj : j < x.length) :
    (tmMorph.expand x)[2 * j + 1]'(by rw [length_tmMorph_expand]; omega) = !x[j] := by
  induction x generalizing j with
  | nil => simp at hj
  | cons b x ih => cases j with
    | zero => rfl
    | succ j =>
      simpa [tmMorph_expand_cons, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using
        ih (Nat.lt_of_succ_lt_succ hj)

private lemma getElem?_tmMorph_expand_even (x : List Bool) {j : ℕ} (hj : j < x.length) :
    (tmMorph.expand x)[2 * j]? = some x[j] := by
  rw [List.getElem?_eq_getElem (by rw [length_tmMorph_expand]; omega),
    getElem_tmMorph_expand_even x hj]

private lemma getElem?_tmMorph_expand_odd (x : List Bool) {j : ℕ} (hj : j < x.length) :
    (tmMorph.expand x)[2 * j + 1]? = some (!x[j]) := by
  rw [List.getElem?_eq_getElem (by rw [length_tmMorph_expand]; omega),
    getElem_tmMorph_expand_odd x hj]

private lemma tmMorph_expand_injective : Function.Injective tmMorph.expand := fun x y h ↦
  List.ext_getElem
    (by have := congrArg List.length h; simp only [length_tmMorph_expand] at this; omega)
    fun j hj1 hj2 ↦ Option.some.inj <| (getElem?_tmMorph_expand_even x hj1).symm.trans
      ((congrArg (·[2 * j]?) h).trans (getElem?_tmMorph_expand_even y hj2))

private lemma take_tmMorph_expand_two_mul (x : List Bool) (m : ℕ) :
    (tmMorph.expand x).take (2 * m) = tmMorph.expand (x.take m) := by
  rw [expand_tmMorph_eq, expand_tmMorph_eq, ← List.subst_wordBlock, ← List.subst_wordBlock]
  exact List.take_subst_mul (List.isUniformSubst_wordBlock TauCeti.thueMorseMorphism) x m

private lemma drop_tmMorph_expand_two_mul (x : List Bool) (m : ℕ) :
    (tmMorph.expand x).drop (2 * m) = tmMorph.expand (x.drop m) := by
  rw [expand_tmMorph_eq, expand_tmMorph_eq, ← List.subst_wordBlock, ← List.subst_wordBlock]
  exact List.drop_subst_mul (List.isUniformSubst_wordBlock TauCeti.thueMorseMorphism) x m

private lemma hasBoundedPeriod_tmMorph_expand {u : List Bool} {p : ℕ}
    (hp : List.HasBoundedPeriod u p) : List.HasBoundedPeriod (tmMorph.expand u) (2 * p) := by
  rcases List.hasBoundedPeriod_iff_take_eq_drop.mp hp with ⟨hp1, hpu, htd⟩
  rw [List.hasBoundedPeriod_iff_take_eq_drop]
  refine ⟨by omega, by rw [length_tmMorph_expand]; omega, ?_⟩
  rw [length_tmMorph_expand, show 2 * u.length - 2 * p = 2 * (u.length - p) by omega,
    take_tmMorph_expand_two_mul, drop_tmMorph_expand_two_mul, htd]

/-- If `tmMorph.expand y` is `α`-free, then `y` is `α`-free. -/
theorem isExtPowerFreeWord_of_tmMorph {α : ExtReal} {y : List Bool}
    (h : IsExtPowerFreeWord α (tmMorph.expand y)) : IsExtPowerFreeWord α y := by
  cases α with
  | ofReal r =>
    rw [isExtPowerFreeWord_ofReal_iff, List.isPowerFreeWord_iff_hasBoundedPeriod] at h ⊢
    intro u hu p hp hle
    refine h (tmMorph.expand u) (tmMorph.expand_infix_of_infix hu) (2 * p)
      (hasBoundedPeriod_tmMorph_expand hp) ?_
    rw [length_tmMorph_expand, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hle
  | plus r =>
    rw [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod] at h ⊢
    intro u hu p hp hlt
    refine h (tmMorph.expand u) (tmMorph.expand_infix_of_infix hu) (2 * p)
      (hasBoundedPeriod_tmMorph_expand hp) ?_
    rw [length_tmMorph_expand, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hlt

private lemma not_sevenThirds_of_hasBoundedPeriod {w u : List Bool} {p : ℕ}
    (hw : IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) w) (hu : u <:+: w)
    (hp : List.HasBoundedPeriod u p) (hle : 7 * p ≤ 3 * u.length) : False := by
  rw [isExtPowerFreeWord_ofReal_iff, List.isPowerFreeWord_iff_hasBoundedPeriod] at hw
  refine hw u hu p hp ?_
  rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hp.pos)]
  exact_mod_cast (by omega : 7 * p ≤ u.length * 3)

private lemma not_sevenThirds_triple (a : Bool) :
    ¬ IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) [a, a, a] := fun h ↦
  not_sevenThirds_of_hasBoundedPeriod h (List.infix_refl _)
    (by cases a <;> decide : List.HasBoundedPeriod [a, a, a] 1) (by simp)

private lemma not_sevenThirds_alt_five (c : Bool) :
    ¬ IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) [c, !c, c, !c, c] := fun h ↦
  not_sevenThirds_of_hasBoundedPeriod h (List.infix_refl _)
    (by cases c <;> decide : List.HasBoundedPeriod [c, !c, c, !c, c] 2) (by simp)

private lemma isOverlapFreeWord_of_sevenThirds_length_le_seven {w : List Bool}
    (hw : IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) w) (hlen : w.length ≤ 7) :
    List.IsOverlapFreeWord w := by
  intro u hu hov
  rcases List.isWordOverlap_iff_take_eq_drop.mp hov with ⟨h3, hmod, htd⟩
  set p := u.length / 2
  have hu_len : u.length = 2 * p + 1 := by omega
  have hp_le : p ≤ 3 := by have := hu.length_le; omega
  have hper : List.HasBoundedPeriod u p := by
    rw [List.hasBoundedPeriod_iff_take_eq_drop]
    refine ⟨by omega, by omega, ?_⟩
    rwa [show u.length - p = (u.length + 1) / 2 by omega]
  exact not_sevenThirds_of_hasBoundedPeriod hw hu hper (by omega)

private lemma not_sevenThirds_two_blocks_tail (a d e : Bool) :
    ¬ IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) (tmMorph.expand [d, e] ++ [a, a, !a]) := by
  intro h
  have hlen : (tmMorph.expand [d, e] ++ [a, a, !a]).length ≤ 7 := by simp
  have hov := isOverlapFreeWord_of_sevenThirds_length_le_seven h hlen
  rw [tmMorph_expand_cons, tmMorph_expand_singleton] at hov
  revert hov; cases a <;> cases d <;> cases e <;> decide

private lemma length_le_two_of_mem_restivoSalemiBoundary {u : List Bool}
    (hu : u ∈ List.restivoSalemiBoundary) : u.length ≤ 2 := by
  rcases List.mem_restivoSalemiBoundary.mp hu with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma singleton_mem_restivoSalemiBoundary (b : Bool) :
    [b] ∈ List.restivoSalemiBoundary := by cases b <;> simp

private lemma pair_mem_restivoSalemiBoundary (b : Bool) :
    [b, b] ∈ List.restivoSalemiBoundary := by cases b <;> simp

private lemma odd_mem_restivoSalemiBoundary {u : List Bool}
    (hu : u ∈ List.restivoSalemiBoundary) (hod : u.length % 2 = 1) : ∃ a, u = [a] := by
  rcases List.mem_restivoSalemiBoundary.mp hu with rfl | rfl | rfl | rfl | rfl <;> simp at hod ⊢

private lemma nil_pair_of_mem_restivoSalemiBoundary {u₁ u₂ : List Bool}
    (hu₁ : u₁ ∈ List.restivoSalemiBoundary) (hu₂ : u₂ ∈ List.restivoSalemiBoundary)
    (hpar : u₁.length % 2 = u₂.length % 2) (hne : u₁.length ≠ u₂.length) :
    (u₁ = [] ∧ ∃ a, u₂ = [a, a]) ∨ (u₂ = [] ∧ ∃ a, u₁ = [a, a]) := by
  rcases List.mem_restivoSalemiBoundary.mp hu₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases List.mem_restivoSalemiBoundary.mp hu₂ with rfl | rfl | rfl | rfl | rfl <;>
    simp at hpar hne ⊢

/-- **Restivo–Salemi factorization for `(7/3)`-free binary words (existence)**: every `(7/3)`-free
binary word `w` factors as `u ++ tmMorph.expand y ++ v` with `u, v ∈ List.restivoSalemiBoundary`
and `y` `(7/3)`-free. -/
theorem exists_restivoSalemi_factorization_sevenThirds {w : List Bool}
    (hw : IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) w) :
    ∃ u ∈ List.restivoSalemiBoundary, ∃ v ∈ List.restivoSalemiBoundary, ∃ y : List Bool,
      IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) y ∧ w = u ++ tmMorph.expand y ++ v := by
  let HasRS (z : List Bool) : Prop :=
    ∃ u ∈ List.restivoSalemiBoundary, ∃ v ∈ List.restivoSalemiBoundary, ∃ y : List Bool,
      z = u ++ tmMorph.expand y ++ v
  suffices hraw : HasRS w by
    rcases hraw with ⟨u, hu, v, hv, y, rfl⟩
    exact ⟨u, hu, v, hv, y, isExtPowerFreeWord_of_tmMorph (hw.of_infix ⟨u, v, rfl⟩), rfl⟩
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], by simp, [], by simp, [], by simp⟩
  | append_singleton w c ih =>
    obtain ⟨u, hu, v, hv, y, rfl⟩ := ih (hw.of_infix (List.prefix_append w [c]).isInfix)
    have hsingle : ∀ a : Bool, v = [a] → HasRS ((u ++ tmMorph.expand y ++ [a]) ++ [c]) :=
      fun a _ ↦ by
        by_cases hca : c = a
        · subst hca
          exact ⟨u, hu, [c, c], pair_mem_restivoSalemiBoundary c, y, by simp [List.append_assoc]⟩
        · obtain rfl : c = !a := by cases a <;> cases c <;> first | exact absurd rfl hca | rfl
          exact ⟨u, hu, [], by simp, y ++ [a], by simp [List.append_assoc]⟩
    have hpair : ∀ a : Bool, v = [a, a] →
        HasRS ((u ++ tmMorph.expand y ++ [a, a]) ++ [c]) := by
      intro a hv_eq; subst hv_eq
      by_cases hca : c = a
      · subst hca
        exact False.elim (not_sevenThirds_triple c
          (hw.of_infix ⟨u ++ tmMorph.expand y, [], by simp [List.append_assoc]⟩))
      · obtain rfl : c = !a := by cases a <;> cases c <;> first | exact absurd rfl hca | rfl
        have hw' : IsExtPowerFreeWord (ExtReal.ofReal (7 / 3))
            (u ++ tmMorph.expand y ++ [a, a, !a]) := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw
        have hshort : y.length ≤ 1 → HasRS ((u ++ tmMorph.expand y ++ [a, a]) ++ [!a]) := by
          intro hylen
          have hlen7 : (u ++ tmMorph.expand y ++ [a, a, !a]).length ≤ 7 := by
            have := length_le_two_of_mem_restivoSalemiBoundary hu
            simp only [List.length_append, length_tmMorph_expand, List.length_cons,
              List.length_nil]
            omega
          obtain ⟨u', hu', v', hv', y', _, heq⟩ := List.exists_restivoSalemi_factorization
            (isOverlapFreeWord_of_sevenThirds_length_le_seven hw' hlen7)
          exact ⟨u', hu', v', hv', y', by
            simpa only [expand_tmMorph_eq, List.append_assoc, List.cons_append,
              List.nil_append] using heq⟩
        induction y using List.reverseRecOn with
        | nil => exact hshort (by simp)
        | append_singleton y₁ e _ => induction y₁ using List.reverseRecOn with
          | nil => exact hshort (by simp)
          | append_singleton y₀ d _ =>
            have hinf : tmMorph.expand [d, e] ++ [a, a, !a] <:+:
                u ++ tmMorph.expand (y₀ ++ [d] ++ [e]) ++ [a, a, !a] :=
              ⟨u ++ tmMorph.expand y₀, [], by
                simp only [WordMorphism.expand_append, WordMorphism.expand_cons,
                  List.cons_append, List.nil_append, List.append_nil, List.append_assoc]⟩
            exact False.elim (not_sevenThirds_two_blocks_tail a d e (hw'.of_infix hinf))
    rcases List.mem_restivoSalemiBoundary.mp hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨u, hu, [c], singleton_mem_restivoSalemiBoundary c, y, by rw [List.append_nil]⟩
    · exact hsingle false rfl
    · exact hsingle true rfl
    · exact hpair false rfl
    · exact hpair true rfl

private lemma getElem?_mid_tmMorph_expand (u y v : List Bool) {j : ℕ} (hj : j < 2 * y.length) :
    (u ++ tmMorph.expand y ++ v)[u.length + j]? = (tmMorph.expand y)[j]? := by
  have h1 : u.length + j < (u ++ tmMorph.expand y).length := by
    rw [List.length_append, length_tmMorph_expand]; omega
  rw [List.getElem?_append_left h1, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

private lemma getElem?_mid_block_tmMorph (u y v : List Bool) {k : ℕ} (hk : k < y.length) :
    (u ++ tmMorph.expand y ++ v)[u.length + 2 * k]? = some y[k] ∧
      (u ++ tmMorph.expand y ++ v)[u.length + (2 * k + 1)]? = some (!y[k]) :=
  ⟨(getElem?_mid_tmMorph_expand u y v (by omega)).trans (getElem?_tmMorph_expand_even y hk),
   (getElem?_mid_tmMorph_expand u y v (by omega)).trans (getElem?_tmMorph_expand_odd y hk)⟩

private lemma false_of_even_and_odd_restivoSalemi_sevenThirds
    {w u₁ v₁ y₁ v₂ y₂ : List Bool} {b : Bool}
    (hw : IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) w) (hlen : 7 ≤ w.length)
    (hu₁ : u₁ ∈ List.restivoSalemiBoundary) (hu₁_even : u₁.length % 2 = 0)
    (hv₁ : v₁ ∈ List.restivoSalemiBoundary) (hv₂ : v₂ ∈ List.restivoSalemiBoundary)
    (h₁ : w = u₁ ++ tmMorph.expand y₁ ++ v₁)
    (h₂ : w = [b] ++ tmMorph.expand y₂ ++ v₂) : False := by
  have := length_le_two_of_mem_restivoSalemiBoundary hv₁
  have := length_le_two_of_mem_restivoSalemiBoundary hv₂
  have := length_le_two_of_mem_restivoSalemiBoundary hu₁
  have hleft₁ : 6 ≤ u₁.length + 2 * y₁.length := by
    have := congrArg List.length h₁
    simp only [List.length_append, length_tmMorph_expand] at this; omega
  have hy₂_ge : 2 ≤ y₂.length := by
    have := congrArg List.length h₂
    simp only [List.length_append, List.length_singleton, length_tmMorph_expand] at this; omega
  set q := 1 - u₁.length / 2
  have hq : u₁.length + 2 * q = 2 ∧ q + 1 < y₁.length := by omega
  obtain ⟨b10, b11⟩ := getElem?_mid_block_tmMorph [b] y₂ v₂ (k := 0) (by omega)
  obtain ⟨b20, b21⟩ := getElem?_mid_block_tmMorph [b] y₂ v₂ (k := 1) (by omega)
  obtain ⟨a10, a11⟩ := getElem?_mid_block_tmMorph u₁ y₁ v₁ (k := q) (by omega)
  obtain ⟨a20, a21⟩ := getElem?_mid_block_tmMorph u₁ y₁ v₁ (k := q + 1) (by omega)
  rw [← h₂] at b10 b11 b20 b21; rw [← h₁] at a10 a11 a20 a21
  have hy₁q : y₁[q]'(by omega) = !y₂[0]'(by omega) :=
    Option.some.inj ((by simpa [hq.1] using a10 : w[2]? = _).symm.trans b11)
  have g3 : w[3]? = some (y₂[0]'(by omega)) := by
    simpa [show u₁.length + (2 * q + 1) = 3 by omega, hy₁q] using a11
  have hy₂1 : y₂[1]'(by omega) = y₂[0]'(by omega) :=
    Option.some.inj ((by simpa using b20 : w[3]? = _).symm.trans g3)
  have g4 : w[4]? = some (!y₂[0]'(by omega)) := by simpa [hy₂1] using b21
  have hy₁q1 : y₁[q + 1]'(by omega) = !y₂[0]'(by omega) :=
    Option.some.inj ((by simpa [show u₁.length + 2 * (q + 1) = 4 by omega] using a20 :
      w[4]? = _).symm.trans g4)
  have g5 : w[5]? = some (y₂[0]'(by omega)) := by
    simpa [show u₁.length + (2 * (q + 1) + 1) = 5 by omega, hy₁q1] using a21
  set c := y₂[0]'(by omega)
  have hsub : (w.drop 1).take 5 = [c, !c, c, !c, c] := by
    refine List.ext_getElem
      (by simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega)
      fun i hi₁ _ ↦ ?_
    have hi5 : i < 5 := by simp only [List.length_take, List.length_drop] at hi₁; omega
    have hget : ((w.drop 1).take 5)[i]'hi₁ = w[1 + i]'(by omega) := by
      simp [List.getElem_take, Nat.add_comm]
    rw [hget]
    have hopt : w[1 + i]? = some ([c, !c, c, !c, c][i]'(by simp; omega)) := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
      exacts [b10, b11, g3, g4, g5]
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega : 1 + i < w.length)).symm.trans hopt)
  have hinf : [c, !c, c, !c, c] <:+: w := by
    rw [← hsub]
    exact ((List.take_prefix 5 (w.drop 1)).isInfix).trans (List.drop_suffix 1 w).isInfix
  exact not_sevenThirds_alt_five c (hw.of_infix hinf)

/-- **Restivo–Salemi factorization for `(7/3)`-free binary words (uniqueness for length `≥ 7`)**:
the decomposition `w = u ++ tmMorph.expand y ++ v` with `u, v ∈ List.restivoSalemiBoundary` is
unique. -/
theorem restivoSalemi_factorization_unique_sevenThirds {w u₁ v₁ y₁ u₂ v₂ y₂ : List Bool}
    (hw : IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) w) (hlen : 7 ≤ w.length)
    (hu₁ : u₁ ∈ List.restivoSalemiBoundary) (hv₁ : v₁ ∈ List.restivoSalemiBoundary)
    (hu₂ : u₂ ∈ List.restivoSalemiBoundary) (hv₂ : v₂ ∈ List.restivoSalemiBoundary)
    (h₁ : w = u₁ ++ tmMorph.expand y₁ ++ v₁) (h₂ : w = u₂ ++ tmMorph.expand y₂ ++ v₂) :
    u₁ = u₂ ∧ y₁ = y₂ ∧ v₁ = v₂ := by
  have hpar_u : u₁.length % 2 = u₂.length % 2 := by
    by_contra hne
    rcases Nat.mod_two_eq_zero_or_one u₁.length with he1 | ho1
    · obtain ⟨b, rfl⟩ := odd_mem_restivoSalemiBoundary hu₂ (by omega)
      exact false_of_even_and_odd_restivoSalemi_sevenThirds hw hlen hu₁ he1 hv₁ hv₂ h₁ h₂
    · obtain ⟨b, rfl⟩ := odd_mem_restivoSalemiBoundary hu₁ ho1
      exact false_of_even_and_odd_restivoSalemi_sevenThirds hw hlen hu₂ (by omega) hv₂ hv₁ h₂ h₁
  have hno_nil_aa : ∀ (v' y' tail : List Bool) (a : Bool),
      v' ∈ List.restivoSalemiBoundary →
      w = [] ++ tmMorph.expand y' ++ v' → w = [a, a] ++ tail → False :=
      fun v' y' tail a hv' hw_nil hw_aa ↦ by
    have := length_le_two_of_mem_restivoSalemiBoundary hv'
    have hy'_pos : 1 ≤ y'.length := by
      have := congrArg List.length hw_nil
      simp only [List.nil_append, List.length_append, length_tmMorph_expand] at this; omega
    obtain ⟨g0, g1⟩ := getElem?_mid_block_tmMorph [] y' v' (k := 0) hy'_pos
    rw [← hw_nil] at g0 g1
    have heq0 : y'[0]'hy'_pos = a := Option.some.inj (g0.symm.trans (by rw [hw_aa]; rfl))
    have heq1 : (!y'[0]'hy'_pos) = a := Option.some.inj (g1.symm.trans (by rw [hw_aa]; rfl))
    rw [heq0] at heq1; exact bool_ne_not a heq1.symm
  have hu_len_eq : u₁.length = u₂.length := by
    by_contra hne
    rcases nil_pair_of_mem_restivoSalemiBoundary hu₁ hu₂ hpar_u hne with
      ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩
    exacts [hno_nil_aa v₁ y₁ _ a hv₁ h₁ (by rw [h₂, List.append_assoc]),
      hno_nil_aa v₂ y₂ _ a hv₂ h₂ (by rw [h₁, List.append_assoc])]
  obtain ⟨rfl, htail⟩ :=
    List.append_inj (by simpa only [List.append_assoc] using h₁.symm.trans h₂) hu_len_eq
  have hv_par : v₁.length % 2 = v₂.length % 2 := by
    have := congrArg List.length htail
    simp only [List.length_append, length_tmMorph_expand] at this; omega
  have hv_len_eq : v₁.length = v₂.length := by
    by_contra hne
    have hno_aa : ∀ (z₁ z₂ : List Bool) (a : Bool),
        tmMorph.expand z₁ = tmMorph.expand z₂ ++ [a, a] → False := by
      intro z₁ z₂ a hz; induction z₁ using List.reverseRecOn with
      | nil => simp at hz
      | append_singleton z₁' c _ =>
        rw [WordMorphism.expand_append, tmMorph_expand_singleton] at hz
        obtain ⟨_, hblock⟩ := List.append_inj' hz rfl
        injection hblock with hc1 hc2; injection hc2 with hc2' _
        rw [hc1] at hc2'; exact bool_ne_not a hc2'.symm
    rcases nil_pair_of_mem_restivoSalemiBoundary hv₁ hv₂ hv_par hne with
      ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩
    exacts [hno_aa y₁ y₂ a (by simpa using htail), hno_aa y₂ y₁ a (by simpa using htail.symm)]
  obtain ⟨hμ_eq, rfl⟩ := List.append_inj' htail hv_len_eq
  exact ⟨rfl, tmMorph_expand_injective hμ_eq, rfl⟩

end SevenThirdsRestivoSalemi

/-! ### 2. Infinite `2⁺`-Extendible Binary Words (`IsInfExtendible2Plus`) -/

section InfExtendible2Plus

/-- A finite binary word `w` is infinitely `2⁺`-extendible (`IsInfExtendible2Plus w`) if it occurs
as a factor of some infinite `2⁺`-free binary word `x : ℕ → Bool`. -/
@[expose] def IsInfExtendible2Plus (w : List Bool) : Prop :=
  ∃ x : ℕ → Bool, InfiniteWord.IsStrictPowerFreeInf 2 x ∧ List.IsFactorOfInf w x

lemma isInfExtendible2Plus_def (w : List Bool) :
    IsInfExtendible2Plus w =
      ∃ x : ℕ → Bool, InfiniteWord.IsStrictPowerFreeInf 2 x ∧ List.IsFactorOfInf w x := rfl

@[simp] lemma isInfExtendible2Plus_iff {w : List Bool} :
    IsInfExtendible2Plus w ↔
      ∃ x : ℕ → Bool, InfiniteWord.IsStrictPowerFreeInf 2 x ∧ List.IsFactorOfInf w x := Iff.rfl

private lemma IsInfExtendible2Plus.of_infix {u w : List Bool} (h : u <:+: w)
    (hw : IsInfExtendible2Plus w) : IsInfExtendible2Plus u := by
  rcases hw with ⟨x, hx, hfac⟩; exact ⟨x, hx, hfac.of_infix h⟩

private lemma IsInfExtendible2Plus.isExtPowerFreeWord {α : ExtReal}
    (hlo : ExtReal.plus 2 ≤ α) {w : List Bool} (hw : IsInfExtendible2Plus w) :
    IsExtPowerFreeWord α w := by
  rcases hw with ⟨x, hx, hfac⟩
  exact (isExtPowerFreeWord_two_plus_iff.mpr
    (List.isStrictPowerFreeWord_two_iff_isOverlapFreeWord.mp (hx w hfac))).mono hlo

private lemma IsInfExtendible2Plus.bitCompl {w : List Bool} (hw : IsInfExtendible2Plus w) :
    IsInfExtendible2Plus w.bitCompl := by
  rcases hw with ⟨x, hx, hfac⟩
  refine ⟨(! ·) ∘ x, ?_, by simpa [List.bitCompl_def] using hfac.map_comp (! ·)⟩
  rw [InfiniteWord.isStrictPowerFreeInf_iff_forall_infPrefix]
  intro n
  rw [List.infPrefix_comp, List.isStrictPowerFreeWord_two_iff_isOverlapFreeWord,
    ← List.bitCompl_def, List.isOverlapFreeWord_bitCompl_iff,
    ← List.isStrictPowerFreeWord_two_iff_isOverlapFreeWord]
  exact hx _ (List.isFactorOfInf_infPrefix x n)

private lemma IsInfExtendible2Plus.exists_append_singleton {w : List Bool}
    (hw : IsInfExtendible2Plus w) : ∃ c : Bool, IsInfExtendible2Plus (w ++ [c]) := by
  rcases hw with ⟨x, hx, hfac⟩
  obtain ⟨i, hi⟩ := List.isFactorOfInf_iff.mp hfac
  refine ⟨x (i + w.length), x, hx, List.isFactorOfInf_iff.mpr ⟨i, ?_⟩⟩
  rw [List.length_append, List.length_singleton, List.infSlice_succ, hi]

/-- Every factor of `TauCeti.thueMorse` satisfies `IsInfExtendible2Plus`. -/
theorem isInfExtendible2Plus_of_isFactorOfInf_thueMorse {w : List Bool}
    (hw : List.IsFactorOfInf w TauCeti.thueMorse) : IsInfExtendible2Plus w :=
  ⟨TauCeti.thueMorse, InfiniteWord.isStrictPowerFreeInf_two_thueMorse, hw⟩

private lemma not_isOverlapFreeWord_iff_exists_index {α : Type*} {z : List α} :
    ¬ List.IsOverlapFreeWord z ↔
      ∃ (s L : ℕ) (_ : 1 ≤ L) (_ : s + 2 * L < z.length),
        ∀ (r : ℕ) (_ : r ≤ L), z[s + r]? = z[s + L + r]? := by
  refine ⟨fun hz ↦ ?_, fun ⟨s, L, hL, hbound, heq⟩ hz ↦ ?_⟩
  · rw [List.isOverlapFreeWord_iff] at hz; push Not at hz
    rcases hz with ⟨u, ⟨p, q, hpq⟩, hov⟩
    rcases List.isWordOverlap_iff_take_eq_drop.mp hov with ⟨h3, hmod, htd⟩
    set L := u.length / 2; have hu_len : u.length = 2 * L + 1 := by omega
    have hbound : p.length + 2 * L < z.length := by
      have := congrArg List.length hpq; simp only [List.length_append] at this; omega
    refine ⟨p.length, L, by omega, hbound, fun r hr ↦ ?_⟩
    have hget : ∀ (k : ℕ) (hk : k < u.length), z[p.length + k]? = some u[k] := fun k hk ↦ by
      rw [List.getElem?_eq_getElem (by omega)]; subst hpq
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
    have hur : u[r]'(by omega) = u[L + r]'(by omega) := by
      have hr_take := congrArg (·[r]?) htd
      rw [show (u.length + 1) / 2 = L + 1 by omega, List.getElem?_take_of_lt (by omega),
        List.getElem?_drop, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega)] at hr_take
      exact Option.some.inj hr_take
    rw [hget r (by omega), show p.length + L + r = p.length + (L + r) by omega,
      hget (L + r) (by omega), hur]
  · let u := (z.drop s).take (2 * L + 1)
    have hu_len : u.length = 2 * L + 1 := by
      simp only [u, List.length_take, List.length_drop]; omega
    refine hz u ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
      (List.isWordOverlap_iff_take_eq_drop.mpr ⟨by omega, by omega, ?_⟩)
    rw [show (u.length + 1) / 2 = L + 1 by omega, show u.length / 2 = L by omega]
    refine List.ext_getElem (by simp only [List.length_take, List.length_drop, hu_len]; omega)
      fun r hr₁ _ ↦ ?_
    have hrL : r ≤ L := by simp only [List.length_take, hu_len] at hr₁; omega
    simp only [u, List.getElem_take, List.getElem_drop]
    have he := heq r hrL
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at he
    simpa only [Nat.add_assoc] using Option.some.inj he

private lemma getElem?_cons_not_tmMorph_even (a : Bool) (x : List Bool) {m : ℕ}
    (hm : m < x.length) : ((!a) :: tmMorph.expand x)[2 * m + 1]? = some x[m] := by
  simpa using getElem?_tmMorph_expand_even x hm

private lemma getElem?_cons_not_tmMorph_odd (a : Bool) (x : List Bool) {m : ℕ}
    (hm : m < x.length) : ((!a) :: tmMorph.expand x)[2 * m + 2]? = some (!x[m]) := by
  simpa using getElem?_tmMorph_expand_odd x hm

/-- Leading-letter overlap-freeness equivalence under `tmMorph.expand`:
`(!a) :: tmMorph.expand x` is overlap-free iff `a :: x` is overlap-free. -/
theorem isOverlapFreeWord_cons_not_tmMorph_iff {a : Bool} {x : List Bool} :
    List.IsOverlapFreeWord ((!a) :: tmMorph.expand x) ↔ List.IsOverlapFreeWord (a :: x) := by
  constructor
  · intro h
    rw [expand_tmMorph_eq] at h
    exact List.isOverlapFreeWord_cons_of_cons_not_expandWord_thueMorseMorphism h
  · contrapose; intro hnot
    obtain ⟨s, L, hL, hbound, heq⟩ := not_isOverlapFreeWord_iff_exists_index.mp hnot
    have hw_len : ((!a) :: tmMorph.expand x).length = 2 * x.length + 1 := by
      simp [length_tmMorph_expand]
    by_cases hs0 : s = 0
    · subst hs0
      rcases Nat.mod_two_eq_zero_or_one L with hLeven | hLodd
      · set k := L / 2; have hk1 : 1 ≤ k := by omega
        have hkx : 2 * k ≤ x.length := by omega
        refine not_isOverlapFreeWord_iff_exists_index.mpr
          ⟨0, k, hk1, by simp; omega, fun r hr ↦ ?_⟩
        rcases eq_or_ne r 0 with rfl | hr0
        · have h0 := heq 0 (by omega)
          rw [show 0 + 0 = 0 by omega, show 0 + L + 0 = 2 * (k - 1) + 2 by omega,
            getElem?_cons_not_tmMorph_odd a x (by omega)] at h0
          have hak : a = x[k - 1]'(by omega) := Bool.not_inj (Option.some.inj h0)
          rw [show 0 + 0 = 0 by rfl, show 0 + k = (k - 1) + 1 by omega,
            List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.getElem?_eq_getElem (by omega : k - 1 < x.length), hak]
        · rcases eq_or_lt_of_le hr with rfl | hrlt
          · have hL' := heq (2 * k) (by omega)
            rw [show 0 + 2 * k = 2 * (k - 1) + 2 by omega,
              show 0 + L + 2 * k = 2 * (2 * k - 1) + 2 by omega,
              getElem?_cons_not_tmMorph_odd a x (by omega),
              getElem?_cons_not_tmMorph_odd a x (by omega)] at hL'
            have heqx := Bool.not_inj (Option.some.inj hL')
            rw [show 0 + k + k = (2 * k - 1) + 1 by omega, show 0 + k = (k - 1) + 1 by omega,
              List.getElem?_cons_succ, List.getElem?_cons_succ,
              List.getElem?_eq_getElem (by omega : k - 1 < x.length),
              List.getElem?_eq_getElem (by omega : 2 * k - 1 < x.length), heqx]
          · have h2r := heq (2 * r - 1) (by omega)
            rw [show 0 + (2 * r - 1) = 2 * (r - 1) + 1 by omega,
              show 0 + L + (2 * r - 1) = 2 * (r + k - 1) + 1 by omega,
              getElem?_cons_not_tmMorph_even a x (by omega),
              getElem?_cons_not_tmMorph_even a x (by omega)] at h2r
            have heqx := Option.some.inj h2r
            rw [show 0 + r = (r - 1) + 1 by omega, show 0 + k + r = (r + k - 1) + 1 by omega,
              List.getElem?_cons_succ, List.getElem?_cons_succ,
              List.getElem?_eq_getElem (by omega : r - 1 < x.length),
              List.getElem?_eq_getElem (by omega : r + k - 1 < x.length), heqx]
      · by_cases hL1 : L = 1
        · subst hL1
          have hx0 : 0 < x.length := by omega
          have h12 := heq 1 (by omega)
          rw [show 0 + 1 = 2 * 0 + 1 by omega, show 0 + 1 + 1 = 2 * 0 + 2 by omega,
            getElem?_cons_not_tmMorph_even a x hx0,
            getElem?_cons_not_tmMorph_odd a x hx0] at h12
          exact absurd (Option.some.inj h12) (bool_ne_not _)
        · set k := L / 2; have hk1 : 1 ≤ k := by omega
          have hxbound : 2 * k + 1 ≤ x.length := by omega
          have h1 := heq 1 (by omega); have h2 := heq 2 (by omega)
          have h2k := heq (2 * k) (by omega); have h2k1 := heq (2 * k + 1) (by omega)
          rw [show 0 + 1 = 2 * 0 + 1 by omega, show 0 + L + 1 = 2 * k + 2 by omega,
            getElem?_cons_not_tmMorph_even a x (by omega),
            getElem?_cons_not_tmMorph_odd a x (by omega)] at h1
          rw [show 0 + 2 = 2 * 0 + 2 by omega, show 0 + L + 2 = 2 * (k + 1) + 1 by omega,
            getElem?_cons_not_tmMorph_odd a x (by omega),
            getElem?_cons_not_tmMorph_even a x (by omega)] at h2
          rw [show 0 + 2 * k = 2 * (k - 1) + 2 by omega,
            show 0 + L + 2 * k = 2 * (2 * k) + 1 by omega,
            getElem?_cons_not_tmMorph_odd a x (by omega),
            getElem?_cons_not_tmMorph_even a x (by omega)] at h2k
          rw [show 0 + (2 * k + 1) = 2 * k + 1 by omega,
            show 0 + L + (2 * k + 1) = 2 * (2 * k) + 2 by omega,
            getElem?_cons_not_tmMorph_even a x (by omega),
            getElem?_cons_not_tmMorph_odd a x (by omega)] at h2k1
          have hx_k1 : x[k - 1]'(by omega) = x[k]'(by omega) := by
            have h2k' := Option.some.inj h2k
            rw [← Bool.not_not (x[2 * k]'(by omega)), ← Option.some.inj h2k1] at h2k'
            exact Bool.not_inj h2k'
          have hx_kk1 : x[k]'(by omega) = x[k + 1]'(by omega) := by
            have := Option.some.inj h2; rw [Option.some.inj h1, Bool.not_not] at this; exact this
          refine not_isOverlapFreeWord_iff_exists_index.mpr
            ⟨k, 1, le_rfl, by simp; omega, fun r hr ↦ ?_⟩
          rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
          · rw [Nat.add_zero, show k = (k - 1) + 1 by omega, List.getElem?_cons_succ,
              List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega : k - 1 < x.length),
              List.getElem?_eq_getElem (by omega : (k - 1) + 1 < x.length)]
            congr 1; simp only [show (k - 1) + 1 = k by omega]; exact hx_k1
          · rw [List.getElem?_cons_succ, show k + 1 + 1 = (k + 1) + 1 by omega,
              List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega : k < x.length),
              List.getElem?_eq_getElem (by omega : k + 1 < x.length), hx_kk1]
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hx_not : ¬ List.IsOverlapFreeWord (tmMorph.expand x) := by
        refine not_isOverlapFreeWord_iff_exists_index.mpr
          ⟨s - 1, L, hL, by rw [length_tmMorph_expand]; omega, fun r hr ↦ ?_⟩
        have h' := heq r hr
        rw [show s + r = (s - 1 + r) + 1 by omega,
          show s + L + r = (s - 1 + L + r) + 1 by omega] at h'
        simpa using h'
      rw [expand_tmMorph_eq, List.isOverlapFreeWord_expandWord_thueMorseMorphism_iff] at hx_not
      exact fun hax ↦ hx_not (hax.of_suffix (List.suffix_cons a x))

private def consInf (a : Bool) (x : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ if n = 0 then a else x (n - 1)

private def tmInf (x : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ if n % 2 = 0 then x (n / 2) else !(x (n / 2))

private lemma tmInf_two_mul (x : ℕ → Bool) (k : ℕ) : tmInf x (2 * k) = x k := by simp [tmInf]

private lemma tmInf_two_mul_add_one (x : ℕ → Bool) (k : ℕ) : tmInf x (2 * k + 1) = !(x k) := by
  simp [tmInf, Nat.add_mod, show (2 * k + 1) / 2 = k by omega]

private lemma infPrefix_consInf (a : Bool) (x : ℕ → Bool) (n : ℕ) :
    List.infPrefix (consInf a x) (n + 1) = a :: List.infPrefix x n := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  cases i with
  | zero => simp [consInf]
  | succ j => simp [consInf, List.getElem_infPrefix]

private lemma infPrefix_tmInf_two_mul (x : ℕ → Bool) (m : ℕ) :
    List.infPrefix (tmInf x) (2 * m) = tmMorph.expand (List.infPrefix x m) := by
  refine List.ext_getElem (by simp [length_tmMorph_expand]) fun i hi₁ hi₂ ↦ ?_
  have hi2m : i < 2 * m := by simpa using hi₁
  rw [List.getElem_infPrefix]
  rcases Nat.mod_two_eq_zero_or_one i with hev | hod
  · have hj : i / 2 < (List.infPrefix x m).length := by simp; omega
    have h1 := getElem?_tmMorph_expand_even (List.infPrefix x m) hj
    rw [show 2 * (i / 2) = i by omega, List.getElem?_eq_getElem hi₂,
      List.getElem_infPrefix] at h1
    have htm : tmInf x i = x (i / 2) := by
      conv_lhs => rw [show i = 2 * (i / 2) by omega, tmInf_two_mul]
    exact htm.trans (Option.some.inj h1).symm
  · have hj : i / 2 < (List.infPrefix x m).length := by simp; omega
    have h1 := getElem?_tmMorph_expand_odd (List.infPrefix x m) hj
    rw [show 2 * (i / 2) + 1 = i by omega, List.getElem?_eq_getElem hi₂,
      List.getElem_infPrefix] at h1
    have htm : tmInf x i = !(x (i / 2)) := by
      conv_lhs => rw [show i = 2 * (i / 2) + 1 by omega, tmInf_two_mul_add_one]
    exact htm.trans (Option.some.inj h1).symm

private lemma isStrictPowerFreeInf_cons_tmInf (a : Bool) (x : ℕ → Bool) :
    InfiniteWord.IsStrictPowerFreeInf 2 (consInf (!a) (tmInf x)) ↔
      InfiniteWord.IsStrictPowerFreeInf 2 (consInf a x) := by
  simp only [InfiniteWord.isStrictPowerFreeInf_iff_forall_infPrefix,
    List.isStrictPowerFreeWord_two_iff_isOverlapFreeWord]
  constructor
  · intro h n
    cases n with
    | zero => exact List.isOverlapFreeWord_nil
    | succ m =>
      rw [infPrefix_consInf, ← isOverlapFreeWord_cons_not_tmMorph_iff,
        ← infPrefix_tmInf_two_mul, ← infPrefix_consInf]
      exact h (2 * m + 1)
  · intro h n
    have hpref : List.infPrefix (consInf (!a) (tmInf x)) n <+:
        List.infPrefix (consInf (!a) (tmInf x)) (2 * n + 1) :=
      List.infPrefix_prefix_of_le (by omega)
    refine List.IsOverlapFreeWord.of_prefix ?_ hpref
    rw [infPrefix_consInf, infPrefix_tmInf_two_mul, isOverlapFreeWord_cons_not_tmMorph_iff,
      ← infPrefix_consInf]
    exact h (n + 1)

private lemma isStrictPowerFreeInf_cons_cons_tmInf {a : Bool} {x : ℕ → Bool}
    (hx : InfiniteWord.IsStrictPowerFreeInf 2 (consInf a (tmInf x)))
    (h0 : x 0 = !a) (h2 : x 2 = !a) :
    InfiniteWord.IsStrictPowerFreeInf 2 (consInf a (consInf a (tmInf x))) := by
  rw [InfiniteWord.isStrictPowerFreeInf_iff_forall_infPrefix]
  intro n
  rw [List.isStrictPowerFreeWord_two_iff_isOverlapFreeWord]
  set m := max n 3
  have hpref : List.infPrefix (consInf a (consInf a (tmInf x))) n <+:
      List.infPrefix (consInf a (consInf a (tmInf x))) (2 * m + 2) :=
    List.infPrefix_prefix_of_le (by omega)
  refine List.IsOverlapFreeWord.of_prefix ?_ hpref
  rw [infPrefix_consInf, infPrefix_consInf, infPrefix_tmInf_two_mul]
  set px := List.infPrefix x m
  set W := a :: a :: tmMorph.expand px
  have htail_ovf : List.IsOverlapFreeWord (a :: tmMorph.expand px) := by
    rw [← infPrefix_tmInf_two_mul, ← infPrefix_consInf,
      ← List.isStrictPowerFreeWord_two_iff_isOverlapFreeWord]
    exact hx _ (List.isFactorOfInf_infPrefix _ _)
  have hpx_ovf : List.IsOverlapFreeWord px := by
    rw [← List.isOverlapFreeWord_expandWord_thueMorseMorphism_iff, ← expand_tmMorph_eq]
    exact htail_ovf.of_suffix (List.suffix_cons a _)
  by_contra hnot
  obtain ⟨s, L, hL, hbound, heq⟩ := not_isOverlapFreeWord_iff_exists_index.mp hnot
  have hW_len : W.length = 2 * m + 2 := by
    simp [W, length_tmMorph_expand, px]
  have hw_even : ∀ (j : ℕ), j < m → W[2 * j + 2]? = some (x j) := fun j hj ↦ by
    have hj' : j < px.length := by simp [px, hj]
    simpa [W, px, List.getElem_infPrefix] using getElem?_tmMorph_expand_even px hj'
  have hw_odd : ∀ (j : ℕ), j < m → W[2 * j + 3]? = some (!(x j)) := fun j hj ↦ by
    have hj' : j < px.length := by simp [px, hj]
    simpa [W, px, List.getElem_infPrefix] using getElem?_tmMorph_expand_odd px hj'
  by_cases hs0 : s = 0
  · subst hs0
    have hm3 : 3 ≤ m := le_max_right n 3
    by_cases hL1 : L = 1
    · subst hL1
      have h12 := heq 1 (by omega)
      rw [show 0 + 1 = 1 by omega, show 0 + 1 + 1 = 2 * 0 + 2 by omega,
        hw_even 0 (by omega)] at h12
      exact bool_ne_not a (by simpa [h0] using Option.some.inj h12)
    · by_cases hL2 : L = 2
      · subst hL2
        have h02 := heq 0 (by omega)
        rw [show 0 + 0 = 0 by omega, show 0 + 2 + 0 = 2 * 0 + 2 by omega,
          hw_even 0 (by omega)] at h02
        exact bool_ne_not a (by simpa [h0] using Option.some.inj h02)
      · by_cases hL3 : L = 3
        · subst hL3
          have h36 := heq 3 (by omega)
          rw [show 0 + 3 = 2 * 0 + 3 by omega, show 0 + 3 + 3 = 2 * 2 + 2 by omega,
            hw_odd 0 (by omega), hw_even 2 (by omega)] at h36
          exact bool_ne_not a (by simpa [h0, h2] using Option.some.inj h36)
        · rcases Nat.mod_two_eq_zero_or_one L with hLeven | hLodd
          · set k := L / 2; have hk2 : 2 ≤ k := by omega
            have hkm : k - 1 < m := by omega
            have h0k := heq 0 (by omega); have h1k := heq 1 (by omega)
            rw [show 0 + 0 = 0 by omega, show 0 + L + 0 = 2 * (k - 1) + 2 by omega,
              hw_even (k - 1) hkm] at h0k
            rw [show 0 + 1 = 1 by omega, show 0 + L + 1 = 2 * (k - 1) + 3 by omega,
              hw_odd (k - 1) hkm] at h1k
            have ha1 := Option.some.inj h0k
            have ha2 := Option.some.inj h1k
            rw [← ha1] at ha2
            exact bool_ne_not a ha2
          · set k := L / 2; have hk2 : 2 ≤ k := by omega
            have hk2m : k + 2 < m := by omega
            have he2 := heq 2 (by omega); have he3 := heq 3 (by omega)
            have he4 := heq 4 (by omega); have he5 := heq 5 (by omega)
            rw [show 0 + 2 = 2 * 0 + 2 by omega, show 0 + L + 2 = 2 * k + 3 by omega,
              hw_even 0 (by omega), hw_odd k (by omega)] at he2
            rw [show 0 + 3 = 2 * 0 + 3 by omega, show 0 + L + 3 = 2 * (k + 1) + 2 by omega,
              hw_odd 0 (by omega), hw_even (k + 1) (by omega)] at he3
            rw [show 0 + 4 = 2 * 1 + 2 by omega, show 0 + L + 4 = 2 * (k + 1) + 3 by omega,
              hw_even 1 (by omega), hw_odd (k + 1) (by omega)] at he4
            rw [show 0 + 5 = 2 * 1 + 3 by omega, show 0 + L + 5 = 2 * (k + 2) + 2 by omega,
              hw_odd 1 (by omega), hw_even (k + 2) (by omega)] at he5
            have hkk1 : x k = x (k + 1) := by
              have := Option.some.inj he3
              rw [Option.some.inj he2, Bool.not_not] at this
              exact this
            have hk1k2 : x (k + 1) = x (k + 2) := by
              have := Option.some.inj he5
              rw [Option.some.inj he4, Bool.not_not] at this
              exact this
            refine not_isOverlapFreeWord_iff_exists_index.mpr
              ⟨k, 1, le_rfl, by simp [px]; omega, fun r hr ↦ ?_⟩ hpx_ovf
            rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
            · simp [px, List.getElem?_eq_getElem (by simp [px]; omega : k < px.length),
                List.getElem?_eq_getElem (by simp [px]; omega : k + 1 < px.length),
                List.getElem_infPrefix, hkk1]
            · simp [px, List.getElem?_eq_getElem (by simp [px]; omega : k + 1 < px.length),
                List.getElem?_eq_getElem (by simp [px]; omega : k + 2 < px.length),
                List.getElem_infPrefix, hk1k2]
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
    refine not_isOverlapFreeWord_iff_exists_index.mpr
      ⟨s - 1, L, hL, by simp [length_tmMorph_expand, px]; omega, fun r hr ↦ ?_⟩ htail_ovf
    have h' := heq r hr
    rw [show s + r = (s - 1 + r) + 1 by omega, show s + L + r = (s - 1 + L + r) + 1 by omega] at h'
    simpa [W] using h'

private lemma thueMorse_lt_sixteen {k : ℕ} (hk : k < 16) :
    TauCeti.thueMorse k =
      ([false, true, true, false, true, false, false, true,
        true, false, false, true, false, true, true, false][k]'(by simpa using hk)) := by
  have h16 := congrArg (·[k]?) ThueMorse.infPrefix_thueMorse_sixteen
  rw [List.getElem?_eq_getElem (by simp [hk]),
    List.getElem?_eq_getElem (by simp; omega), List.getElem_infPrefix] at h16
  exact Option.some.inj h16

private lemma tm_two : TauCeti.thueMorse 2 = true := thueMorse_lt_sixteen (by omega)
private lemma tm_three : TauCeti.thueMorse 3 = false := thueMorse_lt_sixteen (by omega)
private lemma tm_four : TauCeti.thueMorse 4 = true := thueMorse_lt_sixteen (by omega)
private lemma tm_five : TauCeti.thueMorse 5 = false := thueMorse_lt_sixteen (by omega)
private lemma tm_six : TauCeti.thueMorse 6 = false := thueMorse_lt_sixteen (by omega)
private lemma tm_seven : TauCeti.thueMorse 7 = true := thueMorse_lt_sixteen (by omega)
private lemma tm_eight : TauCeti.thueMorse 8 = true := thueMorse_lt_sixteen (by omega)

private def tmShift (k : ℕ) : ℕ → Bool := fun n ↦ TauCeti.thueMorse (n + k)

private lemma isStrictPowerFreeInf_tmShift (k : ℕ) :
    InfiniteWord.IsStrictPowerFreeInf 2 (tmShift k) := by
  rw [InfiniteWord.isStrictPowerFreeInf_iff]
  intro w hw
  obtain ⟨i, hi⟩ := List.isFactorOfInf_iff.mp hw
  refine InfiniteWord.isStrictPowerFreeInf_two_thueMorse w (List.isFactorOfInf_iff.mpr ⟨i + k, ?_⟩)
  rw [← hi]; refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
  simp only [List.getElem_infSlice, tmShift]; congr 1; omega

private lemma consInf_tmShift (k : ℕ) :
    consInf (TauCeti.thueMorse k) (tmShift (k + 1)) = tmShift k := by
  funext n; cases n with
  | zero => simp [consInf, tmShift]
  | succ m => simp [consInf, tmShift, Nat.add_assoc, Nat.add_comm 1 k]

private lemma tmInf_tmShift_two : tmInf (tmShift 2) = tmShift 4 := by
  funext n
  rcases Nat.mod_two_eq_zero_or_one n with hev | hod
  · rw [show n = 2 * (n / 2) by omega, tmInf_two_mul]
    simp only [tmShift, show 2 * (n / 2) + 4 = 2 * (n / 2 + 2) by omega, TauCeti.thueMorse_two_mul]
  · rw [show n = 2 * (n / 2) + 1 by omega, tmInf_two_mul_add_one]
    simp only [tmShift, show 2 * (n / 2) + 1 + 4 = 2 * (n / 2 + 2) + 1 by omega,
      TauCeti.thueMorse_two_mul_add_one]

private def extABInf : ℕ → Bool := consInf false (tmInf (tmShift 5))

private lemma isStrictPowerFreeInf_extABInf : InfiniteWord.IsStrictPowerFreeInf 2 extABInf := by
  rw [extABInf, show false = !true by rfl, isStrictPowerFreeInf_cons_tmInf, ← tm_four,
    consInf_tmShift]
  exact isStrictPowerFreeInf_tmShift 4

private def extAF0Inf : ℕ → Bool :=
  consInf false (consInf false (tmInf (consInf true (tmInf (tmShift 3)))))

private lemma isStrictPowerFreeInf_extAF0Inf : InfiniteWord.IsStrictPowerFreeInf 2 extAF0Inf := by
  have h00_t4 :
      InfiniteWord.IsStrictPowerFreeInf 2 (consInf false (consInf false (tmShift 4))) := by
    rw [← tmInf_tmShift_two]
    refine isStrictPowerFreeInf_cons_cons_tmInf ?_ tm_two tm_four
    rw [tmInf_tmShift_two, ← tm_three, consInf_tmShift]
    exact isStrictPowerFreeInf_tmShift 3
  have h1_m : InfiniteWord.IsStrictPowerFreeInf 2 (consInf true (tmInf (tmShift 3))) := by
    rw [show true = !false by rfl, isStrictPowerFreeInf_cons_tmInf, ← consInf_tmShift 3, tm_three]
    exact h00_t4
  have h11_m : InfiniteWord.IsStrictPowerFreeInf 2
      (consInf true (consInf true (tmInf (tmShift 3)))) :=
    isStrictPowerFreeInf_cons_cons_tmInf h1_m tm_three tm_five
  have h0_mm : InfiniteWord.IsStrictPowerFreeInf 2
      (consInf false (tmInf (consInf true (tmInf (tmShift 3))))) := by
    rw [show false = !true by rfl, isStrictPowerFreeInf_cons_tmInf]
    exact h11_m
  exact isStrictPowerFreeInf_cons_cons_tmInf h0_mm rfl
    (by simp [consInf, tmInf, tmShift, tm_three])

/-- `A ++ B = 00101101` satisfies `IsInfExtendible2Plus`. -/
theorem isInfExtendible2Plus_AB :
    IsInfExtendible2Plus [false, false, true, false, true, true, false, true] := by
  refine ⟨extABInf, isStrictPowerFreeInf_extABInf, ?_⟩
  have h8 : List.infPrefix extABInf 8 =
      [false, false, true, false, true, true, false, true] := by
    simp [List.infPrefix_def, List.range_succ, extABInf, consInf, tmInf, tmShift,
      tm_five, tm_six, tm_seven, tm_eight]
  exact h8 ▸ List.isFactorOfInf_infPrefix extABInf 8

/-- `B ++ A = 11010010` satisfies `IsInfExtendible2Plus`. -/
theorem isInfExtendible2Plus_BA :
    IsInfExtendible2Plus [true, true, false, true, false, false, true, false] := by
  simpa [List.bitCompl_def] using isInfExtendible2Plus_AB.bitCompl

/-- `A ++ F₀ = 001001101001` satisfies `IsInfExtendible2Plus`. -/
theorem isInfExtendible2Plus_AF0 :
    IsInfExtendible2Plus
      [false, false, true, false, false, true, true, false, true, false, false, true] := by
  refine ⟨extAF0Inf, isStrictPowerFreeInf_extAF0Inf, ?_⟩
  have h12 : List.infPrefix extAF0Inf 12 =
      [false, false, true, false, false, true, true, false, true, false, false, true] := by
    simp [List.infPrefix_def, List.range_succ, extAF0Inf, consInf, tmInf, tmShift,
      tm_three, tm_four]
  exact h12 ▸ List.isFactorOfInf_infPrefix extAF0Inf 12

/-- `B ++ F₁ = 110110010110` satisfies `IsInfExtendible2Plus`. -/
theorem isInfExtendible2Plus_BF1 :
    IsInfExtendible2Plus
      [true, true, false, true, true, false, false, true, false, true, true, false] := by
  simpa [List.bitCompl_def] using isInfExtendible2Plus_AF0.bitCompl

/-- `A ++ [0] ++ B = 001001101` satisfies `IsInfExtendible2Plus`. -/
theorem isInfExtendible2Plus_A0B :
    IsInfExtendible2Plus [false, false, true, false, false, true, true, false, true] :=
  isInfExtendible2Plus_AF0.of_infix ⟨[], [false, false, true], rfl⟩

/-- `B ++ [1] ++ A = 110110010` satisfies `IsInfExtendible2Plus`. -/
theorem isInfExtendible2Plus_B1A :
    IsInfExtendible2Plus [true, true, false, true, true, false, false, true, false] := by
  simpa [List.bitCompl_def] using isInfExtendible2Plus_A0B.bitCompl

private lemma isFactorOfInf_tmMorph_expand {u : List Bool}
    (hu : List.IsFactorOfInf u TauCeti.thueMorse) :
    List.IsFactorOfInf (tmMorph.expand u) TauCeti.thueMorse := by
  rw [expand_tmMorph_eq, ← List.subst_wordBlock, ← TauCeti.fixedPoint_thueMorseMorphism,
    ← List.morphFixedPoint_wordBlock TauCeti.thueMorseMorphism (by decide : 2 ≤ 2)
      TauCeti.isProlongable_thueMorseMorphism]
  apply List.isFactorOfInf_subst_morphFixedPoint
    (List.isUniformSubst_wordBlock TauCeti.thueMorseMorphism) (by decide : 2 ≤ 2)
  · exact List.exists_wordBlock_cons_of_isProlongable TauCeti.isProlongable_thueMorseMorphism
  · simpa only [List.morphFixedPoint_wordBlock TauCeti.thueMorseMorphism (by decide : 2 ≤ 2)
      TauCeti.isProlongable_thueMorseMorphism, TauCeti.fixedPoint_thueMorseMorphism] using hu

/-- For all `a, b : Bool`, `F_a ++ F_b = (tmMorph.pow 3).mapLetter a ++ (tmMorph.pow 3).mapLetter b`
satisfies `IsInfExtendible2Plus`. -/
theorem isInfExtendible2Plus_Fa_Fb (a b : Bool) :
    IsInfExtendible2Plus ((tmMorph.pow 3).mapLetter a ++ (tmMorph.pow 3).mapLetter b) := by
  have hab_fac : List.IsFactorOfInf [a, b] TauCeti.thueMorse := by
    refine List.isFactorOfInf_of_infix_infSlice (i := 0) (n := 16) ?_
    rw [List.infSlice_zero_left, ThueMorse.infPrefix_thueMorse_sixteen]
    cases a <;> cases b <;> decide
  have hpow : (tmMorph.pow 3).mapLetter a ++ (tmMorph.pow 3).mapLetter b =
      tmMorph.expand (tmMorph.expand (tmMorph.expand [a, b])) := by
    rw [← WordMorphism.expand_singleton, ← WordMorphism.expand_singleton,
      ← WordMorphism.expand_append, show [a] ++ [b] = [a, b] by rfl,
      WordMorphism.expand_pow]; rfl
  rw [hpow]
  exact isInfExtendible2Plus_of_isFactorOfInf_thueMorse
    (isFactorOfInf_tmMorph_expand (isFactorOfInf_tmMorph_expand
      (isFactorOfInf_tmMorph_expand hab_fac)))

end InfExtendible2Plus

/-! ### 3. Theorem `t:73free` and Corollary `seven_thirds_uniform_lengths` -/

section SevenThirdsMain

private lemma isUniformMorphism_tmMorph_pow (n : ℕ) :
    IsUniformMorphism (2 ^ n) (tmMorph.pow n) := by
  intro b
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [WordMorphism.pow_succ, WordMorphism.comp_mapLetter, isUniformMorphism_tmMorph.length_expand,
      ih, pow_succ']

private lemma tmMorph_comp_thetaMorph :
    tmMorph.comp thetaMorph = thetaMorph.comp tmMorph := by
  ext b; cases b <;> rfl

private lemma tmMorph_pow_comp_thetaMorph (n : ℕ) :
    (tmMorph.pow n).comp thetaMorph = thetaMorph.comp (tmMorph.pow n) := by
  induction n with
  | zero => simp [WordMorphism.pow_zero]
  | succ n ih =>
    rw [WordMorphism.pow_succ, WordMorphism.comp_assoc, ih,
      ← WordMorphism.comp_assoc tmMorph thetaMorph, tmMorph_comp_thetaMorph,
      WordMorphism.comp_assoc]

private lemma isComplementary_tmMorph_pow (n : ℕ) : IsComplementary (tmMorph.pow n) := by
  rw [isComplementary_iff]
  have h := congrArg (fun φ : WordMorphism Bool ↦ φ.mapLetter false)
    (tmMorph_pow_comp_thetaMorph n)
  simpa [WordMorphism.comp_mapLetter, expand_thetaMorph] using h

private lemma isComplementary_theta_comp_tmMorph_pow (n : ℕ) :
    IsComplementary (thetaMorph.comp (tmMorph.pow n)) := by
  rw [isComplementary_iff, WordMorphism.comp_mapLetter, WordMorphism.comp_mapLetter,
    expand_thetaMorph, expand_thetaMorph, (isComplementary_tmMorph_pow n).symm]

private lemma getLast?_ne_of_isComplementary {φ : WordMorphism Bool}
    (hc : IsComplementary φ) (hne : φ.mapLetter false ≠ []) :
    (φ.mapLetter false).getLast? ≠ (φ.mapLetter true).getLast? := by
  rw [isComplementary_iff] at hc
  rw [hc, List.bitCompl_def, List.getLast?_map]
  cases hlast : (φ.mapLetter false).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
  | some c => simp

private def hasBoundedPeriodBool (u : List Bool) (p : ℕ) : Bool :=
  decide (1 ≤ p) && decide (p ≤ u.length) && (u.take (u.length - p) == u.drop p)

private lemma hasBoundedPeriodBool_iff {u : List Bool} {p : ℕ} :
    hasBoundedPeriodBool u p = true ↔ List.HasBoundedPeriod u p := by
  rw [List.hasBoundedPeriod_iff_take_eq_drop, hasBoundedPeriodBool]
  simp [and_assoc]

private def isSevenThirdsFreeBool (w : List Bool) : Bool :=
  (List.range (3 * w.length / 7)).all fun p' ↦
    let p := p' + 1
    let L := (7 * p + 2) / 3
    (List.range (w.length + 1 - L)).all fun i ↦ !hasBoundedPeriodBool ((w.drop i).take L) p

private lemma bool_of_isSevenThirdsFree {w : List Bool}
    (hw : IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) w) :
    isSevenThirdsFreeBool w = true := by
  rw [isSevenThirdsFreeBool, List.all_eq_true]
  intro p' hp'
  rw [List.all_eq_true]
  intro i hi
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro hbp
  have hp : List.HasBoundedPeriod ((w.drop i).take ((7 * (p' + 1) + 2) / 3)) (p' + 1) :=
    hasBoundedPeriodBool_iff.mp hbp
  have hi_lt : i < w.length + 1 - (7 * (p' + 1) + 2) / 3 := List.mem_range.mp hi
  have hlen : ((w.drop i).take ((7 * (p' + 1) + 2) / 3)).length = (7 * (p' + 1) + 2) / 3 := by
    rw [List.length_take, List.length_drop]; omega
  have h7p : 7 * (p' + 1) ≤ 3 * ((7 * (p' + 1) + 2) / 3) := by
    have := Nat.lt_div_mul_add (by omega : 0 < 3) (a := 7 * (p' + 1) + 2); omega
  exact not_sevenThirds_of_hasBoundedPeriod hw
    (((List.take_prefix _ _).isInfix).trans (List.drop_suffix i w).isInfix)
    hp (by rw [hlen]; exact h7p)

private def wordsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => let rest := wordsOfLen n; rest.map (false :: ·) ++ rest.map (true :: ·)

private lemma mem_wordsOfLen : ∀ (n : ℕ) (w : List Bool), w.length = n → w ∈ wordsOfLen n
  | 0, [], _ => by simp [wordsOfLen]
  | n + 1, b :: ws, hw => by
    simp only [wordsOfLen, List.mem_append, List.mem_map]
    have hws := mem_wordsOfLen n ws (by simp only [List.length_cons] at hw; omega)
    cases b <;> [left; right] <;> exact ⟨ws, hws, rfl⟩

private def baseSmallCheck (t16 : List Bool) : Bool :=
  [1, 2, 3, 4].all fun l0 ↦
    (wordsOfLen l0).all fun u0 ↦
      ((List.range (5 - l0)).map (· + 1)).all fun l1 ↦
        (wordsOfLen l1).all fun u1 ↦
          let w := t16.flatMap (fun b ↦ if b then u1 else u0)
          !(isSevenThirdsFreeBool w) ||
            decide ((u0 = [false] ∧ u1 = [true]) ∨ (u0 = [true] ∧ u1 = [false]) ∨
              (u0 = [false, true] ∧ u1 = [true, false]) ∨
              (u0 = [true, false] ∧ u1 = [false, true]))

private lemma baseSmallCheck_true :
    baseSmallCheck [false, true, true, false, true, false, false, true,
      true, false, false, true, false, true, true, false] = true := by
  decide

private lemma append_self_four_not_sevenThirds {u : List Bool} (hu : u ≠ []) :
    ¬ IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) (u ++ u ++ u ++ u) := by
  intro h
  have hu0 : 0 < u.length := List.length_pos_of_ne_nil hu
  have hper : List.HasBoundedPeriod (u ++ u ++ u ++ u) u.length := by
    rw [List.hasBoundedPeriod_iff_take_eq_drop]
    refine ⟨hu0, by simp, ?_⟩
    have hsub : (u ++ u ++ u ++ u).length - u.length = 3 * u.length := by simp; omega
    rw [hsub]
    have ht : (u ++ u ++ u ++ u).take (3 * u.length) = u ++ u ++ u := by
      rw [show u ++ u ++ u ++ u = (u ++ u ++ u) ++ u from rfl,
        show 3 * u.length = (u ++ u ++ u).length by simp; omega, List.take_left]
    have hd : (u ++ u ++ u ++ u).drop u.length = u ++ u ++ u := by
      rw [show u ++ u ++ u ++ u = u ++ (u ++ u ++ u) by simp [List.append_assoc],
        List.drop_left]
    exact ht.trans hd.symm
  exact not_sevenThirds_of_hasBoundedPeriod h (List.infix_refl _) hper (by simp; omega)

private lemma both_ne_nil_of_preserves {h : WordMorphism Bool}
    (hne : h.mapLetter false ≠ [] ∨ h.mapLetter true ≠ [])
    (hpres : ∀ w : List Bool, IsInfExtendible2Plus w →
      IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) (h.expand w)) :
    h.mapLetter false ≠ [] ∧ h.mapLetter true ≠ [] := by
  have ht411 : IsInfExtendible2Plus [true, false, false, true, true, false, false, true] := by
    refine isInfExtendible2Plus_of_isFactorOfInf_thueMorse
      (List.isFactorOfInf_of_infix_infSlice (i := 0) (n := 16) ?_)
    rw [List.infSlice_zero_left, ThueMorse.infPrefix_thueMorse_sixteen]
    decide
  have hw := hpres _ ht411
  constructor
  · intro h0
    have h1 : h.mapLetter true ≠ [] := hne.resolve_left (not_not.mpr h0)
    have heq : h.expand [true, false, false, true, true, false, false, true] =
        h.mapLetter true ++ h.mapLetter true ++ h.mapLetter true ++ h.mapLetter true := by
      simp [WordMorphism.expand_cons, h0, List.append_assoc]
    rw [heq] at hw; exact append_self_four_not_sevenThirds h1 hw
  · intro h1
    have h0 : h.mapLetter false ≠ [] := hne.resolve_right (not_not.mpr h1)
    have heq : h.expand [true, false, false, true, true, false, false, true] =
        h.mapLetter false ++ h.mapLetter false ++ h.mapLetter false ++ h.mapLetter false := by
      simp [WordMorphism.expand_cons, h1, List.append_assoc]
    rw [heq] at hw; exact append_self_four_not_sevenThirds h0 hw

private lemma take_tmMorph_expand_split (y : List Bool) (k : ℕ) (hk : k ≤ 2 * y.length) :
    ∃ (u y' : List Bool), u ∈ List.restivoSalemiBoundary ∧ u.length ≤ 1 ∧
      (tmMorph.expand y).take k = tmMorph.expand y' ++ u := by
  rcases Nat.mod_two_eq_zero_or_one k with hev | hod
  · refine ⟨[], y.take (k / 2), by simp, by simp, ?_⟩
    rw [List.append_nil, ← take_tmMorph_expand_two_mul, show 2 * (k / 2) = k by omega]
  · set q := k / 2
    have hq_lt : q < y.length := by omega
    refine ⟨[y[q]'hq_lt], y.take q, singleton_mem_restivoSalemiBoundary _, by simp, ?_⟩
    have htake_q1 : y.take (q + 1) = y.take q ++ [y[q]'hq_lt] := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      rw [List.getElem_take]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simp at hj; omega : j < q + 1)) with hjq | rfl
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp)]; simp [hq_lt.le]
    have h2q1 : (tmMorph.expand y).take (2 * q + 1) =
        ((tmMorph.expand y).take (2 * (q + 1))).take (2 * q + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [show k = 2 * q + 1 by omega, h2q1, take_tmMorph_expand_two_mul, htake_q1,
      WordMorphism.expand_append, tmMorph_expand_singleton]
    have hpref_len : (tmMorph.expand (y.take q)).length = 2 * q := by
      rw [length_tmMorph_expand, List.length_take_of_le hq_lt.le]
    rw [List.take_append, List.take_of_length_le (by rw [hpref_len]; omega), hpref_len,
      show 2 * q + 1 - 2 * q = 1 by omega]
    rfl

private lemma drop_tmMorph_expand_split (y : List Bool) (k : ℕ) (hk : k ≤ 2 * y.length) :
    ∃ (u y' : List Bool), u ∈ List.restivoSalemiBoundary ∧ u.length ≤ 1 ∧
      (tmMorph.expand y).drop (2 * y.length - k) = u ++ tmMorph.expand y' := by
  set d := 2 * y.length - k
  rcases Nat.mod_two_eq_zero_or_one d with hev | hod
  · refine ⟨[], y.drop (d / 2), by simp, by simp, ?_⟩
    rw [List.nil_append, ← drop_tmMorph_expand_two_mul, show 2 * (d / 2) = d by omega]
  · set i := d / 2
    have hi_lt : i < y.length := by omega
    refine ⟨[!(y[i]'hi_lt)], y.drop (i + 1), singleton_mem_restivoSalemiBoundary _, by simp, ?_⟩
    have hdrop_i : y.drop i = y[i]'hi_lt :: y.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
    have hdrop_2i : (tmMorph.expand y).drop (2 * i + 1) =
        ((tmMorph.expand y).drop (2 * i)).drop 1 := by rw [List.drop_drop, Nat.add_comm]
    rw [show d = 2 * i + 1 by omega, hdrop_2i, drop_tmMorph_expand_two_mul,
      hdrop_i, tmMorph_expand_cons]
    rfl

private lemma rs_sandwich {h : WordMorphism Bool}
    (hpres : ∀ w : List Bool, IsInfExtendible2Plus w →
      IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) (h.expand w))
    {x m z : List Bool} (hxmz : IsInfExtendible2Plus (x ++ m ++ z))
    (hx_len : 7 ≤ (h.expand x).length) (hz_len : 7 ≤ (h.expand z).length) :
    ∀ {ux vx yx uz vz yz : List Bool},
      ux ∈ List.restivoSalemiBoundary → vx ∈ List.restivoSalemiBoundary →
      uz ∈ List.restivoSalemiBoundary → vz ∈ List.restivoSalemiBoundary →
      h.expand x = ux ++ tmMorph.expand yx ++ vx →
      h.expand z = uz ++ tmMorph.expand yz ++ vz →
      vx.length ≤ 1 ∧ uz.length ≤ 1 ∧
        ∃ mid : List Bool, vx ++ h.expand m ++ uz = tmMorph.expand mid := by
  intro ux vx yx uz vz yz hux hvx huz hvz hfx hfz
  have hw_free := hpres (x ++ m ++ z) hxmz
  obtain ⟨uw, huw, vw, hvw, yw, _, hfw⟩ := exists_restivoSalemi_factorization_sevenThirds hw_free
  have := length_le_two_of_mem_restivoSalemiBoundary hux
  have := length_le_two_of_mem_restivoSalemiBoundary hvx
  have := length_le_two_of_mem_restivoSalemiBoundary huz
  have := length_le_two_of_mem_restivoSalemiBoundary hvz
  have := length_le_two_of_mem_restivoSalemiBoundary huw
  have := length_le_two_of_mem_restivoSalemiBoundary hvw
  have hxmz_eq : h.expand (x ++ m ++ z) = h.expand x ++ h.expand m ++ h.expand z := by
    simp [WordMorphism.expand_append]
  have hfull := hxmz_eq.symm.trans hfw
  have hlen_full := congrArg List.length hfull
  simp only [List.length_append, length_tmMorph_expand] at hlen_full
  obtain ⟨vx', yx', hvx', hvx'_le, htake_x⟩ :=
    take_tmMorph_expand_split yw ((h.expand x).length - uw.length) (by omega)
  have hpref_x : h.expand x = uw ++ tmMorph.expand yx' ++ vx' := by
    have hp1 : h.expand x = (h.expand (x ++ m ++ z)).take (h.expand x).length := by
      rw [hxmz_eq, List.append_assoc, List.take_left]
    rw [hp1, hfw, List.take_append_of_le_length
        (by simp only [List.length_append, length_tmMorph_expand]; omega),
      List.take_append, List.take_of_length_le (by omega), htake_x, ← List.append_assoc]
  obtain ⟨rux, _, rvx⟩ := restivoSalemi_factorization_unique_sevenThirds
    (hpres x (hxmz.of_infix ⟨[], m ++ z, by simp [List.append_assoc]⟩))
    hx_len hux hvx huw hvx' hfx hpref_x
  obtain ⟨uz', yz', huz', huz'_le, hdrop_z⟩ :=
    drop_tmMorph_expand_split yw ((h.expand z).length - vw.length) (by omega)
  have hsuf_z : h.expand z = uz' ++ tmMorph.expand yz' ++ vw := by
    set d := 2 * yw.length - ((h.expand z).length - vw.length)
    have hs1 : h.expand z = (h.expand (x ++ m ++ z)).drop (uw.length + d) := by
      have hdrop_eq : uw.length + d = (h.expand x ++ h.expand m).length := by
        simp only [List.length_append, d] at hlen_full ⊢; omega
      rw [hdrop_eq, hxmz_eq, List.drop_left]
    rw [hs1, hfw, List.append_assoc, List.drop_append,
      List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
      List.drop_append_of_le_length (by rw [length_tmMorph_expand]; dsimp only [d]; omega)]
    dsimp only [d]; rw [hdrop_z, List.append_assoc]
  obtain ⟨ruz, _, rvz⟩ := restivoSalemi_factorization_unique_sevenThirds
    (hpres z (hxmz.of_infix ⟨x ++ m, [], by simp [List.append_assoc]⟩))
    hz_len huz hvz huz' hvw hfz hsuf_z
  refine ⟨rvx ▸ hvx'_le, ruz ▸ huz'_le, ?_⟩
  rw [hfx, hfz, rux, rvz] at hfull
  have hcancel_l : tmMorph.expand yx ++ vx ++ h.expand m ++ uz ++ tmMorph.expand yz ++ vw =
      tmMorph.expand yw ++ vw := by
    rw [List.append_assoc uw] at hfull
    simp only [List.append_assoc] at hfull ⊢
    exact List.append_cancel_left hfull
  have hcancel_r : tmMorph.expand yx ++ (vx ++ h.expand m ++ uz) ++ tmMorph.expand yz =
      tmMorph.expand yw := by
    have hcr := List.append_cancel_right hcancel_l
    simpa only [← List.append_assoc] using hcr
  have hyx_len : yx.length ≤ yw.length := by
    have := congrArg List.length hcancel_r
    simp only [List.length_append, length_tmMorph_expand] at this; omega
  have hyz_len : yz.length ≤ yw.length - yx.length := by
    have := congrArg List.length hcancel_r
    simp only [List.length_append, length_tmMorph_expand] at this; omega
  let mid := (yw.drop yx.length).take (yw.length - yx.length - yz.length)
  have hyw_split : yw = yw.take yx.length ++ mid ++ yw.drop (yw.length - yz.length) := by
    have hd : (yw.drop yx.length).drop (yw.length - yx.length - yz.length) =
        yw.drop (yw.length - yz.length) := by
      rw [List.drop_drop]; congr 1; omega
    have h1 : yw.drop yx.length = mid ++ yw.drop (yw.length - yz.length) := by
      conv_rhs => rw [← hd, List.take_append_drop]
    rw [List.append_assoc, ← h1, List.take_append_drop]
  have hmid_exp : tmMorph.expand (yw.take yx.length) ++ tmMorph.expand mid ++
      tmMorph.expand (yw.drop (yw.length - yz.length)) =
      tmMorph.expand yx ++ (vx ++ h.expand m ++ uz) ++ tmMorph.expand yz := by
    rw [← WordMorphism.expand_append, ← WordMorphism.expand_append, ← hyw_split]
    exact hcancel_r.symm
  have hl_eq : (tmMorph.expand (yw.take yx.length)).length = (tmMorph.expand yx).length := by
    rw [length_tmMorph_expand, length_tmMorph_expand, List.length_take_of_le hyx_len]
  have hr_eq : (tmMorph.expand (yw.drop (yw.length - yz.length))).length =
      (tmMorph.expand yz).length := by
    rw [length_tmMorph_expand, length_tmMorph_expand, List.length_drop]; omega
  obtain ⟨hmid_l, _⟩ := List.append_inj' hmid_exp hr_eq
  obtain ⟨_, hmid_eq⟩ := List.append_inj hmid_l hl_eq
  exact ⟨mid, hmid_eq.symm⟩

private lemma step_case_split {h : WordMorphism Bool}
    (h0_ne : h.mapLetter false ≠ []) (h1_ne : h.mapLetter true ≠ [])
    (h6 : 6 ≤ (h.mapLetter false).length + (h.mapLetter true).length)
    (hpres : ∀ w : List Bool, IsInfExtendible2Plus w →
      IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) (h.expand w)) :
    (∃ y0 y1 : List Bool, h.mapLetter false = tmMorph.expand y0 ∧
        h.mapLetter true = tmMorph.expand y1) ∨
      (∃ (b : Bool) (y0 y1 : List Bool),
        h.mapLetter false = [b] ++ tmMorph.expand y0 ++ [!b] ∧
        h.mapLetter true = [b] ++ tmMorph.expand y1 ++ [!b]) := by
  set A : List Bool := [false, false, true, false]
  set B : List Bool := [true, true, false, true]
  set F0 : List Bool := (tmMorph.pow 3).mapLetter false
  set F1 : List Bool := (tmMorph.pow 3).mapLetter true
  have hF0_val : F0 = [false, true, true, false, true, false, false, true] := rfl
  have hF1_val : F1 = [true, false, false, true, false, true, true, false] := rfl
  have := List.length_pos_of_ne_nil h0_ne; have := List.length_pos_of_ne_nil h1_ne
  have hA_len : 7 ≤ (h.expand A).length := by
    simp only [A, WordMorphism.expand_cons, WordMorphism.expand_nil, List.append_nil,
      List.length_append]; omega
  have hB_len : 7 ≤ (h.expand B).length := by
    simp only [B, WordMorphism.expand_cons, WordMorphism.expand_nil, List.append_nil,
      List.length_append]; omega
  have hF0_len : 7 ≤ (h.expand F0).length := by
    simp only [hF0_val, WordMorphism.expand_cons, WordMorphism.expand_nil, List.append_nil,
      List.length_append]; omega
  have hF1_len : 7 ≤ (h.expand F1).length := by
    simp only [hF1_val, WordMorphism.expand_cons, WordMorphism.expand_nil, List.append_nil,
      List.length_append]; omega
  have hAB : IsInfExtendible2Plus (A ++ [] ++ B) := isInfExtendible2Plus_AB
  have hBA : IsInfExtendible2Plus (B ++ [] ++ A) := isInfExtendible2Plus_BA
  have hAF0 : IsInfExtendible2Plus (A ++ [] ++ F0) := isInfExtendible2Plus_AF0
  have hBF1 : IsInfExtendible2Plus (B ++ [] ++ F1) := isInfExtendible2Plus_BF1
  have hA0B : IsInfExtendible2Plus (A ++ [false] ++ B) := isInfExtendible2Plus_A0B
  have hB1A : IsInfExtendible2Plus (B ++ [true] ++ A) := isInfExtendible2Plus_B1A
  have hF00 : IsInfExtendible2Plus (F0 ++ [] ++ F0) := isInfExtendible2Plus_Fa_Fb false false
  have hF01 : IsInfExtendible2Plus (F0 ++ [] ++ F1) := isInfExtendible2Plus_Fa_Fb false true
  obtain ⟨uA, huA, vA, hvA, yA, _, hfA⟩ := exists_restivoSalemi_factorization_sevenThirds
    (hpres A (hAB.of_infix ⟨[], B, by simp⟩))
  obtain ⟨uB, huB, vB, hvB, yB, _, hfB⟩ := exists_restivoSalemi_factorization_sevenThirds
    (hpres B (hAB.of_infix ⟨A, [], by simp⟩))
  obtain ⟨u0, hu0, v0, hv0, y0, _, hf0⟩ := exists_restivoSalemi_factorization_sevenThirds
    (hpres F0 (hAF0.of_infix ⟨A, [], by simp⟩))
  obtain ⟨u1, hu1, v1, hv1, y1, _, hf1⟩ := exists_restivoSalemi_factorization_sevenThirds
    (hpres F1 (hBF1.of_infix ⟨B, [], by simp⟩))
  have pair_rel : ∀ {x z ux vx yx uz vz yz : List Bool},
      IsInfExtendible2Plus (x ++ [] ++ z) → 7 ≤ (h.expand x).length → 7 ≤ (h.expand z).length →
      ux ∈ List.restivoSalemiBoundary → vx ∈ List.restivoSalemiBoundary →
      uz ∈ List.restivoSalemiBoundary → vz ∈ List.restivoSalemiBoundary →
      h.expand x = ux ++ tmMorph.expand yx ++ vx →
      h.expand z = uz ++ tmMorph.expand yz ++ vz →
      (vx = [] ∧ uz = []) ∨ (∃ c : Bool, vx = [c] ∧ uz = [!c]) := by
    intro x z ux vx yx uz vz yz hxz hx hz hux hvx huz hvz hex hez
    obtain ⟨hvx1, huz1, mid, hmid⟩ := rs_sandwich hpres hxz hx hz hux hvx huz hvz hex hez
    simp only [WordMorphism.expand_nil, List.append_nil] at hmid
    have hlen_mid := congrArg List.length hmid
    rw [List.length_append, length_tmMorph_expand] at hlen_mid
    cases mid with
    | nil => simp only [WordMorphism.expand_nil, List.append_eq_nil_iff] at hmid; exact Or.inl hmid
    | cons c mid' =>
      cases mid' with
      | nil =>
        rw [tmMorph_expand_singleton] at hmid
        obtain ⟨vx0, rfl⟩ := List.length_eq_one_iff.mp (by simp at hlen_mid; omega : vx.length = 1)
        obtain ⟨uz0, rfl⟩ := List.length_eq_one_iff.mp (by simp at hlen_mid; omega : uz.length = 1)
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hmid
        exact Or.inr ⟨c, by rw [hmid.1], by rw [hmid.2.1]⟩
      | cons _ _ => simp at hlen_mid; omega
  have rAB := pair_rel hAB hA_len hB_len huA hvA huB hvB hfA hfB
  have rBA := pair_rel hBA hB_len hA_len huB hvB huA hvA hfB hfA
  have rAF0 := pair_rel hAF0 hA_len hF0_len huA hvA hu0 hv0 hfA hf0
  have rBF1 := pair_rel hBF1 hB_len hF1_len huB hvB hu1 hv1 hfB hf1
  have rF00 := pair_rel hF00 hF0_len hF0_len hu0 hv0 hu0 hv0 hf0 hf0
  have rF01 := pair_rel hF01 hF0_len hF1_len hu0 hv0 hu1 hv1 hf0 hf1
  have ⟨_, _, mid0, hmid0⟩ := rs_sandwich hpres hA0B hA_len hB_len huA hvA huB hvB hfA hfB
  have ⟨_, _, mid1, hmid1⟩ := rs_sandwich hpres hB1A hB_len hA_len huB hvB huA hvA hfB hfA
  rw [WordMorphism.expand_singleton] at hmid0 hmid1
  rcases rAF0 with ⟨hvA0, hu00⟩ | ⟨c0, hvA_c, hu0_c⟩
  · have step_nil_l : ∀ {v u : List Bool},
        (v = [] ∧ u = [] ∨ ∃ c, v = [c] ∧ u = [!c]) → u = [] → v = [] := by
      rintro v u (⟨h1, _⟩ | ⟨_, _, h2⟩) hu <;> [exact h1; (rw [hu] at h2; cases h2)]
    have step_nil_r : ∀ {v u : List Bool},
        (v = [] ∧ u = [] ∨ ∃ c, v = [c] ∧ u = [!c]) → v = [] → u = [] := by
      rintro v u (⟨_, h2⟩ | ⟨_, h1, _⟩) hv <;> [exact h2; (rw [hv] at h1; cases h1)]
    have hv00 := step_nil_l rF00 hu00
    have hu10 := step_nil_r rF01 hv00
    have hvB0 := step_nil_l rBF1 hu10
    have huB0 := step_nil_r rAB hvA0
    have huA0 := step_nil_r rBA hvB0
    rw [hvA0, huB0, List.nil_append, List.append_nil] at hmid0
    rw [hvB0, huA0, List.nil_append, List.append_nil] at hmid1
    exact Or.inl ⟨mid0, mid1, hmid0, hmid1⟩
  · have step_c_l : ∀ {v u : List Bool} {b : Bool},
        (v = [] ∧ u = [] ∨ ∃ c, v = [c] ∧ u = [!c]) → u = [b] → v = [!b] := by
      rintro v u b (⟨_, h2⟩ | ⟨c, h1, h2⟩) hu
      · rw [hu] at h2; cases h2
      · rw [hu] at h2
        have hcb : (!c) = b := Option.some.inj (congrArg List.head? h2.symm)
        rw [h1, ← hcb, Bool.not_not]
    have step_c_r : ∀ {v u : List Bool} {b : Bool},
        (v = [] ∧ u = [] ∨ ∃ c, v = [c] ∧ u = [!c]) → v = [!b] → u = [b] := by
      rintro v u b (⟨h1, _⟩ | ⟨c, h1, h2⟩) hv
      · rw [hv] at h1; cases h1
      · rw [hv] at h1
        have hcb : c = !b := Option.some.inj (congrArg List.head? h1.symm)
        rw [h2, hcb, Bool.not_not]
    have h_wrap : ∀ {w mid : List Bool} {b : Bool}, w ≠ [] →
        [!b] ++ w ++ [b] = tmMorph.expand mid →
        ∃ y : List Bool, w = [b] ++ tmMorph.expand y ++ [!b] := by
      intro w mid b hwne hweq
      have hlen_m : 3 ≤ (tmMorph.expand mid).length := by
        rw [← hweq]; have := List.length_pos_of_ne_nil hwne
        simp only [List.length_append, List.length_singleton]; omega
      have hmid2 : 2 ≤ mid.length := by rw [length_tmMorph_expand] at hlen_m; omega
      cases mid with
      | nil => simp at hmid2
      | cons c mid' =>
        have hmid'_ne : mid' ≠ [] :=
          List.ne_nil_of_length_pos (by simp at hmid2; omega : 0 < mid'.length)
        let y := mid'.dropLast; let d := mid'.getLast hmid'_ne
        have hmid'_eq : mid' = y ++ [d] := (List.dropLast_append_getLast hmid'_ne).symm
        rw [hmid'_eq, tmMorph_expand_cons, WordMorphism.expand_append, tmMorph_expand_singleton]
          at hweq
        change (!b) :: (w ++ [b]) = c :: ((!c) :: (tmMorph.expand y ++ [d, !d])) at hweq
        injection hweq with hc htail
        have hc' : c = !b := hc.symm
        rw [hc', Bool.not_not] at htail
        have hg := congrArg List.getLast? htail
        rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
          show b :: (tmMorph.expand y ++ [d, !d]) =
            (b :: tmMorph.expand y ++ [d]) ++ [!d] by simp [List.append_assoc],
          List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at hg
        have hd_eq : d = !b := by rw [← Bool.not_not d, ← Option.some.inj hg]
        rw [hd_eq, Bool.not_not] at htail
        rw [show b :: (tmMorph.expand y ++ [!b, b]) =
            ([b] ++ tmMorph.expand y ++ [!b]) ++ [b] by simp [List.append_assoc]] at htail
        exact ⟨y, List.append_cancel_right htail⟩
    set b := !c0
    have hu0_b : u0 = [b] := hu0_c
    have hvA_b : vA = [!b] := by rw [hvA_c, Bool.not_not]
    have hv0_b := step_c_l rF00 hu0_b
    have hu1_b := step_c_r rF01 hv0_b
    have hvB_b := step_c_l rBF1 hu1_b
    have huB_b := step_c_r rAB hvA_b
    have huA_b := step_c_r rBA hvB_b
    rw [hvA_b, huB_b] at hmid0; rw [hvB_b, huA_b] at hmid1
    obtain ⟨y0', hy0'⟩ := h_wrap h0_ne hmid0
    obtain ⟨y1', hy1'⟩ := h_wrap h1_ne hmid1
    exact Or.inr ⟨b, y0', y1', hy0', hy1'⟩

private lemma expand_case2_append_singleton {h σ : WordMorphism Bool} {b : Bool}
    {y0 y1 : List Bool}
    (h0 : h.mapLetter false = [b] ++ tmMorph.expand y0 ++ [!b])
    (h1 : h.mapLetter true = [b] ++ tmMorph.expand y1 ++ [!b])
    (hσ : σ = ⟨fun a ↦ (if a then y1 else y0) ++ [!b]⟩)
    (w : List Bool) (c : Bool) :
    h.expand (w ++ [c]) =
      [b] ++ tmMorph.expand (σ.expand w) ++ tmMorph.expand (if c then y1 else y0) ++ [!b] := by
  induction w with
  | nil =>
    simp only [List.nil_append, WordMorphism.expand_singleton, WordMorphism.expand_nil,
      List.append_nil]
    cases c <;> simp [h0, h1]
  | cons a w ih =>
    rw [List.cons_append, WordMorphism.expand_cons, ih, WordMorphism.expand_cons]
    have ha : h.mapLetter a = [b] ++ tmMorph.expand (if a then y1 else y0) ++ [!b] := by
      cases a <;> simp [h0, h1]
    have hσa : σ.mapLetter a = (if a then y1 else y0) ++ [!b] := by rw [hσ]
    rw [ha, hσa, WordMorphism.expand_append, WordMorphism.expand_append,
      tmMorph_expand_singleton]
    simp only [List.append_assoc, List.cons_append, List.nil_append, Bool.not_not]

private lemma seven_thirds_classification_core (N : ℕ) (h : WordMorphism Bool)
    (hlen_eq : (h.mapLetter false).length + (h.mapLetter true).length = N)
    (hne : h.mapLetter false ≠ [] ∨ h.mapLetter true ≠ [])
    (hpres : ∀ w : List Bool, IsInfExtendible2Plus w →
      IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) (h.expand w)) :
    ∃ n : ℕ, h = tmMorph.pow n ∨ h = thetaMorph.comp (tmMorph.pow n) := by
  induction N using Nat.strongRecOn generalizing h with
  | ind N ih =>
    obtain ⟨h0_ne, h1_ne⟩ := both_ne_nil_of_preserves hne hpres
    by_cases h5 : N ≤ 5
    · have h0_len_pos : 1 ≤ (h.mapLetter false).length := List.length_pos_of_ne_nil h0_ne
      have h1_len_pos : 1 ≤ (h.mapLetter true).length := List.length_pos_of_ne_nil h1_ne
      have h0_mem : (h.mapLetter false).length ∈ [1, 2, 3, 4] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have h1_mem : (h.mapLetter true).length ∈
          (List.range (5 - (h.mapLetter false).length)).map (· + 1) := by
        rw [List.mem_map]
        exact ⟨(h.mapLetter true).length - 1, List.mem_range.mpr (by omega), by omega⟩
      have ht16 : IsInfExtendible2Plus
          [false, true, true, false, true, false, false, true,
           true, false, false, true, false, true, true, false] := by
        refine isInfExtendible2Plus_of_isFactorOfInf_thueMorse ?_
        rw [← ThueMorse.infPrefix_thueMorse_sixteen]
        exact List.isFactorOfInf_infPrefix TauCeti.thueMorse 16
      have hcheck := baseSmallCheck_true
      rw [baseSmallCheck] at hcheck
      have p1 := List.all_eq_true.mp hcheck _ h0_mem
      have p2 := List.all_eq_true.mp p1 (h.mapLetter false) (mem_wordsOfLen _ _ rfl)
      have p3 := List.all_eq_true.mp p2 _ h1_mem
      have p4 := List.all_eq_true.mp p3 (h.mapLetter true) (mem_wordsOfLen _ _ rfl)
      dsimp only at p4
      have hexp_eq : [false, true, true, false, true, false, false, true,
          true, false, false, true, false, true, true, false].flatMap
          (fun b ↦ if b then h.mapLetter true else h.mapLetter false) =
          h.expand [false, true, true, false, true, false, false, true,
            true, false, false, true, false, true, true, false] := by
        rw [WordMorphism.expand_def]; congr 1; funext b; cases b <;> rfl
      rw [hexp_eq, bool_of_isSevenThirdsFree (hpres _ ht16)] at p4
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at p4
      rcases p4 with ⟨hf, ht⟩ | ⟨hf, ht⟩ | ⟨hf, ht⟩ | ⟨hf, ht⟩
      · exact ⟨0, Or.inl (by ext b; cases b <;> simp [hf, ht, WordMorphism.pow_zero])⟩
      · exact ⟨0, Or.inr (by ext b; cases b <;> simp [hf, ht, WordMorphism.pow_zero])⟩
      · exact ⟨1, Or.inl (by ext b; cases b <;> simp [hf, ht])⟩
      · exact ⟨1, Or.inr (by ext b; cases b <;> simp [hf, ht])⟩
    · have h6 : 6 ≤ (h.mapLetter false).length + (h.mapLetter true).length := by omega
      rcases step_case_split h0_ne h1_ne h6 hpres with
        ⟨y0, y1, hy0, hy1⟩ | ⟨b, y0, y1, hy0, hy1⟩
      · let g : WordMorphism Bool := ⟨fun a ↦ if a then y1 else y0⟩
        have hg_eq : h = tmMorph.comp g := by ext a; cases a <;> simp [g, hy0, hy1]
        have hg_ne : g.mapLetter false ≠ [] ∨ g.mapLetter true ≠ [] := by
          left; intro hnil; exact h0_ne (by simp [hg_eq, hnil])
        have hg_lt : (g.mapLetter false).length + (g.mapLetter true).length < N := by
          have hl0 : (h.mapLetter false).length = 2 * (g.mapLetter false).length := by
            rw [hg_eq, WordMorphism.comp_mapLetter, length_tmMorph_expand]
          have hl1 : (h.mapLetter true).length = 2 * (g.mapLetter true).length := by
            rw [hg_eq, WordMorphism.comp_mapLetter, length_tmMorph_expand]
          have := List.length_pos_of_ne_nil h0_ne; omega
        have hg_pres : ∀ w : List Bool, IsInfExtendible2Plus w →
            IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) (g.expand w) := fun w hw ↦ by
          apply isExtPowerFreeWord_of_tmMorph
          rw [← WordMorphism.expand_comp, ← hg_eq]; exact hpres w hw
        obtain ⟨n, hn | hn⟩ := ih _ hg_lt g rfl hg_ne hg_pres
        · exact ⟨n + 1, Or.inl (by rw [hg_eq, hn, WordMorphism.pow_succ])⟩
        · refine ⟨n + 1, Or.inr ?_⟩
          rw [hg_eq, hn, ← WordMorphism.comp_assoc, tmMorph_comp_thetaMorph,
            WordMorphism.comp_assoc, ← WordMorphism.pow_succ]
      · exfalso
        let σ : WordMorphism Bool := ⟨fun a ↦ (if a then y1 else y0) ++ [!b]⟩
        have hσ_ne : σ.mapLetter false ≠ [] ∨ σ.mapLetter true ≠ [] := Or.inl (by simp [σ])
        have hσ_lt : (σ.mapLetter false).length + (σ.mapLetter true).length < N := by
          have hl0 : (h.mapLetter false).length = 2 * y0.length + 2 := by
            simp [hy0, length_tmMorph_expand]
          have hl1 : (h.mapLetter true).length = 2 * y1.length + 2 := by
            simp [hy1, length_tmMorph_expand]
          have hs0 : (σ.mapLetter false).length = y0.length + 1 := by simp [σ]
          have hs1 : (σ.mapLetter true).length = y1.length + 1 := by simp [σ]
          omega
        have hσ_pres : ∀ w : List Bool, IsInfExtendible2Plus w →
            IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) (σ.expand w) := fun w hw ↦ by
          obtain ⟨c, hwc⟩ := hw.exists_append_singleton
          apply isExtPowerFreeWord_of_tmMorph
          refine (hpres (w ++ [c]) hwc).of_infix ?_
          rw [expand_case2_append_singleton hy0 hy1 (rfl : σ = _) w c]
          exact ⟨[b], tmMorph.expand (if c then y1 else y0) ++ [!b], by simp [List.append_assoc]⟩
        obtain ⟨m, hm | hm⟩ := ih _ hσ_lt σ rfl hσ_ne hσ_pres
        · have hcomp := getLast?_ne_of_isComplementary (isComplementary_tmMorph_pow m)
            (by rw [← hm]; simp [σ])
          rw [← hm] at hcomp; simp [σ] at hcomp
        · have hcomp := getLast?_ne_of_isComplementary
            (isComplementary_theta_comp_tmMorph_pow m) (by rw [← hm]; simp [σ])
          rw [← hm] at hcomp; simp [σ] at hcomp

/-- Theorem `t:73free`: for every `α ∈ ExtReal` with `2⁺ ≤ α ≤ 7/3`, a nontrivial binary morphism
`h` is `α`-free if and only if `h = μ^n` or `h = θ ∘ μ^n` for some `n : ℕ`. -/
theorem seven_thirds_free_morphisms {α : ExtReal}
    (hlo : ExtReal.plus 2 ≤ α) (hhi : α ≤ ExtReal.ofReal (7 / 3))
    {h : WordMorphism Bool}
    (hne : h.mapLetter false ≠ [] ∨ h.mapLetter true ≠ []) :
    IsExtPowerFreeMorphism α h ↔
      ∃ n : ℕ, h = tmMorph.pow n ∨ h = thetaMorph.comp (tmMorph.pow n) := by
  constructor
  · intro hfree
    have hpres : ∀ w : List Bool, IsInfExtendible2Plus w →
        IsExtPowerFreeWord (ExtReal.ofReal (7 / 3)) (h.expand w) := fun w hw ↦
      (hfree w (hw.isExtPowerFreeWord hlo)).mono hhi
    exact seven_thirds_classification_core _ h rfl hne hpres
  · rintro ⟨n, rfl | rfl⟩
    · have h2α : ExtReal.ofReal 2 < α := lt_of_lt_of_le (ExtReal.ofReal_lt_plus 2) hlo
      exact (tmMorph_extPowerFree h2α).pow n
    · have h2α : ExtReal.ofReal 2 < α := lt_of_lt_of_le (ExtReal.ofReal_lt_plus 2) hlo
      exact (isExtPowerFreeMorphism_thetaMorph α).comp ((tmMorph_extPowerFree h2α).pow n)

/-- Corollary (`arxiv3.tex` L269): for `2⁺ ≤ α ≤ 7/3`, every `k`-uniform (`k ≥ 1`) `α`-free
binary morphism has length `k = 2 ^ n` for some `n : ℕ`. -/
theorem seven_thirds_uniform_lengths {α : ExtReal}
    (hlo : ExtReal.plus 2 ≤ α) (hhi : α ≤ ExtReal.ofReal (7 / 3))
    {k : ℕ} (hk : 1 ≤ k) {h : WordMorphism Bool}
    (hunif : IsUniformMorphism k h) (hfree : IsExtPowerFreeMorphism α h) :
    ∃ n : ℕ, k = 2 ^ n := by
  have hne : h.mapLetter false ≠ [] ∨ h.mapLetter true ≠ [] :=
    Or.inl (List.ne_nil_of_length_pos (by rw [hunif false]; exact hk))
  obtain ⟨n, rfl | rfl⟩ := (seven_thirds_free_morphisms hlo hhi hne).mp hfree
  · exact ⟨n, by rw [← hunif false, isUniformMorphism_tmMorph_pow n false]⟩
  · refine ⟨n, ?_⟩
    rw [← hunif false, WordMorphism.comp_mapLetter, expand_thetaMorph, List.length_bitCompl,
      isUniformMorphism_tmMorph_pow n false]

/-- Existence equivalence (`arxiv3.tex` L269): for `2⁺ ≤ α ≤ 7/3` and `k ≥ 1`, a `k`-uniform
`α`-free binary morphism exists if and only if `k = 2 ^ n` for some `n : ℕ`. -/
theorem exists_uniform_seven_thirds_free_iff {α : ExtReal}
    (hlo : ExtReal.plus 2 ≤ α) (hhi : α ≤ ExtReal.ofReal (7 / 3))
    {k : ℕ} (hk : 1 ≤ k) :
    (∃ h : WordMorphism Bool, IsUniformMorphism k h ∧ IsExtPowerFreeMorphism α h) ↔
      ∃ n : ℕ, k = 2 ^ n := by
  constructor
  · rintro ⟨h, hunif, hfree⟩
    exact seven_thirds_uniform_lengths hlo hhi hk hunif hfree
  · rintro ⟨n, rfl⟩
    have h2α : ExtReal.ofReal 2 < α := lt_of_lt_of_le (ExtReal.ofReal_lt_plus 2) hlo
    exact ⟨tmMorph.pow n, isUniformMorphism_tmMorph_pow n, (tmMorph_extPowerFree h2α).pow n⟩

end SevenThirdsMain

end Papers.arxiv_2310_15064
