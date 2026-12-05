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

public import Papers.arxiv_2310_15064.ClippedTM

/-!
# Theorem `t:below3` and Section 2.3 Remark (`arxiv3.tex`)

This module formalizes Section 2.3 and Theorem `t:below3` of Shallit, Shur, and Zorcic,
*Power-free complementary binary morphisms* (`arXiv:2310.15064`), inside
`namespace Papers.arxiv_2310_15064` under standard Lean axioms:

1. `no_almostThreeFree_three_or_six_uniform`, `no_almostThreeFree_three_uniform`, and
   `no_almostThreeFree_six_uniform` (Theorem `t:below3` (a)): proved unconditionally for all
   `1 < α < 3` in `ExtReal` without invoking Observation `o:necessary`, via square-forcing for
   `1 < α ≤ 2`, finite witness checks on `[2⁺, 14/5]`, and `(3 - 1 / m)⁺`-free clipped words
   `wB` on `(14/5, 3)`.
2. `clipTM_twelve_nine_violates_kobayashi_b3`: concrete witness from Section 2.3 that `clipTM 12 9`
   (`0 ↦ 011010010`, `1 ↦ 100101101`) violates Kobayashi's condition `(b3)` (along with
   `clipTM_six_nine_satisfies_kobayashi_b3` showing `clipTM 6 9` satisfies `(b3)`).
3. `exists_complementary_lt_three_free` and `exists_complementary_lt_three_free_pos` (Theorem
   `t:below3` (b)): for every `k ∉ {3, 6}`, there exists `1 < α < 3` and a `k`-uniform
   complementary `α`-free binary morphism.
-/

public section

namespace Papers.arxiv_2310_15064

open PaperLib

/-! ### 1. Power-Free Violation Helpers, Small Witness Words, and Finite Morphism Checks -/

section FiniteWitnesses

private def Violates (α : ExtReal) (L p : ℕ) : Prop :=
  match α with
  | .ofReal r => r ≤ (L : ℝ) / (p : ℝ)
  | .plus r => r < (L : ℝ) / (p : ℝ)

private lemma Violates.mono_ratio {α : ExtReal} {L₁ p₁ L₂ p₂ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hle : L₁ * p₂ ≤ L₂ * p₁) (h : Violates α L₁ p₁) :
    Violates α L₂ p₂ := by
  have hdiv : (L₁ : ℝ) / p₁ ≤ (L₂ : ℝ) / p₂ := by
    rw [div_le_div_iff₀ (by exact_mod_cast hp₁) (by exact_mod_cast hp₂)]
    exact_mod_cast hle
  cases α with
  | ofReal _ => exact le_trans h hdiv
  | plus _ => exact lt_of_lt_of_le h hdiv

private lemma exists_violates_of_not_isExtPowerFreeWord {β : Type*} {α : ExtReal}
    {w : List β} (hw : ¬ IsExtPowerFreeWord α w) :
    ∃ (u : List β) (p : ℕ), u <:+: w ∧ List.HasBoundedPeriod u p ∧ Violates α u.length p := by
  cases α with
  | ofReal _ =>
    rw [isExtPowerFreeWord_ofReal_iff, List.isPowerFreeWord_iff_hasBoundedPeriod] at hw
    push Not at hw; rcases hw with ⟨u, hu, p, hp, hle⟩; exact ⟨u, p, hu, hp, hle⟩
  | plus _ =>
    rw [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod] at hw
    push Not at hw; rcases hw with ⟨u, hu, p, hp, hlt⟩; exact ⟨u, p, hu, hp, hlt⟩

private lemma not_violates_of_isExtPowerFreeWord {β : Type*} {α : ExtReal}
    {w : List β} (hw : IsExtPowerFreeWord α w) {u : List β} (hu : u <:+: w) {p : ℕ}
    (hp : List.HasBoundedPeriod u p) : ¬ Violates α u.length p := by
  cases α with
  | ofReal _ =>
    exact (List.isPowerFreeWord_iff_hasBoundedPeriod.mp
      (isExtPowerFreeWord_ofReal_iff.mp hw)) u hu p hp
  | plus _ =>
    exact (List.isStrictPowerFreeWord_iff_hasBoundedPeriod.mp
      (isExtPowerFreeWord_plus_iff.mp hw)) u hu p hp

private lemma plus_le_of_not_le {α : ExtReal} {a b : ℝ} (hab : a ≤ b)
    (h : ¬ α ≤ ExtReal.ofReal b) : ExtReal.plus a ≤ α := by
  cases α with
  | ofReal _ =>
    simp only [ExtReal.ofReal_le_ofReal, not_le] at h
    exact ExtReal.plus_le_ofReal.mpr (lt_of_le_of_lt hab h)
  | plus _ =>
    simp only [ExtReal.plus_le_ofReal, not_lt] at h
    exact ExtReal.plus_le_plus.mpr (le_trans hab h)

private def isStrictRatioFreeBool (num den : ℕ) (w : List Bool) : Bool :=
  (List.range (den * w.length / num)).all fun p' ↦
    let p := p' + 1
    let L := num * p / den + 1
    (List.range (w.length + 1 - L)).all fun i ↦ !(hasBoundedPeriodBool ((w.drop i).take L) p)

private lemma isStrictRatioFree_of_bool {num den : ℕ} (hnum : 0 < num) (hden : 0 < den)
    (hden_le : den ≤ num) {w : List Bool} (hw : isStrictRatioFreeBool num den w = true) :
    IsExtPowerFreeWord (ExtReal.plus ((num : ℝ) / (den : ℝ))) w := by
  by_contra hnot
  obtain ⟨u, p, hu, hp, hv⟩ := exists_violates_of_not_isExtPowerFreeWord hnot
  have hnp : num * p < den * u.length := by
    have hlt := (div_lt_div_iff₀ (by exact_mod_cast hden : (0 : ℝ) < den)
      (by exact_mod_cast hp.pos : (0 : ℝ) < p)).mp hv
    exact_mod_cast (by linarith : (num : ℝ) * p < den * u.length)
  have huw : u.length ≤ w.length := hu.length_le
  have hnw : num * p < den * w.length := lt_of_lt_of_le hnp (Nat.mul_le_mul_left den huw)
  have hp_hi : p ≤ den * w.length / num :=
    (Nat.le_div_iff_mul_le hnum).mpr (by rw [Nat.mul_comm]; omega)
  have hp1 : 1 ≤ p := hp.pos
  set L := num * p / den + 1
  have hLu : L ≤ u.length := by
    have h1 := Nat.div_mul_le_self (num * p) den
    have h2 : (num * p / den) * den < u.length * den := by
      rw [Nat.mul_comm den u.length] at hnp; omega
    exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hden).mp h2)
  have hpL : p ≤ L := by
    have h1 : p * den ≤ num * p := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right p hden_le
    exact le_trans ((Nat.le_div_iff_mul_le hden).mpr h1) (Nat.le_succ _)
  rcases hu with ⟨pref, suff, hfull⟩
  have hlen : pref.length + u.length + suff.length = w.length := by
    simpa only [List.length_append] using congrArg List.length hfull
  have hi_mem : pref.length ∈ List.range (w.length + 1 - L) := by rw [List.mem_range]; omega
  have hp_mem : p - 1 ∈ List.range (den * w.length / num) := by rw [List.mem_range]; omega
  have htake : (w.drop pref.length).take L = u.take L := by
    have hd : w.drop pref.length = u ++ suff := by rw [← hfull, List.append_assoc, List.drop_left]
    rw [hd, List.take_append_of_le_length hLu]
  have hp_all := List.all_eq_true.mp hw (p - 1) hp_mem
  rw [show p - 1 + 1 = p by omega] at hp_all
  have hi_all := List.all_eq_true.mp hp_all pref.length hi_mem
  rw [htake, hasBoundedPeriodBool_of (hp.take hpL)] at hi_all
  exact absurd hi_all Bool.false_ne_true

private def listPrefixEq : ℕ → List Bool → List Bool → Bool
  | 0, _, _ => true
  | n + 1, a :: as, b :: bs => (a == b) && listPrefixEq n as bs
  | _ + 1, _, _ => false

private lemma listPrefixEq_eq_true : ∀ (n : ℕ) (xs ys : List Bool),
    listPrefixEq n xs ys = true → n ≤ xs.length ∧ n ≤ ys.length ∧ xs.take n = ys.take n
  | 0, _, _, _ => by simp
  | _ + 1, [], _, h => by simp [listPrefixEq] at h
  | _ + 1, _ :: _, [], h => by simp [listPrefixEq] at h
  | n + 1, a :: as, b :: bs, h => by
    simp only [listPrefixEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2, h3⟩ := listPrefixEq_eq_true n as bs h.2
    exact ⟨by simp; omega, by simp; omega, by simp [h.1, h3]⟩

private def slidePeriodBool (m : ℕ) : List Bool → List Bool → Bool
  | [], _ => false
  | _ :: _, [] => false
  | xs@(_ :: xs'), ys@(_ :: ys') => listPrefixEq m xs ys || slidePeriodBool m xs' ys'

private lemma slidePeriodBool_eq_true : ∀ (m : ℕ) (xs ys : List Bool),
    slidePeriodBool m xs ys = true →
    ∃ d : ℕ, d < xs.length ∧ d < ys.length ∧ listPrefixEq m (xs.drop d) (ys.drop d) = true
  | _, [], _, h => by simp [slidePeriodBool] at h
  | _, _ :: _, [], h => by simp [slidePeriodBool] at h
  | m, _ :: as, _ :: bs, h => by
    simp only [slidePeriodBool, Bool.or_eq_true] at h
    rcases h with h0 | hrec
    · exact ⟨0, by simp, by simp, by simpa using h0⟩
    · obtain ⟨d, hd1, hd2, hd3⟩ := slidePeriodBool_eq_true m as bs hrec
      exact ⟨d + 1, by simp; omega, by simp; omega, by simpa using hd3⟩

private def hasPeriodWitBool (num den p : ℕ) (w : List Bool) : Bool :=
  let L := (num * p + den - 1) / den
  1 ≤ p && p ≤ L && slidePeriodBool (L - p) w (w.drop p)

private lemma not_isExtPowerFreeWord_of_hasPeriodWitBool {num den p : ℕ} (hden : 0 < den)
    {w : List Bool} (hw : hasPeriodWitBool num den p w = true) {α : ExtReal}
    (hα : α ≤ ExtReal.ofReal ((num : ℝ) / (den : ℝ))) : ¬ IsExtPowerFreeWord α w := by
  dsimp only [hasPeriodWitBool] at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hp1, hpL⟩, hslide⟩
  set L := (num * p + den - 1) / den
  obtain ⟨d, _, hd2, hpref⟩ := slidePeriodBool_eq_true (L - p) w (w.drop p) hslide
  have hdrop_eq : (w.drop p).drop d = (w.drop d).drop p := by
    rw [List.drop_drop, List.drop_drop, Nat.add_comm]
  rw [hdrop_eq] at hpref
  obtain ⟨_, hlen_drop, htake_eq⟩ := listPrefixEq_eq_true (L - p) _ _ hpref
  have hLw : L ≤ (w.drop d).length := by
    simp only [List.length_drop] at hd2 hlen_drop ⊢; omega
  set u := (w.drop d).take L
  have hulen : u.length = L := List.length_take_of_le hLw
  have hper : List.HasBoundedPeriod u p := by
    rw [List.hasBoundedPeriod_iff_take_eq_drop]
    refine ⟨hp1, by omega, ?_⟩
    rw [hulen, List.take_take, Nat.min_eq_left (by omega), List.drop_take]
    exact htake_eq
  have hmul : num * p ≤ den * u.length := by
    have h1 := Nat.lt_div_mul_add hden (a := num * p + den - 1)
    change num * p + den - 1 < L * den + den at h1
    rw [hulen, Nat.mul_comm den L]; omega
  have hdiv : (num : ℝ) / (den : ℝ) ≤ (u.length : ℝ) / (p : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hden) (by exact_mod_cast (by omega : 0 < p))]
    exact_mod_cast (by rw [Nat.mul_comm den u.length] at hmul; exact hmul)
  intro hfree
  exact (List.isPowerFreeWord_iff_hasBoundedPeriod.mp
    (isExtPowerFreeWord_ofReal_iff.mp (hfree.mono hα))) u (drop_take_infix w d L) p hper hdiv

private def t24Bits : List Bool :=
  [false, true, true, false, true, false, false, true,
   true, false, false, true, false, true, true, false,
   true, false, false, true, false, true, true, false]

private def w2Bits : List Bool := [false, false, true, false, true, false, false]
private def w3Bits : List Bool :=
  [true, false, true, false, false, true, false, false, true, true]
private def w4Bits : List Bool :=
  [false, false, true, true, false, false, true, true, false, false, true, false]
private def w92Bits : List Bool :=
  [false, false, true, false, false, true, true, false, false, true, false, true, false,
   false, true, true, false, false, true, false, true, false, false, true, true, false, true]

private def witnessWords : List (List Bool) :=
  [t24Bits, w2Bits, w3Bits, w4Bits, w4Bits.reverse, w92Bits]

private lemma t24Bits_eq_infPrefix : t24Bits = List.infPrefix TauCeti.thueMorse 24 := by
  have h3 : List.infPrefix TauCeti.thueMorse 3 = [false, true, true] := by
    simpa [List.infPrefix_take] using congrArg (List.take 3) ThueMorse.infPrefix_thueMorse_sixteen
  have h24 : List.infPrefix TauCeti.thueMorse 24 =
      (tmMorph.pow 3).expand [false, true, true] := by
    rw [show (24 : ℕ) = 3 * 2 ^ 3 by decide, infPrefix_thueMorse_mul_two_pow, h3]
  rw [h24]; decide

private lemma isTwoPlusFree_t24Bits : IsExtPowerFreeWord (ExtReal.plus 2) t24Bits := by
  rw [t24Bits_eq_infPrefix, isExtPowerFreeWord_plus_iff]
  exact InfiniteWord.isStrictPowerFreeInf_iff_forall_infPrefix.mp
    InfiniteWord.isStrictPowerFreeInf_two_thueMorse 24

private lemma isPowerFree_w2Bits : IsExtPowerFreeWord (ExtReal.plus ((5 : ℝ) / 2)) w2Bits := by
  simpa using isStrictRatioFree_of_bool (by omega : 0 < 5) (by omega : 0 < 2)
    (by omega : 2 ≤ 5) (by decide : isStrictRatioFreeBool 5 2 w2Bits = true)

private lemma isPowerFree_w3Bits : IsExtPowerFreeWord (ExtReal.plus ((8 : ℝ) / 3)) w3Bits := by
  simpa using isStrictRatioFree_of_bool (by omega : 0 < 8) (by omega : 0 < 3)
    (by omega : 3 ≤ 8) (by decide : isStrictRatioFreeBool 8 3 w3Bits = true)

private lemma isPowerFree_w4Bits : IsExtPowerFreeWord (ExtReal.plus ((11 : ℝ) / 4)) w4Bits := by
  simpa using isStrictRatioFree_of_bool (by omega : 0 < 11) (by omega : 0 < 4)
    (by omega : 4 ≤ 11) (by decide : isStrictRatioFreeBool 11 4 w4Bits = true)

private lemma isPowerFree_w92Bits : IsExtPowerFreeWord (ExtReal.plus ((25 : ℝ) / 9)) w92Bits := by
  simpa using isStrictRatioFree_of_bool (by omega : 0 < 25) (by omega : 0 < 9)
    (by omega : 9 ≤ 25) (by decide : isStrictRatioFreeBool 25 9 w92Bits = true)

private lemma isExtPowerFree_witnessWords {α : ExtReal} {wi : ℕ}
    (h : (wi = 0 ∧ ExtReal.plus 2 ≤ α) ∨ (wi ≤ 1 ∧ ExtReal.plus ((5 : ℝ) / 2) ≤ α) ∨
      (wi ≤ 2 ∧ ExtReal.plus ((8 : ℝ) / 3) ≤ α) ∨
      (wi ≤ 4 ∧ ExtReal.plus ((11 : ℝ) / 4) ≤ α) ∨
      (wi ≤ 5 ∧ ExtReal.plus ((25 : ℝ) / 9) ≤ α)) :
    IsExtPowerFreeWord α (witnessWords.getD wi []) := by
  have go : ∀ {j : ℕ} {b : ℝ}, j ≤ 5 →
      (match j with
        | 0 => (2 : ℝ) | 1 => 5 / 2 | 2 => 8 / 3 | 3 | 4 => 11 / 4 | _ => 25 / 9) ≤ b →
      ExtReal.plus b ≤ α → IsExtPowerFreeWord α (witnessWords.getD j []) := by
    intro j b hj hle hα
    have hpb : ∀ {a : ℝ}, a ≤ b → ExtReal.plus a ≤ α :=
      fun hab ↦ (ExtReal.plus_le_plus.mpr hab).trans hα
    rcases j with _ | _ | _ | _ | _ | _ | _
    · exact isTwoPlusFree_t24Bits.mono (hpb hle)
    · exact isPowerFree_w2Bits.mono (hpb hle)
    · exact isPowerFree_w3Bits.mono (hpb hle)
    · exact isPowerFree_w4Bits.mono (hpb hle)
    · exact (isExtPowerFreeWord_reverse_iff.mpr isPowerFree_w4Bits).mono (hpb hle)
    · exact isPowerFree_w92Bits.mono (hpb hle)
    · omega
  rcases h with ⟨rfl, hα⟩ | ⟨hwi, hα⟩ | ⟨hwi, hα⟩ | ⟨hwi, hα⟩ | ⟨hwi, hα⟩
  · exact go (by omega) (by norm_num) hα
  · exact go (by omega) (by interval_cases wi <;> norm_num) hα
  · exact go (by omega) (by interval_cases wi <;> norm_num) hα
  · exact go (by omega) (by interval_cases wi <;> norm_num) hα
  · exact go hwi (by interval_cases wi <;> norm_num) hα

private def expandPair (h0 h1 : List Bool) : List Bool → List Bool
  | [] => []
  | b :: w => (if b then h1 else h0) ++ expandPair h0 h1 w

private lemma expand_eq_expandPair (h : WordMorphism Bool) (w : List Bool) :
    h.expand w = expandPair (h.mapLetter false) (h.mapLetter true) w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [WordMorphism.expand_cons, expandPair, ih]; cases b <;> rfl

private lemma two_plus_free_pair_word (a b : Bool) :
    IsExtPowerFreeWord (ExtReal.plus 2) [a, b] := by
  rw [isExtPowerFreeWord_two_plus_iff, List.isOverlapFreeWord_iff]
  rintro v hv ⟨c, x, rfl⟩
  have hlen := hv.length_le
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega

private def normHeadMorph (h : WordMorphism Bool) : WordMorphism Bool :=
  if (h.mapLetter false).head? = some true then thetaMorph.comp h else h

private lemma isUniformMorphism_normHeadMorph {k : ℕ} {h : WordMorphism Bool}
    (hunif : IsUniformMorphism k h) : IsUniformMorphism k (normHeadMorph h) := by
  dsimp only [normHeadMorph]; split_ifs
  · simpa using isUniformMorphism_comp (g := thetaMorph) (k₁ := 1)
      (fun b ↦ by cases b <;> rfl) hunif
  · exact hunif

private lemma isExtPowerFreeMorphism_normHeadMorph {α : ExtReal} {h : WordMorphism Bool}
    (hfree : IsExtPowerFreeMorphism α h) : IsExtPowerFreeMorphism α (normHeadMorph h) := by
  dsimp only [normHeadMorph]; split_ifs
  · exact (isExtPowerFreeMorphism_thetaMorph α).comp hfree
  · exact hfree

private lemma normHeadMorph_head_false {k : ℕ} (hk : 1 ≤ k) {h : WordMorphism Bool}
    (hunif : IsUniformMorphism k h) :
    ∃ t : List Bool, (normHeadMorph h).mapLetter false = false :: t := by
  have hlen : (h.mapLetter false).length = k := hunif false
  rcases h0 : h.mapLetter false with _ | ⟨a, r⟩
  · simp [h0] at hlen; omega
  · cases a
    · exact ⟨r, by simp [normHeadMorph, h0]⟩
    · exact ⟨r.bitCompl, by
        simp [normHeadMorph, h0, WordMorphism.comp_mapLetter, expand_thetaMorph]⟩

private def survCand (k : ℕ) : List (List Bool) :=
  (wordsOfLen k).filter fun u ↦ !(hasCubeRangeBool (2 * k / 3) (u ++ u))

private def allSurvPairs (k : ℕ) (p : List Bool → List Bool → Bool) : Bool :=
  let b := 2 * k / 3
  let c1 := survCand k
  ((wordsOfLen (k - 1)).map (false :: ·)).all fun h0 ↦
    hasCubeRangeBool b (h0 ++ h0) ||
      c1.all fun h1 ↦ hasCubeRangeBool b (h0 ++ h1) || hasCubeRangeBool b (h1 ++ h0) || p h0 h1

private lemma allSurvPairs_elim {k : ℕ} (hk : 1 ≤ k) {α : ExtReal} (h2 : ExtReal.plus 2 ≤ α)
    (h3 : α < ExtReal.ofReal 3) {h : WordMorphism Bool} (hunif : IsUniformMorphism k h)
    (hfree : IsExtPowerFreeMorphism α h) (hhead : ∃ t, h.mapLetter false = false :: t)
    {p : List Bool → List Bool → Bool} (hp : allSurvPairs k p = true) :
    p (h.mapLetter false) (h.mapLetter true) = true := by
  set h0 := h.mapLetter false; set h1 := h.mapLetter true
  have hcf : ∀ a b : Bool,
      hasCubeRangeBool (2 * k / 3) (h.mapLetter a ++ h.mapLetter b) = false := by
    intro a b; refine Bool.eq_false_iff.mpr fun ht ↦ ?_
    have himg := hfree [a, b] ((two_plus_free_pair_word a b).mono h2)
    rw [WordMorphism.expand_cons, WordMorphism.expand_singleton] at himg
    exact not_isCubefreeWord_of_hasCubeRangeBool_true ht (himg.mono h3.le)
  rcases hhead with ⟨t, ht⟩
  have htlen : t.length = k - 1 := by
    have := congrArg List.length ht; rw [hunif false] at this; simp at this; omega
  have hm0 : h0 ∈ (wordsOfLen (k - 1)).map (false :: ·) :=
    List.mem_map.mpr ⟨t, mem_wordsOfLen (k - 1) t htlen, ht.symm⟩
  have hm1 : h1 ∈ survCand k :=
    List.mem_filter.mpr ⟨mem_wordsOfLen k h1 (hunif true), by rw [hcf true true]; rfl⟩
  have h0_ok := List.all_eq_true.mp hp h0 hm0
  rw [hcf false false, Bool.false_or] at h0_ok
  have h1_ok := List.all_eq_true.mp h0_ok h1 hm1
  rw [hcf false true, hcf true false, Bool.false_or, Bool.false_or] at h1_ok
  exact h1_ok

private def commonPrefixLen : List Bool → List Bool → ℕ
  | a :: as, b :: bs => if a == b then commonPrefixLen as bs + 1 else 0
  | _, _ => 0

private def commonPrefix (u v : List Bool) : List Bool := u.take (commonPrefixLen u v)
private def commonSuffixLen (u v : List Bool) : ℕ := commonPrefixLen u.reverse v.reverse
private def commonSuffix (u v : List Bool) : List Bool :=
  (commonPrefix u.reverse v.reverse).reverse

private lemma commonPrefixLen_le_left : ∀ u v : List Bool, commonPrefixLen u v ≤ u.length
  | [], _ => by simp [commonPrefixLen]
  | _ :: _, [] => by simp [commonPrefixLen]
  | a :: as, b :: bs => by
    simp only [commonPrefixLen, List.length_cons]
    split_ifs <;> [exact Nat.succ_le_succ (commonPrefixLen_le_left as bs); omega]

private lemma commonPrefix_prefix_left (u v : List Bool) : commonPrefix u v <+: u :=
  List.take_prefix _ u

private lemma commonPrefix_prefix_right : ∀ u v : List Bool, commonPrefix u v <+: v
  | [], _ => by simp [commonPrefix, commonPrefixLen]
  | _ :: _, [] => by simp [commonPrefix, commonPrefixLen]
  | a :: as, b :: bs => by
    simp only [commonPrefix, commonPrefixLen]
    split_ifs with hab
    · have heq : a = b := beq_iff_eq.mp hab; subst heq; rw [List.take_succ_cons]
      exact List.cons_prefix_cons.mpr ⟨rfl, commonPrefix_prefix_right as bs⟩
    · simp

private lemma length_commonPrefix (u v : List Bool) :
    (commonPrefix u v).length = commonPrefixLen u v :=
  List.length_take_of_le (commonPrefixLen_le_left u v)

private lemma commonSuffix_suffix_left (u v : List Bool) : commonSuffix u v <:+ u := by
  simpa [commonSuffix] using List.reverse_suffix.mpr (commonPrefix_prefix_left u.reverse v.reverse)

private lemma commonSuffix_suffix_right (u v : List Bool) : commonSuffix u v <:+ v := by
  simpa [commonSuffix] using List.reverse_suffix.mpr (commonPrefix_prefix_right u.reverse v.reverse)

private lemma length_commonSuffix (u v : List Bool) :
    (commonSuffix u v).length = commonSuffixLen u v := by
  simp [commonSuffix, commonSuffixLen, length_commonPrefix]

private def checkPairsInterval (k : ℕ) (checks : List (ℕ × ℕ)) (num den : ℕ) : Bool :=
  allSurvPairs k fun h0 h1 ↦
    checks.any fun (wi, p) ↦ hasPeriodWitBool num den p (expandPair h0 h1 (witnessWords.getD wi []))

private lemma survPairs_three_lpls :
    allSurvPairs 3 (fun h0 h1 ↦
      decide (2 ≤ commonPrefixLen h0 h1 + commonSuffixLen h0 h1)) = true := by decide

private lemma survPairs_six_lpls :
    allSurvPairs 6 (fun h0 h1 ↦
      decide (2 ≤ commonPrefixLen h0 h1 + commonSuffixLen h0 h1)) = true := by decide

private lemma survPairs_three_i1 : checkPairsInterval 3 [(0, 3)] 5 2 = true := by decide
private lemma survPairs_three_i2 : checkPairsInterval 3 [(0, 3)] 8 3 = true := by decide
private lemma survPairs_three_i3 : checkPairsInterval 3 [(0, 3), (1, 6)] 11 4 = true := by decide
private lemma survPairs_three_i4 : checkPairsInterval 3 [(0, 3), (1, 6)] 67 24 = true := by decide
private lemma survPairs_three_i5 : checkPairsInterval 3 [(0, 3), (1, 6)] 14 5 = true := by decide

private lemma survPairs_six_i1 :
    checkPairsInterval 6 [(0, 2), (0, 3), (0, 6)] 5 2 = true := by decide
private lemma survPairs_six_i2 :
    checkPairsInterval 6 [(0, 3), (0, 6), (1, 12)] 8 3 = true := by decide
private lemma survPairs_six_i3 :
    checkPairsInterval 6 [(0, 6), (1, 12), (2, 18)] 11 4 = true := by decide
private lemma survPairs_six_i4 :
    checkPairsInterval 6 [(0, 6), (1, 12), (2, 18), (3, 24), (4, 24)] 67 24 = true := by decide
private lemma survPairs_six_i5 :
    checkPairsInterval 6 [(0, 6), (1, 12), (2, 18), (3, 24), (4, 24), (5, 54)] 14 5 = true := by
  decide

private lemma survPairs_small_exp_elim {k : ℕ} (hk : k = 3 ∨ k = 6) {α : ExtReal}
    (h2 : ExtReal.plus 2 ≤ α) (h14 : α ≤ ExtReal.ofReal ((14 : ℝ) / 5))
    {h : WordMorphism Bool} (hunif : IsUniformMorphism k h)
    (hfree : IsExtPowerFreeMorphism α h) : False := by
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  set h' := normHeadMorph h
  have hunif' := isUniformMorphism_normHeadMorph hunif
  have hfree' := isExtPowerFreeMorphism_normHeadMorph hfree
  have h3 : α < ExtReal.ofReal 3 :=
    lt_of_le_of_lt h14 (by simp only [ExtReal.ofReal_lt_ofReal]; norm_num)
  have run : ∀ {num den : ℕ} {c₃ c₆ : List (ℕ × ℕ)} (wmax : ℕ),
      checkPairsInterval 3 c₃ num den = true → checkPairsInterval 6 c₆ num den = true →
      0 < den → c₃.all (fun q ↦ decide (q.1 ≤ wmax)) = true →
      c₆.all (fun q ↦ decide (q.1 ≤ wmax)) = true →
      (∀ wi ≤ wmax, IsExtPowerFreeWord α (witnessWords.getD wi [])) →
      α ≤ ExtReal.ofReal ((num : ℝ) / (den : ℝ)) → False := by
    intro num den c₃ c₆ wmax h₃ h₆ hden hm₃ hm₆ hwits hα
    have hchk : checkPairsInterval k (if k = 3 then c₃ else c₆) num den = true := by
      rcases hk with rfl | rfl <;> assumption
    have hwmax : (if k = 3 then c₃ else c₆).all (fun q ↦ decide (q.1 ≤ wmax)) = true := by
      rcases hk with rfl | rfl <;> assumption
    have h1 := allSurvPairs_elim hk1 h2 h3 hunif' hfree' (normHeadMorph_head_false hk1 hunif) hchk
    simp only [List.any_eq_true] at h1
    rcases h1 with ⟨⟨wi, p⟩, hwimem, hper⟩
    have himg := hfree' (witnessWords.getD wi [])
      (hwits wi (of_decide_eq_true (List.all_eq_true.mp hwmax (wi, p) hwimem)))
    rw [expand_eq_expandPair] at himg
    exact not_isExtPowerFreeWord_of_hasPeriodWitBool hden hper hα himg
  by_cases h52 : α ≤ ExtReal.ofReal ((5 : ℝ) / 2)
  · exact run 0 survPairs_three_i1 survPairs_six_i1 (by omega) (by decide) (by decide)
      (fun _ hw ↦ isExtPowerFree_witnessWords (Or.inl ⟨by omega, h2⟩)) h52
  have h52p := plus_le_of_not_le le_rfl h52
  by_cases h83 : α ≤ ExtReal.ofReal ((8 : ℝ) / 3)
  · exact run 1 survPairs_three_i2 survPairs_six_i2 (by omega) (by decide) (by decide)
      (fun _ hw ↦ isExtPowerFree_witnessWords (Or.inr (Or.inl ⟨hw, h52p⟩))) h83
  have h83p := plus_le_of_not_le le_rfl h83
  by_cases h114 : α ≤ ExtReal.ofReal ((11 : ℝ) / 4)
  · exact run 2 survPairs_three_i3 survPairs_six_i3 (by omega) (by decide) (by decide)
      (fun _ hw ↦ isExtPowerFree_witnessWords (Or.inr (Or.inr (Or.inl ⟨hw, h83p⟩)))) h114
  have h114p := plus_le_of_not_le le_rfl h114
  by_cases h67 : α ≤ ExtReal.ofReal ((67 : ℝ) / 24)
  · exact run 4 survPairs_three_i4 survPairs_six_i4 (by omega) (by decide) (by decide)
      (fun _ hw ↦ isExtPowerFree_witnessWords (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, h114p⟩))))) h67
  have h259p : ExtReal.plus ((25 : ℝ) / 9) ≤ α := plus_le_of_not_le (by norm_num) h67
  exact run 5 survPairs_three_i5 survPairs_six_i5 (by omega) (by decide) (by decide)
    (fun _ hw ↦ isExtPowerFree_witnessWords (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, h259p⟩))))) h14

end FiniteWitnesses

/-! ### 2. The Clipped Bridge Words `wB` and `(14/5, 3)` Elimination -/

section LargeExponentBridge

private def wB (v : List Bool) (hv : v ≠ []) : List Bool :=
  let b := v.getLast hv
  [!b] ++ v ++ v ++ v.dropLast ++ [!b]

private lemma length_wB {v : List Bool} (hv : v ≠ []) : (wB v hv).length = 3 * v.length + 1 := by
  have h1 : 1 ≤ v.length := List.length_pos_of_ne_nil hv
  simp [wB, List.length_dropLast]; omega

private lemma wB_bitCompl {v : List Bool} (hv : v ≠ []) :
    wB v.bitCompl (by simpa [List.bitCompl_def] using hv) = (wB v hv).bitCompl := by
  have hv' : v.bitCompl ≠ [] := by simpa [List.bitCompl_def] using hv
  have hlast : v.bitCompl.getLast hv' = !(v.getLast hv) := by
    simp only [List.bitCompl_def, List.getLast_map]
  have hdrop : v.bitCompl.dropLast = v.dropLast.bitCompl := by
    rw [List.bitCompl_def, ← List.map_dropLast, ← List.bitCompl_def]
  simp only [wB, List.bitCompl_def] at hlast hdrop ⊢
  rw [hlast, hdrop]; simp only [List.map_append, List.map_cons, List.map_nil]

private lemma infSlice_thueMorse_lt_sixteen {s m : ℕ} (hm : s + m ≤ 16) :
    List.infSlice TauCeti.thueMorse s m =
      ([false, true, true, false, true, false, false, true,
        true, false, false, true, false, true, true, false].drop s).take m := by
  refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
  have hjm : j < m := by simpa using hj
  have h := congrArg (·[s + j]?) ThueMorse.infPrefix_thueMorse_sixteen
  rw [List.getElem?_infPrefix, ite_eq_left_iff.mpr (by omega),
    List.getElem?_eq_getElem (by simp; omega)] at h
  simp only [List.getElem_infSlice, List.getElem_take, List.getElem_drop]
  exact Option.some.inj h

private lemma not_isFactorOfInf_a_a_na_a_a_thueMorse (a : Bool) :
    ¬ List.IsFactorOfInf [a, a, !a, a, a] TauCeti.thueMorse := by
  intro h; obtain ⟨s, hs⟩ := List.isFactorOfInf_iff.mp h
  have hget : ∀ j (hj : j < 5), TauCeti.thueMorse (s + j) = [a, a, !a, a, a][j]'hj := by
    intro j hj; have hq := congrArg (·[j]?) hs
    rw [List.getElem?_infSlice, List.getElem?_eq_getElem (by simp; omega),
      ite_eq_left_iff.mpr (by intro hlt; exfalso; apply hlt; simp; omega)] at hq
    exact Option.some.inj hq
  have h01 : TauCeti.thueMorse s = TauCeti.thueMorse (s + 1) := by
    simpa using (hget 0 (by omega)).trans (hget 1 (by omega)).symm
  have h34 : TauCeti.thueMorse (s + 3) = TauCeti.thueMorse (s + 4) := by
    simpa using (hget 3 (by omega)).trans (hget 4 (by omega)).symm
  rcases Nat.even_or_odd s with hev | ⟨m, rfl⟩
  · exact ThueMorse.thueMorse_ne_succ_of_even hev h01
  · have hev2 : Even (2 * m + 1 + 3) := ⟨m + 2, by omega⟩
    exact ThueMorse.thueMorse_ne_succ_of_even hev2 (by simpa [Nat.add_assoc] using h34)

private lemma infSlice_thueMorse_four_prefix (s k : ℕ) (hk : 4 ≤ k) :
    List.infSlice TauCeti.thueMorse s 4 <+: List.infSlice TauCeti.thueMorse s k := by
  refine ⟨List.infSlice TauCeti.thueMorse (s + 4) (k - 4),
    List.ext_getElem (by simp; omega) fun j _ _ ↦ ?_⟩
  by_cases hj4 : j < 4
  · rw [List.getElem_append_left (by simp [hj4])]; simp [List.getElem_infSlice]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_infSlice, List.getElem_infSlice]; congr 1; omega

private lemma infSlice_thueMorse_four_suffix (s k : ℕ) (hk : 4 ≤ k) :
    List.infSlice TauCeti.thueMorse (s + k - 4) 4 <:+ List.infSlice TauCeti.thueMorse s k := by
  refine ⟨List.infSlice TauCeti.thueMorse s (k - 4),
    List.ext_getElem (by simp; omega) fun j _ _ ↦ ?_⟩
  by_cases hjk : j < k - 4
  · rw [List.getElem_append_left (by simp [hjk])]; simp [List.getElem_infSlice]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_infSlice, List.getElem_infSlice]; congr 1; omega

private lemma thueMorse_lt_sixteen {r : ℕ} (hr : r < 16) :
    TauCeti.thueMorse r = [false, true, true, false, true, false, false, true,
      true, false, false, true, false, true, true, false][r]'(by simpa using hr) := by
  simpa [List.getElem?_infPrefix, hr] using congrArg (·[r]?) ThueMorse.infPrefix_thueMorse_sixteen

private lemma infSlice_thueMorse_eight_add_one (q : ℕ) :
    List.infSlice TauCeti.thueMorse (8 * q + 1) 4 =
      if TauCeti.thueMorse q then [false, false, true, false]
      else [true, true, false, true] := by
  have h8 : ∀ r, r < 8 →
      TauCeti.thueMorse (8 * q + r) = xor (TauCeti.thueMorse q) (TauCeti.thueMorse r) := by
    intro r hr; rw [show 8 * q + r = q * 2 ^ 3 + r by omega]
    exact ThueMorse.thueMorse_mul_two_pow_add hr
  have h4 : List.infSlice TauCeti.thueMorse (8 * q + 1) 4 =
      [TauCeti.thueMorse (8 * q + 1), TauCeti.thueMorse (8 * q + 2),
       TauCeti.thueMorse (8 * q + 3), TauCeti.thueMorse (8 * q + 4)] := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rcases j with _ | _ | _ | _ | j' <;> [rfl; rfl; rfl; rfl; (simp at hj; omega)]
  rw [h4, show 8 * q + 1 + 1 = 8 * q + 2 by omega, show 8 * q + 1 + 2 = 8 * q + 3 by omega,
    show 8 * q + 1 + 3 = 8 * q + 4 by omega, h8 1 (by decide), h8 2 (by decide),
    h8 3 (by decide), h8 4 (by decide), thueMorse_lt_sixteen (by decide : 1 < 16),
    thueMorse_lt_sixteen (by decide : 2 < 16), thueMorse_lt_sixteen (by decide : 3 < 16),
    thueMorse_lt_sixteen (by decide : 4 < 16)]
  cases TauCeti.thueMorse q <;> rfl

private def sForMod8 (m : ℕ) : ℕ :=
  if m % 8 = 1 then 4 else if m % 8 = 5 then 0 else 6

private lemma shapeA_infSlice_sForMod8 {m : ℕ} (hm5 : 5 ≤ m)
    (hmod : m % 8 = 1 ∨ m % 8 = 5 ∨ m % 8 = 7) :
    ([false, true, true, false] <+: List.infSlice TauCeti.thueMorse (sForMod8 m) m ∨
      [true, false, false, true] <+: List.infSlice TauCeti.thueMorse (sForMod8 m) m) ∧
    ([false, false, true, false] <:+ List.infSlice TauCeti.thueMorse (sForMod8 m) m ∨
      [true, true, false, true] <:+ List.infSlice TauCeti.thueMorse (sForMod8 m) m) := by
  have hsuf : ∀ s q, s + m - 4 = 8 * q + 1 →
      [false, false, true, false] <:+ List.infSlice TauCeti.thueMorse s m ∨
        [true, true, false, true] <:+ List.infSlice TauCeti.thueMorse s m := by
    intro s q hq
    have h4 := infSlice_thueMorse_four_suffix s m (by omega)
    rw [hq, infSlice_thueMorse_eight_add_one q] at h4
    cases hqb : TauCeti.thueMorse q
    · simp only [hqb, Bool.false_eq_true, ↓reduceIte] at h4; exact Or.inr h4
    · simp only [hqb, ↓reduceIte] at h4; exact Or.inl h4
  rcases hmod with h1 | h5 | h7
  · simp only [sForMod8, h1, ↓reduceIte]
    have hpre := infSlice_thueMorse_four_prefix 4 m (by omega)
    rw [infSlice_thueMorse_lt_sixteen (by decide)] at hpre
    exact ⟨Or.inr (by simpa using hpre), hsuf 4 (m / 8) (by omega)⟩
  · simp only [sForMod8, h5, show (5 = 1) = False by decide, ↓reduceIte]
    have hpre := infSlice_thueMorse_four_prefix 0 m (by omega)
    rw [infSlice_thueMorse_lt_sixteen (by decide)] at hpre
    exact ⟨Or.inl (by simpa using hpre), hsuf 0 (m / 8) (by omega)⟩
  · simp only [sForMod8, h7, show (7 = 1) = False by decide,
      show (7 = 5) = False by decide, ↓reduceIte]
    have hpre := infSlice_thueMorse_four_prefix 6 m (by omega)
    rw [infSlice_thueMorse_lt_sixteen (by decide)] at hpre
    exact ⟨Or.inl (by simpa using hpre), hsuf 6 (m / 8 + 1) (by omega)⟩

private lemma not_cube_wB_small {m : ℕ} (hm : m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 13) :
    let v := List.infSlice TauCeti.thueMorse (sForMod8 m) m
    ∀ hv : v ≠ [], hasCubeRangeBool (m - 1) (wB v hv) = false := by
  intro v hv
  have hcheck : ∀ u : List Bool, (hu : u ≠ []) → v = u →
      hasCubeRangeBool (m - 1) (wB u hu) = false → hasCubeRangeBool (m - 1) (wB v hv) = false :=
    fun u _ heq hval ↦ by subst heq; exact hval
  rcases hm with rfl | rfl | rfl | rfl <;>
    exact hcheck _ (by decide) (infSlice_thueMorse_lt_sixteen (by decide)) (by decide)

private lemma wB_no_cube_suffix_le4_0010 {v X : List Bool} (hm12 : 12 ≤ v.length)
    (hv_ovf : List.IsOverlapFreeWord v) (hs0 : [false, false, true, false] <:+ v)
    (hp1 : 1 ≤ X.length) (hp4 : X.length ≤ 4)
    (hsuf : X ++ X ++ X <:+ wB v (List.ne_nil_of_length_pos (by omega))) : False := by
  set m := v.length
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases hs0 with ⟨L0, hL0⟩
  have hL0_len : L0.length = m - 4 := by
    have h := congrArg List.length hL0
    simp only [List.length_append, List.length_cons, List.length_nil] at h; omega
  set L1 := L0.take (L0.length - 8); set u8 := L0.drop (L0.length - 8)
  have hu8_len : u8.length = 8 := by simp [u8, hL0_len]; omega
  have hv_split : L1 ++ (u8 ++ [false, false, true, false]) = v := by
    rw [← List.append_assoc, List.take_append_drop, hL0]
  have hT_ovf : List.IsOverlapFreeWord (u8 ++ [false, false, true, false]) :=
    hv_ovf.of_suffix ⟨L1, hv_split⟩
  have hb_eq : v.getLast hv_ne = false := by
    have hq := congrArg List.getLast? hL0
    rw [List.getLast?_eq_some_getLast hv_ne, List.getLast?_append_of_ne_nil _ (by simp)] at hq
    exact Option.some.inj (by simpa using hq.symm)
  have hv_dl : v.dropLast = L1 ++ u8 ++ [false, false, true] := by
    have hlast : v = (L1 ++ u8 ++ [false, false, true]) ++ [false] := by
      simp [List.append_assoc, hv_split]
    rw [hlast, List.dropLast_concat]
  have hwB_suf : u8 ++ [false, false, true, true] <:+ wB v hv_ne := by
    refine ⟨[true] ++ v ++ v ++ L1, ?_⟩
    simp only [wB, hb_eq, Bool.not_false, hv_dl, List.append_assoc]; rfl
  have hlen3 : (X ++ X ++ X).length ≤ (u8 ++ [false, false, true, true]).length := by
    simp [hu8_len]; omega
  have hX_suf : X ++ X ++ X <:+ u8 ++ [false, false, true, true] := by
    rcases List.suffix_or_suffix_of_suffix hsuf hwB_suf with h | h
    · exact h
    · have := h.length_le; exact ⟨[], by simpa using (h.eq_of_length (by omega)).symm⟩
  rcases hX_suf with ⟨P, hP⟩
  have hP_len : P.length = 12 - 3 * X.length := by
    have := congrArg List.length hP; simp [hu8_len] at this; omega
  rcases X with _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | X'⟩⟩⟩⟩
  · simp at hp1
  · have hP' : P ++ [c, c, c] = u8 ++ [false, false, true, true] := by simpa using hP
    have hd := congrArg (List.drop 9) hP'; simp only [List.length_cons, List.length_nil] at hP_len
    rw [List.drop_left' (by omega : P.length = 9), List.drop_append,
      List.drop_eq_nil_of_le (by rw [hu8_len]; omega), List.nil_append, hu8_len] at hd
    cases c <;> simp at hd
  · have hP' : (P ++ [c, d]) ++ [c, d, c, d] = u8 ++ [false, false, true, true] := by
      simpa [List.append_assoc] using hP
    have hd := congrArg (List.drop 8) hP'; simp only [List.length_cons, List.length_nil] at hP_len
    rw [List.drop_left' (by simp; omega : (P ++ [c, d]).length = 8), List.drop_append,
      List.drop_eq_nil_of_le (by rw [hu8_len]), List.nil_append, hu8_len] at hd
    cases c <;> cases d <;> simp at hd
  · have hP' : (P ++ [c, d, e, c, d]) ++ [e, c, d, e] = u8 ++ [false, false, true, true] := by
      simpa [List.append_assoc] using hP
    have hd := congrArg (List.drop 8) hP'; simp only [List.length_cons, List.length_nil] at hP_len
    rw [List.drop_left' (by simp; omega : (P ++ [c, d, e, c, d]).length = 8), List.drop_append,
      List.drop_eq_nil_of_le (by rw [hu8_len]), List.nil_append, hu8_len] at hd
    cases e <;> simp at hd
  · simp only [List.length_cons, List.length_nil] at hP_len
    have hP_nil : P = [] := List.length_eq_zero_iff.mp (by omega)
    have hP' : [c, d, e, f, c, d, e, f] ++ [c, d, e, f] = u8 ++ [false, false, true, true] := by
      simpa [hP_nil, List.append_assoc] using hP
    obtain ⟨hT_eq, hX_val⟩ := List.append_inj hP' (by simp [hu8_len])
    simp only [List.cons.injEq, and_true] at hX_val
    rcases hX_val with ⟨rfl, rfl, rfl, rfl⟩
    rw [← hT_eq] at hT_ovf; exact absurd (isOverlapFreeBool_of hT_ovf) (by decide)
  · simp only [List.length_cons] at hp4; omega

private lemma wB_W_infix_expand {v : List Bool} (hv_ne : v ≠ []) :
    let b := v.getLast hv_ne
    [(!b)] ++ v ++ v ++ v.dropLast <:+:
      (clipFactorMorph v).expand [true, false, false, false] := by
  intro b
  have hv_last : v.dropLast ++ [b] = v := List.dropLast_append_getLast hv_ne
  have hv_compl_ne : v.bitCompl ≠ [] := by simpa [List.bitCompl_def] using hv_ne
  have hvc : v.bitCompl.dropLast ++ [!b] = v.bitCompl := by
    have h1 := List.dropLast_append_getLast hv_compl_ne
    have hlast : v.bitCompl.getLast hv_compl_ne = !b := by
      simp [b, List.bitCompl_def, List.getLast_map]
    rw [hlast] at h1; exact h1
  refine ⟨v.bitCompl.dropLast, [b], ?_⟩
  simp only [WordMorphism.expand_cons, WordMorphism.expand_nil, clipFactorMorph_true,
    clipFactorMorph_false, List.append_nil]
  calc v.bitCompl.dropLast ++ ([!b] ++ v ++ v ++ v.dropLast) ++ [b]
      = (v.bitCompl.dropLast ++ [!b]) ++ (v ++ (v ++ (v.dropLast ++ [b]))) := by
        simp only [List.append_assoc]
    _ = v.bitCompl ++ (v ++ (v ++ v)) := by rw [hvc, hv_last]

private lemma wB_W_no_long_periodic {v : List Bool}
    (hv_ovf : List.IsOverlapFreeWord v)
    (hno0 : ¬ ([false, false, true, false, false] <:+: v))
    (hno1 : ¬ ([true, true, false, true, true] <:+: v))
    (hp : [false, true, true, false] <+: v)
    (hs : [false, false, true, false] <:+ v ∨ [true, true, false, true] <:+ v)
    {U : List Bool} {p : ℕ} (hp1 : 1 ≤ p) (hpm : p < v.length)
    (hper : List.HasBoundedPeriod U p) (h2p5 : 2 * p + 5 ≤ U.length)
    (hU_W : U <:+: ([!(v.getLast (List.ne_nil_of_length_pos (by omega)))] ++ v ++ v ++
      v.dropLast)) : False := by
  set m := v.length
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases hU_W.trans (wB_W_infix_expand hv_ne) with ⟨pref', suff', hfull'⟩
  obtain ⟨i, M, hi5, hM, hMi⟩ := exists_marker_in_long_periodic hv_ovf (Or.inl hp) hs hfull'
    hper h2p5
  have hlen_c : pref'.length + U.length + suff'.length =
      ((clipFactorMorph v).expand [true, false, false, false]).length := by
    simpa [List.length_append, Nat.add_assoc] using congrArg List.length hfull'
  have hM_shift : ∀ {j : ℕ} (hj : j + 5 ≤ U.length),
      (∀ t (ht : t < 5), U[j + t]'(by omega) = U[i + t]'(by omega)) →
      (pref'.length + j + markerShift M) % m = 0 := by
    intro j hj hget
    have hMj : (U.drop j).take 5 = M := by
      rw [← hMi]
      refine List.ext_getElem (by simp [List.length_take]; omega) fun t ht₁ _ ↦ ?_
      have ht5 : t < 5 := by simp only [List.length_take] at ht₁; omega
      simp only [List.getElem_take, List.getElem_drop]; exact hget t ht5
    exact marker_pos_mod_eq hv_ovf hno0 hno1 (Or.inl hp) hs hM (by omega)
      ((drop_take_infix_eq hfull' hj).symm.trans hMj)
  have hs1 := hM_shift hi5 fun _ _ ↦ rfl
  have hper_idx : ∀ k (hk : k + p < U.length), U[k]'(by omega) = U[k + p]'hk :=
    fun k hk ↦ hper.getElem_eq_add hk
  have hs2 : ∃ s₂ : ℕ, (s₂ + markerShift M) % m = 0 ∧
      (s₂ + p = pref'.length + i ∨ pref'.length + i + p = s₂) := by
    by_cases hpi : p ≤ i
    · exact ⟨pref'.length + (i - p), hM_shift (by omega) fun t ht ↦
        (hper_idx (i - p + t) (by omega)).trans (by congr 1; omega), Or.inl (by omega)⟩
    · exact ⟨pref'.length + (i + p), hM_shift (by omega) fun t ht ↦
        (show U[i + p + t]'(by omega) = U[i + t + p]'(by omega) by congr 1; omega).trans
          (hper_idx (i + t) (by omega)).symm, Or.inr (by omega)⟩
  rcases hs2 with ⟨s₂, hs2_mod, hrel⟩
  have hd1 : m ∣ pref'.length + i + markerShift M := Nat.dvd_of_mod_eq_zero hs1
  have hd2 : m ∣ s₂ + markerShift M := Nat.dvd_of_mod_eq_zero hs2_mod
  have hdvd : m ∣ p := by
    rcases hrel with hrel | hrel
    · exact (Nat.dvd_add_right hd2).mp (by
        rw [show pref'.length + i + markerShift M = (s₂ + markerShift M) + p by omega] at hd1
        exact hd1)
    · exact (Nat.dvd_add_right hd1).mp (by
        rw [show s₂ + markerShift M = (pref'.length + i + markerShift M) + p by omega] at hd2
        exact hd2)
  exact absurd (Nat.le_of_dvd hp1 hdvd) (by omega)

private lemma wB_shape_a_no_cube_lt_m {v : List Bool} (hm15 : 15 ≤ v.length)
    (hv_ovf : List.IsOverlapFreeWord v)
    (hno0 : ¬ ([false, false, true, false, false] <:+: v))
    (hno1 : ¬ ([true, true, false, true, true] <:+: v))
    (hp : [false, true, true, false] <+: v)
    (hs : [false, false, true, false] <:+ v ∨ [true, true, false, true] <:+ v)
    {X : List Bool} (hp1 : 1 ≤ X.length) (hpm : X.length < v.length)
    (hinf : X ++ X ++ X <:+: wB v (List.ne_nil_of_length_pos (by omega))) : False := by
  set m := v.length; set p := X.length
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  set b := v.getLast hv_ne
  set W := [!b] ++ v ++ v ++ v.dropLast
  have hwB_eq : wB v hv_ne = W ++ [!b] := rfl
  rcases hinf with ⟨pref, suff, hfull⟩
  by_cases hsuff : suff = []
  · subst hsuff
    have hsuf_X : X ++ X ++ X <:+ wB v hv_ne := ⟨pref, by simpa using hfull⟩
    by_cases hp4 : p ≤ 4
    · rcases hs with hs0 | hs1
      · exact wB_no_cube_suffix_le4_0010 (by omega) hv_ovf hs0 hp1 hp4 hsuf_X
      · have hvc_suf : X.bitCompl ++ X.bitCompl ++ X.bitCompl <:+
            wB v.bitCompl (by simpa [List.bitCompl_def] using hv_ne) := by
          rw [wB_bitCompl hv_ne]; simpa [List.bitCompl_def, List.map_append] using hsuf_X.map (!·)
        exact wB_no_cube_suffix_le4_0010 (by simpa [List.length_bitCompl] using by omega)
          (isOverlapFreeWord_bitCompl hv_ovf)
          (by simpa [List.bitCompl_def] using hs1.map (!·))
          (by simpa [List.length_bitCompl] using hp1)
          (by simpa [List.length_bitCompl] using hp4) hvc_suf
    · have hU'_suf : (X ++ X ++ X).dropLast <:+ W := by
        have hdl := congrArg List.dropLast hfull
        have hne_cube : X ++ X ++ X ≠ [] :=
          List.ne_nil_of_length_pos (by simp only [List.length_append]; omega)
        rw [List.append_nil, List.dropLast_append_of_ne_nil hne_cube, hwB_eq,
          List.dropLast_concat] at hdl
        exact ⟨pref, hdl⟩
      have hU'_len : ((X ++ X ++ X).dropLast).length = 3 * p - 1 := by
        simp only [List.length_dropLast, List.length_append]; omega
      have hU'_per : List.HasBoundedPeriod ((X ++ X ++ X).dropLast) p := by
        rw [List.dropLast_eq_take, show (X ++ X ++ X).length = 3 * p by simp [p]; omega]
        exact (hasBoundedPeriod_cube hp1).take (by omega : p ≤ 3 * p - 1)
      by_cases hp5 : p = 5
      · have hU'_vdl : (X ++ X ++ X).dropLast <:+ v.dropLast := by
          have hW_eq : W = ([!b] ++ v ++ v) ++ v.dropLast := by simp [W, List.append_assoc]
          rw [hW_eq] at hU'_suf
          rcases List.suffix_or_suffix_of_suffix hU'_suf (List.suffix_append _ _) with h | h
          · exact h
          · have := h.length_le; have hdl_len : v.dropLast.length = m - 1 := List.length_dropLast
            exact ⟨[], by simpa using (h.eq_of_length (by omega)).symm⟩
        have hle := not_hasBoundedPeriod_two_mul_add_one_of_isOverlapFree
          (hv_ovf.of_infix (hU'_vdl.isInfix.trans (List.dropLast_prefix v).isInfix)) hU'_per
        omega
      · exact wB_W_no_long_periodic hv_ovf hno0 hno1 hp hs hp1 hpm hU'_per
          (by omega) hU'_suf.isInfix
  · have hU_W : X ++ X ++ X <:+: W := by
      have hdrop := congrArg List.dropLast hfull
      have hdl_wB : (wB v hv_ne).dropLast = W := by simp [hwB_eq]
      have hdl_pref : (pref ++ (X ++ X ++ X) ++ suff).dropLast =
          pref ++ (X ++ X ++ X) ++ suff.dropLast := by
        rw [← List.append_assoc, List.dropLast_append_of_ne_nil hsuff]
      rw [hdl_wB, hdl_pref] at hdrop; exact ⟨pref, suff.dropLast, hdrop⟩
    by_cases hp4 : p ≤ 4
    · exact not_cube_le_four_clipFactorMorph_shape_a hv_ovf hp (hs.imp id id) hp1 hp4
        (hU_W.trans (wB_W_infix_expand hv_ne))
    · exact wB_W_no_long_periodic hv_ovf hno0 hno1 hp hs hp1 hpm (hasBoundedPeriod_cube hp1)
        (by simp only [List.length_append]; omega) hU_W

private lemma isAlmostThreeFree_wB {m : ℕ}
    (hm : m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 13 ∨
      (15 ≤ m ∧ (m % 8 = 1 ∨ m % 8 = 5 ∨ m % 8 = 7))) :
    let v := List.infSlice TauCeti.thueMorse (sForMod8 m) m
    ∀ hv : v ≠ [], IsExtPowerFreeWord (ExtReal.plus (3 - 1 / (m : ℝ))) (wB v hv) := by
  intro v hv
  have hm5 : 5 ≤ m := by rcases hm with rfl | rfl | rfl | rfl | ⟨h15, _⟩ <;> omega
  have hvlen : v.length = m := List.length_infSlice _ _ _
  by_contra hnot
  obtain ⟨U, p, hU_inf, hp_per, hviol⟩ := exists_violates_of_not_isExtPowerFreeWord hnot
  have hp_pos : 0 < p := hp_per.pos
  have hlt_ratio : 3 - 1 / (m : ℝ) < (U.length : ℝ) / (p : ℝ) := by simpa [Violates] using hviol
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmul_nat : (3 * m - 1) * p < m * U.length := by
    have h1 : (3 * (m : ℝ) - 1) / (m : ℝ) < (U.length : ℝ) / (p : ℝ) := by
      have : (3 : ℝ) - 1 / (m : ℝ) = (3 * (m : ℝ) - 1) / (m : ℝ) := by field_simp [hm_r.ne']
      linarith
    rw [div_lt_div_iff₀ hm_r (by exact_mod_cast hp_pos)] at h1
    have hcast : ((3 * m - 1 : ℕ) : ℝ) = 3 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← hcast] at h1
    exact_mod_cast (by linarith : ((3 * m - 1 : ℕ) : ℝ) * p < m * U.length)
  have hU_len : U.length ≤ 3 * m + 1 := by simpa [length_wB hv, hvlen] using hU_inf.length_le
  by_cases hpm_gt : m + 1 ≤ p
  · have h1 : m * (3 * m + 1) ≤ (3 * m - 1) * p := by
      zify [show 1 ≤ 3 * m by omega]; nlinarith
    have h2 : m * U.length ≤ m * (3 * m + 1) := Nat.mul_le_mul_left m hU_len
    omega
  · by_cases hpm_eq : p = m
    · by_cases hU_le : U.length ≤ 3 * m - 1
      · have h1 : m * U.length ≤ (3 * m - 1) * m := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_right m hU_le
        rw [hpm_eq] at hmul_nat; omega
      · set b := v.getLast hv
        have hdl : v.dropLast ++ [b] = v := List.dropLast_append_getLast hv
        have hwB_eq : wB v hv = [!b] ++ v ++ v ++ v.dropLast ++ [!b] := rfl
        have h_at : ∀ {L R : List Bool} {x : Bool} {idx : ℕ},
            wB v hv = L ++ [x] ++ R → L.length = idx →
            ∀ hi : idx < (wB v hv).length, (wB v hv)[idx]'hi = x := by
          intro L R x idx heq hL hi; subst hL
          have heq' : wB v hv = L ++ x :: R := by simpa [List.append_assoc] using heq
          simp [heq']
        have hwB0 := h_at (L := []) (R := v ++ v ++ v.dropLast ++ [!b]) (x := !b) (idx := 0)
          (by rw [hwB_eq]; simp [List.append_assoc]) rfl (by rw [length_wB hv, hvlen]; omega)
        have hwBm := h_at (L := [!b] ++ v.dropLast) (R := v ++ v.dropLast ++ [!b]) (x := b)
          (idx := m) (by
            calc wB v hv = [!b] ++ (v.dropLast ++ [b]) ++ v ++ v.dropLast ++ [!b] := by
                  rw [hwB_eq, hdl]
              _ = _ := by simp only [List.append_assoc])
          (by simp [List.length_dropLast, hvlen]; omega) (by rw [length_wB hv, hvlen]; omega)
        have hwB2m := h_at (L := [!b] ++ v ++ v.dropLast) (R := v.dropLast ++ [!b]) (x := b)
          (idx := 2 * m) (by
            calc wB v hv = [!b] ++ v ++ (v.dropLast ++ [b]) ++ v.dropLast ++ [!b] := by
                  rw [hwB_eq, hdl]
              _ = _ := by simp only [List.append_assoc])
          (by simp [List.length_dropLast, hvlen]; omega) (by rw [length_wB hv, hvlen]; omega)
        have hwB3m := h_at (L := [!b] ++ v ++ v ++ v.dropLast) (R := []) (x := !b) (idx := 3 * m)
          (by rw [hwB_eq, List.append_nil]) (by simp [List.length_dropLast, hvlen]; omega)
          (by rw [length_wB hv, hvlen]; omega)
        rcases hU_inf with ⟨pref, suff, hfull⟩
        have hsum : pref.length + U.length + suff.length = 3 * m + 1 := by
          have h := congrArg List.length hfull
          simp only [List.length_append, length_wB hv, hvlen] at h; omega
        have hin : ∀ j (hj : j < U.length) (hw : pref.length + j < (wB v hv).length),
            U[j]'hj = (wB v hv)[pref.length + j]'hw := fun j hj _ ↦ by
          have hfull' : wB v hv = pref ++ (U ++ suff) := hfull.symm.trans (List.append_assoc _ _ _)
          simp_rw [hfull', List.getElem_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem_append_left hj]
        have hp_eq : ∀ {i} (hi : i + m < U.length), U[i]'(by omega) = U[i + m]'hi :=
          fun hi ↦ by simpa [hpm_eq] using hp_per.getElem_eq_add (hpm_eq ▸ hi)
        by_cases hp0 : pref.length = 0
        · have heq := hp_eq (i := 0) (by omega)
          rw [hin 0 (by omega) (by rw [length_wB hv, hvlen]; omega),
            hin (0 + m) (by omega) (by rw [length_wB hv, hvlen]; omega)] at heq
          simp_rw [hp0, Nat.zero_add] at heq
          rw [hwB0, hwBm] at heq; cases b <;> simp at heq
        · have hp1 : pref.length = 1 := by omega
          have heq := hp_eq (i := 2 * m - 1) (by omega)
          rw [hin (2 * m - 1) (by omega) (by rw [length_wB hv, hvlen]; omega),
            hin (2 * m - 1 + m) (by omega) (by rw [length_wB hv, hvlen]; omega)] at heq
          have h2m : pref.length + (2 * m - 1) = 2 * m := by omega
          have h3m : pref.length + (2 * m - 1 + m) = 3 * m := by omega
          simp_rw [h2m, h3m] at heq
          rw [hwB2m, hwB3m] at heq; cases b <;> simp at heq
    · have hp_lt_m : p < m := by omega
      have h3p : 3 * p ≤ U.length := by
        have h_le : (3 * p - 1) * m ≤ (3 * m - 1) * p := by
          zify [show 1 ≤ 3 * p by omega, show 1 ≤ 3 * m by omega]; nlinarith
        have h_lt : m * (3 * p - 1) < m * U.length := by
          rw [Nat.mul_comm m (3 * p - 1)]; exact lt_of_le_of_lt h_le hmul_nat
        have := Nat.lt_of_mul_lt_mul_left h_lt
        omega
      let X := U.take p
      have hX_len : X.length = p := List.length_take_of_le (by omega)
      have htake3p : U.take (3 * p) = X ++ X ++ X := by
        refine List.HasBoundedPeriod.eq_of_take_eq (hp_per.take (by omega : p ≤ 3 * p))
          (hX_len ▸ hasBoundedPeriod_cube (hX_len ▸ hp_pos))
          (by simp [List.length_take, hX_len]; omega) ?_
        rw [List.take_take, Nat.min_eq_left (by omega : p ≤ 3 * p), List.append_assoc]
        conv_rhs => rw [← hX_len, List.take_left]
      have hX_inf : X ++ X ++ X <:+: wB v hv :=
        (htake3p ▸ (List.take_prefix (3 * p) U).isInfix).trans hU_inf
      have h_small : (m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 13) → False := fun h ↦
        Bool.false_ne_true ((not_cube_wB_small h hv).symm.trans
          (hasCubeRangeBool_of_cube (by omega) (by omega) hX_inf))
      rcases hm with rfl | rfl | rfl | rfl | ⟨hm15, hmod⟩
      · exact h_small (Or.inl rfl)
      · exact h_small (Or.inr (Or.inl rfl))
      · exact h_small (Or.inr (Or.inr (Or.inl rfl)))
      · exact h_small (Or.inr (Or.inr (Or.inr rfl)))
      · obtain ⟨hp_sh, hs_sh⟩ := shapeA_infSlice_sForMod8 hm5 hmod
        have hv_inf : List.IsFactorOfInf v TauCeti.thueMorse := List.isFactorOfInf_infSlice _ _ _
        have hv_ovf := isOverlapFreeWord_of_isFactorOfInf_thueMorse hv_inf
        have hno0 : ¬ ([false, false, true, false, false] <:+: v) := fun h ↦
          not_isFactorOfInf_a_a_na_a_a_thueMorse false (hv_inf.of_infix h)
        have hno1 : ¬ ([true, true, false, true, true] <:+: v) := fun h ↦
          not_isFactorOfInf_a_a_na_a_a_thueMorse true (hv_inf.of_infix h)
        rcases hp_sh with hp0 | hp1
        · exact wB_shape_a_no_cube_lt_m (by omega) hv_ovf hno0 hno1 hp0 hs_sh
            (by omega) (by omega) hX_inf
        · have hX_c : X.bitCompl ++ X.bitCompl ++ X.bitCompl <:+:
              wB v.bitCompl (by simpa [List.bitCompl_def] using hv) := by
            rw [wB_bitCompl hv]; simpa [List.bitCompl_def, List.map_append] using hX_inf.map (!·)
          exact wB_shape_a_no_cube_lt_m (by simpa [List.length_bitCompl] using by omega)
            (isOverlapFreeWord_bitCompl hv_ovf)
            (fun h ↦ hno1 (by simpa [List.bitCompl_def, List.map_map, Function.comp_def,
              Bool.not_not] using h.map (!·)))
            (fun h ↦ hno0 (by simpa [List.bitCompl_def, List.map_map, Function.comp_def,
              Bool.not_not] using h.map (!·)))
            (by simpa [List.bitCompl_def] using hp1.map (!·))
            (hs_sh.elim (fun h ↦ Or.inr (by simpa [List.bitCompl_def] using h.map (!·)))
              (fun h ↦ Or.inl (by simpa [List.bitCompl_def] using h.map (!·))))
            (by simpa [List.length_bitCompl] using by omega)
            (by simpa [List.length_bitCompl] using by omega) hX_c

end LargeExponentBridge

/-! ### 3. Theorem `t:below3` (a), Section 2.3 Remark, and Theorem `t:below3` (b) -/

section TheoremBelowThree

private lemma isExtPowerFreeWord_ft {α : ExtReal} (h1 : ExtReal.ofReal 1 < α) :
    IsExtPowerFreeWord α [false, true] := by
  by_contra hnot
  obtain ⟨u, p, hu, hp, hviol⟩ := exists_violates_of_not_isExtPowerFreeWord hnot
  have hup : u.length = p := by
    have hle := hu.length_le; have hp1 := hp.pos; have hpu := hp.le_length
    rcases (by simp at hle; omega : u.length = 1 ∨ u.length = 2) with h1' | h2'
    · omega
    · have hu_eq : u = [false, true] := hu.eq_of_length (by simpa using h2')
      rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
      · have h01 := hp.getElem_eq_add (i := 0) (by omega); simp [hu_eq] at h01
      · omega
  rw [hup] at hviol
  have hdiv : ((p : ℝ) / (p : ℝ)) = 1 := div_self (by exact_mod_cast hp.pos.ne')
  cases α with
  | ofReal _ =>
    simp only [ExtReal.ofReal_lt_ofReal] at h1; simp only [Violates, hdiv] at hviol; linarith
  | plus _ =>
    simp only [ExtReal.ofReal_lt_plus_iff] at h1; simp only [Violates, hdiv] at hviol; linarith

private lemma exists_square_of_length_ge_four (w : List Bool) (hw : 4 ≤ w.length) :
    ∃ X : List Bool, 1 ≤ X.length ∧ X.length ≤ 2 ∧ X ++ X <:+: w := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp at hw
  · simp at hw
  · simp at hw
  · simp at hw
  · by_cases hab : a = b
    · exact ⟨[a], by simp, by simp, ⟨[], c :: d :: t, by subst hab; rfl⟩⟩
    · by_cases hbc : b = c
      · exact ⟨[b], by simp, by simp, ⟨[a], d :: t, by subst hbc; rfl⟩⟩
      · by_cases hcd : c = d
        · exact ⟨[c], by simp, by simp, ⟨[a, b], t, by subst hcd; rfl⟩⟩
        · have hca : c = a := by cases a <;> cases b <;> cases c <;> simp_all
          have hdb : d = b := by cases a <;> cases b <;> cases c <;> cases d <;> simp_all
          exact ⟨[a, b], by simp, by simp, ⟨[], t, by subst hca hdb; rfl⟩⟩

private lemma no_small_uniform_three_or_six {k : ℕ} (hk : k = 3 ∨ k = 6) {α : ExtReal}
    (h1 : ExtReal.ofReal 1 < α) (h2 : α ≤ ExtReal.ofReal 2)
    {h : WordMorphism Bool} (hunif : IsUniformMorphism k h)
    (hfree : IsExtPowerFreeMorphism α h) : False := by
  have himg := hfree [false, true] (isExtPowerFreeWord_ft h1)
  have hlen : 4 ≤ (h.expand [false, true]).length := by
    rw [hunif.length_expand]; rcases hk with rfl | rfl <;> simp
  obtain ⟨X, hX1, _, hXinf⟩ := exists_square_of_length_ge_four _ hlen
  have hper : List.HasBoundedPeriod (X ++ X) X.length := by
    rw [List.hasBoundedPeriod_iff_take_eq_drop]
    refine ⟨hX1, by simp, ?_⟩
    rw [List.length_append, show X.length + X.length - X.length = X.length by omega,
      List.take_left, List.drop_left]
  have hviol : Violates α (X ++ X).length X.length := by
    have hdiv : (((X ++ X).length : ℝ) / (X.length : ℝ)) = 2 := by
      rw [List.length_append, Nat.cast_add, ← two_mul,
        mul_div_cancel_right₀ _ (by exact_mod_cast (by omega : X.length ≠ 0))]
    cases α with
    | ofReal _ => simp only [ExtReal.ofReal_le_ofReal] at h2; simp only [Violates, hdiv]; exact h2
    | plus _ => simp only [ExtReal.plus_le_ofReal] at h2; simp only [Violates, hdiv]; exact h2
  exact not_violates_of_isExtPowerFreeWord himg hXinf hper hviol

private lemma exists_mod8_in_four (n : ℕ) (hn : 4 ≤ n) :
    ∃ m : ℕ, n - 3 ≤ m ∧ m ≤ n ∧ (m % 8 = 1 ∨ m % 8 = 5 ∨ m % 8 = 7) := by
  have hlt : n % 8 < 8 := Nat.mod_lt n (by omega)
  interval_cases h : n % 8 <;> first
    | exact ⟨n, by omega, le_rfl, by omega⟩
    | exact ⟨n - 1, by omega, by omega, by omega⟩
    | exact ⟨n - 2, by omega, by omega, by omega⟩
    | exact ⟨n - 3, le_rfl, by omega, by omega⟩

private lemma exists_bridge_m {α : ExtReal}
    (h14 : ExtReal.ofReal ((14 : ℝ) / 5) < α) (h3 : α < ExtReal.ofReal 3) :
    ∃ m : ℕ, (m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 13 ∨
        (15 ≤ m ∧ (m % 8 = 1 ∨ m % 8 = 5 ∨ m % 8 = 7))) ∧
      ExtReal.plus (3 - 1 / (m : ℝ)) ≤ α ∧ Violates α (3 * (6 * m) - 4) (6 * m) := by
  have hcast : ∀ m : ℕ, 1 ≤ m → ((3 * (6 * m) - 4 : ℕ) : ℝ) = 18 * (m : ℝ) - 4 := fun m hm ↦ by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have check_ofReal : ∀ {r : ℝ} {m : ℕ}, 5 ≤ m → (m : ℝ) * (3 - r) < 1 →
      2 ≤ 3 * (m : ℝ) * (3 - r) → ExtReal.plus (3 - 1 / (m : ℝ)) ≤ ExtReal.ofReal r ∧
        Violates (ExtReal.ofReal r) (3 * (6 * m) - 4) (6 * m) := by
    intro r m hm5 hlt hge; have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    refine ⟨ExtReal.plus_le_ofReal.mpr (lt_of_mul_lt_mul_left (by
      rw [mul_sub, mul_one_div_cancel hm_r.ne']; linarith) hm_r.le), ?_⟩
    simp only [Violates]; rw [hcast m (by omega), Nat.cast_mul, Nat.cast_ofNat,
      le_div_iff₀ (by positivity)]; linarith
  have check_plus : ∀ {r : ℝ} {m : ℕ}, 5 ≤ m → (m : ℝ) * (3 - r) ≤ 1 →
      2 < 3 * (m : ℝ) * (3 - r) → ExtReal.plus (3 - 1 / (m : ℝ)) ≤ ExtReal.plus r ∧
        Violates (ExtReal.plus r) (3 * (6 * m) - 4) (6 * m) := by
    intro r m hm5 hle hgt; have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    refine ⟨ExtReal.plus_le_plus.mpr (le_of_mul_le_mul_left (by
      rw [mul_sub, mul_one_div_cancel hm_r.ne']; linarith) hm_r), ?_⟩
    simp only [Violates]; rw [hcast m (by omega), Nat.cast_mul, Nat.cast_ofNat,
      lt_div_iff₀ (by positivity)]; linarith
  cases α with
  | ofReal r =>
    simp only [ExtReal.ofReal_lt_ofReal] at h14 h3
    by_cases h5 : 2 / 15 ≤ 3 - r
    · exact ⟨5, Or.inl rfl, check_ofReal (by omega) (by norm_num; linarith) (by norm_num; linarith)⟩
    by_cases h7 : 2 / 21 ≤ 3 - r
    · exact ⟨7, Or.inr (Or.inl rfl),
        check_ofReal (by omega) (by norm_num; linarith) (by norm_num; linarith)⟩
    by_cases h9 : 2 / 27 ≤ 3 - r
    · exact ⟨9, Or.inr (Or.inr (Or.inl rfl)),
        check_ofReal (by omega) (by norm_num; linarith) (by norm_num; linarith)⟩
    by_cases h13 : 2 / 39 ≤ 3 - r
    · exact ⟨13, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        check_ofReal (by omega) (by norm_num; linarith) (by norm_num; linarith)⟩
    by_cases h15 : 2 / 45 ≤ 3 - r
    · exact ⟨15, Or.inr (Or.inr (Or.inr (Or.inr ⟨le_rfl, Or.inr (Or.inr (by decide))⟩))),
        check_ofReal (by omega) (by norm_num; linarith) (by norm_num; linarith)⟩
    set D := 1 / (3 - r); have h3r : 0 < 3 - r := by linarith
    have hDd : D * (3 - r) = 1 := one_div_mul_cancel h3r.ne'
    have hD_gt : (45 : ℝ) / 2 < D := (lt_div_iff₀ h3r).mpr (by linarith)
    have hceil_ge : 23 ≤ Nat.ceil D := by
      by_contra hlt; have : (Nat.ceil D : ℝ) ≤ 22 := by exact_mod_cast (by omega : Nat.ceil D ≤ 22)
      linarith [Nat.le_ceil D]
    set n := Nat.ceil D - 1; have hn_ge : 22 ≤ n := by omega
    have hn_lt : (n : ℝ) < D := Nat.lt_ceil.mp (by omega)
    have hD_le : D ≤ (n : ℝ) + 1 := by
      have := Nat.le_ceil D
      rwa [show Nat.ceil D = n + 1 by omega, Nat.cast_add, Nat.cast_one] at this
    obtain ⟨m, hm_lo, hm_hi, hmod⟩ := exists_mod8_in_four n (by omega)
    have hm_lt_D : (m : ℝ) < D := lt_of_le_of_lt (by exact_mod_cast hm_hi) hn_lt
    have hmn : ((n - 3 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    rw [Nat.cast_sub (by omega)] at hmn; norm_num at hmn
    have hn_r : (22 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have h2D_le : 2 * D ≤ 3 * (m : ℝ) := by linarith
    have hp2 : 2 ≤ 3 * (m : ℝ) * (3 - r) := by
      have h1 := mul_le_mul_of_nonneg_right h2D_le h3r.le
      rw [mul_assoc 2 D (3 - r), hDd, mul_one] at h1; linarith
    exact ⟨m, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hmod⟩))),
      check_ofReal (by omega) (hDd ▸ mul_lt_mul_of_pos_right hm_lt_D h3r) hp2⟩
  | plus r =>
    simp only [ExtReal.ofReal_lt_plus_iff] at h14; simp only [ExtReal.plus_lt_ofReal] at h3
    by_cases h5 : 2 / 15 < 3 - r
    · exact ⟨5, Or.inl rfl, check_plus (by omega) (by norm_num; linarith) (by norm_num; linarith)⟩
    by_cases h7 : 2 / 21 < 3 - r
    · exact ⟨7, Or.inr (Or.inl rfl),
        check_plus (by omega) (by norm_num; linarith) (by norm_num; linarith)⟩
    by_cases h9 : 2 / 27 < 3 - r
    · exact ⟨9, Or.inr (Or.inr (Or.inl rfl)),
        check_plus (by omega) (by norm_num; linarith) (by norm_num; linarith)⟩
    by_cases h13 : 2 / 39 < 3 - r
    · exact ⟨13, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        check_plus (by omega) (by norm_num; linarith) (by norm_num; linarith)⟩
    by_cases h15 : 2 / 45 < 3 - r
    · exact ⟨15, Or.inr (Or.inr (Or.inr (Or.inr ⟨le_rfl, Or.inr (Or.inr (by decide))⟩))),
        check_plus (by omega) (by norm_num; linarith) (by norm_num; linarith)⟩
    set D := 1 / (3 - r); have h3r : 0 < 3 - r := by linarith
    have hDd : D * (3 - r) = 1 := one_div_mul_cancel h3r.ne'
    have hD_ge : (45 : ℝ) / 2 ≤ D := (le_div_iff₀ h3r).mpr (by linarith)
    set n := Nat.floor D
    have hn_ge : 22 ≤ n := Nat.le_floor (by norm_num; linarith)
    have hn_le : (n : ℝ) ≤ D := Nat.floor_le (by linarith)
    have hD_lt : D < (n : ℝ) + 1 := Nat.lt_floor_add_one D
    obtain ⟨m, hm_lo, hm_hi, hmod⟩ := exists_mod8_in_four n (by omega)
    have hm_le_D : (m : ℝ) ≤ D := le_trans (by exact_mod_cast hm_hi) hn_le
    have hmn : ((n - 3 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    rw [Nat.cast_sub (by omega)] at hmn; norm_num at hmn
    have hn_r : (22 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have h2D_lt : 2 * D < 3 * (m : ℝ) := by linarith
    have hp2 : 2 < 3 * (m : ℝ) * (3 - r) := by
      have h1 := mul_lt_mul_of_pos_right h2D_lt h3r
      rw [mul_assoc 2 D (3 - r), hDd, mul_one] at h1; linarith
    exact ⟨m, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hmod⟩))),
      check_plus (by omega) (hDd ▸ mul_le_mul_of_nonneg_right hm_le_D h3r.le) hp2⟩

/-- Theorem `t:below3` (a), unified form: for all `α ∈ ExtReal` with `1 < α < 3`, no
`3`-uniform or `6`-uniform binary morphism is `α`-free. -/
theorem no_almostThreeFree_three_or_six_uniform {k : ℕ} (hk : k = 3 ∨ k = 6)
    {α : ExtReal} (h1 : ExtReal.ofReal 1 < α) (h3 : α < ExtReal.ofReal 3)
    (h : WordMorphism Bool) (hunif : IsUniformMorphism k h) :
    ¬ IsExtPowerFreeMorphism α h := by
  intro hfree
  by_cases h2 : α ≤ ExtReal.ofReal 2
  · exact no_small_uniform_three_or_six hk h1 h2 hunif hfree
  have h2p := plus_le_of_not_le le_rfl h2
  by_cases h14 : α ≤ ExtReal.ofReal ((14 : ℝ) / 5)
  · exact survPairs_small_exp_elim hk h2p h14 hunif hfree
  have h14_lt : ExtReal.ofReal ((14 : ℝ) / 5) < α := lt_of_not_ge h14
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  set h' := normHeadMorph h
  have hunif' := isUniformMorphism_normHeadMorph hunif
  have hfree' := isExtPowerFreeMorphism_normHeadMorph hfree
  have hlpls : 2 ≤ commonPrefixLen (h'.mapLetter false) (h'.mapLetter true) +
      commonSuffixLen (h'.mapLetter false) (h'.mapLetter true) := by
    have hdec : allSurvPairs k (fun p0 p1 ↦
        decide (2 ≤ commonPrefixLen p0 p1 + commonSuffixLen p0 p1)) = true := by
      rcases hk with rfl | rfl <;> [exact survPairs_three_lpls; exact survPairs_six_lpls]
    exact of_decide_eq_true
      (allSurvPairs_elim hk1 h2p h3 hunif' hfree' (normHeadMorph_head_false hk1 hunif) hdec)
  set P := commonPrefix (h'.mapLetter false) (h'.mapLetter true)
  set S := commonSuffix (h'.mapLetter false) (h'.mapLetter true)
  have hPS_len : 2 ≤ P.length + S.length := by
    simpa [P, S, length_commonPrefix, length_commonSuffix] using hlpls
  obtain ⟨m, hm_ok, hm_le_α, hm_viol⟩ := exists_bridge_m h14_lt h3
  have hm5 : 5 ≤ m := by rcases hm_ok with rfl | rfl | rfl | rfl | ⟨h15, _⟩ <;> omega
  set v := List.infSlice TauCeti.thueMorse (sForMod8 m) m
  have hvlen : v.length = m := List.length_infSlice _ _ _
  have hv : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  have himg : IsExtPowerFreeWord α (h'.expand (wB v hv)) :=
    hfree' _ ((isAlmostThreeFree_wB hm_ok hv).mono hm_le_α)
  set b := v.getLast hv
  have hP_pre : ∀ c : Bool, P <+: h'.mapLetter c := fun c ↦ by
    cases c <;> [exact commonPrefix_prefix_left _ _; exact commonPrefix_prefix_right _ _]
  have hS_suf : ∀ c : Bool, S <:+ h'.mapLetter c := fun c ↦ by
    cases c <;> [exact commonSuffix_suffix_left _ _; exact commonSuffix_suffix_right _ _]
  rcases hS_suf (!b) with ⟨L_S, hLS⟩; rcases hP_pre (!b) with ⟨R_P, hRP⟩
  rcases hS_suf b with ⟨L_Vb, hLVb⟩; rcases hP_pre b with ⟨R_Vb, hRVb⟩
  set V := h'.expand v
  have hV_len : V.length = k * m := by rw [hunif'.length_expand, hvlen]
  have hV_eq : h'.expand v.dropLast ++ h'.mapLetter b = V := by
    rw [← WordMorphism.expand_singleton, ← WordMorphism.expand_append,
      List.dropLast_append_getLast hv]
  set U := S ++ V ++ V ++ h'.expand v.dropLast ++ P
  have hU_in_wB : U <:+: h'.expand (wB v hv) := ⟨L_S, R_P, by
    simp only [wB, WordMorphism.expand_append, WordMorphism.expand_singleton]
    calc L_S ++ U ++ R_P
        = (L_S ++ S) ++ V ++ V ++ h'.expand v.dropLast ++ (P ++ R_P) := by
          simp only [U, List.append_assoc]
      _ = h'.mapLetter (!b) ++ V ++ V ++ h'.expand v.dropLast ++ h'.mapLetter (!b) := by
          rw [hLS, hRP]⟩
  have hU_in_V4 : U <:+: V ++ V ++ V ++ V := ⟨h'.expand v.dropLast ++ L_Vb, R_Vb, by
    have hV_S : h'.expand v.dropLast ++ L_Vb ++ S = V := by
      rw [← hV_eq, List.append_assoc, hLVb]
    have hV_P : h'.expand v.dropLast ++ P ++ R_Vb = V := by
      rw [← hV_eq, List.append_assoc, hRVb]
    calc (h'.expand v.dropLast ++ L_Vb) ++ U ++ R_Vb
        = (h'.expand v.dropLast ++ L_Vb ++ S) ++ V ++ V ++
            (h'.expand v.dropLast ++ P ++ R_Vb) := by simp only [U, List.append_assoc]
      _ = V ++ V ++ V ++ V := by rw [hV_S, hV_P]⟩
  have hU_len : U.length = 3 * (k * m) - k + P.length + S.length := by
    have hdl_len : (h'.expand v.dropLast).length = k * m - k := by
      rw [hunif'.length_expand, List.length_dropLast, hvlen, Nat.mul_sub_left_distrib,
        Nat.mul_one]
    have hk_km : k ≤ k * m := Nat.le_mul_of_pos_right k (by omega)
    simp only [U, List.length_append, hV_len, hdl_len]; omega
  have hkm_pos : 0 < k * m := by rcases hk with rfl | rfl <;> omega
  have hU_ge : k * m ≤ U.length := by
    have : k ≤ 2 * (k * m) := by rcases hk with rfl | rfl <;> omega
    omega
  have hV4_per : List.HasBoundedPeriod (V ++ V ++ V ++ V) (k * m) := by
    rw [List.hasBoundedPeriod_iff_take_eq_drop]
    refine ⟨hkm_pos, by simp [hV_len], ?_⟩
    rw [List.length_append, List.length_append, List.length_append, hV_len,
      show k * m + k * m + k * m + k * m - k * m = (V ++ V ++ V).length by
        simp [hV_len]; omega]
    have h1 : (V ++ V ++ V ++ V).take (V ++ V ++ V).length = V ++ V ++ V := List.take_left
    have h2 : (V ++ V ++ V ++ V).drop (k * m) = V ++ V ++ V := by
      rw [← hV_len, List.append_assoc, List.append_assoc, List.drop_left, List.append_assoc]
    exact h1.trans h2.symm
  have hU_lb : 3 * (k * m) - k + 2 ≤ U.length := by omega
  have hU_viol : Violates α U.length (k * m) := hm_viol.mono_ratio (by omega) hkm_pos (by
    rcases hk with rfl | rfl
    · have : (3 * (6 * m) - 4) * (3 * m) ≤ (3 * (3 * m) - 3 + 2) * (6 * m) := by
        zify [show 4 ≤ 3 * (6 * m) by omega, show 3 ≤ 3 * (3 * m) by omega]; nlinarith
      exact le_trans this (Nat.mul_le_mul_right _ hU_lb)
    · exact Nat.mul_le_mul_right (6 * m) (by omega : 3 * (6 * m) - 4 ≤ U.length))
  exact not_violates_of_isExtPowerFreeWord himg hU_in_wB (hV4_per.infix hU_in_V4 hU_ge) hU_viol

/-- Theorem `t:below3` (a), `k = 3`: for all `α ∈ ExtReal` with `1 < α < 3`, no `3`-uniform
binary morphism is `α`-free. -/
theorem no_almostThreeFree_three_uniform {α : ExtReal} (h1 : ExtReal.ofReal 1 < α)
    (h3 : α < ExtReal.ofReal 3) (h : WordMorphism Bool) (hunif : IsUniformMorphism 3 h) :
    ¬ IsExtPowerFreeMorphism α h :=
  no_almostThreeFree_three_or_six_uniform (Or.inl rfl) h1 h3 h hunif

/-- Theorem `t:below3` (a), `k = 6`: for all `α ∈ ExtReal` with `1 < α < 3`, no `6`-uniform
binary morphism is `α`-free. -/
theorem no_almostThreeFree_six_uniform {α : ExtReal} (h1 : ExtReal.ofReal 1 < α)
    (h3 : α < ExtReal.ofReal 3) (h : WordMorphism Bool) (hunif : IsUniformMorphism 6 h) :
    ¬ IsExtPowerFreeMorphism α h :=
  no_almostThreeFree_three_or_six_uniform (Or.inr rfl) h1 h3 h hunif

/-- Section 2.3 remark (`arxiv3.tex:730–731`): `clipTM 12 9` (`0 ↦ 011010010`, `1 ↦ 100101101`)
violates condition `(b3)` of Kobayashi's criterion, since `01101` is both a prefix of
`(clipTM 12 9).mapLetter false` and a suffix of `(clipTM 12 9).mapLetter true` with
`9 ≤ 2 * 5` while the remainders differ. -/
theorem clipTM_twelve_nine_violates_kobayashi_b3 :
    (clipTM 12 9).mapLetter false =
      [false, true, true, false, true, false, false, true, false] ∧
    (clipTM 12 9).mapLetter true =
      [true, false, false, true, false, true, true, false, true] ∧
    ∃ u v v' : List Bool,
      (clipTM 12 9).mapLetter false = u ++ v ∧
      (clipTM 12 9).mapLetter true = v' ++ u ∧
      9 ≤ 2 * u.length ∧ v ≠ v' := by
  have h16 : ∀ r, r < 16 → TauCeti.thueMorse (16 + r) = !(TauCeti.thueMorse r) := fun r hr ↦ by
    rw [show 16 + r = 1 * 2 ^ 4 + r by omega,
      ThueMorse.thueMorse_mul_two_pow_add hr, TauCeti.thueMorse_one]; simp
  have h12_4 : List.infSlice TauCeti.thueMorse 12 4 = [false, true, true, false] := by
    rw [infSlice_thueMorse_lt_sixteen (by decide)]; decide
  have h16_5 : List.infSlice TauCeti.thueMorse 16 5 = [true, false, false, true, false] := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    have hj5 : j < 5 := by simpa using hj
    rw [List.getElem_infSlice, h16 j (by omega), thueMorse_lt_sixteen (by omega)]
    rcases j with _ | _ | _ | _ | _ | _ <;> first | rfl | omega
  have hslice : List.infSlice TauCeti.thueMorse 12 9 =
      [false, true, true, false, true, false, false, true, false] := by
    have hcat : List.infSlice TauCeti.thueMorse 12 9 =
        List.infSlice TauCeti.thueMorse 12 4 ++ List.infSlice TauCeti.thueMorse 16 5 := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      by_cases hj4 : j < 4
      · rw [List.getElem_append_left (by simp [hj4])]; simp [List.getElem_infSlice]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_infSlice, List.getElem_infSlice]; congr 1; omega
    rw [hcat, h12_4, h16_5]; rfl
  have h0 : (clipTM 12 9).mapLetter false =
      [false, true, true, false, true, false, false, true, false] := by simp [clipTM_def, hslice]
  have h1 : (clipTM 12 9).mapLetter true =
      [true, false, false, true, false, true, true, false, true] := by
    simp [clipTM_def, hslice, List.bitCompl_def]
  exact ⟨h0, h1, [false, true, true, false, true], [false, false, true, false],
    [true, false, false, true], by rw [h0]; rfl, by rw [h1]; rfl, by decide, by decide⟩

/-- Companion check: `clipTM 6 9` (`0 ↦ 011001011`, `1 ↦ 100110100`) satisfies Kobayashi's
condition `(b3)` vacuously (distinguishing it from `clipTM 12 9` above). -/
theorem clipTM_six_nine_satisfies_kobayashi_b3 :
    (clipTM 6 9).mapLetter false =
      [false, true, true, false, false, true, false, true, true] ∧
    (∀ a b : Bool, ∀ u v v' : List Bool, a ≠ b →
      (clipTM 6 9).mapLetter a = u ++ v → (clipTM 6 9).mapLetter b = v' ++ u →
      9 ≤ 2 * u.length → v = v') := by
  have hslice : List.infSlice TauCeti.thueMorse 6 9 =
      [false, true, true, false, false, true, false, true, true] := by
    rw [infSlice_thueMorse_lt_sixteen (by decide : 6 + 9 ≤ 16)]; decide
  refine ⟨by simp [clipTM_def, hslice], ?_⟩
  let g := clipFactorMorph [false, true, true, false, false, true, false, true, true]
  have hdec : [false, true].all (fun a ↦ (List.range 5).all fun i ↦
      (g.mapLetter a).take (i + 5) != (g.mapLetter (!a)).drop (9 - (i + 5))) = true := by decide
  intro a b u v v' hab ha hb hlen
  have hb_eq : b = !a := by cases a <;> cases b <;> simp_all
  subst hb_eq; rw [clipTM_def, hslice] at ha hb
  have hunif : IsUniformMorphism 9 g := by simp [g]
  have hulen : u.length ≤ 9 := by
    have := congrArg List.length ha; rw [hunif a, List.length_append] at this; omega
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hdec a (by cases a <;> simp))
    (u.length - 5) (List.mem_range.mpr (by omega))
  simp only [show u.length - 5 + 5 = u.length by omega, bne_iff_ne] at h2
  have htake : (g.mapLetter a).take u.length = u := by rw [ha, List.take_left]
  have hv'len : v'.length = 9 - u.length := by
    have := congrArg List.length hb; rw [hunif (!a), List.length_append] at this; omega
  have hdrop : (g.mapLetter (!a)).drop (9 - u.length) = u := by rw [hb, ← hv'len, List.drop_left]
  exact absurd (htake.trans hdrop.symm) h2

private lemma exists_odd_mul_two_pow {k : ℕ} (hk : 1 ≤ k) :
    ∃ m n : ℕ, Odd m ∧ k = m * 2 ^ n := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hodd : k % 2 = 1
    · exact ⟨k, 0, Nat.odd_iff.mpr hodd, by simp⟩
    · obtain ⟨m, n, hm, heq⟩ := ih (k / 2) (by omega) (by omega)
      have hk2 : k = 2 * (k / 2) := by omega
      exact ⟨m, n + 1, hm, by rw [hk2, heq, pow_succ]; ring⟩

private lemma exists_complementary_lt_three_free_of_pos {k : ℕ} (hk : 1 ≤ k)
    (hk3 : k ≠ 3) (hk6 : k ≠ 6) :
    ∃ α : ExtReal, ExtReal.ofReal 1 < α ∧ α < ExtReal.ofReal 3 ∧
      ∃ h : WordMorphism Bool, IsUniformMorphism k h ∧ IsComplementary h ∧
        IsExtPowerFreeMorphism α h := by
  obtain ⟨m, n, hm, hkm⟩ := exists_odd_mul_two_pow hk
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨ExtReal.plus 2, by simp, by simp; norm_num, tmMorph.pow n,
      by simp [hkm], isComplementary_tmMorph_pow n, thue_tmMorph_two_plus_free.pow n⟩
  · by_cases hm3 : m = 3
    · subst hm3
      have hn2 : 2 ≤ n := by
        by_contra hn_lt
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
        · exact hk3 (by simpa using hkm)
        · exact hk6 (by simpa using hkm)
      have h1 : ExtReal.ofReal 1 < ExtReal.plus ((18 : ℝ) / 7) := by
        rw [ExtReal.ofReal_lt_plus_iff]; norm_num
      have h2 : ExtReal.ofReal 2 < ExtReal.plus ((18 : ℝ) / 7) := by
        rw [ExtReal.ofReal_lt_plus_iff]; norm_num
      have h3 : ExtReal.plus ((18 : ℝ) / 7) < ExtReal.ofReal 3 := by
        rw [ExtReal.plus_lt_ofReal]; norm_num
      have hk_eq : k = 12 * 2 ^ (n - 2) := by
        conv_lhs => rw [hkm, show n = 2 + (n - 2) by omega, pow_add]
        ring
      refine ⟨ExtReal.plus ((18 : ℝ) / 7), h1, h3, gMorph.comp (tmMorph.pow (n - 2)), ?_,
        isComplementary_comp isComplementary_gMorph (isComplementary_tmMorph_pow (n - 2)),
        isAlmostThreeFree_gMorph.comp ((tmMorph_extPowerFree h2).pow (n - 2))⟩
      rw [hk_eq]
      exact isUniformMorphism_comp isUniformMorphism_gMorph (isUniformMorphism_tmMorph_pow (n - 2))
    · have hm_odd := Nat.odd_iff.mp hm
      have hm5 : 5 ≤ m := by omega
      obtain ⟨ℓ, _, hfree_m⟩ := exists_almostThreeFree_odd_clipTM hm hm5
      set α := ExtReal.plus (3 - 1 / (m : ℝ))
      have hm_r : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
      have h15_le : 1 / (m : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hm_r
      have h1 : ExtReal.ofReal 1 < α := by rw [ExtReal.ofReal_lt_plus_iff]; linarith
      have h2 : ExtReal.ofReal 2 < α := by rw [ExtReal.ofReal_lt_plus_iff]; linarith
      have h3 : α < ExtReal.ofReal 3 := by
        rw [ExtReal.plus_lt_ofReal]
        have : 0 < 1 / (m : ℝ) := one_div_pos.mpr (by linarith)
        linarith
      refine ⟨α, h1, h3, (tmMorph.pow n).comp (clipTM ℓ m), ?_, ?_,
        ((tmMorph_extPowerFree h2).pow n).comp hfree_m⟩
      · have hunif_m : IsUniformMorphism m (clipTM ℓ m) := by
          simp [clipTM_def, List.length_infSlice]
        rw [hkm, Nat.mul_comm m (2 ^ n)]
        exact isUniformMorphism_comp (isUniformMorphism_tmMorph_pow n) hunif_m
      · refine isComplementary_comp (isComplementary_tmMorph_pow n) ?_
        rw [clipTM_def]; exact isComplementary_clipFactorMorph _

/-- Theorem `t:below3` (b): for every `k : ℕ` with `k ≠ 3` and `k ≠ 6`, there exist
`1 < α < 3` in `ExtReal` and a `k`-uniform complementary `α`-free binary morphism. -/
theorem exists_complementary_lt_three_free {k : ℕ} (hk3 : k ≠ 3) (hk6 : k ≠ 6) :
    ∃ α : ExtReal, ExtReal.ofReal 1 < α ∧ α < ExtReal.ofReal 3 ∧
      ∃ h : WordMorphism Bool, IsUniformMorphism k h ∧ IsComplementary h ∧
        IsExtPowerFreeMorphism α h := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · refine ⟨ExtReal.plus 2, by simp, by simp; norm_num, clipFactorMorph [],
      by simp, isComplementary_clipFactorMorph [], fun w _ ↦ ?_⟩
    have hnil : ∀ u : List Bool, (clipFactorMorph []).expand u = [] := fun u ↦ by
      induction u with
      | nil => rfl
      | cons b u ih => rw [WordMorphism.expand_cons, ih]; cases b <;> rfl
    rw [hnil w]; exact isExtPowerFreeWord_nil
  · exact exists_complementary_lt_three_free_of_pos hk1 hk3 hk6

/-- Positive-length specialization of Theorem `t:below3` (b). -/
theorem exists_complementary_lt_three_free_pos {k : ℕ} (hk : 1 ≤ k)
    (hk3 : k ≠ 3) (hk6 : k ≠ 6) :
    ∃ α : ExtReal, ExtReal.ofReal 1 < α ∧ α < ExtReal.ofReal 3 ∧
      ∃ h : WordMorphism Bool, IsUniformMorphism k h ∧ IsComplementary h ∧
        IsExtPowerFreeMorphism α h :=
  exists_complementary_lt_three_free_of_pos hk hk3 hk6

end TheoremBelowThree

end Papers.arxiv_2310_15064
