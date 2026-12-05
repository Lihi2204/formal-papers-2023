module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James D. Currie, Narad Rampersad, "A small
   morphism giving Abelian repetition threshold less than 2", arXiv:2312.16665v1,
   https://arxiv.org/abs/2312.16665v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16665.Morphism

import Mathlib.Tactic.Linarith

/-!
# Search Depth Reductions for `crWord` (`arXiv:2312.16665v1`)

Formalizes Section 5 (`Search depth`) of James D. Currie and Narad Rampersad,
*"A small morphism giving Abelian repetition threshold less than 2"*
(`main.tex`, `arXiv:2312.16665v1`):

1. **Shift equivalence (`ShiftEquiv`)** under powers of `sigmaWord` (`u = σ^i(v)`), its
   equivalence-relation API, length/anagram/Abelian-exponent invariance, and Remark 1: every
   factor of `crWord` of length `2` (and of length `≤ 2`) is
   shift-equivalent to a factor of the length-`11` prefix `[0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2]` of
   `crWord`, and cyclicity of `crSubst` transfers factors of `List.subst crSubst u` to
   shift-equivalent factors of `List.subst crSubst v`.
2. **Search-depth contraction map `searchStep`** (`g(x) = ⌊(x + 24) / 13⌋`) and Lemma 5
   (`\label{13p}`, `shiftEquiv_infix_infPrefix_of_searchStep_iter_le_two`): if `u` is a factor of
   `crWord` with `g^[t](|u|) ≤ 2`, then `u` is shift-equivalent to a factor of the prefix of
   `crWord` of length `13^t * 11`.
3. **Reduction to `f^5(0)` (`exists_infix_crIter_five_of_gt`, Lemma 6 / `\label{13^5}`)**: if
   `crWord` contains a factor `X_1 ++ Y ++ X_2` with `X_1 ~ X_2`, `|X_1| ≤ 1000`, and
   `abelianExponent X_1 Y X_2 > 1713 / 1000`, then `crIter 5` (`f^5(0)`) contains such a factor.

## Main declarations

- `Papers.arxiv_2312_16665.ShiftEquiv`.
- `Papers.arxiv_2312_16665.exists_shiftEquiv_infix_prefix_eleven_of_length_two`,
  `Papers.arxiv_2312_16665.exists_shiftEquiv_infix_prefix_eleven_of_length_le_two`,
  `Papers.arxiv_2312_16665.exists_shiftEquiv_infix_subst_of_shiftEquiv`.
- `Papers.arxiv_2312_16665.searchStep`,
  `Papers.arxiv_2312_16665.shiftEquiv_infix_infPrefix_of_searchStep_iter_le_two`.
- `Papers.arxiv_2312_16665.exists_infix_crIter_five_of_gt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.16665v1`),
Section 5 (`Search depth`):
- `\label{length 2}`: `ShiftEquiv`, `exists_shiftEquiv_infix_prefix_eleven_of_length_two`,
  `exists_shiftEquiv_infix_subst_of_shiftEquiv`.
- `g(x) = ⌊(x + 24) / 13⌋` and `\label{13p}`: `searchStep`,
  `shiftEquiv_infix_infPrefix_of_searchStep_iter_le_two`.
- `\label{13^5}`: `exists_infix_crIter_five_of_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_16665

/-! ### 1. Cyclic Shift Equivalence and Length-`2` Factors (Remark 1) -/

section ShiftEquiv

open scoped Fin.NatCast

/-- Two finite words `u, v : List (Fin 8)` are shift-equivalent if `u = sigmaWord^[i] v` for some
shift `i : ℕ` (equivalently for some integer shift modulo `8`, since `sigmaWord^[8] = id`). -/
def ShiftEquiv (u v : List (Fin 8)) : Prop :=
  ∃ i : ℕ, u = sigmaWord^[i] v

lemma shiftEquiv_def (u v : List (Fin 8)) :
    ShiftEquiv u v = (∃ i : ℕ, u = sigmaWord^[i] v) := rfl

@[simp, grind =] lemma shiftEquiv_iff {u v : List (Fin 8)} :
    ShiftEquiv u v ↔ ∃ i : ℕ, u = sigmaWord^[i] v := Iff.rfl

/-- Reflexivity of `ShiftEquiv`. -/
@[refl] lemma ShiftEquiv.refl (u : List (Fin 8)) : ShiftEquiv u u :=
  ⟨0, rfl⟩

/-- Symmetry of `ShiftEquiv`, using `sigmaWord^[8] = id`. -/
@[symm] lemma ShiftEquiv.symm {u v : List (Fin 8)} (h : ShiftEquiv u v) : ShiftEquiv v u := by
  rcases h with ⟨i, rfl⟩
  refine ⟨8 - i % 8, ?_⟩
  rw [← Function.iterate_add_apply]
  have hmod : (8 - i % 8) + i = 8 * (i / 8 + 1) := by
    have := Nat.div_add_mod i 8
    have := Nat.mod_lt i (by decide : 0 < 8)
    omega
  rw [hmod]
  have hmul : ∀ m : ℕ, sigmaWord^[8 * m] v = v := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, sigmaWord_iter_eight, ih]
  exact (hmul (i / 8 + 1)).symm

/-- Transitivity of `ShiftEquiv`. -/
@[trans] lemma ShiftEquiv.trans {u v w : List (Fin 8)} (h₁ : ShiftEquiv u v)
    (h₂ : ShiftEquiv v w) : ShiftEquiv u w := by
  rcases h₁ with ⟨i, rfl⟩
  rcases h₂ with ⟨j, rfl⟩
  exact ⟨i + j, (Function.iterate_add_apply sigmaWord i j w).symm⟩

/-- `ShiftEquiv` is an equivalence relation on `List (Fin 8)`. -/
lemma shiftEquiv_equivalence : Equivalence ShiftEquiv :=
  ⟨ShiftEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Shift-equivalent words have equal length. -/
lemma ShiftEquiv.length_eq {u v : List (Fin 8)} (h : ShiftEquiv u v) : u.length = v.length := by
  rcases h with ⟨i, rfl⟩
  exact sigmaWord_iter_length i v

private lemma natCast_val_fin8 (k : Fin 8) : (k.1 : Fin 8) = k := by
  ext
  exact Nat.mod_eq_of_lt k.isLt

private lemma length_crZero_eq : crZero.length = 13 := by
  simp [crZero_def]

private lemma crZero_adj_shift_infix_eleven :
    ∀ r : Fin 12, ∃ k : Fin 8,
      [crZero[r.1]'(by rw [length_crZero_eq]; omega) - k,
        crZero[r.1 + 1]'(by rw [length_crZero_eq]; omega) - k] <:+:
        ([0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2] : List (Fin 8)) := by
  decide

private lemma pair_crWord_shiftEquiv_infix_eleven :
    ∀ i : ℕ, ∃ w : List (Fin 8),
      w <:+: List.infPrefix crWord 11 ∧ ShiftEquiv [crWord i, crWord (i + 1)] w := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    set q := i / 13
    set r := i % 13
    have hqr : 13 * q + r = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod' i 13
    have hr_lt : r < 13 := Nat.mod_lt i (by decide)
    by_cases hr12 : r < 12
    · have hi0 : crWord i = crZero[r]'(by rw [length_crZero_eq]; exact hr_lt) + crWord q := by
        conv_lhs => rw [← hqr]
        rw [crWord_mul_add q hr_lt]
        simp only [crSubst_def, List.getElem_map]
      have hi1 : crWord (i + 1) =
          crZero[r + 1]'(by rw [length_crZero_eq]; omega) + crWord q := by
        rw [show i + 1 = 13 * q + (r + 1) by omega, crWord_mul_add q (by omega)]
        simp only [crSubst_def, List.getElem_map]
      obtain ⟨k, hw_inf⟩ := crZero_adj_shift_infix_eleven ⟨r, hr12⟩
      let w : List (Fin 8) :=
        [crZero[r]'(by rw [length_crZero_eq]; exact hr_lt) - k,
          crZero[r + 1]'(by rw [length_crZero_eq]; omega) - k]
      refine ⟨w, crWord_prefix_eleven.symm ▸ hw_inf, ⟨(k + crWord q).1, ?_⟩⟩
      rw [hi0, hi1, sigmaWord_iter_apply, natCast_val_fin8]
      simp only [w, List.map_cons, List.map_nil, ← add_assoc, sub_add_cancel]
    · have hr_eq : r = 12 := by omega
      have hi0 : crWord i = crWord q := by
        conv_lhs => rw [← hqr, hr_eq]
        rw [crWord_mul_add q (by decide : 12 < 13)]
        simp only [crSubst_def, List.getElem_map, crZero_def]
        exact zero_add _
      have hi1 : crWord (i + 1) = crWord (q + 1) := by
        rw [show i + 1 = 13 * (q + 1) + 0 by omega,
          crWord_mul_add (q + 1) (by decide : 0 < 13)]
        simp only [crSubst_def, List.getElem_map, crZero_def]
        exact zero_add _
      rw [hi0, hi1]
      exact ih q (by omega)

/-- Remark 1, part 1: every factor `v` of `crWord` of length `2` is
shift-equivalent to a factor (infix) of `[0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2]`, the length-`11`
prefix of `crWord`. -/
theorem exists_shiftEquiv_infix_prefix_eleven_of_length_two {v : List (Fin 8)}
    (hv : List.IsFactorOfInf v crWord) (hlen : v.length = 2) :
    ∃ w : List (Fin 8), w <:+: List.infPrefix crWord 11 ∧ ShiftEquiv v w := by
  rcases hv with ⟨i, hi⟩
  rw [hlen, List.infSlice_succ, List.infSlice_one, List.singleton_append] at hi
  rw [← hi]
  exact pair_crWord_shiftEquiv_infix_eleven i

/-- Extension of Remark 1 to all factors `v` of `crWord` with `v.length ≤ 2`. -/
theorem exists_shiftEquiv_infix_prefix_eleven_of_length_le_two {v : List (Fin 8)}
    (hv : List.IsFactorOfInf v crWord) (hlen : v.length ≤ 2) :
    ∃ w : List (Fin 8), w <:+: List.infPrefix crWord 11 ∧ ShiftEquiv v w := by
  rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact ⟨[], List.nil_infix, ShiftEquiv.refl []⟩
  · refine ⟨[0], ?_, ⟨a.1, ?_⟩⟩
    · rw [crWord_prefix_eleven]
      exact ⟨[], [7, 4, 0, 1, 0, 3, 0, 5, 0, 2], rfl⟩
    · simp only [sigmaWord_iter_apply, List.map_cons, List.map_nil, zero_add, natCast_val_fin8]
  · exact exists_shiftEquiv_infix_prefix_eleven_of_length_two hv rfl
  · simp only [List.length_cons] at hlen; omega

/-- Remark 1, part 2: because `crSubst` is cyclic, if `ShiftEquiv u v` and
`z` is a factor (infix) of `List.subst crSubst u`, then `z` is shift-equivalent to a factor (infix)
of `List.subst crSubst v`. -/
theorem exists_shiftEquiv_infix_subst_of_shiftEquiv {u v z : List (Fin 8)}
    (huv : ShiftEquiv u v) (hz : z <:+: List.subst crSubst u) :
    ∃ z' : List (Fin 8), z' <:+: List.subst crSubst v ∧ ShiftEquiv z z' := by
  rcases huv with ⟨i, rfl⟩
  rw [subst_crSubst_sigmaWord_iter, sigmaWord_iter_map] at hz
  rcases hz with ⟨l, r, hlr⟩
  let z' := ((List.subst crSubst v).drop l.length).take z.length
  have hz'_inf : z' <:+: List.subst crSubst v :=
    (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have hmap : sigmaWord^[i] z' = z := by
    rw [sigmaWord_iter_map]
    have htd := congrArg (fun t ↦ (t.drop l.length).take z.length) hlr
    simpa only [z', ← List.map_drop, ← List.map_take, List.append_assoc,
      List.drop_left, List.take_left] using htd.symm
  exact ⟨z', hz'_inf, ⟨i, hmap.symm⟩⟩

/-- Iterated version of `exists_shiftEquiv_infix_subst_of_shiftEquiv`: if `ShiftEquiv u v` and
`z <:+: (List.subst crSubst)^[t] u`, then `z` is shift-equivalent to an infix of
`(List.subst crSubst)^[t] v`. -/
lemma exists_shiftEquiv_infix_subst_iter_of_shiftEquiv :
    ∀ (t : ℕ) {u v z : List (Fin 8)},
      ShiftEquiv u v → z <:+: (List.subst crSubst)^[t] u →
      ∃ z' : List (Fin 8), z' <:+: (List.subst crSubst)^[t] v ∧ ShiftEquiv z z'
  | 0, _, v, z, huv, hz => by
    rcases huv with ⟨i, rfl⟩
    simp only [List.subst_iter_zero] at hz ⊢
    rw [sigmaWord_iter_map] at hz
    rcases hz with ⟨l, r, hlr⟩
    let z' := (v.drop l.length).take z.length
    have hz'_inf : z' <:+: v :=
      (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
    have hmap : sigmaWord^[i] z' = z := by
      rw [sigmaWord_iter_map]
      have htd := congrArg (fun m ↦ (m.drop l.length).take z.length) hlr
      simpa only [z', ← List.map_drop, ← List.map_take, List.append_assoc,
        List.drop_left, List.take_left] using htd.symm
    exact ⟨z', hz'_inf, ⟨i, hmap.symm⟩⟩
  | t + 1, u, v, z, huv, hz => by
    rw [List.subst_iter_succ_left] at hz ⊢
    have hsub_uv : ShiftEquiv (List.subst crSubst u) (List.subst crSubst v) := by
      rcases huv with ⟨i, rfl⟩
      exact ⟨i, subst_crSubst_sigmaWord_iter i v⟩
    exact exists_shiftEquiv_infix_subst_iter_of_shiftEquiv t hsub_uv hz

end ShiftEquiv

/-! ### 2. Search Contraction Map `searchStep` and Prefix Reduction (Lemma 5) -/

section SearchContraction

/-- The search-depth contraction map `g(x) = ⌊(x + 24) / 13⌋` on word lengths. -/
def searchStep (x : ℕ) : ℕ := (x + 24) / 13

lemma searchStep_def (x : ℕ) : searchStep x = (x + 24) / 13 := rfl

/-- `searchStep` is monotone on `ℕ`. -/
lemma searchStep_mono : Monotone searchStep :=
  fun _ _ h ↦ Nat.div_le_div_right (Nat.add_le_add_right h 24)

lemma searchStep_iter_mono (t : ℕ) : Monotone (searchStep^[t]) :=
  searchStep_mono.iterate t

private lemma exists_factor_preimage_step {u : List (Fin 8)} (hu : List.IsFactorOfInf u crWord) :
    ∃ u' : List (Fin 8),
      List.IsFactorOfInf u' crWord ∧
      u <:+: List.subst crSubst u' ∧
      u'.length ≤ searchStep u.length := by
  rcases hu with ⟨S, hS⟩
  have hpre := List.infSlice_morphFixedPoint_infix_subst isUniformSubst_crSubst
    (by decide : 2 ≤ 13) crSubst_zero_cons S u.length
  let u' := List.infSlice crWord (S / 13) ((S + u.length + 13 - 1) / 13 - S / 13)
  have hu'_fac : List.IsFactorOfInf u' crWord :=
    List.isFactorOfInf_infSlice crWord _ _
  have hu_inf : u <:+: List.subst crSubst u' := by
    rw [← hS]
    exact hpre.1
  have hu'_len : u'.length ≤ searchStep u.length := by
    have h13 : 13 * u'.length ≤ u.length + 24 := by
      simpa only [u', List.length_infSlice] using hpre.2
    rw [searchStep_def]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 13)).mpr (by rw [Nat.mul_comm]; exact h13)
  exact ⟨u', hu'_fac, hu_inf, hu'_len⟩

private lemma exists_factor_preimage_iter :
    ∀ (t : ℕ) {u : List (Fin 8)}, List.IsFactorOfInf u crWord →
      ∃ u_t : List (Fin 8),
        List.IsFactorOfInf u_t crWord ∧
        u <:+: (List.subst crSubst)^[t] u_t ∧
        u_t.length ≤ searchStep^[t] u.length
  | 0, u, hu => ⟨u, hu, List.infix_rfl, le_rfl⟩
  | t + 1, u, hu => by
    obtain ⟨u_t, hu_t_fac, hu_inf, hu_t_len⟩ := exists_factor_preimage_iter t hu
    obtain ⟨u_next, hu_next_fac, hu_t_inf, hu_next_len⟩ := exists_factor_preimage_step hu_t_fac
    refine ⟨u_next, hu_next_fac, ?_, ?_⟩
    · rw [List.subst_iter_succ_left]
      exact hu_inf.trans (List.subst_iter_infix_of_infix crSubst t hu_t_inf)
    · rw [Function.iterate_succ_apply']
      exact hu_next_len.trans (searchStep_mono hu_t_len)

private lemma subst_iter_crSubst_infPrefix :
    ∀ (t m : ℕ),
      (List.subst crSubst)^[t] (List.infPrefix crWord m) = List.infPrefix crWord (13 ^ t * m)
  | 0, m => by simp
  | t + 1, m => by
    rw [List.subst_iter_succ_left, subst_crSubst_infPrefix, subst_iter_crSubst_infPrefix t,
      pow_succ, ← Nat.mul_assoc]

/-- Lemma 5: if `u` is a factor of `crWord` and `searchStep^[t] u.length ≤ 2`, then
`u` is shift-equivalent to a factor (infix) of the prefix of `crWord` of length `13^t * 11`. -/
theorem shiftEquiv_infix_infPrefix_of_searchStep_iter_le_two {u : List (Fin 8)} {t : ℕ}
    (hu : List.IsFactorOfInf u crWord) (hg : searchStep^[t] u.length ≤ 2) :
    ∃ w : List (Fin 8), w <:+: List.infPrefix crWord (13 ^ t * 11) ∧ ShiftEquiv u w := by
  obtain ⟨u_t, hu_t_fac, hu_inf, hu_t_len⟩ := exists_factor_preimage_iter t hu
  obtain ⟨w₀, hw₀_inf, hsh₀⟩ :=
    exists_shiftEquiv_infix_prefix_eleven_of_length_le_two hu_t_fac (hu_t_len.trans hg)
  obtain ⟨w, hw_inf, hsh⟩ := exists_shiftEquiv_infix_subst_iter_of_shiftEquiv t hsh₀ hu_inf
  have hw_pref : w <:+: List.infPrefix crWord (13 ^ t * 11) := by
    rw [← subst_iter_crSubst_infPrefix t 11]
    exact hw_inf.trans (List.subst_iter_infix_of_infix crSubst t hw₀_inf)
  exact ⟨w, hw_pref, hsh⟩

end SearchContraction

/-! ### 3. Reduction of High-Exponent Factors with `|X_1| ≤ 1000` to `crIter 5` (Lemma 6) -/

section CrIterFiveReduction

/-- Lemma 6: suppose `crWord` contains a factor `X_1 ++ Y ++ X_2` such that
`X_1 ~ X_2`, `abelianExponent X_1 Y X_2 > 1713 / 1000`, and `X_1.length ≤ 1000`. Then `crIter 5`
(`f^5(0)`) contains a factor `X_1' ++ Y' ++ X_2'` satisfying the same three conditions. -/
theorem exists_infix_crIter_five_of_gt {X₁ Y X₂ : List (Fin 8)}
    (hfac : List.IsFactorOfInf (X₁ ++ Y ++ X₂) crWord) (hAna : X₁.IsAnagram X₂)
    (hexp : (1713 / 1000 : ℝ) < List.abelianExponent X₁ Y X₂)
    (hX₁ : X₁.length ≤ 1000) :
    ∃ X₁' Y' X₂' : List (Fin 8),
      (X₁' ++ Y' ++ X₂') <:+: crIter 5 ∧
      X₁'.IsAnagram X₂' ∧
      (1713 / 1000 : ℝ) < List.abelianExponent X₁' Y' X₂' ∧
      X₁'.length ≤ 1000 := by
  have hXY_pos : 0 < X₁.length + Y.length := by
    by_contra h0
    have hXY_eq0 : X₁.length + Y.length = 0 := by omega
    rw [List.abelianExponent_def, hXY_eq0, Nat.cast_zero, div_zero] at hexp
    linarith
  have hX₁_pos : 0 < X₁.length := by
    by_contra h0
    have hX₁_zero : X₁.length = 0 := by omega
    have hX₂_zero : X₂.length = 0 := hAna.length_eq.symm.trans hX₁_zero
    have hY_pos : 0 < Y.length := by omega
    have hexp_one : List.abelianExponent X₁ Y X₂ = 1 := by
      rw [List.abelianExponent_def, hX₁_zero, hX₂_zero, Nat.zero_add, Nat.add_zero, div_self]
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [hexp_one] at hexp
    linarith
  have hab : List.IsAbelianFactor X₁ Y X₂ := ⟨hAna, hX₁_pos⟩
  have hlen_lt : (X₁ ++ Y ++ X₂).length ≤ 2402 := by
    have hlt_real : (1713 / 1000 : ℝ) * ((X₁.length + Y.length : ℕ) : ℝ) <
        ((X₁.length + Y.length + X₂.length : ℕ) : ℝ) :=
      hab.lt_abelianExponent_iff.mp hexp
    have hX₁_r : ((X₁.length : ℕ) : ℝ) ≤ 1000 := by exact_mod_cast hX₁
    have hX₂_eq : ((X₂.length : ℕ) : ℝ) = ((X₁.length : ℕ) : ℝ) := by
      exact_mod_cast hAna.length_eq.symm
    have htot_r : ((X₁.length + Y.length + X₂.length : ℕ) : ℝ) < 2403 := by
      push_cast at hlt_real ⊢
      linarith
    have htot_nat : X₁.length + Y.length + X₂.length < 2403 := by exact_mod_cast htot_r
    simp only [List.length_append]
    omega
  have hg4 : searchStep^[4] (X₁ ++ Y ++ X₂).length ≤ 2 :=
    (searchStep_iter_mono 4 hlen_lt).trans (by decide : searchStep^[4] 2402 ≤ 2)
  obtain ⟨w, hw_inf, hsh⟩ := shiftEquiv_infix_infPrefix_of_searchStep_iter_le_two hfac hg4
  obtain ⟨k, hk_eq⟩ := hsh.symm
  let X₁' := sigmaWord^[k] X₁
  let Y' := sigmaWord^[k] Y
  let X₂' := sigmaWord^[k] X₂
  have hw_eq : w = X₁' ++ Y' ++ X₂' := by
    rw [hk_eq, sigmaWord_iter_append, sigmaWord_iter_append]
  have hinf_5 : w <:+: crIter 5 := by
    rw [crIter_eq_infPrefix 5]
    exact hw_inf.trans
      ((List.infPrefix_prefix_of_le (by decide : 13 ^ 4 * 11 ≤ 13 ^ 5)).isInfix)
  have hAna' : X₁'.IsAnagram X₂' := (sigmaWord_iter_isAnagram_iff (n := k)).mpr hAna
  have hexp' : List.abelianExponent X₁' Y' X₂' = List.abelianExponent X₁ Y X₂ := by
    simp only [X₁', Y', X₂', sigmaWord_iter_map, List.abelianExponent_map]
  have hlen' : X₁'.length ≤ 1000 := by
    simpa only [X₁', sigmaWord_iter_length] using hX₁
  exact ⟨X₁', Y', X₂', hw_eq ▸ hinf_5, hAna', hexp' ▸ hexp, hlen'⟩

end CrIterFiveReduction

end Papers.arxiv_2312_16665
