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

public import Papers.arxiv_2312_16665.PreimageAnagrams

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preimages of Abelian Powers in `crWord` (`arXiv:2312.16665v1`)

Formalizes Section 4 (`Preimages of Abelian powers`) of James D. Currie and Narad Rampersad,
*"A small morphism giving Abelian repetition threshold less than 2"*
(`main.tex`, `arXiv:2312.16665v1`):

1. **Exact slice boundary parsing in `crWord`**: decomposing any factor `X_1 Y X_2` of `crWord`
   with `X_1 ~ X_2` and `|X_1| > 24` into `s_1 f(x_1) p_1 Y s_2 f(x_2) p_2` with optional
   boundary letters `b_1, a_1, b_2, a_2` aligned with `crWord` block indices.
2. **Preimage descent (`exists_abelianFactor_preimage`, Lemma 4 / `\label{previous power}`)**:
   for every real `n > 1` and every Abelian factor `X_1 Y X_2` in `crWord` with `|X_1| ≥ 24 n`,
   there exists an Abelian factor `xHat_1 yHat xHat_2` in `crWord` satisfying
   `|X_1 Y| ≥ (13 n / (n + 1)) |xHat_1 yHat|` and
   `e_ab(X_1, Y, X_2) ≤ e_ab(xHat_1, yHat, xHat_2) + 72 / |X_1 Y|`.
3. **Iterated geometric bound (`abelianExponent_le_of_bounded_le`, Corollary 1 /
   `\label{bound}`)**: if every Abelian factor `x_1 y x_2` in `crWord` with `|x_1| ≤ 24 n` has
   exponent at most `c`, then every Abelian factor `X_1 Y X_2` in `crWord` satisfies
   `e_ab(X_1, Y, X_2) ≤ c + k / (1 - r)` where `k = 3 / n` and `r = (n + 1) / (13 n)`.

## Main declarations

- `Papers.arxiv_2312_16665.exists_extended_preimage_crWord`.
- `Papers.arxiv_2312_16665.exists_abelianFactor_preimage`.
- `Papers.arxiv_2312_16665.abelianExponent_le_of_bounded_le`.
- `Papers.arxiv_2312_16665.avoidsAbelianPowerAbove_crWord_of_bounded`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.16665v1`),
Section 4 (`Preimages of Abelian powers`):
- Block alignment: `dvd_index_of_infSlice_eq_crSubst` (in `Morphism.lean`) and slice boundary
  parsing `crWord_slice_decomp_of_long`.
- `\label{previous power}`: `exists_extended_preimage_crWord`, `exists_abelianFactor_preimage`.
- `\label{bound}`: `abelianExponent_le_of_bounded_le`,
  `avoidsAbelianPowerAbove_crWord_of_bounded`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_16665

/-! ### 1. Exact Slice Boundary Decomposition in `crWord` -/

section SliceDecomp

private lemma mul_div_13_le (n : ℕ) : 13 * (n / 13) ≤ n := by
  rw [Nat.mul_comm]; exact Nat.div_mul_le_self n 13

private lemma lt_mul_div_13_add (n : ℕ) : n < 13 * (n / 13) + 13 := by
  have hlt := Nat.lt_mul_div_succ n (by decide : 0 < 13)
  rwa [Nat.mul_add, Nat.mul_one] at hlt

private lemma le_mul_ceil13 (n : ℕ) : n ≤ 13 * ((n + 12) / 13) := by
  have h := lt_mul_div_13_add (n + 12)
  omega

private lemma mul_ceil13_le (n : ℕ) : 13 * ((n + 12) / 13) ≤ n + 12 :=
  mul_div_13_le (n + 12)

private lemma ceil13_eq_div_of_dvd {n : ℕ} (hdvd : n % 13 = 0) :
    (n + 12) / 13 = n / 13 := by
  have h1 : 13 * (n / 13) + n % 13 = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod' n 13
  rw [hdvd, Nat.add_zero] at h1
  conv_lhs => rw [← h1]
  rw [Nat.mul_add_div (by decide : 0 < 13), show 12 / 13 = 0 from rfl, Nat.add_zero]

private lemma ceil13_eq_div_add_one_of_ne {n : ℕ} (hndvd : n % 13 ≠ 0) :
    (n + 12) / 13 = n / 13 + 1 := by
  have hmod_lt : n % 13 < 13 := Nat.mod_lt n (by decide)
  have h1 : 13 * (n / 13) + n % 13 = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod' n 13
  have h2 : n + 12 = 13 * (n / 13 + 1) + (n % 13 - 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [h2, Nat.mul_add_div (by decide : 0 < 13),
    show (n % 13 - 1) / 13 = 0 from Nat.div_eq_of_lt (by omega), Nat.add_zero]

private lemma crWord_slice_decomp_of_long {A B : ℕ} (hAB : 24 < B - A) :
    let q := A / 13
    let i := (A + 12) / 13
    let j := B / 13
    let q' := (B + 12) / 13
    let s := List.infSlice crWord A (13 * i - A)
    let x := List.infSlice crWord i (j - i)
    let p := List.infSlice crWord (13 * j) (B - 13 * j)
    q ≤ i ∧ i < j ∧ j ≤ q' ∧
      13 * q ≤ A ∧ A ≤ 13 * i ∧ 13 * i - A ≤ 12 ∧
      13 * j ≤ B ∧ B ≤ 13 * q' ∧ B - 13 * j ≤ 12 ∧
      List.infSlice crWord A (B - A) = s ++ List.subst crSubst x ++ p ∧
      s <:+ optCrSubst (if A % 13 = 0 then none else some (crWord q)) ∧
      p <+: optCrSubst (if B % 13 = 0 then none else some (crWord j)) ∧
      (A % 13 = 0 → i = q) ∧ (A % 13 ≠ 0 → i = q + 1) ∧
      (B % 13 = 0 → q' = j) ∧ (B % 13 ≠ 0 → q' = j + 1) := by
  intro q i j q' s x p
  have h13q : 13 * q ≤ A := mul_div_13_le A
  have hAq : A < 13 * q + 13 := lt_mul_div_13_add A
  have hAi : A ≤ 13 * i := le_mul_ceil13 A
  have hki_ub : 13 * i ≤ A + 12 := mul_ceil13_le A
  have h13j : 13 * j ≤ B := mul_div_13_le B
  have hBj : B < 13 * j + 13 := lt_mul_div_13_add B
  have hBq' : B ≤ 13 * q' := le_mul_ceil13 B
  have hij : i < j := (Nat.mul_lt_mul_left (by decide : 0 < 13)).mp (by omega)
  have hdecomp : List.infSlice crWord A (B - A) = s ++ List.subst crSubst x ++ p := by
    rw [show B - A = (13 * i - A) + (13 * j - 13 * i) + (B - 13 * j) by omega,
      List.infSlice_add, List.infSlice_add, subst_crSubst_infSlice, Nat.mul_sub,
      ← Nat.add_assoc A (13 * i - A) (13 * j - 13 * i),
      show A + (13 * i - A) = 13 * i by omega,
      show 13 * i + (13 * j - 13 * i) = 13 * j by omega]
  have hs_suff : s <:+ optCrSubst (if A % 13 = 0 then none else some (crWord q)) := by
    by_cases hdiv : A % 13 = 0
    · have hiq : i = q := ceil13_eq_div_of_dvd hdiv
      rw [ite_eq_left hdiv, optCrSubst_none]
      have hs_nil : s = [] := by
        simp only [s, hiq, Nat.sub_eq_zero_of_le h13q, List.infSlice_zero_right]
      rw [hs_nil]
    · have hiq : i = q + 1 := ceil13_eq_div_add_one_of_ne hdiv
      have hki_eq : 13 * i = 13 * q + 13 := by rw [hiq, Nat.mul_succ]
      rw [ite_eq_right hdiv, optCrSubst_some, ← infSlice_crWord_mul q]
      dsimp only [s]
      rw [hki_eq]
      refine ⟨List.infSlice crWord (13 * q) (A - 13 * q), ?_⟩
      conv_rhs => arg 3; rw [show (13 : ℕ) = (A - 13 * q) + (13 * q + 13 - A) by omega]
      rw [List.infSlice_add, show 13 * q + (A - 13 * q) = A by omega]
  have hp_pref : p <+: optCrSubst (if B % 13 = 0 then none else some (crWord j)) := by
    by_cases hdiv : B % 13 = 0
    · have hB_eq : B = 13 * j := by
        have h1 : 13 * j + B % 13 = B := by rw [Nat.mul_comm]; exact Nat.div_add_mod' B 13
        omega
      rw [ite_eq_left hdiv, optCrSubst_none]
      have hp_nil : p = [] := by
        simp only [p, hB_eq, Nat.sub_self, List.infSlice_zero_right]
      rw [hp_nil]
    · rw [ite_eq_right hdiv, optCrSubst_some, ← infSlice_crWord_mul j]
      dsimp only [p]
      refine ⟨List.infSlice crWord B (13 * j + 13 - B), ?_⟩
      conv_rhs => arg 3; rw [show (13 : ℕ) = (B - 13 * j) + (13 * j + 13 - B) by omega]
      rw [List.infSlice_add, show 13 * j + (B - 13 * j) = B by omega]
  exact ⟨Nat.div_le_div_right (by omega), hij, Nat.div_le_div_right (by omega),
    h13q, hAi, by omega, h13j, hBq', by omega, hdecomp, hs_suff, hp_pref,
    ceil13_eq_div_of_dvd, ceil13_eq_div_add_one_of_ne,
    ceil13_eq_div_of_dvd, ceil13_eq_div_add_one_of_ne⟩

end SliceDecomp

/-! ### 2. Preimage Descent for Abelian Factors (Lemma 4) -/

section PreimageDescent

private lemma infSlice_step_left {M : ℕ → Fin 8} {a b : ℕ} (hab : a < b) :
    [M a] ++ List.infSlice M (a + 1) (b - (a + 1)) = List.infSlice M a (b - a) := by
  have h1 : b - a = 1 + (b - (a + 1)) := by omega
  rw [h1, List.infSlice_add, List.infSlice_one]

private lemma infSlice_step_right {M : ℕ → Fin 8} {a b : ℕ} (hab : a < b) :
    List.infSlice M a (b - 1 - a) ++ [M (b - 1)] = List.infSlice M a (b - a) := by
  have h1 : b - a = (b - 1 - a) + 1 := by omega
  have h2 : a + (b - 1 - a) = b - 1 := by omega
  rw [h1, List.infSlice_add, h2, List.infSlice_one]

private lemma mod_ne_zero_of_isSome_ite {m : ℕ} {x : Fin 8}
    (h : (if m % 13 = 0 then none else some x).isSome = true) : m % 13 ≠ 0 := by
  intro h0
  rw [ite_eq_left h0, Option.isSome_none] at h
  exact Bool.false_ne_true h

private lemma abelianExponent_preimage_ineq {A B a b : ℝ}
    (hA24 : 24 < A) (hB24 : 24 < B) (ha_pos : 0 < a) (hB_le : B ≤ 2 * A)
    (ha_ub : 13 * a ≤ A + 24) (hb_lb : B ≤ 13 * b + 24) :
    B / A ≤ b / a + 72 / A := by
  have hA_pos : 0 < A := by linarith
  have hA24_pos : 0 < A + 24 := by linarith
  have hb_pos : 0 < b := by linarith
  have hfrac_lb : (B - 24) / (A + 24) ≤ b / a := by
    rw [div_le_div_iff₀ hA24_pos ha_pos]
    calc (B - 24) * a ≤ (13 * b) * a := mul_le_mul_of_nonneg_right (by linarith) ha_pos.le
      _ = b * (13 * a) := by ring
      _ ≤ b * (A + 24) := mul_le_mul_of_nonneg_left ha_ub hb_pos.le
  have hdiff_eq : B / A - (B - 24) / (A + 24) = 24 * (B + A) / (A * (A + 24)) := by
    field_simp
    ring
  have hdiff_le1 : 24 * (B + A) / (A * (A + 24)) ≤ 72 / (A + 24) := by
    rw [div_le_div_iff₀ (mul_pos hA_pos hA24_pos) hA24_pos]
    have h1 : 24 * (B + A) ≤ 72 * A := by linarith
    have h2 : 24 * (B + A) * (A + 24) ≤ (72 * A) * (A + 24) :=
      mul_le_mul_of_nonneg_right h1 hA24_pos.le
    linarith
  have hdiff_le2 : 72 / (A + 24) ≤ 72 / A :=
    div_le_div_of_nonneg_left (by norm_num) hA_pos (by linarith)
  linarith

/-- Slice-indexed preimage window extraction for any Abelian occurrence
`List.infSlice crWord S (|X_1| + |Y| + |X_2|) = X_1 ++ Y ++ X_2` with `X_1 ~ X_2` and
`24 < |X_1|`, recording the exact slice coordinates `startIdx`, `l = |xHat_1|`, and `y = |yHat|`
together with the `25`-letter boundary windows around `13 * startIdx`, `13 * (startIdx + l)`, and
`13 * (startIdx + l + y)`. -/
theorem exists_extended_preimage_crWord {S : ℕ} {X₁ Y X₂ : List (Fin 8)}
    (hS_raw : List.infSlice crWord S (X₁.length + Y.length + X₂.length) = X₁ ++ Y ++ X₂)
    (hAna : X₁.IsAnagram X₂) (hX₁_gt24 : 24 < X₁.length) :
    ∃ (startIdx l y : ℕ),
      0 < l ∧
      l ≤ (X₁.length + 12) / 13 + 1 ∧
      (List.infSlice crWord startIdx l).IsAnagram (List.infSlice crWord (startIdx + l + y) l) ∧
      13 * (l + y) ≤ X₁.length + Y.length + 24 ∧
      X₁.length + Y.length + X₂.length ≤ 13 * (2 * l + y) + 24 ∧
      S ≤ 13 * startIdx + 12 ∧
      (0 < startIdx → 13 * (startIdx - 1) + 1 ≤ S) ∧
      13 * (startIdx + l) ≤ S + X₁.length + 12 ∧ S + X₁.length ≤ 13 * (startIdx + l) + 12 ∧
      13 * (startIdx + l + y) ≤ S + X₁.length + Y.length + 12 ∧
      S + X₁.length + Y.length ≤ 13 * (startIdx + l + y) + 12 ∧
      S + X₁.length + Y.length + X₂.length ≤ 13 * (startIdx + 2 * l + y) + 12 := by
  have hX₂_gt24 : 24 < X₂.length := hAna.length_eq ▸ hX₁_gt24
  set E₁ := S + X₁.length
  set S₂ := S + X₁.length + Y.length
  set E₂ := S + X₁.length + Y.length + X₂.length
  have hS : List.infSlice crWord S (E₂ - S) = X₁ ++ Y ++ X₂ := by
    simpa only [show E₂ - S = X₁.length + Y.length + X₂.length by omega] using hS_raw
  have hX₁_eq : X₁ = List.infSlice crWord S (E₁ - S) := by
    have h := congrArg (List.take X₁.length) hS.symm
    rw [List.infSlice_take, Nat.min_eq_left (by omega), List.append_assoc, List.take_left] at h
    simpa only [show E₁ - S = X₁.length by omega] using h
  have hX₂_eq : X₂ = List.infSlice crWord S₂ (E₂ - S₂) := by
    have h := congrArg (List.drop (X₁.length + Y.length)) hS.symm
    have hdrop : (X₁ ++ Y ++ X₂).drop (X₁.length + Y.length) = X₂ := by
      rw [← List.length_append]; exact List.drop_left
    rwa [List.infSlice_drop, hdrop, show S + (X₁.length + Y.length) = S₂ by omega,
      show E₂ - S - (X₁.length + Y.length) = E₂ - S₂ by omega] at h
  obtain ⟨hqS, hi₁j₁, _, h13qS, hSi₁, hs₁_le, h13j₁, _, hp₁_le, hX₁_dec, hs₁_suff,
      hp₁_pref, _, hi₁_ndvd, _, _⟩ :=
    crWord_slice_decomp_of_long (A := S) (B := E₁) (by omega)
  obtain ⟨_, hi₂j₂, hj₂qE₂, h13qS₂, hS₂i₂, hs₂_le, h13j₂, _, hp₂_le, hX₂_dec, hs₂_suff,
      hp₂_pref, _, hi₂_ndvd, _, hqE₂_ndvd⟩ :=
    crWord_slice_decomp_of_long (A := S₂) (B := E₂) (by omega)
  set q_S := S / 13; set i₁ := (S + 12) / 13; set j₁ := E₁ / 13
  set q_S₂ := S₂ / 13; set i₂ := (S₂ + 12) / 13; set j₂ := E₂ / 13; set q_E := (E₂ + 12) / 13
  set s₁ := List.infSlice crWord S (13 * i₁ - S)
  set x₁ := List.infSlice crWord i₁ (j₁ - i₁)
  set p₁ := List.infSlice crWord (13 * j₁) (E₁ - 13 * j₁)
  set s₂ := List.infSlice crWord S₂ (13 * i₂ - S₂)
  set x₂ := List.infSlice crWord i₂ (j₂ - i₂)
  set p₂ := List.infSlice crWord (13 * j₂) (E₂ - 13 * j₂)
  let b₁ : Option (Fin 8) := if S % 13 = 0 then none else some (crWord q_S)
  let a₁ : Option (Fin 8) := if E₁ % 13 = 0 then none else some (crWord j₁)
  let b₂ : Option (Fin 8) := if S₂ % 13 = 0 then none else some (crWord q_S₂)
  let a₂ : Option (Fin 8) := if E₂ % 13 = 0 then none else some (crWord j₂)
  have hj₁i₂ : j₁ ≤ i₂ := Nat.div_le_div_right (by omega)
  have ha₁_lt : a₁.isSome → j₁ < i₂ := fun ha ↦ by
    have hE₁_ndvd : E₁ % 13 ≠ 0 := mod_ne_zero_of_isSome_ite ha
    have h13_lt : 13 * j₁ < E₁ := by
      have hdm : 13 * j₁ + E₁ % 13 = E₁ := by rw [Nat.mul_comm]; exact Nat.div_add_mod' E₁ 13
      omega
    exact (Nat.mul_lt_mul_left (by decide : 0 < 13)).mp (by omega)
  have hb₂_lt : b₂.isSome → j₁ < i₂ := fun hb ↦ by
    have hS₂_ndvd : S₂ % 13 ≠ 0 := mod_ne_zero_of_isSome_ite hb
    have h13_lt : 13 * q_S₂ < S₂ := by
      have hdm : 13 * q_S₂ + S₂ % 13 = S₂ := by rw [Nat.mul_comm]; exact Nat.div_add_mod' S₂ 13
      omega
    have hi₂_eq : i₂ = q_S₂ + 1 := hi₂_ndvd hS₂_ndvd
    have hq_ge : j₁ ≤ q_S₂ := Nat.div_le_div_right (by omega)
    omega
  obtain ⟨useB₁, useA₁, useB₂, useA₂, hhat_ana, hb₁s, ha₁s, hb₂s, ha₂s, hdisj⟩ :=
    exists_hat_isAnagram_ordered hAna
      (hX₁_eq.trans hX₁_dec) hs₁_suff (by simpa only [s₁, List.length_infSlice] using hs₁_le)
      hp₁_pref (by simpa only [p₁, List.length_infSlice] using hp₁_le)
      (hX₂_eq.trans hX₂_dec) hs₂_suff (by simpa only [s₂, List.length_infSlice] using hs₂_le)
      hp₂_pref (by simpa only [p₂, List.length_infSlice] using hp₂_le)
  let xHat₁ := (if useB₁ then b₁.toList else []) ++ x₁ ++ (if useA₁ then a₁.toList else [])
  let xHat₂ := (if useB₂ then b₂.toList else []) ++ x₂ ++ (if useA₂ then a₂.toList else [])
  let startIdx := if useB₁ then q_S else i₁
  let midStart := if useA₁ then j₁ + 1 else j₁
  let midEnd := if useB₂ then i₂ - 1 else i₂
  let endIdx := if useA₂ then q_E else j₂
  have hstart_le : startIdx ≤ i₁ := by
    by_cases h : useB₁
    · dsimp only [startIdx]; rw [ite_eq_left h]; exact hqS
    · dsimp only [startIdx]; rw [ite_eq_right h]
  have hstart_ge : q_S ≤ startIdx := by
    by_cases h : useB₁
    · dsimp only [startIdx]; rw [ite_eq_left h]
    · dsimp only [startIdx]; rw [ite_eq_right h]; exact hqS
  have hend_ge : j₂ ≤ endIdx := by
    by_cases h : useA₂
    · dsimp only [endIdx]; rw [ite_eq_left h]; exact hj₂qE₂
    · dsimp only [endIdx]; rw [ite_eq_right h]
  have hj₁_le_midStart : j₁ ≤ midStart := by
    by_cases h : useA₁
    · dsimp only [midStart]; rw [ite_eq_left h]; omega
    · dsimp only [midStart]; rw [ite_eq_right h]
  have hmidStart_le_j₁1 : midStart ≤ j₁ + 1 := by
    by_cases h : useA₁
    · dsimp only [midStart]; rw [ite_eq_left h]
    · dsimp only [midStart]; rw [ite_eq_right h]; omega
  have hmidEnd_le_i₂ : midEnd ≤ i₂ := by
    by_cases h : useB₂
    · dsimp only [midEnd]; rw [ite_eq_left h]; omega
    · dsimp only [midEnd]; rw [ite_eq_right h]
  have hmid_le : midStart ≤ midEnd := by
    by_cases hA : useA₁ <;> by_cases hB : useB₂
    · have ha_lt := ha₁_lt (ha₁s hA)
      have hb_lt := hb₂_lt (hb₂s hB)
      have hne_idx : j₁ ≠ i₂ - 1 := by
        intro heq_idx
        apply hdisj hA hB
        have hE₁_ndvd : E₁ % 13 ≠ 0 := mod_ne_zero_of_isSome_ite (ha₁s hA)
        have hS₂_ndvd : S₂ % 13 ≠ 0 := mod_ne_zero_of_isSome_ite (hb₂s hB)
        have hqS₂_eq : q_S₂ = i₂ - 1 := by have := hi₂_ndvd hS₂_ndvd; omega
        rw [ite_eq_right hE₁_ndvd, ite_eq_right hS₂_ndvd, heq_idx, hqS₂_eq]
      dsimp only [midStart, midEnd]; rw [ite_eq_left hA, ite_eq_left hB]; omega
    · have ha_lt := ha₁_lt (ha₁s hA)
      dsimp only [midStart, midEnd]; rw [ite_eq_left hA, ite_eq_right hB]; omega
    · have hb_lt := hb₂_lt (hb₂s hB)
      dsimp only [midStart, midEnd]; rw [ite_eq_right hA, ite_eq_left hB]; omega
    · dsimp only [midStart, midEnd]; rw [ite_eq_right hA, ite_eq_right hB]; exact hj₁i₂
  have hx₁_left : (if useB₁ then b₁.toList else []) ++ x₁ =
      List.infSlice crWord startIdx (j₁ - startIdx) := by
    by_cases hB : useB₁
    · have hS_ndvd : S % 13 ≠ 0 := mod_ne_zero_of_isSome_ite (hb₁s hB)
      have hi₁_eq : i₁ = q_S + 1 := hi₁_ndvd hS_ndvd
      dsimp only [startIdx, b₁, x₁]
      rw [ite_eq_left hB, ite_eq_left hB, ite_eq_right hS_ndvd, Option.toList_some, hi₁_eq]
      exact infSlice_step_left (by omega : q_S < j₁)
    · dsimp only [startIdx, x₁]
      rw [ite_eq_right hB, ite_eq_right hB, List.nil_append]
  have hxHat₁_eq : xHat₁ = List.infSlice crWord startIdx (midStart - startIdx) := by
    dsimp only [xHat₁]
    rw [hx₁_left]
    by_cases hA : useA₁
    · have hE₁_ndvd : E₁ % 13 ≠ 0 := mod_ne_zero_of_isSome_ite (ha₁s hA)
      dsimp only [midStart, a₁]
      rw [ite_eq_left hA, ite_eq_left hA, ite_eq_right hE₁_ndvd, Option.toList_some]
      simpa only [Nat.add_sub_cancel] using
        infSlice_step_right (M := crWord) (by omega : startIdx < j₁ + 1)
    · dsimp only [midStart]
      rw [ite_eq_right hA, ite_eq_right hA, List.append_nil]
  have hxHat₂_eq : xHat₂ = List.infSlice crWord midEnd (endIdx - midEnd) := by
    have hL : (if useB₂ then b₂.toList else []) ++ x₂ =
        List.infSlice crWord midEnd (j₂ - midEnd) := by
      by_cases hB : useB₂
      · have hS₂_ndvd : S₂ % 13 ≠ 0 := mod_ne_zero_of_isSome_ite (hb₂s hB)
        have hi₂_eq : i₂ = q_S₂ + 1 := hi₂_ndvd hS₂_ndvd
        have hqS₂_eq : q_S₂ = i₂ - 1 := by omega
        have hi₂_pos : 1 ≤ i₂ := by have := hb₂_lt (hb₂s hB); omega
        dsimp only [midEnd, b₂, x₂]
        rw [ite_eq_left hB, ite_eq_left hB, ite_eq_right hS₂_ndvd, Option.toList_some, hqS₂_eq,
          show i₂ = (i₂ - 1) + 1 by omega]
        exact infSlice_step_left (by omega : i₂ - 1 < j₂)
      · dsimp only [midEnd, x₂]
        rw [ite_eq_right hB, ite_eq_right hB, List.nil_append]
    dsimp only [xHat₂]
    rw [hL]
    by_cases hA : useA₂
    · have hE₂_ndvd : E₂ % 13 ≠ 0 := mod_ne_zero_of_isSome_ite (ha₂s hA)
      have hqE_eq : q_E = j₂ + 1 := hqE₂_ndvd hE₂_ndvd
      dsimp only [endIdx, a₂]
      rw [ite_eq_left hA, ite_eq_left hA, ite_eq_right hE₂_ndvd, Option.toList_some, hqE_eq]
      simpa only [Nat.add_sub_cancel] using
        infSlice_step_right (M := crWord) (by omega : midEnd < j₂ + 1)
    · dsimp only [endIdx]
      rw [ite_eq_right hA, ite_eq_right hA, List.append_nil]
  have hana_sl : (List.infSlice crWord startIdx (midStart - startIdx)).IsAnagram
      (List.infSlice crWord midEnd (endIdx - midEnd)) := by
    rwa [← hxHat₁_eq, ← hxHat₂_eq]
  set l := midStart - startIdx
  set y := midEnd - midStart
  have hl_pos : 0 < l := by omega
  have hl_eq2 : endIdx - midEnd = l := by
    have hlen := hana_sl.length_eq
    simpa only [List.length_infSlice] using hlen.symm
  have hmidS_eq : startIdx + l = midStart := by omega
  have hmidE_eq : startIdx + l + y = midEnd := by omega
  have h13_qS_ub : S ≤ 13 * q_S + 12 := by have := lt_mul_div_13_add S; omega
  have h13_i₁_ub : 13 * i₁ ≤ S + 12 := mul_ceil13_le S
  have h13_j₁_ub : E₁ ≤ 13 * j₁ + 12 := by have := lt_mul_div_13_add E₁; omega
  have h13_qS₂_ub : S₂ ≤ 13 * q_S₂ + 12 := by have := lt_mul_div_13_add S₂; omega
  have h13_i₂_ub : 13 * i₂ ≤ S₂ + 12 := mul_ceil13_le S₂
  have h13_j₂_ub : E₂ ≤ 13 * j₂ + 12 := by have := lt_mul_div_13_add E₂; omega
  have hl_ub : l ≤ (X₁.length + 12) / 13 + 1 := by
    have h13 : 13 * (j₁ - q_S) ≤ X₁.length + 12 := by rw [Nat.mul_sub]; omega
    have hjq : j₁ - q_S ≤ (X₁.length + 12) / 13 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 13)).mpr (by rw [Nat.mul_comm]; exact h13)
    omega
  have h13_xy : 13 * (l + y) ≤ X₁.length + Y.length + 24 := by
    have hle : l + y ≤ i₂ - q_S := by omega
    have hm := Nat.mul_le_mul_left 13 hle
    rw [Nat.mul_sub] at hm; omega
  have h13_tot : X₁.length + Y.length + X₂.length ≤ 13 * (2 * l + y) + 24 := by
    have hge : j₂ - i₁ ≤ 2 * l + y := by omega
    have hm := Nat.mul_le_mul_left 13 hge
    rw [Nat.mul_sub] at hm; omega
  refine ⟨startIdx, l, y, hl_pos, hl_ub, ?_, h13_xy, h13_tot, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl_eq2, ← hmidE_eq] at hana_sl
    exact hana_sl
  · have hm := Nat.mul_le_mul_left 13 hstart_ge
    exact h13_qS_ub.trans (Nat.add_le_add_right hm 12)
  · intro hpos
    by_cases hB : useB₁
    · have hnd := mod_ne_zero_of_isSome_ite (hb₁s hB)
      have hdm : 13 * q_S + S % 13 = S := by rw [Nat.mul_comm]; exact Nat.div_add_mod' S 13
      have hst : startIdx = q_S := by dsimp only [startIdx]; rw [ite_eq_left hB]
      have hmod_pos : 1 ≤ S % 13 := Nat.pos_of_ne_zero hnd
      have hle1 : 13 * (q_S - 1) ≤ 13 * q_S := Nat.mul_le_mul_left 13 (Nat.sub_le q_S 1)
      rw [hst, ← hdm]
      exact Nat.add_le_add hle1 hmod_pos
    · have hst : startIdx = i₁ := by dsimp only [startIdx]; rw [ite_eq_right hB]
      rw [hst] at hpos ⊢
      have hm1 : 13 * (i₁ - 1) + 13 = 13 * i₁ := by
        calc 13 * (i₁ - 1) + 13 = 13 * (i₁ - 1) + 13 * 1 := by rw [Nat.mul_one]
          _ = 13 * (i₁ - 1 + 1) := (Nat.mul_add 13 (i₁ - 1) 1).symm
          _ = 13 * i₁ := by rw [Nat.sub_add_cancel hpos]
      have hle2 : 13 * (i₁ - 1) + 13 ≤ S + 12 := hm1.symm ▸ h13_i₁_ub
      omega
  · rw [hmidS_eq]
    by_cases hA : useA₁
    · have hnd := mod_ne_zero_of_isSome_ite (ha₁s hA)
      have hdm : 13 * j₁ + E₁ % 13 = E₁ := by rw [Nat.mul_comm]; exact Nat.div_add_mod' E₁ 13
      have hm : midStart = j₁ + 1 := by dsimp only [midStart]; rw [ite_eq_left hA]
      have hmod_pos : 1 ≤ E₁ % 13 := Nat.pos_of_ne_zero hnd
      rw [hm, Nat.mul_succ, ← hdm]
      omega
    · have hm : midStart = j₁ := by dsimp only [midStart]; rw [ite_eq_right hA]
      rw [hm]
      exact h13j₁.trans (Nat.le_add_right E₁ 12)
  · rw [hmidS_eq]
    by_cases hA : useA₁
    · have hm : midStart = j₁ + 1 := by dsimp only [midStart]; rw [ite_eq_left hA]
      rw [hm, Nat.mul_succ]
      exact h13_j₁_ub.trans (Nat.add_le_add_right (Nat.le_add_right _ 13) 12)
    · have hm : midStart = j₁ := by dsimp only [midStart]; rw [ite_eq_right hA]
      rw [hm]
      exact h13_j₁_ub
  · rw [hmidE_eq]
    by_cases hB : useB₂
    · have hm : midEnd = q_S₂ := by
        have hnd := mod_ne_zero_of_isSome_ite (hb₂s hB)
        have hiq : i₂ = q_S₂ + 1 := hi₂_ndvd hnd
        dsimp only [midEnd]; rw [ite_eq_left hB, hiq, Nat.add_sub_cancel]
      rw [hm]
      exact h13qS₂.trans (Nat.le_add_right S₂ 12)
    · have hm : midEnd = i₂ := by dsimp only [midEnd]; rw [ite_eq_right hB]
      rw [hm]
      exact h13_i₂_ub
  · rw [hmidE_eq]
    by_cases hB : useB₂
    · have hm : midEnd = q_S₂ := by
        have hnd := mod_ne_zero_of_isSome_ite (hb₂s hB)
        have hiq : i₂ = q_S₂ + 1 := hi₂_ndvd hnd
        dsimp only [midEnd]; rw [ite_eq_left hB, hiq, Nat.add_sub_cancel]
      rw [hm]
      exact h13_qS₂_ub
    · have hm : midEnd = i₂ := by dsimp only [midEnd]; rw [ite_eq_right hB]
      rw [hm]
      exact hS₂i₂.trans (Nat.le_add_right _ 12)
  · have hm : 13 * j₂ ≤ 13 * endIdx := Nat.mul_le_mul_left 13 hend_ge
    have hmid_le_end : midEnd ≤ endIdx := hmidEnd_le_i₂.trans (hi₂j₂.le.trans hend_ge)
    have hend_eq : endIdx = startIdx + 2 * l + y := by
      calc endIdx = midEnd + (endIdx - midEnd) := (Nat.add_sub_cancel' hmid_le_end).symm
        _ = (startIdx + l + y) + l := by rw [hl_eq2, hmidE_eq]
        _ = (startIdx + l + l) + y := Nat.add_right_comm (startIdx + l) y l
        _ = (startIdx + (l + l)) + y := by rw [Nat.add_assoc startIdx l l]
        _ = startIdx + 2 * l + y := by rw [← Nat.two_mul]
    exact h13_j₂_ub.trans (Nat.add_le_add_right (hm.trans_eq (congrArg (13 * ·) hend_eq)) 12)

/-- Lemma 4: suppose `n > 1` (as a real number) and `crWord` contains
an Abelian factor `X_1 ++ Y ++ X_2` with `X_1 ~ X_2` and `|X_1| ≥ 24 n`. Then `crWord` contains an
Abelian factor `xHat_1 ++ yHat ++ xHat_2` (`IsAbelianFactor xHat_1 yHat xHat_2`) with
`|X_1 Y| ≥ (13 n / (n + 1)) * |xHat_1 yHat|` and
`abelianExponent X_1 Y X_2 ≤ abelianExponent xHat_1 yHat xHat_2 + 72 / |X_1 Y|`. -/
theorem exists_abelianFactor_preimage {n : ℝ} (hn : 1 < n) {X₁ Y X₂ : List (Fin 8)}
    (hfac : List.IsFactorOfInf (X₁ ++ Y ++ X₂) crWord) (hAna : X₁.IsAnagram X₂)
    (hX₁_ge : 24 * n ≤ (X₁.length : ℝ)) :
    ∃ xHat₁ yHat xHat₂ : List (Fin 8),
      List.IsFactorOfInf (xHat₁ ++ yHat ++ xHat₂) crWord ∧
      List.IsAbelianFactor xHat₁ yHat xHat₂ ∧
      (13 * n / (n + 1)) * ((xHat₁.length + yHat.length : ℕ) : ℝ) ≤
        ((X₁.length + Y.length : ℕ) : ℝ) ∧
      List.abelianExponent X₁ Y X₂ ≤
        List.abelianExponent xHat₁ yHat xHat₂ + 72 / ((X₁.length + Y.length : ℕ) : ℝ) := by
  have hX₁_gt24 : 24 < X₁.length := by
    have hlt : (24 : ℝ) < (X₁.length : ℝ) := by linarith
    exact_mod_cast hlt
  rcases hfac with ⟨S, hS⟩
  simp only [List.length_append] at hS
  obtain ⟨startIdx, l, y, hl_pos, _, hana_sl, h13_xy_le, h13_tot_ge, _, _, _, _, _, _, _⟩ :=
    exists_extended_preimage_crWord hS hAna hX₁_gt24
  let xHat₁ := List.infSlice crWord startIdx l
  let yHat := List.infSlice crWord (startIdx + l) y
  let xHat₂ := List.infSlice crWord (startIdx + l + y) l
  have hslice_eq : xHat₁ ++ yHat ++ xHat₂ = List.infSlice crWord startIdx (2 * l + y) := by
    rw [show 2 * l + y = l + y + l by omega, List.infSlice_add, List.infSlice_add, ← Nat.add_assoc]
  have hfac_hat : List.IsFactorOfInf (xHat₁ ++ yHat ++ xHat₂) crWord := by
    rw [hslice_eq]; exact List.isFactorOfInf_infSlice crWord startIdx (2 * l + y)
  have hab_hat : List.IsAbelianFactor xHat₁ yHat xHat₂ :=
    ⟨hana_sl, by simpa only [xHat₁, List.length_infSlice] using hl_pos⟩
  have hlen_xy : xHat₁.length + yHat.length = l + y := by simp [xHat₁, yHat]
  have hlen_tot : xHat₁.length + yHat.length + xHat₂.length = 2 * l + y := by
    simp only [xHat₁, yHat, xHat₂, List.length_infSlice]; omega
  have hA_ge : 24 * n ≤ ((X₁.length + Y.length : ℕ) : ℝ) := by
    have h1 : ((X₁.length : ℕ) : ℝ) ≤ ((X₁.length + Y.length : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right X₁.length Y.length
    linarith
  have ha_pos : (0 : ℝ) < ((xHat₁.length + yHat.length : ℕ) : ℝ) := by
    exact_mod_cast hab_hat.length_add_pos
  have hlen_bound : (13 * n / (n + 1)) * ((xHat₁.length + yHat.length : ℕ) : ℝ) ≤
      ((X₁.length + Y.length : ℕ) : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn1_pos : (0 : ℝ) < n + 1 := by linarith
    have h13_r : (13 : ℝ) * ((xHat₁.length + yHat.length : ℕ) : ℝ) ≤
        ((X₁.length + Y.length : ℕ) : ℝ) + 24 := by
      rw [hlen_xy]; exact_mod_cast h13_xy_le
    have h24_le : (24 : ℝ) ≤ ((X₁.length + Y.length : ℕ) : ℝ) / n := by
      rw [le_div_iff₀ hn_pos]; exact hA_ge
    have hcomb : (13 : ℝ) * ((xHat₁.length + yHat.length : ℕ) : ℝ) ≤
        ((X₁.length + Y.length : ℕ) : ℝ) * ((n + 1) / n) := by
      calc (13 : ℝ) * ((xHat₁.length + yHat.length : ℕ) : ℝ)
          ≤ ((X₁.length + Y.length : ℕ) : ℝ) + 24 := h13_r
        _ ≤ ((X₁.length + Y.length : ℕ) : ℝ) + ((X₁.length + Y.length : ℕ) : ℝ) / n := by linarith
        _ = ((X₁.length + Y.length : ℕ) : ℝ) * ((n + 1) / n) := by field_simp
    rw [div_mul_eq_mul_div, div_le_iff₀ hn1_pos]
    have hcomb' := mul_le_mul_of_nonneg_right hcomb hn_pos.le
    have hre : ((X₁.length + Y.length : ℕ) : ℝ) * ((n + 1) / n) * n =
        ((X₁.length + Y.length : ℕ) : ℝ) * (n + 1) := by field_simp
    rw [hre] at hcomb'
    linarith
  have hexp_bound : List.abelianExponent X₁ Y X₂ ≤
      List.abelianExponent xHat₁ yHat xHat₂ + 72 / ((X₁.length + Y.length : ℕ) : ℝ) := by
    rw [List.abelianExponent_def, List.abelianExponent_def]
    have hB24 : (24 : ℝ) < ((X₁.length + Y.length + X₂.length : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 24 < X₁.length + Y.length + X₂.length)
    refine abelianExponent_preimage_ineq (by linarith) hB24 ha_pos ?_
      (by rw [hlen_xy]; exact_mod_cast h13_xy_le)
      (by rw [hlen_tot]; exact_mod_cast h13_tot_ge)
    have hlen_nat : X₁.length + Y.length + X₂.length ≤ 2 * (X₁.length + Y.length) := by
      rw [hAna.length_eq]; omega
    exact_mod_cast hlen_nat
  exact ⟨xHat₁, yHat, xHat₂, hfac_hat, hab_hat, hlen_bound, hexp_bound⟩

end PreimageDescent

/-! ### 3. Iterated Geometric Bound (Corollary 1) -/

section GeometricBound

private lemma sum_72_div_le_of_isChain :
    ∀ (Ls : List ℝ) {r B : ℝ},
      0 < r → 0 < B →
      (Ls.head?.elim True (fun h ↦ B ≤ h)) →
      Ls.IsChain (fun a b ↦ (1 / r) * a ≤ b) →
      (Ls.map (fun x ↦ 72 / x)).sum ≤
        (72 / B) * ∑ j ∈ Finset.range Ls.length, r ^ j
  | [], _, _, _, _, _, _ => by simp
  | [x], _, _, _, hB, hd, _ => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_singleton, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) hB hd
  | x :: y :: ys, r, B, hr, hB, hd, hch => by
    rw [List.isChain_cons_cons] at hch
    have hB' : 0 < (1 / r) * B := mul_pos (one_div_pos.mpr hr) hB
    have hy_ge : (1 / r) * B ≤ y := by
      have h1 : (1 / r) * B ≤ (1 / r) * x :=
        mul_le_mul_of_nonneg_left hd (one_div_nonneg.mpr hr.le)
      exact h1.trans hch.1
    have ih := sum_72_div_le_of_isChain (y :: ys) hr hB' (by simpa using hy_ge) hch.2
    have hx_le : 72 / x ≤ 72 / B := div_le_div_of_nonneg_left (by norm_num) hB hd
    have hscale : 72 / ((1 / r) * B) = (72 / B) * r := by field_simp
    rw [hscale] at ih
    have hsum_eq : ∑ j ∈ Finset.range (ys.length + 1 + 1), r ^ j =
        1 + r * ∑ j ∈ Finset.range (ys.length + 1), r ^ j := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hx_le ih ⊢
    rw [hsum_eq, mul_add, mul_one]
    linarith

private lemma exists_descent_chain {n c : ℝ} (hn : 1 < n)
    (hbase : ∀ x₁ y x₂ : List (Fin 8),
      List.IsFactorOfInf (x₁ ++ y ++ x₂) crWord → List.IsAbelianFactor x₁ y x₂ →
      (x₁.length : ℝ) ≤ 24 * n → List.abelianExponent x₁ y x₂ ≤ c) :
    ∀ (M : ℕ) (X₁ Y X₂ : List (Fin 8)),
      X₁.length + Y.length = M →
      List.IsFactorOfInf (X₁ ++ Y ++ X₂) crWord → List.IsAbelianFactor X₁ Y X₂ →
      ∃ Ls : List ℝ,
        Ls.head?.elim True (fun h ↦ 24 * n < h) ∧
        (Ls = [] ∨ Ls.getLast? = some (M : ℝ)) ∧
        Ls.IsChain (fun a b ↦ (13 * n / (n + 1)) * a ≤ b) ∧
        List.abelianExponent X₁ Y X₂ ≤ c + (Ls.map (fun x ↦ 72 / x)).sum := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro X₁ Y X₂ hM hfac hab
    by_cases hle : (X₁.length : ℝ) ≤ 24 * n
    · exact ⟨[], by simp, Or.inl rfl, List.IsChain.nil,
        by simp [hbase X₁ Y X₂ hfac hab hle]⟩
    · push Not at hle
      obtain ⟨xHat₁, yHat, xHat₂, hfac', hab', hlen', hexp'⟩ :=
        exists_abelianFactor_preimage hn hfac hab.isAnagram hle.le
      set M' := xHat₁.length + yHat.length
      have hM'_pos : (0 : ℝ) < (M' : ℝ) := by exact_mod_cast hab'.length_add_pos
      have hratio_gt : 1 < 13 * n / (n + 1) := by
        rw [one_lt_div (by linarith : 0 < n + 1)]
        linarith
      have hM'_lt : M' < M := by
        have h1 : (M' : ℝ) < (M : ℝ) := by
          calc (M' : ℝ)
              < (13 * n / (n + 1)) * (M' : ℝ) := lt_mul_of_one_lt_left hM'_pos hratio_gt
            _ ≤ (M : ℝ) := by simpa only [← hM] using hlen'
        exact_mod_cast h1
      obtain ⟨Ls', hLs'_hd, hLs'_last, hLs'_ch, hLs'_exp⟩ :=
        ih M' hM'_lt xHat₁ yHat xHat₂ rfl hfac' hab'
      have hM_gt24n : 24 * n < (M : ℝ) := by
        have h1 : (X₁.length : ℝ) ≤ (M : ℝ) := by
          rw [← hM]; exact_mod_cast Nat.le_add_right X₁.length Y.length
        linarith
      rcases hLs'_last with rfl | hlast
      · refine ⟨[(M : ℝ)], by simpa using hM_gt24n, Or.inr (by simp),
          List.isChain_singleton _, ?_⟩
        simp only [List.map_nil, List.sum_nil, add_zero] at hLs'_exp
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← hM]
        linarith
      · refine ⟨Ls' ++ [(M : ℝ)], ?_, Or.inr (by simp), ?_, ?_⟩
        · cases Ls' with
          | nil => simp at hlast
          | cons hd tl => simpa using hLs'_hd
        · refine hLs'_ch.append (List.isChain_singleton _) fun a ha b hb ↦ ?_
          have ha_eq : a = (M' : ℝ) := Option.some.inj ((Option.mem_def.mp ha).symm.trans hlast)
          have hb_eq : b = (M : ℝ) := Option.some.inj (Option.mem_def.mp hb).symm
          rw [ha_eq, hb_eq, ← hM]
          exact hlen'
        · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
            List.sum_cons, List.sum_nil, add_zero, ← hM]
          linarith

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∑ j ∈ Finset.range m, r ^ j) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  have hid : (∑ j ∈ Finset.range m, r ^ j) * (1 - r) = 1 - r ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [hid]
  have hpow : 0 ≤ r ^ m := pow_nonneg hr0 m
  linarith

/-- Corollary 1: suppose `n > 1` and `c : ℝ` satisfy `e_ab(x_1, y, x_2) ≤ c`
for every Abelian factor `x_1 y x_2` in `crWord` with `|x_1| ≤ 24 n`. Then for every Abelian factor
`X_1 Y X_2` in `crWord`, `e_ab(X_1, Y, X_2) ≤ c + k / (1 - r)` where `k = 3 / n` and
`r = (n + 1) / (13 n)`. -/
theorem abelianExponent_le_of_bounded_le {n c : ℝ} (hn : 1 < n)
    (hbase : ∀ x₁ y x₂ : List (Fin 8),
      List.IsFactorOfInf (x₁ ++ y ++ x₂) crWord → List.IsAbelianFactor x₁ y x₂ →
      (x₁.length : ℝ) ≤ 24 * n → List.abelianExponent x₁ y x₂ ≤ c)
    {X₁ Y X₂ : List (Fin 8)} (hfac : List.IsFactorOfInf (X₁ ++ Y ++ X₂) crWord)
    (hab : List.IsAbelianFactor X₁ Y X₂) :
    List.abelianExponent X₁ Y X₂ ≤ c + (3 / n) / (1 - (n + 1) / (13 * n)) := by
  obtain ⟨Ls, hhd, _, hch, hexp⟩ :=
    exists_descent_chain hn hbase (X₁.length + Y.length) X₁ Y X₂ rfl hfac hab
  set r : ℝ := (n + 1) / (13 * n)
  have hn_pos : 0 < n := by linarith
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  have hr_lt : r < 1 := by
    rw [div_lt_one (by linarith : 0 < 13 * n)]
    linarith
  have hB_pos : 0 < 24 * n := by linarith
  have h1r_eq : 1 / r = 13 * n / (n + 1) := by
    simp only [r, one_div_div]
  have hhd_le : Ls.head?.elim True (fun h ↦ 24 * n ≤ h) := by
    cases Ls with
    | nil => trivial
    | cons a _ => exact le_of_lt (by simpa using hhd)
  have hch' : Ls.IsChain (fun a b ↦ (1 / r) * a ≤ b) := by
    rwa [h1r_eq]
  have hsum_le := sum_72_div_le_of_isChain Ls hr_pos hB_pos hhd_le hch'
  have h72_eq : 72 / (24 * n) = 3 / n := by ring
  rw [h72_eq] at hsum_le
  have hgeom := geom_sum_le_inv_one_sub hr_pos.le hr_lt Ls.length
  have h3n_nonneg : 0 ≤ 3 / n := by positivity
  have hcomb : (Ls.map (fun x ↦ 72 / x)).sum ≤ (3 / n) * (1 / (1 - r)) :=
    hsum_le.trans (mul_le_mul_of_nonneg_left hgeom h3n_nonneg)
  have hdiv_eq : (3 / n) * (1 / (1 - r)) = (3 / n) / (1 - (n + 1) / (13 * n)) := by
    simp only [r, mul_one_div]
  rw [hdiv_eq] at hcomb
  linarith

/-- Avoidance formulation of Corollary 1: under the hypothesis of
`abelianExponent_le_of_bounded_le`, when the resulting bound is strictly below `2`, `crWord` avoids
all Abelian powers above `c + (3 / n) / (1 - (n + 1) / (13 * n))`. -/
theorem avoidsAbelianPowerAbove_crWord_of_bounded {n c : ℝ} (hn : 1 < n)
    (hbase : ∀ x₁ y x₂ : List (Fin 8),
      List.IsFactorOfInf (x₁ ++ y ++ x₂) crWord → List.IsAbelianFactor x₁ y x₂ →
      (x₁.length : ℝ) ≤ 24 * n → List.abelianExponent x₁ y x₂ ≤ c)
    (hlt : c + (3 / n) / (1 - (n + 1) / (13 * n)) < 2) :
    List.AvoidsAbelianPowerAbove crWord (c + (3 / n) / (1 - (n + 1) / (13 * n))) :=
  (List.avoidsAbelianPowerAbove_iff_of_lt_two hlt).mpr
    fun _ _ _ hfac hab ↦ abelianExponent_le_of_bounded_le hn hbase hfac hab

end GeometricBound

end Papers.arxiv_2312_16665
