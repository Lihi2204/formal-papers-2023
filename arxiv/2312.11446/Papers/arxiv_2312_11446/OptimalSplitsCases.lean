module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11446.OptimalSplitsBase

import Mathlib.Tactic

/-!
# Twelve-Subcase Inductive Analysis for Optimal 2-Recursive Splits

This module formalizes the major-term `[x]` and minor-term `[x, y]` decomposition and proves all
twelve inductive subcases (Cases 1.1.1, 1.1.2, 1.2.1, 1.2.2, 2.1, 2.2.1, 2.2.2, 2.3.1, 2.3.2,
2.3.3, 2.4.1, and 2.4.2) for `k ≥ 5`, `3 · 2^(k - 1) ≤ m < 3 · 2^k`, and all `α ≥ 2` from Wallace
Peaslee, Attila Sali, and Jun Yan, *An intermediate case of exponential multivalued forbidden
matrix configuration* (`arXiv:2312.11446v1`), under standard Lean axioms.

## Main declarations

- `majorTerm`, `majorTerm_def`, `minorTerm`, `minorTerm_def`, `minorTerm_comm`: major term
  `[x] = x h_2(x, α)` and minor term `[x, y] = 2 x y / α ^ (x + y)`.
- `majorTerm_ge_split`, `majorTerm_eq_split_of_maxTwoRecWeight`: split inequality and equality
  characterization in terms of `[x]` and `[x, y]`.
- `majorTerm_split_le_dyadic_of_ge_five`: master inductive inequality across all twelve subcases
  for `k ≥ 5`, `3 · 2^(k - 1) ≤ m < 3 · 2^k`, and `2 ≤ α`.

## Source correspondence

- Theorem 5.4 (`optimalsplit`, Cases 1.1.1–2.4.2, `mainr_3.tex`): `majorTerm`, `minorTerm`,
  `majorTerm_ge_split`, `majorTerm_split_le_dyadic_of_ge_five`.
- Theorem 6.2 (`generallower`, inductive step for `α ≥ 2`, `mainr_3.tex`):
  `majorTerm_split_le_dyadic_of_ge_five`.

## Formalization Notes

None. (The minor notation typos `[2^(k-1), 2^(k-2)]` for `[2^(k-2), 2^(k-2)]` in the displayed
expansions of `[2^(k-1)]` in Cases 2.3.1 and 2.3.2 on p. 23, ll. 1154 and 1164 are corrected in
the proof.)
-/

public section

namespace Papers.arxiv_2312_11446

/-! ### Major and minor terms and the 12 inductive subcases (`k ≥ 5`, `α ≥ 2`) -/

section InductiveSubcases

/-- The major term `[x] = x * h_2(x, α)` in the optimal-split analysis. -/
noncomputable def majorTerm (x : ℕ) (α : ℝ) : ℝ :=
  (x : ℝ) * normTwoRecWeight x α

theorem majorTerm_def (x : ℕ) (α : ℝ) :
    majorTerm x α = (x : ℝ) * normTwoRecWeight x α := by rfl

/-- The minor term `[x, y] = 2 x y / α ^ (x + y)` in the optimal-split analysis. -/
noncomputable def minorTerm (x y : ℕ) (α : ℝ) : ℝ :=
  2 * (x : ℝ) * (y : ℝ) / α ^ (x + y)

theorem minorTerm_def (x y : ℕ) (α : ℝ) :
    minorTerm x y α = 2 * (x : ℝ) * (y : ℝ) / α ^ (x + y) := by rfl

theorem minorTerm_comm (x y : ℕ) (α : ℝ) :
    minorTerm x y α = minorTerm y x α := by
  rw [minorTerm_def, minorTerm_def, Nat.add_comm]
  ring

/-- Every nontrivial split `x + y = n` (`1 ≤ x`, `1 ≤ y`, `0 < α`) satisfies
`[x] + [y] + [x, y] ≤ [n]`. -/
theorem majorTerm_ge_split {n x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y = n)
    {α : ℝ} (hα : 0 < α) :
    majorTerm x α + majorTerm y α + minorTerm x y α ≤ majorTerm n α := by
  rw [majorTerm_def, majorTerm_def, majorTerm_def, minorTerm_def, hxy]
  exact mul_normTwoRecWeight_ge_split hx hy hxy hα

/-- Converting an unnormalized split equality for `H_2(n, α)` into `[n] = [x] + [y] + [x, y]`. -/
theorem majorTerm_eq_split_of_maxTwoRecWeight {n x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : x + y = n) {α : ℝ} (hα : α ≠ 0)
    (hEq : maxTwoRecWeight n α =
      maxTwoRecWeight x α * α ^ y + maxTwoRecWeight y α * α ^ x + (x : ℝ) * (y : ℝ)) :
    majorTerm n α = majorTerm x α + majorTerm y α + minorTerm x y α := by
  have hx_ne : (x : ℝ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
  have hy_ne : (y : ℝ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [majorTerm_def, majorTerm_def, majorTerm_def, minorTerm_def,
    normTwoRecWeight_def, normTwoRecWeight_def, normTwoRecWeight_def, hEq, ← hxy, pow_add]
  push_cast
  field_simp [hx_ne, hy_ne, hn_ne, hα]

private lemma minorTerm_mul_scale {m x y : ℕ} (hle : x + y ≤ m) {α : ℝ} (hα : α ≠ 0) :
    minorTerm x y α * (α ^ m / 2) = (x : ℝ) * (y : ℝ) * α ^ (m - (x + y)) := by
  rw [minorTerm_def]
  have hp : α ^ m = α ^ (x + y) * α ^ (m - (x + y)) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  have hne : α ^ (x + y) ≠ 0 := pow_ne_zero _ hα
  rw [hp]
  field_simp [hne]

private lemma le_of_mul_scale_le {A B α : ℝ} (m : ℕ) (hα : 0 < α)
    (h : A * (α ^ m / 2) ≤ B * (α ^ m / 2)) : A ≤ B :=
  le_of_mul_le_mul_right h (by positivity)

private lemma two_mul_le_pow {x : ℕ} (hx : 1 ≤ x) {α : ℝ} (hα : 2 ≤ α) :
    2 * (x : ℝ) ≤ α ^ x := by
  have hnat : 2 * x ≤ 2 ^ x := by
    obtain ⟨d, rfl⟩ : ∃ d, x = d + 1 := ⟨x - 1, by omega⟩
    clear hx
    induction d with
    | zero => decide
    | succ d ih =>
      have hp : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by ring
      omega
  calc 2 * (x : ℝ) = ((2 * x : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((2 ^ x : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ x := by push_cast; rfl
    _ ≤ α ^ x := pow_le_pow_left₀ (by positivity) hα x

private lemma sixteen_mul_le_pow_pred {s : ℕ} (hs : 8 ≤ s) {α : ℝ} (hα : 2 ≤ α) :
    16 * (s : ℝ) ≤ α ^ (s - 1) := by
  have hnat : 16 * s ≤ 2 ^ (s - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, s = d + 8 := ⟨s - 8, by omega⟩
    clear hs
    induction d with
    | zero => decide
    | succ d ih =>
      have hp : 2 ^ (d + 1 + 8 - 1) = 2 * 2 ^ (d + 8 - 1) := by
        rw [show d + 1 + 8 - 1 = (d + 8 - 1) + 1 by omega, pow_succ']
      omega
  calc 16 * (s : ℝ) = ((16 * s : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((2 ^ (s - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ (s - 1) := by push_cast; rfl
    _ ≤ α ^ (s - 1) := pow_le_pow_left₀ (by positivity) hα (s - 1)

private lemma mul_pow_le_mul_pow {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {α : ℝ} (hα : 2 ≤ α) :
    (b : ℝ) * α ^ a ≤ (a : ℝ) * α ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hα0 : 0 ≤ α := by linarith
    have hp_nn : 0 ≤ α ^ a := pow_nonneg hα0 a
    have hstep : ((a + (d + 1) : ℕ) : ℝ) ≤ ((a + d : ℕ) : ℝ) * α := by
      push_cast
      by_cases h1 : a + d = 1
      · have ha1 : a = 1 := by omega
        have hd0 : d = 0 := by omega
        subst ha1 hd0; norm_num; linarith
      · have h2 : (2 : ℝ) ≤ (a : ℝ) + (d : ℝ) := by exact_mod_cast (show 2 ≤ a + d by omega)
        nlinarith
    calc ((a + (d + 1) : ℕ) : ℝ) * α ^ a
        ≤ (((a + d : ℕ) : ℝ) * α) * α ^ a := mul_le_mul_of_nonneg_right hstep hp_nn
      _ = (((a + d : ℕ) * α ^ a) * α) := by push_cast; ring
      _ ≤ ((a : ℝ) * α ^ (a + d)) * α :=
          mul_le_mul_of_nonneg_right (by push_cast at ih ⊢; exact ih) hα0
      _ = (a : ℝ) * α ^ (a + (d + 1)) := by
          rw [show a + (d + 1) = a + d + 1 by omega, pow_succ]; ring

private lemma sub_le_mul_pow_sub_mul_pow (t s : ℕ) (hts : t ≤ s) {α : ℝ} (hα : 2 ≤ α) :
    0 ≤ (t : ℝ) * α ^ s - (s : ℝ) * α ^ t + ((s : ℝ) - (t : ℝ)) := by
  rcases t with _ | t'
  · simp
  · have h1 := mul_pow_le_mul_pow (by omega) hts hα
    have h2 : (t' + 1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hts
    push_cast at h1 ⊢
    linarith

private lemma mul_pow_add_sub_ge {s : ℕ} (hs : 2 ≤ s) (x : ℕ) {α : ℝ} (hα : 2 ≤ α) :
    ((s : ℝ) - 1) * (x : ℝ) ≤ (s : ℝ) * α ^ (s + x) - ((s : ℝ) + (x : ℝ)) * α ^ s := by
  rcases x with _ | x'
  · simp
  · have hx_pow : 2 * ((x' + 1 : ℕ) : ℝ) ≤ α ^ (x' + 1) := two_mul_le_pow (by omega) hα
    have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hx_r : (1 : ℝ) ≤ ((x' + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_left 1 x')
    have hp1 : (1 : ℝ) ≤ α ^ s := one_le_pow₀ (by linarith)
    have hinner : ((s : ℝ) - 1) * ((x' + 1 : ℕ) : ℝ) ≤
        (s : ℝ) * α ^ (x' + 1) - ((s : ℝ) + ((x' + 1 : ℕ) : ℝ)) := by nlinarith
    calc ((s : ℝ) - 1) * ((x' + 1 : ℕ) : ℝ)
        ≤ ((s : ℝ) - 1) * ((x' + 1 : ℕ) : ℝ) * α ^ s :=
          le_mul_of_one_le_right (mul_nonneg (by linarith) (by positivity)) hp1
      _ ≤ ((s : ℝ) * α ^ (x' + 1) - ((s : ℝ) + ((x' + 1 : ℕ) : ℝ))) * α ^ s :=
          mul_le_mul_of_nonneg_right hinner (by linarith)
      _ = (s : ℝ) * α ^ (s + (x' + 1)) - ((s : ℝ) + ((x' + 1 : ℕ) : ℝ)) * α ^ s := by
          rw [pow_add]; ring

private lemma mul_pow_add_sub_nonneg {s : ℕ} (hs : 2 ≤ s) (x : ℕ) {α : ℝ} (hα : 2 ≤ α) :
    0 ≤ (s : ℝ) * α ^ (s + x) - ((s : ℝ) + (x : ℝ)) * α ^ s := by
  have h := mul_pow_add_sub_ge hs x hα
  have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hnn : 0 ≤ ((s : ℝ) - 1) * (x : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg x)
  linarith

private lemma pow_ge_two {s : ℕ} (hs : 1 ≤ s) {α : ℝ} (hα : 2 ≤ α) :
    (2 : ℝ) ≤ α ^ s := by
  calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs
    _ ≤ α ^ s := pow_le_pow_left₀ (by positivity) hα s

private lemma dyadic_k1_facts {k : ℕ} (hk : 5 ≤ k) :
    16 ≤ 2 ^ (k - 1) ∧ 2 ^ k = 2 * 2 ^ (k - 1) ∧ 2 ^ (k + 1) = 4 * 2 ^ (k - 1) ∧
      3 * 2 ^ (k - 1 - 1) ≤ 2 * 2 ^ (k - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 5 := ⟨k - 5, by omega⟩
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hp1 : 2 ^ (d + 5 - 1) = 16 * 2 ^ d := by
    rw [show d + 5 - 1 = d + 4 by omega]; ring
  have hp2 : 2 ^ (d + 5) = 32 * 2 ^ d := by ring
  have hp3 : 2 ^ (d + 5 + 1) = 64 * 2 ^ d := by ring
  have hp4 : 3 * 2 ^ (d + 5 - 1 - 1) = 24 * 2 ^ d := by
    rw [show d + 5 - 1 - 1 = d + 3 by omega]; ring
  omega

private lemma dyadic_k2_facts {k : ℕ} (hk : 5 ≤ k) :
    8 ≤ 2 ^ (k - 2) ∧ 2 ^ (k - 1) = 2 * 2 ^ (k - 2) ∧ 2 ^ k = 4 * 2 ^ (k - 2) ∧
      2 ^ (k + 1) = 8 * 2 ^ (k - 2) ∧ 3 * 2 ^ (k - 2 - 1) ≤ 2 * 2 ^ (k - 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 5 := ⟨k - 5, by omega⟩
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hp1 : 2 ^ (d + 5 - 2) = 8 * 2 ^ d := by
    rw [show d + 5 - 2 = d + 3 by omega]; ring
  have hp2 : 2 ^ (d + 5 - 1) = 16 * 2 ^ d := by
    rw [show d + 5 - 1 = d + 4 by omega]; ring
  have hp3 : 2 ^ (d + 5) = 32 * 2 ^ d := by ring
  have hp4 : 2 ^ (d + 5 + 1) = 64 * 2 ^ d := by ring
  have hp5 : 3 * 2 ^ (d + 5 - 2 - 1) = 12 * 2 ^ d := by
    rw [show d + 5 - 2 - 1 = d + 2 by omega]; ring
  omega

private def ihProp (m : ℕ) (α : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → n < m → n ≠ 6 →
    majorTerm n α =
      majorTerm (2 ^ dyadicExp n) α + majorTerm (n - 2 ^ dyadicExp n) α +
        minorTerm (2 ^ dyadicExp n) (n - 2 ^ dyadicExp n) α

private lemma ih_dyadic (n l : ℕ) {m : ℕ} {α : ℝ} (hih : ihProp m α) (hl : 3 ≤ l)
    (hlo : 3 * 2 ^ (l - 1) ≤ n) (hhi : n < 3 * 2 ^ l) (hlt : n < m) :
    majorTerm n α =
      majorTerm (2 ^ l) α + majorTerm (n - 2 ^ l) α + minorTerm (2 ^ l) (n - 2 ^ l) α := by
  obtain ⟨r, rfl⟩ : ∃ r, l = r + 3 := ⟨l - 3, by omega⟩
  have hpow_ge : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hn12 : 12 ≤ n := by
    have hp : 3 * 2 ^ (r + 3 - 1) = 12 * 2 ^ r := by
      rw [show r + 3 - 1 = r + 2 by omega]; ring
    omega
  have hexp : dyadicExp n = r + 3 := by
    symm
    refine dyadicExp_unique (by omega) ?_ ?_
    · have hp : 2 ^ (r + 3) + 2 ^ (r + 3 - 1) = 3 * 2 ^ (r + 3 - 1) := by
        rw [show r + 3 - 1 = r + 2 by omega]; ring
      omega
    · have hp : 2 ^ (r + 3) + 2 ^ (r + 3 + 1) = 3 * 2 ^ (r + 3) := by ring
      omega
  have h := hih n (by omega) hlt (by omega)
  rwa [hexp] at h

private lemma ih_pow_two (l : ℕ) {m : ℕ} {α : ℝ} (hih : ihProp m α) (hl : 3 ≤ l)
    (hlt : 2 ^ (l + 1) < m) :
    majorTerm (2 ^ (l + 1)) α =
      majorTerm (2 ^ l) α + majorTerm (2 ^ l) α + minorTerm (2 ^ l) (2 ^ l) α := by
  have hlo : 3 * 2 ^ (l - 1) ≤ 2 ^ (l + 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, l = r + 3 := ⟨l - 3, by omega⟩
    have hp1 : 3 * 2 ^ (r + 3 - 1) = 12 * 2 ^ r := by
      rw [show r + 3 - 1 = r + 2 by omega]; ring
    have hp2 : 2 ^ (r + 3 + 1) = 16 * 2 ^ r := by ring
    omega
  have hhi : 2 ^ (l + 1) < 3 * 2 ^ l := by
    have hp : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
    have h1 : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
    omega
  have hsub : 2 ^ (l + 1) - 2 ^ l = 2 ^ l := by
    have hp : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by ring
    omega
  have h := ih_dyadic (2 ^ (l + 1)) l hih hl hlo hhi hlt
  rwa [hsub] at h

private lemma ih_two_pow_k_s {k m : ℕ} {α : ℝ} (hk : 5 ≤ k) (hih : ihProp m α)
    (hlt : 2 ^ k < m) :
    majorTerm (2 ^ k) α =
      majorTerm (2 * 2 ^ (k - 2)) α + majorTerm (2 * 2 ^ (k - 2)) α +
        minorTerm (2 * 2 ^ (k - 2)) (2 * 2 ^ (k - 2)) α ∧
    majorTerm (2 * 2 ^ (k - 2)) α =
      majorTerm (2 ^ (k - 2)) α + majorTerm (2 ^ (k - 2)) α +
        minorTerm (2 ^ (k - 2)) (2 ^ (k - 2)) α := by
  obtain ⟨_, h2k1, h2k, _, _⟩ := dyadic_k2_facts hk
  have h1 := ih_pow_two (k - 1) hih (by omega)
    (by rw [show k - 1 + 1 = k by omega]; exact hlt)
  have h2 := ih_pow_two (k - 2) hih (by omega)
    (by rw [show k - 2 + 1 = k - 1 by omega]; omega)
  rw [show k - 1 + 1 = k by omega, h2k1] at h1
  rw [show k - 2 + 1 = k - 1 by omega, h2k1] at h2
  exact ⟨h1, h2⟩

private lemma ih_dyadic_k1 (n : ℕ) {k m : ℕ} {α : ℝ} (hk : 5 ≤ k) (hih : ihProp m α)
    (hlo : 3 * 2 ^ (k - 2) ≤ n) (hhi : n < 6 * 2 ^ (k - 2)) (hlt : n < m) :
    majorTerm n α =
      majorTerm (2 * 2 ^ (k - 2)) α + majorTerm (n - 2 * 2 ^ (k - 2)) α +
        minorTerm (2 * 2 ^ (k - 2)) (n - 2 * 2 ^ (k - 2)) α := by
  obtain ⟨_, h2k1, _, _, _⟩ := dyadic_k2_facts hk
  have h := ih_dyadic n (k - 1) hih (by omega)
    (by rw [show k - 1 - 1 = k - 2 by omega]; exact hlo) (by omega) hlt
  rwa [h2k1] at h

-- Cases 1.1.1 and 2.1 (`1 ≤ a < 2^k` and `3 * 2^(k-1) ≤ b < 3 * 2^k`).
private lemma subcase_1_1_1_and_2_1 {k m a b : ℕ} {α : ℝ} (hk : 5 ≤ k) (hα : 2 ≤ α)
    (hih : ihProp m α) (ha1 : 1 ≤ a) (ha_hi : a < 2 ^ k)
    (hb_lo : 3 * 2 ^ (k - 1) ≤ b) (hb_hi : b < 3 * 2 ^ k) (hab : a + b = m) :
    majorTerm a α + majorTerm b α + minorTerm a b α ≤
      majorTerm (2 ^ k) α + majorTerm (m - 2 ^ k) α + minorTerm (2 ^ k) (m - 2 ^ k) α := by
  have hpos : 0 < α := by linarith
  obtain ⟨hs1_ge, h2k, _, _⟩ := dyadic_k1_facts hk
  set s := 2 ^ k with hs_def
  set c := m - s
  have hb_eq := ih_dyadic b k hih (by omega) hb_lo hb_hi (by omega)
  rw [← hs_def] at hb_eq
  have hc_ge := majorTerm_ge_split ha1 (by omega : 1 ≤ b - s) (show a + (b - s) = c by omega) hpos
  suffices hmin : minorTerm a b α + minorTerm s (b - s) α ≤
      minorTerm s c α + minorTerm a (b - s) α by linarith
  refine le_of_mul_scale_le m hpos ?_
  rw [add_mul, add_mul, minorTerm_mul_scale (by omega) hpos.ne',
    minorTerm_mul_scale (by omega) hpos.ne', minorTerm_mul_scale (by omega) hpos.ne',
    minorTerm_mul_scale (by omega) hpos.ne']
  set r := b - s
  rw [show m - (a + b) = 0 by omega, show m - (s + r) = a by omega,
    show m - (s + c) = 0 by omega, show m - (a + r) = s by omega,
    pow_zero, mul_one, mul_one, show c = a + r by omega, show b = s + r by omega]
  push_cast
  have hmul := mul_nonneg (Nat.cast_nonneg r) (sub_le_mul_pow_sub_mul_pow a s (by omega) hα)
  linarith

-- Case 1.1.2 (`2^k ≤ a < 3 * 2^(k-1)` and `3 * 2^(k-1) ≤ b` with `m < 3 * 2^k`).
private lemma subcase_1_1_2 {k m a b : ℕ} {α : ℝ} (hk : 5 ≤ k) (hα : 2 ≤ α)
    (hih : ihProp m α) (hm_hi : m < 3 * 2 ^ k)
    (ha_lo : 2 ^ k ≤ a) (ha_hi : a < 3 * 2 ^ (k - 1))
    (hb_lo : 3 * 2 ^ (k - 1) ≤ b) (hab : a + b = m) :
    majorTerm a α + majorTerm b α + minorTerm a b α ≤
      majorTerm (2 ^ k) α + majorTerm (m - 2 ^ k) α + minorTerm (2 ^ k) (m - 2 ^ k) α := by
  have hpos : 0 < α := by linarith
  obtain ⟨hs_ge, h2k, _, hlo_k1⟩ := dyadic_k1_facts hk
  set s := 2 ^ (k - 1) with hs_def
  set c := m - 2 ^ k
  have ha_eq := ih_dyadic a (k - 1) hih (by omega) (by omega) (by omega) (by omega)
  have hb_eq := ih_dyadic b k hih (by omega) (by omega) (by omega) (by omega)
  have hc_eq := ih_dyadic c k hih (by omega) (by omega) (by omega) (by omega)
  have h2k_eq := ih_pow_two (k - 1) hih (by omega)
    (by rw [show k - 1 + 1 = k by omega]; omega)
  rw [show k - 1 + 1 = k by omega] at h2k_eq
  have hcs_eq := ih_dyadic (c - s) (k - 1) hih (by omega) (by omega) (by omega) (by omega)
  have hcs_ge := majorTerm_ge_split (n := c - s) (x := a - s) (y := b - 2 ^ k)
    (by omega) (by omega) (by omega) hpos
  simp only [← hs_def] at ha_eq hb_eq hc_eq h2k_eq hcs_eq ⊢
  rw [show c - s - s = c - 2 ^ k by omega] at hcs_eq
  suffices hmin : minorTerm a b α + minorTerm s (a - s) α + minorTerm (2 ^ k) (b - 2 ^ k) α +
      minorTerm s (c - 2 ^ k) α ≤
      minorTerm (2 ^ k) c α + minorTerm (2 ^ k) (c - 2 ^ k) α + minorTerm s s α +
        minorTerm (a - s) (b - 2 ^ k) α by linarith
  refine le_of_mul_scale_le m hpos ?_
  simp only [add_mul]
  repeat rw [minorTerm_mul_scale (by omega) hpos.ne']
  set t := a - 2 * s
  set r := b - 3 * s
  rw [show m - (a + b) = 0 by omega, show m - (s + (a - s)) = 3 * s + r by omega,
    show m - (2 ^ k + (b - 2 ^ k)) = 2 * s + t by omega,
    show m - (s + (c - 2 ^ k)) = 3 * s by omega,
    show m - (2 ^ k + c) = 0 by omega, show m - (2 ^ k + (c - 2 ^ k)) = 2 * s by omega,
    show m - (s + s) = 3 * s + t + r by omega,
    show m - (a - s + (b - 2 ^ k)) = 3 * s by omega,
    show a - s = s + t by omega, show b - 2 ^ k = s + r by omega,
    show c - 2 ^ k = s + t + r by omega, h2k, show a = 2 * s + t by omega,
    show b = 3 * s + r by omega, show c = 3 * s + t + r by omega, pow_zero]
  push_cast
  have hs16 : (16 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
  have hf1 : ((s : ℝ) + (r : ℝ)) ≤ (s : ℝ) * α ^ (2 * s + r) - (2 * (s : ℝ) + (r : ℝ)) * α ^ s := by
    have h := mul_pow_add_sub_ge (s := s) (by omega) (s + r) hα
    rw [show s + (s + r) = 2 * s + r by omega] at h
    push_cast at h
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith [hs16, hs_nn, hr_nn, h]
  have hf2 : (t : ℝ) ≤ (s : ℝ) * α ^ (s + t) - ((s : ℝ) + (t : ℝ)) * α ^ s := by
    have h := mul_pow_add_sub_ge (s := s) (by omega) t hα
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith [hs16, ht_nn, h]
  have hprod := mul_le_mul hf1 hf2 (Nat.cast_nonneg t) (le_trans (by positivity) hf1)
  have hrem : 0 ≤ α ^ (2 * s) * (r : ℝ) *
      ((t : ℝ) * α ^ s - (s : ℝ) * α ^ t + ((s : ℝ) - (t : ℝ))) :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg r))
      (sub_le_mul_pow_sub_mul_pow t s (by omega) hα)
  have hId : (2 * (s : ℝ) * (3 * (s : ℝ) + (t : ℝ) + (r : ℝ)) * 1 +
      2 * (s : ℝ) * ((s : ℝ) + (t : ℝ) + (r : ℝ)) * α ^ (2 * s) +
      (s : ℝ) * (s : ℝ) * α ^ (3 * s + t + r) +
      ((s : ℝ) + (t : ℝ)) * ((s : ℝ) + (r : ℝ)) * α ^ (3 * s)) -
      ((2 * (s : ℝ) + (t : ℝ)) * (3 * (s : ℝ) + (r : ℝ)) * 1 +
        (s : ℝ) * ((s : ℝ) + (t : ℝ)) * α ^ (3 * s + r) +
        2 * (s : ℝ) * ((s : ℝ) + (r : ℝ)) * α ^ (2 * s + t) +
        (s : ℝ) * ((s : ℝ) + (t : ℝ) + (r : ℝ)) * α ^ (3 * s)) =
      ((s : ℝ) * α ^ (2 * s + r) - (2 * (s : ℝ) + (r : ℝ)) * α ^ s) *
        ((s : ℝ) * α ^ (s + t) - ((s : ℝ) + (t : ℝ)) * α ^ s) +
      α ^ (2 * s) * (r : ℝ) * ((t : ℝ) * α ^ s - (s : ℝ) * α ^ t + ((s : ℝ) - (t : ℝ))) -
      ((s : ℝ) + (r : ℝ)) * (t : ℝ) := by
    rw [show 3 * s + t + r = (2 * s + r) + (s + t) by omega,
      show 3 * s + r = (2 * s + r) + s by omega,
      show 2 * s + t = s + (s + t) by omega,
      show 3 * s = 2 * s + s by omega]
    simp only [pow_add]; ring
  linarith

-- Cases 1.2.1 (`2^k ≤ a ≤ b < 3 * 2^(k-1)`) and 2.4.1 (`3 * 2^(k-2) ≤ a ≤ b < 2^k`).
private lemma subcase_1_2_1_and_2_4_1 {k m a b : ℕ} {α : ℝ} (hk : 5 ≤ k) (hα : 2 ≤ α)
    (hih : ihProp m α)
    (ha_lo : 3 * 2 ^ (k - 2) ≤ a) (hb_hi : b < 3 * 2 ^ (k - 1))
    (hab_le : a ≤ b) (hab : a + b = m)
    (hsame_side : (2 ^ k ≤ a ∧ 2 ^ k ≤ b) ∨ (a < 2 ^ k ∧ b < 2 ^ k)) :
    majorTerm a α + majorTerm b α + minorTerm a b α ≤
      majorTerm (2 ^ k) α + majorTerm (m - 2 ^ k) α + minorTerm (2 ^ k) (m - 2 ^ k) α := by
  have hpos : 0 < α := by linarith
  obtain ⟨hs2_ge, h2k1, h2k, _, _⟩ := dyadic_k2_facts hk
  set s := 2 ^ (k - 1) with hs_def
  have hs_ge : 16 ≤ s := by omega
  have hk1_sub : k - 1 - 1 = k - 2 := by omega
  have ha_eq := ih_dyadic a (k - 1) hih (by omega) (by rw [hk1_sub]; exact ha_lo)
    (by omega) (by omega)
  have hb_eq := ih_dyadic b (k - 1) hih (by omega) (by rw [hk1_sub]; omega)
    (by omega) (by omega)
  have h2k_eq := ih_pow_two (k - 1) hih (by omega)
    (by rw [show k - 1 + 1 = k by omega]; omega)
  rw [show k - 1 + 1 = k by omega] at h2k_eq
  set c := m - 2 ^ k
  have hc_ge := majorTerm_ge_split (n := c) (x := a - s) (y := b - s)
    (by omega) (by omega) (by omega) hpos
  simp only [← hs_def] at ha_eq hb_eq h2k_eq ⊢
  suffices hmin : minorTerm a b α + minorTerm s (a - s) α + minorTerm s (b - s) α ≤
      minorTerm (2 ^ k) c α + minorTerm s s α + minorTerm (a - s) (b - s) α by linarith
  refine le_of_mul_scale_le m hpos ?_
  simp only [add_mul]
  repeat rw [minorTerm_mul_scale (by omega) hpos.ne']
  set t := a - s
  set r := b - s
  rw [show m - (a + b) = 0 by omega, show m - (s + t) = s + r by omega,
    show m - (s + r) = s + t by omega, show m - (2 ^ k + c) = 0 by omega,
    show m - (s + s) = t + r by omega, show m - (t + r) = 2 * s by omega,
    show 2 ^ k = 2 * s by omega, show a = s + t by omega, show b = s + r by omega,
    show c = t + r by omega, pow_zero]
  push_cast
  have hId : (2 * (s : ℝ) * ((t : ℝ) + (r : ℝ)) * 1 + (s : ℝ) * (s : ℝ) * α ^ (t + r) +
      (t : ℝ) * (r : ℝ) * α ^ (2 * s)) -
      (((s : ℝ) + (t : ℝ)) * ((s : ℝ) + (r : ℝ)) * 1 + (s : ℝ) * (t : ℝ) * α ^ (s + r) +
        (s : ℝ) * (r : ℝ) * α ^ (s + t)) =
      ((s : ℝ) * α ^ t - (t : ℝ) * α ^ s) * ((s : ℝ) * α ^ r - (r : ℝ) * α ^ s) -
        ((t : ℝ) - (s : ℝ)) * ((r : ℝ) - (s : ℝ)) := by
    rw [pow_add α t r, pow_add α s r, pow_add α s t, show 2 * s = s + s by omega, pow_add α s s]
    ring
  have hfactor {p q : ℕ} (hp : 8 ≤ p) (hpq : p ≤ q) :
      (q : ℝ) - (p : ℝ) ≤ (p : ℝ) * α ^ q - (q : ℝ) * α ^ p := by
    have h := mul_pow_add_sub_ge (s := p) (by omega) (q - p) hα
    rw [show p + (q - p) = q by omega, Nat.cast_sub hpq] at h
    have hp8 : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hqp_nn : 0 ≤ (q : ℝ) - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast hpq)
    nlinarith [hp8, hqp_nn, h]
  rcases hsame_side with ⟨hat, hbr⟩ | ⟨hat, hbr⟩
  · have ht_ge : s ≤ t := by omega
    have hr_ge : s ≤ r := by omega
    have hf1 := hfactor (by omega) ht_ge
    have hf2 := hfactor (by omega) hr_ge
    have hts_nn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (by exact_mod_cast ht_ge)
    have hrs_nn : 0 ≤ (r : ℝ) - (s : ℝ) := sub_nonneg.mpr (by exact_mod_cast hr_ge)
    have hprod := mul_le_mul hf1 hf2 hrs_nn (by linarith)
    linarith
  · have ht_le : t ≤ s := by omega
    have hr_le : r ≤ s := by omega
    have hf1 := hfactor (by omega) ht_le
    have hf2 := hfactor (by omega) hr_le
    have hst_nn : 0 ≤ (s : ℝ) - (t : ℝ) := sub_nonneg.mpr (by exact_mod_cast ht_le)
    have hsr_nn : 0 ≤ (s : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast hr_le)
    have hprod := mul_le_mul hf1 hf2 hsr_nn (by linarith)
    have hneg : ((s : ℝ) * α ^ t - (t : ℝ) * α ^ s) * ((s : ℝ) * α ^ r - (r : ℝ) * α ^ s) -
        ((t : ℝ) - (s : ℝ)) * ((r : ℝ) - (s : ℝ)) =
        ((t : ℝ) * α ^ s - (s : ℝ) * α ^ t) * ((r : ℝ) * α ^ s - (s : ℝ) * α ^ r) -
          ((s : ℝ) - (t : ℝ)) * ((s : ℝ) - (r : ℝ)) := by ring
    linarith

-- Case 1.2.2 (`2^(k-1) ≤ a < 2^k ≤ b < 3 * 2^(k-1)` with `2^(k+1) ≤ m`).
private lemma subcase_1_2_2 {k m a b : ℕ} {α : ℝ} (hk : 5 ≤ k) (hα : 2 ≤ α)
    (hih : ihProp m α) (hm_lo : 2 ^ (k + 1) ≤ m)
    (ha_lo : 2 ^ (k - 1) ≤ a) (ha_hi : a < 2 ^ k)
    (hb_lo : 2 ^ k ≤ b) (hb_hi : b < 3 * 2 ^ (k - 1)) (hab : a + b = m) :
    majorTerm a α + majorTerm b α + minorTerm a b α ≤
      majorTerm (2 ^ k) α + majorTerm (m - 2 ^ k) α + minorTerm (2 ^ k) (m - 2 ^ k) α := by
  have hpos : 0 < α := by linarith
  obtain ⟨hs_ge, h2k, h2k1, hk1_lo⟩ := dyadic_k1_facts hk
  set s := 2 ^ (k - 1) with hs_def
  set c := m - 2 ^ k
  have hb_eq := ih_dyadic b (k - 1) hih (by omega) (by omega) (by omega) (by omega)
  have hc_eq := ih_dyadic c (k - 1) hih (by omega) (by omega) (by omega) (by omega)
  have hcs_eq := ih_dyadic (c + s) k hih (by omega) (by omega) (by omega) (by omega)
  rw [show c + s - 2 ^ k = c - s by omega] at hcs_eq
  have hcs_ge := majorTerm_ge_split (n := c + s) (x := a) (y := b - s)
    (by omega) (by omega) (by omega) hpos
  simp only [← hs_def] at hb_eq hc_eq hcs_eq ⊢
  suffices hmin : minorTerm a b α + minorTerm s (b - s) α + minorTerm (2 ^ k) (c - s) α ≤
      minorTerm (2 ^ k) c α + minorTerm s (c - s) α + minorTerm a (b - s) α by
    linarith
  refine le_of_mul_scale_le m hpos ?_
  simp only [add_mul]
  repeat rw [minorTerm_mul_scale (by omega) hpos.ne']
  set t := a - s
  set r := b - 2 * s
  rw [show m - (a + b) = 0 by omega, show m - (s + (b - s)) = s + t by omega,
    show m - (2 ^ k + (c - s)) = s by omega, show m - (2 ^ k + c) = 0 by omega,
    show m - (s + (c - s)) = 2 * s by omega, show m - (a + (b - s)) = s by omega,
    show b - s = s + r by omega, show c - s = t + r by omega, h2k,
    show a = s + t by omega, show b = 2 * s + r by omega,
    show c = s + t + r by omega, pow_zero]
  rcases eq_or_ne t 0 with ht0 | ht_ne
  · rw [ht0]
    push_cast
    have hpow2 : 0 ≤ (s : ℝ) * (r : ℝ) * α ^ s * (α ^ s - 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (pow_ge_two (by omega) hα))
    have hsr : 0 ≤ (s : ℝ) * (r : ℝ) := by positivity
    have hId0 : (2 * (s : ℝ) * ((s : ℝ) + 0 + (r : ℝ)) * 1 +
        (s : ℝ) * (0 + (r : ℝ)) * α ^ (2 * s) +
        ((s : ℝ) + 0) * ((s : ℝ) + (r : ℝ)) * α ^ s) -
        (((s : ℝ) + 0) * (2 * (s : ℝ) + (r : ℝ)) * 1 +
          (s : ℝ) * ((s : ℝ) + (r : ℝ)) * α ^ (s + 0) +
          2 * (s : ℝ) * (0 + (r : ℝ)) * α ^ s) =
        (s : ℝ) * (r : ℝ) + (s : ℝ) * (r : ℝ) * α ^ s * (α ^ s - 2) := by
      rw [Nat.add_zero, show 2 * s = s + s by omega, pow_add α s s]
      ring
    linarith
  · push_cast
    have ht_le : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show t ≤ s by omega)
    have h1 : 0 ≤ ((s : ℝ) - (t : ℝ)) * (r : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg r)
    have hp_ts : α ^ t ≤ α ^ s := pow_le_pow_right₀ (by linarith) (by omega)
    have hts_pow : (s : ℝ) * α ^ t ≤ (t : ℝ) * α ^ s :=
      mul_pow_le_mul_pow (by omega) (by omega) hα
    have h2 : 0 ≤ (s : ℝ) * (α ^ s - 2) *
        ((r : ℝ) * (α ^ s - α ^ t) + ((t : ℝ) * α ^ s - (s : ℝ) * α ^ t)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (sub_nonneg.mpr (pow_ge_two (by omega) hα)))
        (add_nonneg (mul_nonneg (Nat.cast_nonneg r) (by linarith)) (by linarith))
    have hst_pow : 0 ≤ ((s : ℝ) + (t : ℝ)) * α ^ s - 2 * (s : ℝ) * α ^ t := by
      have hmul := mul_pow_le_mul_pow (a := s + t) (b := 2 * s) (by omega) (by omega) hα
      push_cast at hmul
      have hscale : α ^ s * (((s : ℝ) + (t : ℝ)) * α ^ s - 2 * (s : ℝ) * α ^ t) =
          ((s : ℝ) + (t : ℝ)) * α ^ (2 * s) - 2 * (s : ℝ) * α ^ (s + t) := by
        rw [show 2 * s = s + s by omega, pow_add α s s, pow_add α s t]; ring
      have h0 : α ^ s * 0 ≤ α ^ s * (((s : ℝ) + (t : ℝ)) * α ^ s - 2 * (s : ℝ) * α ^ t) := by
        linarith
      exact le_of_mul_le_mul_left h0 (by positivity)
    have h3 : 0 ≤ ((s : ℝ) + (r : ℝ)) * (((s : ℝ) + (t : ℝ)) * α ^ s - 2 * (s : ℝ) * α ^ t) :=
      mul_nonneg (by positivity) hst_pow
    have hId : (2 * (s : ℝ) * ((s : ℝ) + (t : ℝ) + (r : ℝ)) * 1 +
        (s : ℝ) * ((t : ℝ) + (r : ℝ)) * α ^ (2 * s) +
        ((s : ℝ) + (t : ℝ)) * ((s : ℝ) + (r : ℝ)) * α ^ s) -
        (((s : ℝ) + (t : ℝ)) * (2 * (s : ℝ) + (r : ℝ)) * 1 +
          (s : ℝ) * ((s : ℝ) + (r : ℝ)) * α ^ (s + t) +
          2 * (s : ℝ) * ((t : ℝ) + (r : ℝ)) * α ^ s) =
        ((s : ℝ) - (t : ℝ)) * (r : ℝ) +
          (s : ℝ) * (α ^ s - 2) *
            ((r : ℝ) * (α ^ s - α ^ t) + ((t : ℝ) * α ^ s - (s : ℝ) * α ^ t)) +
          ((s : ℝ) + (r : ℝ)) * (((s : ℝ) + (t : ℝ)) * α ^ s - 2 * (s : ℝ) * α ^ t) := by
      rw [show 2 * s = s + s by omega, pow_add α s s, pow_add α s t]
      ring
    linarith

-- Case 2.2.1 (`2^(k-1) ≤ a < 3 * 2^(k-2)` and `5 * 2^(k-2) ≤ b < 3 * 2^(k-1)` with `m < 2^(k+1)`).
private lemma subcase_2_2_1 {k m a b : ℕ} {α : ℝ} (hk : 5 ≤ k) (hα : 2 ≤ α)
    (hih : ihProp m α) (hm_hi : m < 2 ^ (k + 1))
    (ha_lo : 2 ^ (k - 1) ≤ a) (ha_hi : a < 3 * 2 ^ (k - 2))
    (hb_lo : 5 * 2 ^ (k - 2) ≤ b) (hb_hi : b < 3 * 2 ^ (k - 1)) (hab : a + b = m) :
    majorTerm a α + majorTerm b α + minorTerm a b α ≤
      majorTerm (2 ^ k) α + majorTerm (m - 2 ^ k) α + minorTerm (2 ^ k) (m - 2 ^ k) α := by
  have hpos : 0 < α := by linarith
  obtain ⟨hs_ge, h2k1, h2k, h2kp1, hk2_lo⟩ := dyadic_k2_facts hk
  set s := 2 ^ (k - 2) with hs_def
  set c := m - 2 ^ k
  have ha_eq := ih_dyadic a (k - 2) hih (by omega) (by omega) ha_hi (by omega)
  have hb_eq := ih_dyadic_k1 b hk hih (by omega) (by omega) (by omega)
  have hbs_eq := ih_dyadic_k1 (b - 2 * s) hk hih (by omega) (by omega) (by omega)
  have hc_eq := ih_dyadic_k1 c hk hih (by omega) (by omega) (by omega)
  obtain ⟨h2k_eq, h2k1_eq⟩ := ih_two_pow_k_s hk hih (by omega)
  have hcs_eq := ih_dyadic (c - s) (k - 2) hih (by omega) (by omega) (by omega) (by omega)
  have hcs_ge := majorTerm_ge_split (n := c - s) (x := a - s) (y := b - 4 * s)
    (by omega) (by omega) (by omega) hpos
  simp only [← hs_def] at ha_eq hb_eq hbs_eq hc_eq h2k_eq h2k1_eq hcs_eq ⊢
  rw [show b - 2 * s - 2 * s = b - 4 * s by omega] at hbs_eq
  rw [show c - s - s = c - 2 * s by omega] at hcs_eq
  suffices hmin : minorTerm a b α + minorTerm s (a - s) α + minorTerm (2 * s) (b - 2 * s) α +
      minorTerm (2 * s) (b - 4 * s) α + minorTerm s (c - 2 * s) α ≤
      minorTerm (2 ^ k) c α + minorTerm (2 * s) (2 * s) α + minorTerm (2 * s) (c - 2 * s) α +
        minorTerm s s α + minorTerm (a - s) (b - 4 * s) α by linarith
  refine le_of_mul_scale_le m hpos ?_
  simp only [add_mul]
  repeat rw [minorTerm_mul_scale (by omega) hpos.ne']
  set t := a - 2 * s
  set r := b - 5 * s
  rw [show m - (a + b) = 0 by omega, show m - (s + (a - s)) = 5 * s + r by omega,
    show m - (2 * s + (b - 2 * s)) = 2 * s + t by omega,
    show m - (2 * s + (b - 4 * s)) = 4 * s + t by omega,
    show m - (s + (c - 2 * s)) = 5 * s by omega, show m - (2 ^ k + c) = 0 by omega,
    show m - (2 * s + 2 * s) = 3 * s + t + r by omega,
    show m - (2 * s + (c - 2 * s)) = 4 * s by omega,
    show m - (s + s) = 5 * s + t + r by omega,
    show m - (a - s + (b - 4 * s)) = 5 * s by omega,
    show a - s = s + t by omega, show b - 2 * s = 3 * s + r by omega,
    show b - 4 * s = s + r by omega, show c - 2 * s = s + t + r by omega,
    h2k, show a = 2 * s + t by omega, show b = 5 * s + r by omega,
    show c = 3 * s + t + r by omega, pow_zero]
  push_cast
  have ht_le : (t : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (show t ≤ 2 * s by omega)
  have h1 : 0 ≤ (2 * (s : ℝ) - (t : ℝ)) * ((s : ℝ) + (r : ℝ)) :=
    mul_nonneg (by linarith) (by positivity)
  have hf1 : 0 ≤ (s : ℝ) * α ^ (2 * s + r) - 2 * ((s : ℝ) + (r : ℝ)) * α ^ s := by
    have hp := two_mul_le_pow (x := s + r) (by omega) hα
    push_cast at hp
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    have hinner : 0 ≤ (s : ℝ) * α ^ (s + r) - 2 * ((s : ℝ) + (r : ℝ)) := by
      have hp_nn : 0 ≤ α ^ (s + r) := by positivity
      nlinarith [hp, hs1, hp_nn]
    calc 0 ≤ α ^ s * ((s : ℝ) * α ^ (s + r) - 2 * ((s : ℝ) + (r : ℝ))) :=
          mul_nonneg (by positivity) hinner
      _ = (s : ℝ) * α ^ (2 * s + r) - 2 * ((s : ℝ) + (r : ℝ)) * α ^ s := by
          rw [show 2 * s + r = s + (s + r) by omega, pow_add]; ring
  have hf2 := mul_pow_add_sub_nonneg (s := s) (by omega) t hα
  have h2 : 0 ≤ α ^ (2 * s) *
      ((s : ℝ) * α ^ (2 * s + r) - 2 * ((s : ℝ) + (r : ℝ)) * α ^ s) *
      ((s : ℝ) * α ^ (s + t) - ((s : ℝ) + (t : ℝ)) * α ^ s) :=
    mul_nonneg (mul_nonneg (by positivity) hf1) hf2
  have h3 : 0 ≤ 2 * (s : ℝ) * α ^ t *
      (2 * (s : ℝ) * α ^ (3 * s + r) - (3 * (s : ℝ) + (r : ℝ)) * α ^ (2 * s)) := by
    have h := mul_pow_add_sub_nonneg (s := 2 * s) (by omega) (s + r) hα
    rw [show 2 * s + (s + r) = 3 * s + r by omega] at h
    push_cast at h
    exact mul_nonneg (by positivity) (by linarith)
  have h4 : 0 ≤ (t : ℝ) * (r : ℝ) * α ^ (4 * s) * (α ^ s - 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (pow_ge_two (by omega) hα))
  have hId : (4 * (s : ℝ) * (3 * (s : ℝ) + (t : ℝ) + (r : ℝ)) * 1 +
      2 * (s : ℝ) * (2 * (s : ℝ)) * α ^ (3 * s + t + r) +
      2 * (s : ℝ) * ((s : ℝ) + (t : ℝ) + (r : ℝ)) * α ^ (4 * s) +
      (s : ℝ) * (s : ℝ) * α ^ (5 * s + t + r) +
      ((s : ℝ) + (t : ℝ)) * ((s : ℝ) + (r : ℝ)) * α ^ (5 * s)) -
      ((2 * (s : ℝ) + (t : ℝ)) * (5 * (s : ℝ) + (r : ℝ)) * 1 +
        (s : ℝ) * ((s : ℝ) + (t : ℝ)) * α ^ (5 * s + r) +
        2 * (s : ℝ) * (3 * (s : ℝ) + (r : ℝ)) * α ^ (2 * s + t) +
        2 * (s : ℝ) * ((s : ℝ) + (r : ℝ)) * α ^ (4 * s + t) +
        (s : ℝ) * ((s : ℝ) + (t : ℝ) + (r : ℝ)) * α ^ (5 * s)) =
      (2 * (s : ℝ) - (t : ℝ)) * ((s : ℝ) + (r : ℝ)) +
        α ^ (2 * s) * ((s : ℝ) * α ^ (2 * s + r) - 2 * ((s : ℝ) + (r : ℝ)) * α ^ s) *
          ((s : ℝ) * α ^ (s + t) - ((s : ℝ) + (t : ℝ)) * α ^ s) +
        2 * (s : ℝ) * α ^ t *
          (2 * (s : ℝ) * α ^ (3 * s + r) - (3 * (s : ℝ) + (r : ℝ)) * α ^ (2 * s)) +
        (t : ℝ) * (r : ℝ) * α ^ (4 * s) * (α ^ s - 2) := by
    rw [show 5 * s + t + r = 2 * s + (2 * s + r) + (s + t) by omega,
      show 5 * s + r = 2 * s + (2 * s + r) + s by omega,
      show 4 * s + t = 2 * s + s + (s + t) by omega,
      show 3 * s + t + r = t + (3 * s + r) by omega,
      show 2 * s + t = t + 2 * s by omega,
      show 5 * s = 4 * s + s by omega,
      show 4 * s = 2 * s + s + s by omega]
    simp only [pow_add]; ring
  linarith

-- Case 2.2.2 (`1 ≤ a < 2^(k-1)` and `5 * 2^(k-2) ≤ b < 3 * 2^(k-1)`).
private lemma subcase_2_2_2 {k m a b : ℕ} {α : ℝ} (hk : 5 ≤ k) (hα : 2 ≤ α)
    (hih : ihProp m α)
    (ha_lo : 1 ≤ a) (ha_hi : a < 2 ^ (k - 1))
    (hb_lo : 5 * 2 ^ (k - 2) ≤ b) (hb_hi : b < 3 * 2 ^ (k - 1)) (hab : a + b = m) :
    majorTerm a α + majorTerm b α + minorTerm a b α ≤
      majorTerm (2 ^ k) α + majorTerm (m - 2 ^ k) α + minorTerm (2 ^ k) (m - 2 ^ k) α := by
  have hpos : 0 < α := by linarith
  obtain ⟨hs_ge, h2k1, h2k, _, _⟩ := dyadic_k2_facts hk
  set s := 2 ^ (k - 2) with hs_def
  set c := m - 2 ^ k
  have hb_eq := ih_dyadic_k1 b hk hih (by omega) (by omega) (by omega)
  have hbs_eq := ih_dyadic_k1 (b - 2 * s) hk hih (by omega) (by omega) (by omega)
  have h2k_eq := (ih_two_pow_k_s hk hih (by omega)).1
  have hc_ge := majorTerm_ge_split (n := c) (x := a) (y := b - 4 * s)
    ha_lo (by omega) (by omega) hpos
  simp only [← hs_def] at hb_eq hbs_eq h2k_eq ⊢
  rw [show b - 2 * s - 2 * s = b - 4 * s by omega] at hbs_eq
  suffices hmin : minorTerm a b α + minorTerm (2 * s) (b - 2 * s) α +
      minorTerm (2 * s) (b - 4 * s) α ≤
      minorTerm (2 ^ k) c α + minorTerm (2 * s) (2 * s) α + minorTerm a (b - 4 * s) α by linarith
  refine le_of_mul_scale_le m hpos ?_
  simp only [add_mul]
  repeat rw [minorTerm_mul_scale (by omega) hpos.ne']
  set r := b - 5 * s
  rw [show m - (a + b) = 0 by omega, show m - (2 * s + (b - 2 * s)) = a by omega,
    show m - (2 * s + (b - 4 * s)) = 2 * s + a by omega, show m - (2 ^ k + c) = 0 by omega,
    show m - (2 * s + 2 * s) = s + a + r by omega, show m - (a + (b - 4 * s)) = 4 * s by omega,
    show b - 2 * s = 3 * s + r by omega, show b - 4 * s = s + r by omega,
    h2k, show b = 5 * s + r by omega, show c = s + a + r by omega, pow_zero]
  push_cast
  have ha_le : (a : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast (show a ≤ 4 * s by omega)
  have h1 : 0 ≤ (4 * (s : ℝ) - (a : ℝ)) * ((s : ℝ) + (r : ℝ)) :=
    mul_nonneg (by linarith) (by positivity)
  have h2 : 0 ≤ ((s : ℝ) + (r : ℝ)) * α ^ (2 * s) *
      ((a : ℝ) * α ^ (2 * s) - 2 * (s : ℝ) * α ^ a) := by
    have h := mul_pow_le_mul_pow ha_lo (show a ≤ 2 * s by omega) hα
    push_cast at h
    exact mul_nonneg (by positivity) (by linarith)
  have h3 : 0 ≤ 2 * (s : ℝ) * α ^ a * (2 * (s : ℝ) * α ^ (s + r) - (3 * (s : ℝ) + (r : ℝ))) := by
    have hp : (2 : ℝ) ≤ α ^ (s + r) := pow_ge_two (by omega) hα
    have hr_lt : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show r ≤ s by omega)
    have hs_pos : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    exact mul_nonneg (by positivity) (by nlinarith [hp, hr_lt, hs_pos])
  have hId : (4 * (s : ℝ) * ((s : ℝ) + (a : ℝ) + (r : ℝ)) * 1 +
      2 * (s : ℝ) * (2 * (s : ℝ)) * α ^ (s + a + r) +
      (a : ℝ) * ((s : ℝ) + (r : ℝ)) * α ^ (4 * s)) -
      ((a : ℝ) * (5 * (s : ℝ) + (r : ℝ)) * 1 +
        2 * (s : ℝ) * (3 * (s : ℝ) + (r : ℝ)) * α ^ a +
        2 * (s : ℝ) * ((s : ℝ) + (r : ℝ)) * α ^ (2 * s + a)) =
      (4 * (s : ℝ) - (a : ℝ)) * ((s : ℝ) + (r : ℝ)) +
        ((s : ℝ) + (r : ℝ)) * α ^ (2 * s) * ((a : ℝ) * α ^ (2 * s) - 2 * (s : ℝ) * α ^ a) +
        2 * (s : ℝ) * α ^ a * (2 * (s : ℝ) * α ^ (s + r) - (3 * (s : ℝ) + (r : ℝ))) := by
    rw [show s + a + r = a + (s + r) by omega, show 4 * s = 2 * s + 2 * s by omega]
    simp only [pow_add]; ring
  linarith

-- Case 2.3.1 (`3 * 2^(k-2) ≤ a < 2^k ≤ b < 5 * 2^(k-2)` with `m < 2^(k+1)`).
private lemma subcase_2_3_1 {k m a b : ℕ} {α : ℝ} (hk : 5 ≤ k) (hα : 2 ≤ α)
    (hih : ihProp m α) (hm_hi : m < 2 ^ (k + 1))
    (ha_lo : 3 * 2 ^ (k - 2) ≤ a) (ha_hi : a < 2 ^ k)
    (hb_lo : 2 ^ k ≤ b) (hb_hi : b < 5 * 2 ^ (k - 2)) (hab : a + b = m) :
    majorTerm a α + majorTerm b α + minorTerm a b α ≤
      majorTerm (2 ^ k) α + majorTerm (m - 2 ^ k) α + minorTerm (2 ^ k) (m - 2 ^ k) α := by
  have hpos : 0 < α := by linarith
  obtain ⟨hs_ge, h2k1, h2k, h2kp1, hk2_lo⟩ := dyadic_k2_facts hk
  set s := 2 ^ (k - 2) with hs_def
  set c := m - 2 ^ k
  have ha_eq := ih_dyadic_k1 a hk hih ha_lo (by omega) (by omega)
  have hb_eq := ih_dyadic_k1 b hk hih (by omega) (by omega) (by omega)
  have hbs_eq := ih_dyadic (b - 2 * s) (k - 2) hih (by omega) (by omega) (by omega) (by omega)
  have hc_eq := ih_dyadic_k1 c hk hih (by omega) (by omega) (by omega)
  obtain ⟨h2k_eq, h2k1_eq⟩ := ih_two_pow_k_s hk hih (by omega)
  have hcs_eq := ih_dyadic (c - s) (k - 2) hih (by omega) (by omega) (by omega) (by omega)
  have hcs_ge := majorTerm_ge_split (n := c - s) (x := a - 2 * s) (y := b - 3 * s)
    (by omega) (by omega) (by omega) hpos
  simp only [← hs_def] at ha_eq hb_eq hbs_eq hc_eq h2k_eq h2k1_eq hcs_eq ⊢
  rw [show b - 2 * s - s = b - 3 * s by omega] at hbs_eq
  rw [show c - s - s = c - 2 * s by omega] at hcs_eq
  suffices hmin : minorTerm a b α + minorTerm (2 * s) (a - 2 * s) α +
      minorTerm (2 * s) (b - 2 * s) α + minorTerm s (b - 3 * s) α + minorTerm s (c - 2 * s) α ≤
      minorTerm (2 ^ k) c α + minorTerm (2 * s) (2 * s) α + minorTerm (2 * s) (c - 2 * s) α +
        minorTerm s s α + minorTerm (a - 2 * s) (b - 3 * s) α by linarith
  refine le_of_mul_scale_le m hpos ?_
  simp only [add_mul]
  repeat rw [minorTerm_mul_scale (by omega) hpos.ne']
  set t := a - 3 * s
  set r := b - 4 * s
  rw [show m - (a + b) = 0 by omega, show m - (2 * s + (a - 2 * s)) = 4 * s + r by omega,
    show m - (2 * s + (b - 2 * s)) = 3 * s + t by omega,
    show m - (s + (b - 3 * s)) = 5 * s + t by omega,
    show m - (s + (c - 2 * s)) = 5 * s by omega, show m - (2 ^ k + c) = 0 by omega,
    show m - (2 * s + 2 * s) = 3 * s + t + r by omega,
    show m - (2 * s + (c - 2 * s)) = 4 * s by omega,
    show m - (s + s) = 5 * s + t + r by omega,
    show m - (a - 2 * s + (b - 3 * s)) = 5 * s by omega,
    show a - 2 * s = s + t by omega, show b - 2 * s = 2 * s + r by omega,
    show b - 3 * s = s + r by omega, show c - 2 * s = s + t + r by omega,
    h2k, show a = 3 * s + t by omega, show b = 4 * s + r by omega,
    show c = 3 * s + t + r by omega, pow_zero]
  push_cast
  have ht_le : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show t ≤ s by omega)
  have h1 : 0 ≤ ((s : ℝ) - (t : ℝ)) * (r : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg r)
  have hf1 := mul_pow_add_sub_nonneg (s := s) (by omega) r hα
  have hf2 : 0 ≤ (s : ℝ) * α ^ (s + t) - 2 * ((s : ℝ) + (t : ℝ)) := by
    have hp := two_mul_le_pow (x := s + t) (by omega) hα
    push_cast at hp
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    have hp_nn : 0 ≤ α ^ (s + t) := by positivity
    nlinarith [hp, hs1, hp_nn]
  have h2 : 0 ≤ α ^ (3 * s) *
      ((s : ℝ) * α ^ (s + r) - ((s : ℝ) + (r : ℝ)) * α ^ s) *
      ((s : ℝ) * α ^ (s + t) - 2 * ((s : ℝ) + (t : ℝ))) :=
    mul_nonneg (mul_nonneg (by positivity) hf1) hf2
  have h3 : 0 ≤ 2 * (s : ℝ) * α ^ (s + t) *
      (2 * (s : ℝ) * α ^ (2 * s + r) - (2 * (s : ℝ) + (r : ℝ)) * α ^ (2 * s)) := by
    have h := mul_pow_add_sub_nonneg (s := 2 * s) (by omega) r hα
    push_cast at h
    exact mul_nonneg (by positivity) (by linarith)
  have h4 : 0 ≤ (t : ℝ) * (r : ℝ) * α ^ (4 * s) * (α ^ s - 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (pow_ge_two (by omega) hα))
  have hId : (4 * (s : ℝ) * (3 * (s : ℝ) + (t : ℝ) + (r : ℝ)) * 1 +
      2 * (s : ℝ) * (2 * (s : ℝ)) * α ^ (3 * s + t + r) +
      2 * (s : ℝ) * ((s : ℝ) + (t : ℝ) + (r : ℝ)) * α ^ (4 * s) +
      (s : ℝ) * (s : ℝ) * α ^ (5 * s + t + r) +
      ((s : ℝ) + (t : ℝ)) * ((s : ℝ) + (r : ℝ)) * α ^ (5 * s)) -
      ((3 * (s : ℝ) + (t : ℝ)) * (4 * (s : ℝ) + (r : ℝ)) * 1 +
        2 * (s : ℝ) * ((s : ℝ) + (t : ℝ)) * α ^ (4 * s + r) +
        2 * (s : ℝ) * (2 * (s : ℝ) + (r : ℝ)) * α ^ (3 * s + t) +
        (s : ℝ) * ((s : ℝ) + (r : ℝ)) * α ^ (5 * s + t) +
        (s : ℝ) * ((s : ℝ) + (t : ℝ) + (r : ℝ)) * α ^ (5 * s)) =
      ((s : ℝ) - (t : ℝ)) * (r : ℝ) +
        α ^ (3 * s) * ((s : ℝ) * α ^ (s + r) - ((s : ℝ) + (r : ℝ)) * α ^ s) *
          ((s : ℝ) * α ^ (s + t) - 2 * ((s : ℝ) + (t : ℝ))) +
        2 * (s : ℝ) * α ^ (s + t) *
          (2 * (s : ℝ) * α ^ (2 * s + r) - (2 * (s : ℝ) + (r : ℝ)) * α ^ (2 * s)) +
        (t : ℝ) * (r : ℝ) * α ^ (4 * s) * (α ^ s - 2) := by
    rw [show 5 * s + t + r = 3 * s + (s + r) + (s + t) by omega,
      show 4 * s + r = 3 * s + (s + r) by omega,
      show 5 * s + t = 3 * s + s + (s + t) by omega,
      show 3 * s + t + r = (s + t) + (2 * s + r) by omega,
      show 3 * s + t = (s + t) + 2 * s by omega,
      show 5 * s = 4 * s + s by omega,
      show 4 * s = 3 * s + s by omega]
    simp only [pow_add]; ring
  linarith

-- Case 2.3.2 (`2^(k-1) ≤ a < 3 * 2^(k-2)` and `2^k ≤ b < 5 * 2^(k-2)`).
private lemma subcase_2_3_2 {k m a b : ℕ} {α : ℝ} (hk : 5 ≤ k) (hα : 2 ≤ α)
    (hih : ihProp m α)
    (ha_lo : 2 ^ (k - 1) ≤ a) (ha_hi : a < 3 * 2 ^ (k - 2))
    (hb_lo : 2 ^ k ≤ b) (hb_hi : b < 5 * 2 ^ (k - 2)) (hab : a + b = m) :
    majorTerm a α + majorTerm b α + minorTerm a b α ≤
      majorTerm (2 ^ k) α + majorTerm (m - 2 ^ k) α + minorTerm (2 ^ k) (m - 2 ^ k) α := by
  have hpos : 0 < α := by linarith
  obtain ⟨hs_ge, h2k1, h2k, _, hk2_lo⟩ := dyadic_k2_facts hk
  set s := 2 ^ (k - 2) with hs_def
  set c := m - 2 ^ k
  have ha_eq := ih_dyadic a (k - 2) hih (by omega) (by omega) ha_hi (by omega)
  have hb_eq := ih_dyadic_k1 b hk hih (by omega) (by omega) (by omega)
  have hbs_eq := ih_dyadic (b - 2 * s) (k - 2) hih (by omega) (by omega) (by omega) (by omega)
  obtain ⟨h2k_eq, h2k1_eq⟩ := ih_two_pow_k_s hk hih (by omega)
  have hc_ge := majorTerm_ge_split (n := c) (x := a - s) (y := b - 3 * s)
    (by omega) (by omega) (by omega) hpos
  simp only [← hs_def] at ha_eq hb_eq hbs_eq h2k_eq h2k1_eq ⊢
  rw [show b - 2 * s - s = b - 3 * s by omega] at hbs_eq
  suffices hmin : minorTerm a b α + minorTerm s (a - s) α + minorTerm (2 * s) (b - 2 * s) α +
      minorTerm s (b - 3 * s) α ≤
      minorTerm (2 ^ k) c α + minorTerm (2 * s) (2 * s) α + minorTerm s s α +
        minorTerm (a - s) (b - 3 * s) α by linarith
  refine le_of_mul_scale_le m hpos ?_
  simp only [add_mul]
  repeat rw [minorTerm_mul_scale (by omega) hpos.ne']
  set t := a - 2 * s
  set r := b - 4 * s
  rw [show m - (a + b) = 0 by omega, show m - (s + (a - s)) = 4 * s + r by omega,
    show m - (2 * s + (b - 2 * s)) = 2 * s + t by omega,
    show m - (s + (b - 3 * s)) = 4 * s + t by omega,
    show m - (2 ^ k + c) = 0 by omega, show m - (2 * s + 2 * s) = 2 * s + t + r by omega,
    show m - (s + s) = 4 * s + t + r by omega,
    show m - (a - s + (b - 3 * s)) = 4 * s by omega,
    show a - s = s + t by omega, show b - 2 * s = 2 * s + r by omega,
    show b - 3 * s = s + r by omega, h2k, show a = 2 * s + t by omega,
    show b = 4 * s + r by omega, show c = 2 * s + t + r by omega, pow_zero]
  push_cast
  have ht_le : (t : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (show t ≤ 2 * s by omega)
  have h1 : 0 ≤ (2 * (s : ℝ) - (t : ℝ)) * (r : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg r)
  have h2 : 0 ≤ α ^ (2 * s) *
      ((s : ℝ) * α ^ (s + t) - ((s : ℝ) + (t : ℝ)) * α ^ s) *
      ((s : ℝ) * α ^ (s + r) - ((s : ℝ) + (r : ℝ)) * α ^ s) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_pow_add_sub_nonneg (by omega) t hα))
      (mul_pow_add_sub_nonneg (by omega) r hα)
  have h3 : 0 ≤ 2 * (s : ℝ) * α ^ t *
      (2 * (s : ℝ) * α ^ (2 * s + r) - (2 * (s : ℝ) + (r : ℝ)) * α ^ (2 * s)) := by
    have h := mul_pow_add_sub_nonneg (s := 2 * s) (by omega) r hα
    push_cast at h
    exact mul_nonneg (by positivity) (by linarith)
  have hId : (4 * (s : ℝ) * (2 * (s : ℝ) + (t : ℝ) + (r : ℝ)) * 1 +
      2 * (s : ℝ) * (2 * (s : ℝ)) * α ^ (2 * s + t + r) +
      (s : ℝ) * (s : ℝ) * α ^ (4 * s + t + r) +
      ((s : ℝ) + (t : ℝ)) * ((s : ℝ) + (r : ℝ)) * α ^ (4 * s)) -
      ((2 * (s : ℝ) + (t : ℝ)) * (4 * (s : ℝ) + (r : ℝ)) * 1 +
        (s : ℝ) * ((s : ℝ) + (t : ℝ)) * α ^ (4 * s + r) +
        2 * (s : ℝ) * (2 * (s : ℝ) + (r : ℝ)) * α ^ (2 * s + t) +
        (s : ℝ) * ((s : ℝ) + (r : ℝ)) * α ^ (4 * s + t)) =
      (2 * (s : ℝ) - (t : ℝ)) * (r : ℝ) +
        α ^ (2 * s) * ((s : ℝ) * α ^ (s + t) - ((s : ℝ) + (t : ℝ)) * α ^ s) *
          ((s : ℝ) * α ^ (s + r) - ((s : ℝ) + (r : ℝ)) * α ^ s) +
        2 * (s : ℝ) * α ^ t *
          (2 * (s : ℝ) * α ^ (2 * s + r) - (2 * (s : ℝ) + (r : ℝ)) * α ^ (2 * s)) := by
    rw [show 4 * s + t + r = 2 * s + (s + t) + (s + r) by omega,
      show 4 * s + r = 2 * s + s + (s + r) by omega,
      show 4 * s + t = 2 * s + (s + t) + s by omega,
      show 2 * s + t + r = t + (2 * s + r) by omega,
      show 2 * s + t = t + 2 * s by omega,
      show 4 * s = 2 * s + s + s by omega]
    simp only [pow_add]; ring
  linarith

-- Case 2.3.3 (`2^(k-2) ≤ a < 2^(k-1)` and `2^k ≤ b < 5 * 2^(k-2)` with `3 * 2^(k-1) ≤ m`).
private lemma subcase_2_3_3 {k m a b : ℕ} {α : ℝ} (hk : 5 ≤ k) (hα : 2 ≤ α)
    (hih : ihProp m α) (hm_lo : 3 * 2 ^ (k - 1) ≤ m)
    (ha_lo : 2 ^ (k - 2) ≤ a) (ha_hi : a < 2 ^ (k - 1))
    (hb_lo : 2 ^ k ≤ b) (hb_hi : b < 5 * 2 ^ (k - 2)) (hab : a + b = m) :
    majorTerm a α + majorTerm b α + minorTerm a b α ≤
      majorTerm (2 ^ k) α + majorTerm (m - 2 ^ k) α + minorTerm (2 ^ k) (m - 2 ^ k) α := by
  have hpos : 0 < α := by linarith
  obtain ⟨hs_ge, h2k1, h2k, _, _⟩ := dyadic_k2_facts hk
  set s := 2 ^ (k - 2) with hs_def
  set c := m - 2 ^ k
  have hb_eq := ih_dyadic_k1 b hk hih (by omega) (by omega) (by omega)
  have h2k_eq := (ih_two_pow_k_s hk hih (by omega)).1
  have hcs_eq := ih_dyadic_k1 (c + 2 * s) hk hih (by omega) (by omega) (by omega)
  have hcs_ge := majorTerm_ge_split (n := c + 2 * s) (x := a) (y := b - 2 * s)
    (by omega) (by omega) (by omega) hpos
  simp only [← hs_def] at hb_eq h2k_eq hcs_eq ⊢
  rw [show c + 2 * s - 2 * s = c by omega] at hcs_eq
  suffices hmin : minorTerm a b α + minorTerm (2 * s) (b - 2 * s) α + minorTerm (2 * s) c α ≤
      minorTerm (2 ^ k) c α + minorTerm (2 * s) (2 * s) α + minorTerm a (b - 2 * s) α by linarith
  refine le_of_mul_scale_le m hpos ?_
  simp only [add_mul]
  repeat rw [minorTerm_mul_scale (by omega) hpos.ne']
  set t := a - s
  set r := b - 4 * s
  rw [show m - (a + b) = 0 by omega, show m - (2 * s + (b - 2 * s)) = s + t by omega,
    show m - (2 * s + c) = 2 * s by omega, show m - (2 ^ k + c) = 0 by omega,
    show m - (2 * s + 2 * s) = s + t + r by omega,
    show m - (a + (b - 2 * s)) = 2 * s by omega, show b - 2 * s = 2 * s + r by omega,
    h2k, show a = s + t by omega, show b = 4 * s + r by omega,
    show c = s + t + r by omega, pow_zero]
  push_cast
  have ht_le : (t : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast (show t ≤ 3 * s by omega)
  have h1 : 0 ≤ (3 * (s : ℝ) - (t : ℝ)) * (r : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg r)
  have h2 : 0 ≤ (2 * (s : ℝ) + (r : ℝ)) *
      (((s : ℝ) + (t : ℝ)) * α ^ (2 * s) - 2 * (s : ℝ) * α ^ (s + t)) := by
    have h := mul_pow_le_mul_pow (a := s + t) (b := 2 * s) (by omega) (by omega) hα
    push_cast at h
    exact mul_nonneg (by positivity) (by linarith)
  have h3 : 0 ≤ 2 * (s : ℝ) *
      (2 * (s : ℝ) * α ^ (s + t + r) - ((s : ℝ) + (t : ℝ) + (r : ℝ)) * α ^ (2 * s)) := by
    have h := mul_pow_add_sub_nonneg (s := 2 * s) (by omega) (t + r - s) hα
    have htr_ge : s ≤ t + r := by omega
    rw [show 2 * s + (t + r - s) = s + t + r by omega] at h
    have hcast : ((2 * s : ℕ) : ℝ) + ((t + r - s : ℕ) : ℝ) = (s : ℝ) + (t : ℝ) + (r : ℝ) := by
      rw [Nat.cast_sub htr_ge]; push_cast; ring
    rw [hcast] at h
    push_cast at h
    exact mul_nonneg (by positivity) (by linarith)
  have hId : (4 * (s : ℝ) * ((s : ℝ) + (t : ℝ) + (r : ℝ)) * 1 +
      2 * (s : ℝ) * (2 * (s : ℝ)) * α ^ (s + t + r) +
      ((s : ℝ) + (t : ℝ)) * (2 * (s : ℝ) + (r : ℝ)) * α ^ (2 * s)) -
      (((s : ℝ) + (t : ℝ)) * (4 * (s : ℝ) + (r : ℝ)) * 1 +
        2 * (s : ℝ) * (2 * (s : ℝ) + (r : ℝ)) * α ^ (s + t) +
        2 * (s : ℝ) * ((s : ℝ) + (t : ℝ) + (r : ℝ)) * α ^ (2 * s)) =
      (3 * (s : ℝ) - (t : ℝ)) * (r : ℝ) +
        (2 * (s : ℝ) + (r : ℝ)) *
          (((s : ℝ) + (t : ℝ)) * α ^ (2 * s) - 2 * (s : ℝ) * α ^ (s + t)) +
        2 * (s : ℝ) *
          (2 * (s : ℝ) * α ^ (s + t + r) - ((s : ℝ) + (t : ℝ) + (r : ℝ)) * α ^ (2 * s)) := by
    ring
  linarith

-- Case 2.4.2 (`2^(k-1) ≤ a < 3 * 2^(k-2) ≤ b < 2^k` with `3 * 2^(k-1) ≤ m`).
private lemma subcase_2_4_2 {k m a b : ℕ} {α : ℝ} (hk : 5 ≤ k) (hα : 2 ≤ α)
    (hih : ihProp m α) (hm_lo : 3 * 2 ^ (k - 1) ≤ m)
    (ha_lo : 2 ^ (k - 1) ≤ a) (ha_hi : a < 3 * 2 ^ (k - 2))
    (hb_lo : 3 * 2 ^ (k - 2) ≤ b) (hb_hi : b < 2 ^ k) (hab : a + b = m) :
    majorTerm a α + majorTerm b α + minorTerm a b α ≤
      majorTerm (2 ^ k) α + majorTerm (m - 2 ^ k) α + minorTerm (2 ^ k) (m - 2 ^ k) α := by
  have hpos : 0 < α := by linarith
  obtain ⟨hs_ge, h2k1, h2k, _, hk2_lo⟩ := dyadic_k2_facts hk
  set s := 2 ^ (k - 2) with hs_def
  set c := m - 2 ^ k
  have ha_eq := ih_dyadic a (k - 2) hih (by omega) (by omega) ha_hi (by omega)
  have hb_eq := ih_dyadic_k1 b hk hih hb_lo (by omega) (by omega)
  have h2k_eq := (ih_two_pow_k_s hk hih (by omega)).1
  have hc_eq := ih_dyadic c (k - 2) hih (by omega) (by omega) (by omega) (by omega)
  have hcs_eq := ih_dyadic_k1 (c + s) hk hih (by omega) (by omega) (by omega)
  have hcs_ge := majorTerm_ge_split (n := c + s) (x := a - s) (y := b - 2 * s)
    (by omega) (by omega) (by omega) hpos
  simp only [← hs_def] at ha_eq hb_eq h2k_eq hc_eq hcs_eq ⊢
  rw [show c + s - 2 * s = c - s by omega] at hcs_eq
  suffices hmin : minorTerm a b α + minorTerm s (a - s) α + minorTerm (2 * s) (b - 2 * s) α +
      minorTerm (2 * s) (c - s) α ≤
      minorTerm (2 ^ k) c α + minorTerm (2 * s) (2 * s) α + minorTerm s (c - s) α +
        minorTerm (a - s) (b - 2 * s) α by linarith
  refine le_of_mul_scale_le m hpos ?_
  simp only [add_mul]
  repeat rw [minorTerm_mul_scale (by omega) hpos.ne']
  set t := a - 2 * s
  set r := b - 3 * s
  rw [show m - (a + b) = 0 by omega, show m - (s + (a - s)) = 3 * s + r by omega,
    show m - (2 * s + (b - 2 * s)) = 2 * s + t by omega,
    show m - (2 * s + (c - s)) = 3 * s by omega, show m - (2 ^ k + c) = 0 by omega,
    show m - (2 * s + 2 * s) = s + t + r by omega,
    show m - (s + (c - s)) = 4 * s by omega,
    show m - (a - s + (b - 2 * s)) = 3 * s by omega,
    show a - s = s + t by omega, show b - 2 * s = s + r by omega,
    show c - s = t + r by omega, h2k, show a = 2 * s + t by omega,
    show b = 3 * s + r by omega, show c = s + t + r by omega, pow_zero]
  push_cast
  have htr_ge : (s : ℝ) ≤ (t : ℝ) + (r : ℝ) := by exact_mod_cast (show s ≤ t + r by omega)
  have ht_ub : (t : ℝ) ≤ (s : ℝ) - 1 := by
    have hr_cast : (t : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (show t + 1 ≤ s by omega)
    linarith
  have hr_ub : (r : ℝ) ≤ (s : ℝ) - 1 := by
    have hr_cast : (r : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (show r + 1 ≤ s by omega)
    linarith
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hp_3sr : α ^ (3 * s + r) ≤ α ^ (4 * s - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hp_4s : 2 * α ^ (4 * s - 1) ≤ α ^ (4 * s) := by
    calc 2 * α ^ (4 * s - 1) = α ^ (4 * s - 1) * 2 := by ring
      _ ≤ α ^ (4 * s - 1) * α := mul_le_mul_of_nonneg_left hα (by positivity)
      _ = α ^ (4 * s) := by rw [← pow_succ, show 4 * s - 1 + 1 = 4 * s by omega]
  have hp_2st : α ^ (2 * s + t) ≤ α ^ (3 * s) := pow_le_pow_right₀ (by linarith) (by omega)
  have hp_1 : (1 : ℝ) ≤ α ^ (3 * s) := one_le_pow₀ (by linarith)
  have hs2_pow_nn : 0 ≤ (s : ℝ) ^ 2 * α ^ (3 * s) := by positivity
  have hp_16 : 16 * (s : ℝ) ^ 2 * α ^ (3 * s) ≤ (s : ℝ) * α ^ (4 * s - 1) := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sixteen_mul_le_pow_pred hs_ge hα) hs_nn)
      (show 0 ≤ α ^ (3 * s) by positivity)
    rw [show 4 * s - 1 = (s - 1) + 3 * s by omega, pow_add]
    linarith
  have hmain : (s : ℝ) * ((s : ℝ) + (t : ℝ)) * α ^ (3 * s + r) +
      (s : ℝ) * α ^ (4 * s - 1) ≤ (s : ℝ) * ((t : ℝ) + (r : ℝ)) * α ^ (4 * s) := by
    have hst_ub : (s : ℝ) * ((s : ℝ) + (t : ℝ)) ≤ (s : ℝ) * (2 * (s : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hs_nn
    have h1 : (s : ℝ) * ((s : ℝ) + (t : ℝ)) * α ^ (3 * s + r) ≤
        (s : ℝ) * (2 * (s : ℝ) - 1) * α ^ (4 * s - 1) :=
      le_trans (mul_le_mul_of_nonneg_left hp_3sr (by positivity))
        (mul_le_mul_of_nonneg_right hst_ub (by positivity))
    have hs2_le : (s : ℝ) ^ 2 ≤ (s : ℝ) * ((t : ℝ) + (r : ℝ)) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left htr_ge hs_nn
    have h2 : 2 * (s : ℝ) ^ 2 * α ^ (4 * s - 1) ≤
        (s : ℝ) * ((t : ℝ) + (r : ℝ)) * α ^ (4 * s) := by
      calc 2 * (s : ℝ) ^ 2 * α ^ (4 * s - 1)
          = (s : ℝ) ^ 2 * (2 * α ^ (4 * s - 1)) := by ring
        _ ≤ (s : ℝ) ^ 2 * α ^ (4 * s) := mul_le_mul_of_nonneg_left hp_4s (by positivity)
        _ ≤ (s : ℝ) * ((t : ℝ) + (r : ℝ)) * α ^ (4 * s) :=
            mul_le_mul_of_nonneg_right hs2_le (by positivity)
    linarith
  have hb1 : 2 * (s : ℝ) * ((s : ℝ) + (r : ℝ)) * α ^ (2 * s + t) ≤
      4 * (s : ℝ) ^ 2 * α ^ (3 * s) := by
    have hsr_ub : 2 * (s : ℝ) * ((s : ℝ) + (r : ℝ)) ≤ 4 * (s : ℝ) ^ 2 := by
      calc 2 * (s : ℝ) * ((s : ℝ) + (r : ℝ))
          ≤ 2 * (s : ℝ) * (2 * (s : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 4 * (s : ℝ) ^ 2 := by ring
    exact le_trans (mul_le_mul_of_nonneg_left hp_2st (by positivity))
      (mul_le_mul_of_nonneg_right hsr_ub (by positivity))
  have hb2 : 2 * (s : ℝ) * ((t : ℝ) + (r : ℝ)) * α ^ (3 * s) ≤
      4 * (s : ℝ) ^ 2 * α ^ (3 * s) := by
    have htr_ub : 2 * (s : ℝ) * ((t : ℝ) + (r : ℝ)) ≤ 4 * (s : ℝ) ^ 2 := by
      calc 2 * (s : ℝ) * ((t : ℝ) + (r : ℝ))
          ≤ 2 * (s : ℝ) * (2 * (s : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 4 * (s : ℝ) ^ 2 := by ring
    exact mul_le_mul_of_nonneg_right htr_ub (by positivity)
  have hb3 : (2 * (s : ℝ) + (t : ℝ)) * (3 * (s : ℝ) + (r : ℝ)) * 1 -
      4 * (s : ℝ) * ((s : ℝ) + (t : ℝ) + (r : ℝ)) * 1 ≤
      4 * (s : ℝ) ^ 2 * α ^ (3 * s) := by
    have hId_c : (2 * (s : ℝ) + (t : ℝ)) * (3 * (s : ℝ) + (r : ℝ)) * 1 -
        4 * (s : ℝ) * ((s : ℝ) + (t : ℝ) + (r : ℝ)) * 1 =
        2 * (s : ℝ) ^ 2 - (s : ℝ) * (t : ℝ) - (r : ℝ) * (2 * (s : ℝ) - (t : ℝ)) := by ring
    have hc1 : 0 ≤ (s : ℝ) * (t : ℝ) := by positivity
    have hc2 : 0 ≤ (r : ℝ) * (2 * (s : ℝ) - (t : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg r) (by linarith)
    have hc3 : 0 ≤ (s : ℝ) ^ 2 := sq_nonneg (s : ℝ)
    have hc4 : 4 * (s : ℝ) ^ 2 ≤ 4 * (s : ℝ) ^ 2 * α ^ (3 * s) :=
      le_mul_of_one_le_right (by positivity) hp_1
    linarith
  have hnn_lhs : 0 ≤ 2 * (s : ℝ) * (2 * (s : ℝ)) * α ^ (s + t + r) +
      ((s : ℝ) + (t : ℝ)) * ((s : ℝ) + (r : ℝ)) * α ^ (3 * s) := by positivity
  linarith

/-- Master inductive step across all twelve subcases: for `k ≥ 5`, `3 · 2^(k - 1) ≤ m < 3 · 2^k`,
`2 ≤ α`, and any nontrivial split `a + b = m` with `1 ≤ a ≤ b`, if optimal dyadic splits hold for
all `3 ≤ n < m` with `n ≠ 6`, then `[a] + [b] + [a, b] ≤ [2^k] + [m - 2^k] + [2^k, m - 2^k]`. -/
theorem majorTerm_split_le_dyadic_of_ge_five {k m a b : ℕ} {α : ℝ} (hk : 5 ≤ k) (hα : 2 ≤ α)
    (hm_lo : 3 * 2 ^ (k - 1) ≤ m) (hm_hi : m < 3 * 2 ^ k)
    (ha1 : 1 ≤ a) (hab_le : a ≤ b) (hab : a + b = m)
    (hih : ∀ n : ℕ, 3 ≤ n → n < m → n ≠ 6 →
      majorTerm n α =
        majorTerm (2 ^ dyadicExp n) α + majorTerm (n - 2 ^ dyadicExp n) α +
          minorTerm (2 ^ dyadicExp n) (n - 2 ^ dyadicExp n) α) :
    majorTerm a α + majorTerm b α + minorTerm a b α ≤
      majorTerm (2 ^ k) α + majorTerm (m - 2 ^ k) α + minorTerm (2 ^ k) (m - 2 ^ k) α := by
  obtain ⟨_, hp_k2, hp_k, hp_k1, _⟩ := dyadic_k2_facts hk
  by_cases hcase1 : 2 ^ (k + 1) ≤ m
  · by_cases hb11 : 3 * 2 ^ (k - 1) ≤ b
    · by_cases ha111 : a < 2 ^ k
      · exact subcase_1_1_1_and_2_1 hk hα hih ha1 ha111 hb11 (by omega) hab
      · exact subcase_1_1_2 hk hα hih hm_hi (by omega) (by omega) hb11 hab
    · by_cases ha121 : 2 ^ k ≤ a
      · exact subcase_1_2_1_and_2_4_1 hk hα hih (by omega) (by omega) hab_le hab
          (Or.inl ⟨ha121, by omega⟩)
      · exact subcase_1_2_2 hk hα hih hcase1 (by omega) (by omega) (by omega) (by omega) hab
  · by_cases hb21 : 3 * 2 ^ (k - 1) ≤ b
    · exact subcase_1_1_1_and_2_1 hk hα hih ha1 (by omega) hb21 (by omega) hab
    · by_cases hb22 : 5 * 2 ^ (k - 2) ≤ b
      · by_cases ha221 : 2 ^ (k - 1) ≤ a
        · exact subcase_2_2_1 hk hα hih (by omega) ha221 (by omega) hb22 (by omega) hab
        · exact subcase_2_2_2 hk hα hih ha1 (by omega) hb22 (by omega) hab
      · by_cases hb23 : 2 ^ k ≤ b
        · by_cases ha231 : 3 * 2 ^ (k - 2) ≤ a
          · exact subcase_2_3_1 hk hα hih (by omega) ha231 (by omega) hb23 (by omega) hab
          · by_cases ha232 : 2 ^ (k - 1) ≤ a
            · exact subcase_2_3_2 hk hα hih ha232 (by omega) hb23 (by omega) hab
            · exact subcase_2_3_3 hk hα hih hm_lo (by omega) (by omega) hb23 (by omega) hab
        · by_cases ha241 : 3 * 2 ^ (k - 2) ≤ a
          · exact subcase_1_2_1_and_2_4_1 hk hα hih ha241 (by omega) hab_le hab
              (Or.inr ⟨by omega, by omega⟩)
          · exact subcase_2_4_2 hk hα hih hm_lo (by omega) (by omega) (by omega) (by omega) hab

end InductiveSubcases

end Papers.arxiv_2312_11446
