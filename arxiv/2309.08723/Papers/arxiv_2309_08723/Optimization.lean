module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Radionova, Alexander Okhotin,
   "Sweeping Permutation Automata", arXiv:2309.08723, https://arxiv.org/abs/2309.08723, DOI:
   https://doi.org/10.4204/EPTCS.388.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08723.LowerBound
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sweeping Permutation Automata: Optimal Partition and State Complexity Theorem

Formalizes the optimal partition analysis (Lemma 2, `main.tex:646-676`), the main sharp state
complexity theorem (Theorem 3, `main.tex:681-709`), and the table of exact values of `F(n)` for
`1 ≤ n ≤ 12` (`main.tex:743-766`) of Maria Radionova and Alexander Okhotin,
*Sweeping Permutation Automata* (`arXiv:2309.08723`).

## Main definitions

* `Papers.arxiv_2309_08723.kOpt`, `lOpt`, `mOpt`: optimal parameters `k = ⌊(n + 2) / 2⌋`,
  `ℓ = ⌈(n - 2) / 2⌉`, and `m` (`main.tex:655-659`).

## Main results

* `F_maximum_gt`: for every `n ≥ 1`, every maximizer `(k, ℓ, m)` of `G` satisfies `k > ℓ`.
* `F_maximum_lemma`: Lemma 2 (`main.tex:646-661`) — for `n ≥ 8`, `(kOpt n, lOpt n, mOpt n)`
  is valid and attains `F(n)`.
* `state_complexity_theorem`: Theorem 3 (`main.tex:681-686`) — for every `n ≥ 1`, every `n`-state
  2PerFA has an equivalent `F(n)`-state 1PerFA, and there exists an `n`-state 2PerFA for which
  every equivalent 1DFA (and hence every 1PerFA) requires at least `F(n)` states.
* `F_table_values`: exact values of `F(n)` for `n = 1, ..., 12` (`main.tex:743-766`).
-/

public section

namespace Papers.arxiv_2309_08723

/-! ### Optimal parameters for `F(n)` (`main.tex:655-659`) -/

/-- Optimal right-moving state count `k = ⌊(n + 2) / 2⌋` (`main.tex:655`). -/
def kOpt (n : ℕ) : ℕ := (n + 2) / 2

/-- Optimal left-moving state count `ℓ = ⌈(n - 2) / 2⌉` for `n ≥ 2` (`main.tex:655`). -/
def lOpt (n : ℕ) : ℕ := (n - 1) / 2

/-- Optimal count `m` of left-moving states undefined at `⊢` for `n ≥ 8`
(`main.tex:655-659`). -/
noncomputable def mOpt (n : ℕ) : ℕ :=
  if Odd n then
    Nat.ceil ((Real.sqrt (3 + 2 * (n : ℝ)) - 3) / 2)
  else
    Nat.ceil ((Real.sqrt (4 + 2 * (n : ℝ)) - 4) / 2)

/-- `kOpt n` equals `⌊(n + 2) / 2⌋` over `ℝ`. -/
theorem kOpt_eq_floor (n : ℕ) : kOpt n = Nat.floor (((n : ℝ) + 2) / 2) := by
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  have h1 : 2 * kOpt n ≤ n + 2 := Nat.mul_div_le (n + 2) 2
  have h2 : n + 2 < 2 * (kOpt n + 1) := by
    have := Nat.lt_div_mul_add (a := n + 2) (b := 2) (by omega)
    dsimp only [kOpt]
    omega
  have h1R : (2 * kOpt n : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast h1
  have h2R : (n : ℝ) + 2 < 2 * ((kOpt n : ℝ) + 1) := by exact_mod_cast h2
  constructor <;> linarith

/-- `lOpt n` equals `⌈(n - 2) / 2⌉` over `ℝ` for `n ≥ 2`. -/
theorem lOpt_eq_ceil {n : ℕ} (hn : 2 ≤ n) : lOpt n = Nat.ceil (((n : ℝ) - 2) / 2) := by
  by_cases hn2 : n = 2
  · subst hn2
    norm_num [lOpt]
  · symm
    have hlpos : 1 ≤ lOpt n := by dsimp only [lOpt]; omega
    rw [Nat.ceil_eq_iff (by omega)]
    have h1 : n - 2 ≤ 2 * lOpt n := by dsimp only [lOpt]; omega
    have h2 : 2 * lOpt n < n := by dsimp only [lOpt]; omega
    constructor
    · have hcast : (2 * lOpt n : ℝ) < (n : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_sub hlpos]
      push_cast at hcast ⊢
      linarith
    · have hcast : ((n - 2 : ℕ) : ℝ) ≤ (2 * lOpt n : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub hn] at hcast
      push_cast at hcast ⊢
      linarith

/-- Sum identity `kOpt n + lOpt n = n` for `n ≥ 1`. -/
theorem kOpt_add_lOpt {n : ℕ} (hn : 1 ≤ n) : kOpt n + lOpt n = n := by
  dsimp only [kOpt, lOpt]
  omega

/-- Strict inequality `lOpt n < kOpt n` for `n ≥ 1`. -/
theorem lOpt_lt_kOpt {n : ℕ} (hn : 1 ≤ n) : lOpt n < kOpt n := by
  dsimp only [kOpt, lOpt]
  omega

/-! ### Part 1 of Lemma 2: Symmetry eliminates `k ≤ ℓ` -/

/-- Every valid triple `(k, ℓ, m)` with `k ≤ ℓ` is strictly dominated by
`(ℓ + 1, k - 1, k - 1 - (ℓ - m))`, which has the same sum `k + ℓ` and satisfies `k' > ℓ'`. -/
theorem G_lt_reflected {n k l m : ℕ} (hv : IsValidTriple n k l m) (hkl : k ≤ l) :
    IsValidTriple n (l + 1) (k - 1) (k - 1 - (l - m)) ∧
      G k l m < G (l + 1) (k - 1) (k - 1 - (l - m)) := by
  rcases (isValidTriple_iff.mp hv) with ⟨hsum, hkpos, hml, hbound⟩
  let k' := l + 1
  let l' := k - 1
  let m' := k - 1 - (l - m)
  have hv' : IsValidTriple n k' l' m' :=
    isValidTriple_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨hv', ?_⟩
  have hlm' : l' - m' = l - m := by omega
  have hrem' : k' - 1 - (l' - m') = m := by omega
  have hG1 := G_mul_factorials hkpos hml hbound
  have hG2 := G_mul_factorials (k := k') (l := l') (m := m') (by omega) (by omega) (by omega)
  rw [hrem', hlm'] at hG2
  let D := m.factorial * (l - m).factorial * m'.factorial
  have hD_pos : 0 < D := by
    dsimp only [D]
    have h1 := Nat.factorial_pos m
    have h2 := Nat.factorial_pos (l - m)
    have h3 := Nat.factorial_pos m'
    positivity
  have hprod1 : G k l m * D = k * ((k - 1).factorial * l.factorial) := by
    have hkfac : k.factorial = k * (k - 1).factorial := by
      cases k with
      | zero => omega
      | succ k₀ => exact Nat.factorial_succ k₀
    calc
      G k l m * D = G k l m * m.factorial * (l - m).factorial * (k - 1 - (l - m)).factorial := by
        dsimp only [D, m']; ring
      _ = k.factorial * l.factorial := hG1
      _ = k * ((k - 1).factorial * l.factorial) := by rw [hkfac]; ring
  have hprod2 : G k' l' m' * D = (l + 1) * ((k - 1).factorial * l.factorial) := by
    have hlfac : (l + 1).factorial = (l + 1) * l.factorial := Nat.factorial_succ l
    calc
      G k' l' m' * D = G k' l' m' * m'.factorial * (l - m).factorial * m.factorial := by
        dsimp only [D]; ring
      _ = k'.factorial * l'.factorial := hG2
      _ = (l + 1) * ((k - 1).factorial * l.factorial) := by
        dsimp only [k', l']; rw [hlfac]; ring
  have hfac_pos : 0 < (k - 1).factorial * l.factorial := by
    have h1 := Nat.factorial_pos (k - 1)
    have h2 := Nat.factorial_pos l
    positivity
  have hlt_prod : G k l m * D < G k' l' m' * D := by
    rw [hprod1, hprod2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hfac_pos
  exact Nat.lt_of_mul_lt_mul_right hlt_prod

/-- Every valid triple maximizing `G` over `k + ℓ = n` satisfies `k > ℓ`. -/
theorem lt_of_G_eq_F {n k l m : ℕ} (hv : IsValidTriple n k l m) (hmax : G k l m = F n) :
    l < k := by
  by_contra hle
  push Not at hle
  obtain ⟨hv', hlt⟩ := G_lt_reflected hv hle
  have hleF : G (l + 1) (k - 1) (k - 1 - (l - m)) ≤ F n := G_le_F hv'
  omega

/-- First assertion of Lemma 2 (`main.tex:652`): for every `n ≥ 1`, `F(n)` is attained on a valid
triple `(k, ℓ, m)` with `k > ℓ`. -/
theorem exists_max_gt {n : ℕ} (hn : 1 ≤ n) :
    ∃ k l m, IsValidTriple n k l m ∧ l < k ∧ G k l m = F n := by
  obtain ⟨k, l, m, hv, hEq⟩ := exists_validTriple_eq_F hn
  exact ⟨k, l, m, hv, lt_of_G_eq_F hv hEq, hEq⟩

/-! ### Part 2 of Lemma 2: Exact ratios and optimal `(k, ℓ)` for `n ≥ 4` -/

/-- Exact comparison between `G(k, ℓ, m)` and `G(k, ℓ, m + 1)` when `ℓ < k` and `m < ℓ`. -/
private theorem G_step_m_le_iff {k l m : ℕ} (hkl : l < k) (hml : m < l) :
    G k l (m + 1) ≤ G k l m ↔ l - m ≤ (m + 1) * (k - l + m) := by
  have h1 := G_mul_factorials (k := k) (l := l) (m := m) (by omega) (le_of_lt hml) (by omega)
  have h2 := G_mul_factorials (k := k) (l := l) (m := m + 1) (by omega)
    (show m + 1 ≤ l by omega) (by omega)
  have hfac_m : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hfac_lm : (l - m).factorial = (l - m) * (l - (m + 1)).factorial := by
    have heq : l - m = (l - (m + 1)) + 1 := by omega
    rw [heq, Nat.factorial_succ, ← heq]
  have hfac_c : (k - 1 - (l - (m + 1))).factorial =
      (k - l + m) * (k - 1 - (l - m)).factorial := by
    have heq : k - 1 - (l - (m + 1)) = (k - 1 - (l - m)) + 1 := by omega
    have hval : (k - 1 - (l - m)) + 1 = k - l + m := by omega
    rw [heq, Nat.factorial_succ, hval]
  let D := (m + 1).factorial * (l - m).factorial * (k - 1 - (l - (m + 1))).factorial
  have hD_pos : 0 < D := by
    dsimp only [D]
    have a := Nat.factorial_pos (m + 1)
    have b := Nat.factorial_pos (l - m)
    have c := Nat.factorial_pos (k - 1 - (l - (m + 1)))
    positivity
  have hkl_pos : 0 < k.factorial * l.factorial := by
    have a := Nat.factorial_pos k
    have b := Nat.factorial_pos l
    positivity
  have hmul1 : G k l m * D = ((m + 1) * (k - l + m)) * (k.factorial * l.factorial) := by
    calc
      G k l m * D
        = (m + 1) * (k - l + m) *
            (G k l m * m.factorial * (l - m).factorial * (k - 1 - (l - m)).factorial) := by
          dsimp only [D]; rw [hfac_m, hfac_c]; ring
      _ = ((m + 1) * (k - l + m)) * (k.factorial * l.factorial) := by rw [h1]
  have hmul2 : G k l (m + 1) * D = (l - m) * (k.factorial * l.factorial) := by
    calc
      G k l (m + 1) * D
        = (l - m) *
            (G k l (m + 1) * (m + 1).factorial * (l - (m + 1)).factorial *
              (k - 1 - (l - (m + 1))).factorial) := by
          dsimp only [D]; rw [hfac_lm]; ring
      _ = (l - m) * (k.factorial * l.factorial) := by rw [h2]
  constructor
  · intro hle
    have := Nat.mul_le_mul_right D hle
    rw [hmul1, hmul2] at this
    exact Nat.le_of_mul_le_mul_right this hkl_pos
  · intro hle
    have : G k l (m + 1) * D ≤ G k l m * D := by
      rw [hmul1, hmul2]
      exact Nat.mul_le_mul_right _ hle
    exact Nat.le_of_mul_le_mul_right this hD_pos

/-- Exact comparison for the reverse step `G(k, ℓ, m) ≤ G(k, ℓ, m + 1)` when `ℓ < k` and
`m < ℓ`. -/
private theorem G_le_step_m_iff {k l m : ℕ} (hkl : l < k) (hml : m < l) :
    G k l m ≤ G k l (m + 1) ↔ (m + 1) * (k - l + m) ≤ l - m := by
  have h1 := G_mul_factorials (k := k) (l := l) (m := m) (by omega) (le_of_lt hml) (by omega)
  have h2 := G_mul_factorials (k := k) (l := l) (m := m + 1) (by omega)
    (show m + 1 ≤ l by omega) (by omega)
  have hfac_m : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hfac_lm : (l - m).factorial = (l - m) * (l - (m + 1)).factorial := by
    have heq : l - m = (l - (m + 1)) + 1 := by omega
    rw [heq, Nat.factorial_succ, ← heq]
  have hfac_c : (k - 1 - (l - (m + 1))).factorial =
      (k - l + m) * (k - 1 - (l - m)).factorial := by
    have heq : k - 1 - (l - (m + 1)) = (k - 1 - (l - m)) + 1 := by omega
    have hval : (k - 1 - (l - m)) + 1 = k - l + m := by omega
    rw [heq, Nat.factorial_succ, hval]
  let D := (m + 1).factorial * (l - m).factorial * (k - 1 - (l - (m + 1))).factorial
  have hD_pos : 0 < D := by
    dsimp only [D]
    have a := Nat.factorial_pos (m + 1)
    have b := Nat.factorial_pos (l - m)
    have c := Nat.factorial_pos (k - 1 - (l - (m + 1)))
    positivity
  have hkl_pos : 0 < k.factorial * l.factorial := by
    have a := Nat.factorial_pos k
    have b := Nat.factorial_pos l
    positivity
  have hmul1 : G k l m * D = ((m + 1) * (k - l + m)) * (k.factorial * l.factorial) := by
    calc
      G k l m * D
        = (m + 1) * (k - l + m) *
            (G k l m * m.factorial * (l - m).factorial * (k - 1 - (l - m)).factorial) := by
          dsimp only [D]; rw [hfac_m, hfac_c]; ring
      _ = ((m + 1) * (k - l + m)) * (k.factorial * l.factorial) := by rw [h1]
  have hmul2 : G k l (m + 1) * D = (l - m) * (k.factorial * l.factorial) := by
    calc
      G k l (m + 1) * D
        = (l - m) *
            (G k l (m + 1) * (m + 1).factorial * (l - (m + 1)).factorial *
              (k - 1 - (l - (m + 1))).factorial) := by
          dsimp only [D]; rw [hfac_lm]; ring
      _ = (l - m) * (k.factorial * l.factorial) := by rw [h2]
  constructor
  · intro hle
    have := Nat.mul_le_mul_right D hle
    rw [hmul1, hmul2] at this
    exact Nat.le_of_mul_le_mul_right this hkl_pos
  · intro hle
    have : G k l m * D ≤ G k l (m + 1) * D := by
      rw [hmul1, hmul2]
      exact Nat.mul_le_mul_right _ hle
    exact Nat.le_of_mul_le_mul_right this hD_pos

/-- Exact comparison between `G(k, ℓ, m)` and `G(k - 1, ℓ + 1, m + 1)` when `k ≥ ℓ + 3`. -/
private theorem G_le_shift_kl {k l m : ℕ} (hkl : l + 3 ≤ k) (hml : m ≤ l)
    (hineq : k * (m + 1) ≤ (l + 1) * (k - 1 - (l - m))) :
    G k l m ≤ G (k - 1) (l + 1) (m + 1) := by
  have h1 := G_mul_factorials (k := k) (l := l) (m := m) (by omega) hml (by omega)
  have h2 := G_mul_factorials (k := k - 1) (l := l + 1) (m := m + 1) (by omega) (by omega)
    (by omega)
  have hlm_eq : l + 1 - (m + 1) = l - m := by omega
  have hfac_m : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hfac_k : k.factorial = k * (k - 1).factorial := by
    cases k with
    | zero => omega
    | succ k₀ => exact Nat.factorial_succ k₀
  have hfac_l : (l + 1).factorial = (l + 1) * l.factorial := Nat.factorial_succ l
  have hfac_c : (k - 1 - (l - m)).factorial =
      (k - 1 - (l - m)) * (k - 1 - 1 - (l - m)).factorial := by
    have heq : k - 1 - (l - m) = (k - 1 - 1 - (l - m)) + 1 := by omega
    rw [heq, Nat.factorial_succ, ← heq]
  let D := (m + 1).factorial * (l - m).factorial * (k - 1 - (l - m)).factorial
  have hD_pos : 0 < D := by
    dsimp only [D]
    have a := Nat.factorial_pos (m + 1)
    have b := Nat.factorial_pos (l - m)
    have c := Nat.factorial_pos (k - 1 - (l - m))
    positivity
  have hmul1 : G k l m * D = (k * (m + 1)) * ((k - 1).factorial * l.factorial) := by
    calc
      G k l m * D
        = (m + 1) * (G k l m * m.factorial * (l - m).factorial * (k - 1 - (l - m)).factorial) := by
          dsimp only [D]; rw [hfac_m]; ring
      _ = (m + 1) * (k.factorial * l.factorial) := by rw [h1]
      _ = (k * (m + 1)) * ((k - 1).factorial * l.factorial) := by rw [hfac_k]; ring
  have hmul2 : G (k - 1) (l + 1) (m + 1) * D =
      ((l + 1) * (k - 1 - (l - m))) * ((k - 1).factorial * l.factorial) := by
    rw [hlm_eq] at h2
    calc
      G (k - 1) (l + 1) (m + 1) * D
        = (k - 1 - (l - m)) *
            (G (k - 1) (l + 1) (m + 1) * (m + 1).factorial * (l - m).factorial *
              (k - 1 - 1 - (l - m)).factorial) := by
          dsimp only [D]; rw [hfac_c]; ring
      _ = (k - 1 - (l - m)) * ((k - 1).factorial * (l + 1).factorial) := by rw [h2]
      _ = ((l + 1) * (k - 1 - (l - m))) * ((k - 1).factorial * l.factorial) := by rw [hfac_l]; ring
  have hprod : G k l m * D ≤ G (k - 1) (l + 1) (m + 1) * D := by
    rw [hmul1, hmul2]
    exact Nat.mul_le_mul_right _ hineq
  exact Nat.le_of_mul_le_mul_right hprod hD_pos

/-- For every `n ≥ 4`, the maximum `F(n)` is attained at `k = kOpt n`, `ℓ = lOpt n`, and some
`m ≤ ℓ`. -/
theorem exists_m_opt_eq_F {n : ℕ} (hn : 4 ≤ n) :
    ∃ m ≤ lOpt n, G (kOpt n) (lOpt n) m = F n := by
  classical
  have hex : ∃ k, ∃ l m, IsValidTriple n k l m ∧ G k l m = F n := by
    obtain ⟨k, l, m, hv, hEq⟩ := exists_validTriple_eq_F (n := n) (by omega)
    exact ⟨k, l, m, hv, hEq⟩
  set kMin := Nat.find hex
  obtain ⟨l, m, hv, hEq⟩ := Nat.find_spec hex
  change IsValidTriple n kMin l m at hv
  change G kMin l m = F n at hEq
  have hkl_lt : l < kMin := lt_of_G_eq_F hv hEq
  rcases (isValidTriple_iff.mp hv) with ⟨hsum, hkpos, hml, hbound⟩
  have hle2 : kMin ≤ l + 2 := by
    by_contra hgt
    have hge3 : l + 3 ≤ kMin := by omega
    by_cases hm0 : m = 0
    · subst hm0
      by_cases hl0 : l = 0
      · subst hl0
        have hk_eq : kMin = n := by omega
        have hG0 : G n 0 0 = n := by
          simp only [G_eq, Nat.choose_zero_right, Nat.sub_zero, Nat.factorial_zero, mul_one]
        have hv1 : IsValidTriple n (n - 1) 1 0 :=
          isValidTriple_iff.mpr ⟨by omega, by omega, Nat.zero_le 1, by omega⟩
        have hG1 : G (n - 1) 1 0 = (n - 1) * (n - 2) := by
          simp only [G_eq, Nat.choose_zero_right, Nat.sub_zero, Nat.choose_one_right,
            Nat.factorial_one, mul_one]
          rfl
        have hlt : n < (n - 1) * (n - 2) := by
          obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
          have h1 : r + 4 - 1 = r + 3 := by omega
          have h2 : r + 4 - 2 = r + 2 := by omega
          rw [h1, h2]
          nlinarith
        have hleF := G_le_F hv1
        rw [hG1] at hleF
        rw [hk_eq, hG0] at hEq
        omega
      · have hineq : kMin * (0 + 1) ≤ (l + 1) * (kMin - 1 - (l - 0)) := by
          set c := kMin - 1 - l
          have hk_eq : kMin = l + c + 1 := by omega
          have hc_ge : 2 ≤ c := by omega
          have hl_ge : 1 ≤ l := by omega
          have hsub : kMin - 1 - (l - 0) = c := by omega
          rw [hsub, hk_eq]
          nlinarith
        have hshift := G_le_shift_kl hge3 hml hineq
        have hv' : IsValidTriple n (kMin - 1) (l + 1) 1 :=
          isValidTriple_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
        have hEq' : G (kMin - 1) (l + 1) 1 = F n :=
          le_antisymm (G_le_F hv') (hEq ▸ hshift)
        exact Nat.find_min hex (show kMin - 1 < kMin by omega) ⟨l + 1, 1, hv', hEq'⟩
    · have hm_pos : 1 ≤ m := by omega
      have hv_prev : IsValidTriple n kMin l (m - 1) :=
        isValidTriple_iff.mpr ⟨hsum, hkpos, by omega, by omega⟩
      have hprev_le : G kMin l (m - 1) ≤ G kMin l m := by
        rw [hEq]; exact G_le_F hv_prev
      have hratio : m * (kMin - l + (m - 1)) ≤ l - (m - 1) := by
        have h := (G_le_step_m_iff (k := kMin) (l := l) (m := m - 1) hkl_lt (by omega)).mp
          (by rwa [show m - 1 + 1 = m by omega])
        rwa [show m - 1 + 1 = m by omega] at h
      have hineq : kMin * (m + 1) ≤ (l + 1) * (kMin - 1 - (l - m)) := by
        set b := l - m
        set c := kMin - 1 - b
        have hk_eq : kMin = b + c + 1 := by omega
        have hl_eq : l = m + b := by omega
        have hc_ge : m + 2 ≤ c := by omega
        have hmc : m * c ≤ b + 1 := by
          have h1 : kMin - l + (m - 1) = c := by omega
          have h2 : l - (m - 1) = b + 1 := by omega
          rw [h1, h2] at hratio
          exact hratio
        have h3m : 3 * m ≤ m * c := by nlinarith
        have hb_ge : 3 * m ≤ b + 1 := le_trans h3m hmc
        rw [hk_eq, hl_eq]
        nlinarith
      have hshift := G_le_shift_kl hge3 hml hineq
      have hv' : IsValidTriple n (kMin - 1) (l + 1) (m + 1) :=
        isValidTriple_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
      have hEq' : G (kMin - 1) (l + 1) (m + 1) = F n :=
        le_antisymm (G_le_F hv') (hEq ▸ hshift)
      exact Nat.find_min hex (show kMin - 1 < kMin by omega) ⟨l + 1, m + 1, hv', hEq'⟩
  have hk_opt : kMin = kOpt n := by dsimp only [kOpt]; omega
  have hl_opt : l = lOpt n := by dsimp only [lOpt]; omega
  rw [hk_opt, hl_opt] at hEq
  rw [hl_opt] at hml
  exact ⟨m, hml, hEq⟩

/-! ### Part 3 of Lemma 2: Unimodality in `m` and the exact `mOpt` formula -/

/-- Unimodality criterion for `m ↦ G k ℓ m` when `ℓ < k`: if `mStar ≤ ℓ` satisfies the forward
descent condition and (when `mStar ≥ 1`) the backward ascent condition, then `mStar` maximizes
`G k ℓ m` over all `m ≤ ℓ`. -/
private theorem G_le_of_unimodal {k l mStar : ℕ} (hkl : l < k) (hmStar : mStar ≤ l)
    (hright : mStar < l → l - mStar ≤ (mStar + 1) * (k - l + mStar))
    (hleft : 0 < mStar → mStar * (k - l + (mStar - 1)) ≤ l - (mStar - 1)) :
    ∀ m ≤ l, G k l m ≤ G k l mStar := by
  intro m hml
  rcases le_total m mStar with hle | hge
  · obtain ⟨d, hd⟩ : ∃ d, mStar = m + d := ⟨mStar - m, by omega⟩
    induction d generalizing m with
    | zero => rw [hd, Nat.add_zero]
    | succ d ih =>
      have hstep : G k l m ≤ G k l (m + 1) := by
        rw [G_le_step_m_iff hkl (by omega)]
        have hprev := hleft (by omega)
        have hmono1 : (m + 1) * (k - l + m) ≤ mStar * (k - l + (mStar - 1)) := by
          apply Nat.mul_le_mul <;> omega
        have hmono2 : l - (mStar - 1) ≤ l - m := by omega
        exact le_trans (le_trans hmono1 hprev) hmono2
      exact le_trans hstep (ih (m + 1) (by omega) (by omega) (by omega))
  · obtain ⟨d, rfl⟩ : ∃ d, m = mStar + d := ⟨m - mStar, by omega⟩
    induction d with
    | zero => rw [Nat.add_zero]
    | succ d ih =>
      have hstep : G k l (mStar + d + 1) ≤ G k l (mStar + d) := by
        rw [G_step_m_le_iff hkl (by omega)]
        have hnext := hright (by omega)
        have hmono1 : l - (mStar + d) ≤ l - mStar := by omega
        have hmono2 : (mStar + 1) * (k - l + mStar) ≤
            (mStar + d + 1) * (k - l + (mStar + d)) := by
          apply Nat.mul_le_mul <;> omega
        exact le_trans (le_trans hmono1 hnext) hmono2
      exact le_trans hstep (ih (by omega) (by omega))

/-- For `n ≥ 8`, `mOpt n` satisfies `1 ≤ mOpt n ≤ lOpt n`. -/
theorem mOpt_bounds {n : ℕ} (hn : 8 ≤ n) : 1 ≤ mOpt n ∧ mOpt n ≤ lOpt n := by
  dsimp only [mOpt, lOpt]
  split_ifs with hodd
  · have hpos : (0 : ℝ) < (Real.sqrt (3 + 2 * (n : ℝ)) - 3) / 2 := by
      have h9 : (3 : ℝ) < Real.sqrt (3 + 2 * (n : ℝ)) := by
        rw [Real.lt_sqrt (by norm_num)]
        have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      linarith
    have h1 : 1 ≤ Nat.ceil ((Real.sqrt (3 + 2 * (n : ℝ)) - 3) / 2) :=
      Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hpos))
    have h2 : Nat.ceil ((Real.sqrt (3 + 2 * (n : ℝ)) - 3) / 2) ≤ (n - 1) / 2 := by
      rw [Nat.ceil_le]
      have hodd' : 2 * ((n - 1) / 2) + 1 = n := by
        rcases hodd with ⟨r, rfl⟩
        omega
      have hcast : (2 * ((n - 1) / 2 : ℕ) + 1 : ℝ) = (n : ℝ) := by exact_mod_cast hodd'
      have hsq : 3 + 2 * (n : ℝ) ≤ (2 * (((n - 1) / 2 : ℕ) : ℝ) + 3) ^ 2 := by
        have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hrt : Real.sqrt (3 + 2 * (n : ℝ)) ≤ 2 * (((n - 1) / 2 : ℕ) : ℝ) + 3 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      linarith
    exact ⟨h1, h2⟩
  · have heven : 2 * ((n - 1) / 2) + 2 = n := by
      have hnot : ¬ (n % 2 = 1) := by
        intro h
        exact hodd ⟨n / 2, by omega⟩
      omega
    have hpos : (0 : ℝ) < (Real.sqrt (4 + 2 * (n : ℝ)) - 4) / 2 := by
      have h16 : (4 : ℝ) < Real.sqrt (4 + 2 * (n : ℝ)) := by
        rw [Real.lt_sqrt (by norm_num)]
        have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      linarith
    have h1 : 1 ≤ Nat.ceil ((Real.sqrt (4 + 2 * (n : ℝ)) - 4) / 2) :=
      Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hpos))
    have h2 : Nat.ceil ((Real.sqrt (4 + 2 * (n : ℝ)) - 4) / 2) ≤ (n - 1) / 2 := by
      rw [Nat.ceil_le]
      have hcast : (2 * ((n - 1) / 2 : ℕ) + 2 : ℝ) = (n : ℝ) := by exact_mod_cast heven
      have hsq : 4 + 2 * (n : ℝ) ≤ (2 * (((n - 1) / 2 : ℕ) : ℝ) + 4) ^ 2 := by
        have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hrt : Real.sqrt (4 + 2 * (n : ℝ)) ≤ 2 * (((n - 1) / 2 : ℕ) : ℝ) + 4 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      linarith
    exact ⟨h1, h2⟩

/-- Lemma 2 (`F_maximum_lemma`, `main.tex:646-661`):
1. For every `n ≥ 1`, `F(n)` is attained by a valid triple `(k, ℓ, m)` with `k > ℓ`.
2. For every `n ≥ 8`, the triple `(kOpt n, lOpt n, mOpt n)` is valid, satisfies
   `kOpt n > lOpt n > 0` and `lOpt n ≥ mOpt n > 0`, and achieves
   `G (kOpt n) (lOpt n) (mOpt n) = F n`. -/
theorem F_maximum_lemma {n : ℕ} (hn : 8 ≤ n) :
    IsValidTriple n (kOpt n) (lOpt n) (mOpt n) ∧
    lOpt n < kOpt n ∧ 0 < lOpt n ∧ 0 < mOpt n ∧ mOpt n ≤ lOpt n ∧
    G (kOpt n) (lOpt n) (mOpt n) = F n := by
  have hmB := mOpt_bounds hn
  have hsum := kOpt_add_lOpt (n := n) (by omega)
  have hlt := lOpt_lt_kOpt (n := n) (by omega)
  have hlpos : 0 < lOpt n := by dsimp only [lOpt]; omega
  have hkpos : 0 < kOpt n := by dsimp only [kOpt]; omega
  have hv : IsValidTriple n (kOpt n) (lOpt n) (mOpt n) :=
    isValidTriple_iff.mpr ⟨hsum, hkpos, hmB.2, by omega⟩
  refine ⟨hv, hlt, hlpos, hmB.1, hmB.2, ?_⟩
  obtain ⟨mBest, hmBest_le, hmBest_eq⟩ := exists_m_opt_eq_F (n := n) (by omega)
  apply le_antisymm (G_le_F hv)
  rw [← hmBest_eq]
  apply G_le_of_unimodal hlt hmB.2 _ _ mBest hmBest_le
  · intro _
    dsimp only [mOpt, kOpt, lOpt]
    split_ifs with hodd
    · have hceil : (Real.sqrt (3 + 2 * (n : ℝ)) - 3) / 2 ≤
          (Nat.ceil ((Real.sqrt (3 + 2 * (n : ℝ)) - 3) / 2) : ℝ) := Nat.le_ceil _
      set m := Nat.ceil ((Real.sqrt (3 + 2 * (n : ℝ)) - 3) / 2)
      have hrt : Real.sqrt (3 + 2 * (n : ℝ)) ≤ 2 * (m : ℝ) + 3 := by linarith
      have hsq : 3 + 2 * (n : ℝ) ≤ (2 * (m : ℝ) + 3) ^ 2 := by
        have hnn : 0 ≤ 3 + 2 * (n : ℝ) := by positivity
        calc
          3 + 2 * (n : ℝ) = (Real.sqrt (3 + 2 * (n : ℝ))) ^ 2 := (Real.sq_sqrt hnn).symm
          _ ≤ (2 * (m : ℝ) + 3) ^ 2 := by nlinarith [Real.sqrt_nonneg (3 + 2 * (n : ℝ))]
      have hodd' : 2 * ((n - 1) / 2) + 1 = n := by rcases hodd with ⟨r, rfl⟩; omega
      have hdiff : (n + 2) / 2 - (n - 1) / 2 = 1 := by rcases hodd with ⟨r, rfl⟩; omega
      rw [hdiff]
      have hnat : 3 + 2 * n ≤ (2 * m + 3) ^ 2 := by exact_mod_cast hsq
      set l := (n - 1) / 2
      have h4 : 4 * l ≤ 4 * ((m + 1) * (1 + m) + m) := by nlinarith
      omega
    · have hceil : (Real.sqrt (4 + 2 * (n : ℝ)) - 4) / 2 ≤
          (Nat.ceil ((Real.sqrt (4 + 2 * (n : ℝ)) - 4) / 2) : ℝ) := Nat.le_ceil _
      set m := Nat.ceil ((Real.sqrt (4 + 2 * (n : ℝ)) - 4) / 2)
      have hrt : Real.sqrt (4 + 2 * (n : ℝ)) ≤ 2 * (m : ℝ) + 4 := by linarith
      have hsq : 4 + 2 * (n : ℝ) ≤ (2 * (m : ℝ) + 4) ^ 2 := by
        have hnn : 0 ≤ 4 + 2 * (n : ℝ) := by positivity
        calc
          4 + 2 * (n : ℝ) = (Real.sqrt (4 + 2 * (n : ℝ))) ^ 2 := (Real.sq_sqrt hnn).symm
          _ ≤ (2 * (m : ℝ) + 4) ^ 2 := by nlinarith [Real.sqrt_nonneg (4 + 2 * (n : ℝ))]
      have heven : n % 2 = 0 := by
        by_contra h
        exact hodd ⟨n / 2, by omega⟩
      have hrel : 2 * ((n - 1) / 2) + 2 = n := by omega
      have hdiff : (n + 2) / 2 - (n - 1) / 2 = 2 := by omega
      rw [hdiff]
      have hnat : 4 + 2 * n ≤ (2 * m + 4) ^ 2 := by exact_mod_cast hsq
      set l := (n - 1) / 2
      have h4 : 4 * l ≤ 4 * ((m + 1) * (2 + m) + m) := by nlinarith
      omega
  · intro _
    dsimp only [mOpt, kOpt, lOpt]
    split_ifs with hodd
    · have hpos : (0 : ℝ) < (Real.sqrt (3 + 2 * (n : ℝ)) - 3) / 2 := by
        have h9 : (3 : ℝ) < Real.sqrt (3 + 2 * (n : ℝ)) := by
          rw [Real.lt_sqrt (by norm_num)]
          have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        linarith
      set m := Nat.ceil ((Real.sqrt (3 + 2 * (n : ℝ)) - 3) / 2)
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hpos))
      have hlt_ceil : (m : ℝ) < (Real.sqrt (3 + 2 * (n : ℝ)) - 3) / 2 + 1 :=
        Nat.ceil_lt_add_one (le_of_lt hpos)
      have hrt : 2 * (m : ℝ) + 1 < Real.sqrt (3 + 2 * (n : ℝ)) := by linarith
      have hsq : (2 * (m : ℝ) + 1) ^ 2 < 3 + 2 * (n : ℝ) := by
        have hnn : 0 ≤ 3 + 2 * (n : ℝ) := by positivity
        calc
          (2 * (m : ℝ) + 1) ^ 2 < (Real.sqrt (3 + 2 * (n : ℝ))) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (3 + 2 * (n : ℝ))]
          _ = 3 + 2 * (n : ℝ) := Real.sq_sqrt hnn
      have hodd' : 2 * ((n - 1) / 2) + 1 = n := by rcases hodd with ⟨r, rfl⟩; omega
      have hdiff : (n + 2) / 2 - (n - 1) / 2 = 1 := by rcases hodd with ⟨r, rfl⟩; omega
      rw [hdiff]
      have hnat : (2 * m + 1) ^ 2 < 3 + 2 * n := by exact_mod_cast hsq
      have h1 : 1 + (m - 1) = m := by omega
      rw [h1]
      set l := (n - 1) / 2
      have h4 : 4 * (m * m + m) < 4 * (l + 1) := by nlinarith
      omega
    · have hpos : (0 : ℝ) < (Real.sqrt (4 + 2 * (n : ℝ)) - 4) / 2 := by
        have h16 : (4 : ℝ) < Real.sqrt (4 + 2 * (n : ℝ)) := by
          rw [Real.lt_sqrt (by norm_num)]
          have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        linarith
      set m := Nat.ceil ((Real.sqrt (4 + 2 * (n : ℝ)) - 4) / 2)
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hpos))
      have hlt_ceil : (m : ℝ) < (Real.sqrt (4 + 2 * (n : ℝ)) - 4) / 2 + 1 :=
        Nat.ceil_lt_add_one (le_of_lt hpos)
      have hrt : 2 * (m : ℝ) + 2 < Real.sqrt (4 + 2 * (n : ℝ)) := by linarith
      have hsq : (2 * (m : ℝ) + 2) ^ 2 < 4 + 2 * (n : ℝ) := by
        have hnn : 0 ≤ 4 + 2 * (n : ℝ) := by positivity
        calc
          (2 * (m : ℝ) + 2) ^ 2 < (Real.sqrt (4 + 2 * (n : ℝ))) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (4 + 2 * (n : ℝ))]
          _ = 4 + 2 * (n : ℝ) := Real.sq_sqrt hnn
      have heven : n % 2 = 0 := by
        by_contra h
        exact hodd ⟨n / 2, by omega⟩
      have hrel : 2 * ((n - 1) / 2) + 2 = n := by omega
      have hdiff : (n + 2) / 2 - (n - 1) / 2 = 2 := by omega
      rw [hdiff]
      have hnat : (2 * m + 2) ^ 2 < 4 + 2 * n := by exact_mod_cast hsq
      have h1 : 2 + (m - 1) = m + 1 := by omega
      rw [h1]
      set l := (n - 1) / 2
      have h4 : 4 * (m * (m + 1) + m) < 4 * (l + 1) := by nlinarith
      omega

/-! ### Exact values of `F(n)` for `1 ≤ n ≤ 12` (Table 1, `main.tex:743-766`) -/

/-- Exact values of `F(n)` for `1 ≤ n ≤ 12`, matching Table 1 (`main.tex:749-760`). -/
theorem F_table_values :
    F 1 = 1 ∧ F 2 = 2 ∧ F 3 = 3 ∧ F 4 = 6 ∧ F 5 = 12 ∧ F 6 = 24 ∧
    F 7 = 72 ∧ F 8 = 180 ∧ F 9 = 480 ∧ F 10 = 1440 ∧ F 11 = 3600 ∧ F 12 = 12600 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### Theorem 3: Exact State Complexity of 2PerFA to 1PerFA (`main.tex:681-709`) -/

/-- Lower-bound half of Theorem 3 (`main.tex:681-709`): for every `n ≥ 1`, there exists an
`n`-state 2PerFA (over `Fin 4`) such that every 1DFA (and in particular every 1PerFA) recognizing
its language must have at least `F(n)` states. -/
theorem state_complexity_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ k l : ℕ, k + l = n ∧ ∃ A : SweepingPermAutomaton (Fin 4) (Fin k) (Fin l),
      ∀ {S : Type*} [Fintype S] (D : DFA (Fin 4) S),
        D.accepts = A.accepts → F n ≤ Fintype.card S := by
  by_cases h8 : 8 ≤ n
  · obtain ⟨hv, hlt, _, hmpos, hmle, hGeq⟩ := F_maximum_lemma h8
    obtain ⟨A, _, hLB⟩ := lower_bound_theorem hlt hmle hmpos
    refine ⟨kOpt n, lOpt n, kOpt_add_lOpt hn, A, fun D hD ↦ ?_⟩
    rw [← hGeq]
    exact hLB D hD
  · interval_cases n
    · refine ⟨1, 0, rfl, cyclicWitnessAutomaton 1 (by omega), fun D hD ↦ ?_⟩
      rw [F_table_values.1]
      exact cyclicWitnessAutomaton_lower_bound (by omega) D hD
    · refine ⟨2, 0, rfl, cyclicWitnessAutomaton 2 (by omega), fun D hD ↦ ?_⟩
      rw [F_table_values.2.1]
      exact cyclicWitnessAutomaton_lower_bound (by omega) D hD
    · refine ⟨3, 0, rfl, cyclicWitnessAutomaton 3 (by omega), fun D hD ↦ ?_⟩
      rw [F_table_values.2.2.1]
      exact cyclicWitnessAutomaton_lower_bound (by omega) D hD
    · refine ⟨3, 1, rfl, witnessN4, fun D hD ↦ ?_⟩
      rw [F_table_values.2.2.2.1]
      exact witnessN4_lower_bound D hD
    · obtain ⟨A, _, hLB⟩ := lower_bound_theorem (k := 3) (l := 2) (m := 1)
        (by omega) (by omega) (by omega)
      refine ⟨3, 2, rfl, A, fun D hD ↦ ?_⟩
      have hF5 : F 5 = G 3 2 1 := by decide
      rw [hF5]
      exact hLB D hD
    · obtain ⟨A, _, hLB⟩ := lower_bound_theorem (k := 4) (l := 2) (m := 1)
        (by omega) (by omega) (by omega)
      refine ⟨4, 2, rfl, A, fun D hD ↦ ?_⟩
      have hF6 : F 6 = G 4 2 1 := by decide
      rw [hF6]
      exact hLB D hD
    · obtain ⟨A, _, hLB⟩ := lower_bound_theorem (k := 4) (l := 3) (m := 1)
        (by omega) (by omega) (by omega)
      refine ⟨4, 3, rfl, A, fun D hD ↦ ?_⟩
      have hF7 : F 7 = G 4 3 1 := by decide
      rw [hF7]
      exact hLB D hD

/-- Theorem 3 (`main.tex:681-686`): let `n ≥ 1`.
1. For every `n`-state 2PerFA there exists a 1PerFA with `F(n)` states recognizing the same
   language.
2. In the worst case `F(n)` states are necessary: there exists an `n`-state 2PerFA such that every
   1DFA (and hence every 1PerFA) recognizing the same language has at least `F(n)` states. -/
theorem state_complexity_theorem.{u, v, w, s} {n : ℕ} (hn : 1 ≤ n) :
    (∀ {α : Type u} {QPlus : Type v} {QMinus : Type w} [Fintype QPlus] [Fintype QMinus]
      (A : SweepingPermAutomaton α QPlus QMinus),
      Fintype.card QPlus + Fintype.card QMinus = n →
      ∃ M : DFA α (Fin (F n)), IsPermDFA M ∧ M.accepts = A.accepts) ∧
    (∃ k l : ℕ, k + l = n ∧ ∃ A : SweepingPermAutomaton (Fin 4) (Fin k) (Fin l),
      ∀ {S : Type s} [Fintype S] (D : DFA (Fin 4) S),
        D.accepts = A.accepts → F n ≤ Fintype.card S) := by
  refine ⟨fun A hcard ↦ upper_bound_corollary A hcard, ?_⟩
  obtain ⟨k, l, hkl, A, hLB⟩ := state_complexity_lower_bound hn
  exact ⟨k, l, hkl, A, fun D hD ↦ hLB D hD⟩

end Papers.arxiv_2309_08723
