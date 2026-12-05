module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter A. Kehowski, "Fibonacci Cycles and
   Fixed Points", arXiv:2310.04439 (v1), https://arxiv.org/abs/2310.04439. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2310_04439.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fundamental Fibonacci Cycles of Type I and Type II

This module formalizes Sections 1.1, 4, and 5 of `arXiv:2310.04439v1` under standard Lean axioms:

* Type I Fibonacci identity (`thm:fibplus`, `e:fibplus`), index-pair space `PairsPlus`,
  bijective pair map `psiPlus`, base-`F_{N+1}` evaluation `PsiPlus`, orbit theorem
  (`thm:psiplus`), dichotomy corollary, general correspondence (`thm:fullfibplus`), fundamental
  cycle theorem (`thm:fibpluscycle`), and Introductory Example 1 (`N = 11`, `b = F_{12} = 144`).
* Type II Fibonacci identity (`thm:fibminus`, `e:fibminus`), positive index-pair space
  `PairsMinus`, bijective pair map `psiMinus`, base-`F_{N-1}` evaluation `PsiMinus`, orbit
  theorem (`thm:psiminus`), dichotomy corollary (`cor:psiminus`), general correspondence
  (`thm:fullfibminus`), fundamental cycle theorem (`thm:fibminuscycle`, distinguishing the `n = 2`
  fixed point from genuine cycles of length at least `2` for `3 ≤ n`), and Introductory Example 2
  (`N = 13`, `b = F_{12} = 144`).

## Main declarations

* `thm_fibplus`: Type I Fibonacci sum-of-squares identity (`e:fibplus`).
* `PairsPlus`, `psiPlus`, `psiPlus_bijective`, `PsiPlus`, `PsiPlus_injective`,
  `sumSqDigits_PsiPlus`: Type I index-pair dynamics and semiconjugacy (`eqn:psiplus`).
* `thm_psiplus`, `cor_psiplus`, `thm_fullfibplus_cycleWithTerminal`, `thm_fibpluscycle`,
  `example_fibpluscycle_11`: Type I cycle theorems and `N = 11` worked cycle.
* `thm_fibminus`: Type II Fibonacci sum-of-squares identity (`e:fibminus`).
* `PairsMinus`, `psiMinus`, `psiMinus_bijective`, `PsiMinus`, `PsiMinus_injOn`,
  `sumSqDigits_PsiMinus`: Type II index-pair dynamics and semiconjugacy (`eqn:psiminus`).
* `thm_psiminus`, `cor_psiminus`, `thm_fullfibminus_cycleWithTerminal`, `thm_fibminuscycle`,
  `fibminuscycle_two_fixedPt`, `example_fibminuscycle_13`: Type II cycle theorems and `N = 13`
  worked cycle.

## Source correspondence

Corresponds to Section 1.1 (`tab:fibcycle-example-type-I`), Section 4 (`s:fibonacci-i`, lines
270–376), and Section 5 (`s:fibonacci-ii`, lines 377–493) of `arXiv:2310.04439v1`.
-/

namespace Papers.arxiv_2310_04439

public section

/-! ### Auxiliary parity and Fibonacci identity helpers -/

/-- `2n - 1` is odd for `1 ≤ n`. -/
theorem odd_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) : Odd (2 * n - 1) :=
  ⟨n - 1, by omega⟩

/-- `2n + 1` is odd for every `n`. -/
theorem odd_two_mul_add_one (n : ℕ) : Odd (2 * n + 1) :=
  ⟨n, rfl⟩

private theorem even_of_add_odd_eq_odd {r s N : ℕ} (hrs : r + s = N) (hs : Odd s) (hN : Odd N) :
    Even r := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := hN
  exact ⟨b - a, by omega⟩

private theorem fibplus_identity_of_le {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ 2 * n - 1) :
    Nat.fib (2 * n - 1 - i) ^ 2 + Nat.fib i ^ 2 =
      Nat.fib (2 * n - 1 - (2 * min i (2 * n - 1 - i) + 1)) * Nat.fib (2 * n) +
        Nat.fib (2 * min i (2 * n - 1 - i) + 1) := by
  set N := 2 * n - 1
  set j := min i (N - i)
  have hj_le : j ≤ n - 1 := by omega
  have hswap : Nat.fib (N - i) ^ 2 + Nat.fib i ^ 2 = Nat.fib (N - j) ^ 2 + Nat.fib j ^ 2 := by
    by_cases hle : i ≤ N - i
    · have hj : j = i := min_eq_left hle
      rw [hj]
    · have hj : j = N - i := min_eq_right (by omega)
      have hNj : N - j = i := by omega
      rw [hNj, hj, add_comm]
  have hcat := fib_catalan (n := N - j) (r := j + 1) (by omega)
  have hadd : N - j + (j + 1) = 2 * n := by omega
  have hsub : N - j - (j + 1) = 2 * (n - 1 - j) := by omega
  have hev : (-1 : ℤ) ^ (2 * (n - 1 - j)) = 1 := by simp [pow_mul]
  rw [hadd, hsub, hev, one_mul] at hcat
  have hluc : (Nat.fib (2 * j + 1) : ℤ) = (Nat.fib (j + 1) : ℤ) ^ 2 + (Nat.fib j : ℤ) ^ 2 := by
    exact_mod_cast fib_lucas j
  have hsub' : N - (2 * j + 1) = 2 * (n - 1 - j) := by omega
  rw [hswap, hsub']
  zify
  linear_combination hcat - hluc

/-- **Theorem `thm:fibplus` (`e:fibplus`, Section 4)**: For `N = 2n - 1` (`1 ≤ n`) and
`0 ≤ i ≤ n - 1` with `j = min i (N - i)`,
`F_{N - i}^2 + F_i^2 = F_{N - (2j + 1)} F_{N + 1} + F_{2j + 1}`. -/
theorem thm_fibplus {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n - 1) :
    let N := 2 * n - 1
    let j := min i (N - i)
    Nat.fib (N - i) ^ 2 + Nat.fib i ^ 2 =
      Nat.fib (N - (2 * j + 1)) * Nat.fib (N + 1) + Nat.fib (2 * j + 1) := by
  dsimp only
  have h := fibplus_identity_of_le hn (show i ≤ 2 * n - 1 by omega)
  rwa [show 2 * n - 1 + 1 = 2 * n by omega]

/-! ### Type I index-pair dynamics (`PairsPlus`, `psiPlus`, `PsiPlus`) -/

/-- The set `𝒫_+(N)` of pairs `(r, s)` of natural numbers with `r + s = N` and `s` odd
(Section 4, line 311). -/
@[ext]
structure PairsPlus (N : ℕ) where
  /-- First index `r`. -/
  fst : ℕ
  /-- Second index `s`. -/
  snd : ℕ
  /-- Index sum `r + s = N`. -/
  sum_eq : fst + snd = N
  /-- Parity condition `Odd s`. -/
  odd_snd : Odd snd

/-- Explicit bijection `𝒫_+(2n - 1) ≃ Fin n` for `1 ≤ n`. -/
def pairsPlusEquivFin {n : ℕ} (hn : 1 ≤ n) : PairsPlus (2 * n - 1) ≃ Fin n where
  toFun z := ⟨z.snd / 2, by
    obtain ⟨k, hk⟩ := z.odd_snd
    have := z.sum_eq
    omega⟩
  invFun k := ⟨2 * n - 1 - (2 * k.1 + 1), 2 * k.1 + 1, by omega, ⟨k.1, rfl⟩⟩
  left_inv z := by
    ext <;> dsimp <;> obtain ⟨k, hk⟩ := z.odd_snd <;> have := z.sum_eq <;> omega
  right_inv k := by
    ext
    dsimp
    omega

noncomputable instance instFintypePairsPlus (N : ℕ) : Fintype (PairsPlus N) :=
  Fintype.ofInjective
    (fun z : PairsPlus N ↦
      ((⟨z.fst, by have := z.sum_eq; omega⟩ : Fin (N + 1)),
       (⟨z.snd, by have := z.sum_eq; omega⟩ : Fin (N + 1))))
    (fun z₁ z₂ h ↦ by
      have h1 : z₁.fst = z₂.fst := congrArg Fin.val (Prod.mk.inj h).1
      have h2 : z₁.snd = z₂.snd := congrArg Fin.val (Prod.mk.inj h).2
      exact PairsPlus.ext h1 h2)

/-- Cardinality `|𝒫_+(2n - 1)| = n` for `1 ≤ n` (Section 4, line 311). -/
theorem card_pairsPlus {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (PairsPlus (2 * n - 1)) = n := by
  rw [Fintype.card_congr (pairsPlusEquivFin hn), Fintype.card_fin]

/-- The Type I index-pair map `ψ_+([r, s]) = [N - (2t + 1), 2t + 1]` where `t = min r s`
(Section 4, line 313). -/
def psiPlus {N : ℕ} (hN : Odd N) (z : PairsPlus N) : PairsPlus N :=
  let t := min z.fst z.snd
  ⟨N - (2 * t + 1), 2 * t + 1, by
    have hsum := z.sum_eq
    obtain ⟨k, hk⟩ := hN
    omega, ⟨t, rfl⟩⟩

@[simp]
theorem psiPlus_fst {N : ℕ} (hN : Odd N) (z : PairsPlus N) :
    (psiPlus hN z).fst = N - (2 * min z.fst z.snd + 1) := by
  dsimp only [psiPlus]

@[simp]
theorem psiPlus_snd {N : ℕ} (hN : Odd N) (z : PairsPlus N) :
    (psiPlus hN z).snd = 2 * min z.fst z.snd + 1 := by
  dsimp only [psiPlus]

/-- Explicit inverse of `ψ_+` on `𝒫_+(N)` (Section 4, proof of `thm:psiplus`, line 326). -/
def psiPlusInv {N : ℕ} (hN : Odd N) (z : PairsPlus N) : PairsPlus N :=
  if ht : Odd (z.snd / 2) then
    ⟨N - z.snd / 2, z.snd / 2, by
      obtain ⟨k, hk⟩ := z.odd_snd
      have hsum := z.sum_eq
      omega, ht⟩
  else
    ⟨z.snd / 2, N - z.snd / 2, by
      obtain ⟨k, hk⟩ := z.odd_snd
      have hsum := z.sum_eq
      omega, by
      obtain ⟨k, hk⟩ := z.odd_snd
      have hsum := z.sum_eq
      obtain ⟨m, hm⟩ := hN
      obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp ht
      exact ⟨m - j, by omega⟩⟩

theorem psiPlus_leftInverse {N : ℕ} (hN : Odd N) :
    Function.LeftInverse (psiPlusInv hN) (psiPlus hN) := by
  intro z
  have hev : Even z.fst := even_of_add_odd_eq_odd z.sum_eq z.odd_snd hN
  have hsum := z.sum_eq
  dsimp only [psiPlusInv, psiPlus]
  have hdiv : (2 * min z.fst z.snd + 1) / 2 = min z.fst z.snd := by omega
  simp only [hdiv]
  split_ifs with hodd
  · ext
    · dsimp
      obtain ⟨a, ha⟩ := hev
      obtain ⟨b, hb⟩ := hodd
      have hmin : min z.fst z.snd = z.snd := by omega
      omega
    · dsimp
      obtain ⟨a, ha⟩ := hev
      obtain ⟨b, hb⟩ := hodd
      omega
  · ext
    · dsimp
      obtain ⟨a, ha⟩ := hev
      have hmin : min z.fst z.snd = z.fst := by
        by_contra hlt
        have h1 : z.snd < z.fst := by omega
        rw [min_eq_right (le_of_lt h1)] at hodd
        exact hodd z.odd_snd
      omega
    · dsimp
      obtain ⟨a, ha⟩ := hev
      have hmin : min z.fst z.snd = z.fst := by
        by_contra hlt
        have h1 : z.snd < z.fst := by omega
        rw [min_eq_right (le_of_lt h1)] at hodd
        exact hodd z.odd_snd
      omega

theorem psiPlus_rightInverse {N : ℕ} (hN : Odd N) :
    Function.RightInverse (psiPlusInv hN) (psiPlus hN) := by
  intro z
  obtain ⟨k, hk⟩ := z.odd_snd
  have hsum := z.sum_eq
  dsimp only [psiPlusInv, psiPlus]
  have hdiv : z.snd / 2 = k := by omega
  simp only [hdiv]
  split_ifs <;> ext <;> dsimp <;> omega

/-- `ψ_+` is a bijection on `𝒫_+(N)` for every odd `N`. -/
theorem psiPlus_bijective {N : ℕ} (hN : Odd N) :
    Function.Bijective (psiPlus hN) :=
  ⟨(psiPlus_leftInverse hN).injective, (psiPlus_rightInverse hN).surjective⟩

/-- Evaluation map `Ψ_+([r, s]) = F_r · F_{N + 1} + F_s` in base `b = F_{N + 1}`
(Section 4, line 315). -/
def PsiPlus {N : ℕ} (z : PairsPlus N) : ℕ :=
  Nat.fib z.fst * Nat.fib (N + 1) + Nat.fib z.snd

theorem PsiPlus_def {N : ℕ} (z : PairsPlus N) :
    PsiPlus z = Nat.fib z.fst * Nat.fib (N + 1) + Nat.fib z.snd := by
  dsimp only [PsiPlus]

/-- `Ψ_+` is injective on `𝒫_+(2n - 1)` for `2 ≤ n`. -/
theorem PsiPlus_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (PsiPlus (N := 2 * n - 1)) := by
  set N := 2 * n - 1
  have hN : Odd N := odd_two_mul_sub_one (by omega)
  intro z₁ z₂ h
  have hs₁ : Nat.fib z₁.snd < Nat.fib (N + 1) :=
    fib_lt_fib_of_lt_of_three_le (by have := z₁.sum_eq; omega) (by omega)
  have hs₂ : Nat.fib z₂.snd < Nat.fib (N + 1) :=
    fib_lt_fib_of_lt_of_three_le (by have := z₂.sum_eq; omega) (by omega)
  have hfib1 : Nat.fib z₁.fst = Nat.fib z₂.fst := by
    have heq : Nat.fib z₁.fst * Nat.fib (N + 1) + Nat.fib z₁.snd =
        Nat.fib z₂.fst * Nat.fib (N + 1) + Nat.fib z₂.snd := h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : Nat.fib z₁.fst + 1 ≤ Nat.fib z₂.fst := hlt
      nlinarith
    · have : Nat.fib z₂.fst + 1 ≤ Nat.fib z₁.fst := hgt
      nlinarith
  have hev₁ : z₁.fst ≠ 1 := by
    obtain ⟨a, ha⟩ := even_of_add_odd_eq_odd z₁.sum_eq z₁.odd_snd hN
    omega
  have hev₂ : z₂.fst ≠ 1 := by
    obtain ⟨a, ha⟩ := even_of_add_odd_eq_odd z₂.sum_eq z₂.odd_snd hN
    omega
  have hr_eq : z₁.fst = z₂.fst := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (fib_lt_fib_of_lt_of_ne_one hlt (by omega) hev₁) hfib1
    · exact ne_of_gt (fib_lt_fib_of_lt_of_ne_one hgt (by omega) hev₂) hfib1
  ext
  · exact hr_eq
  · have := z₁.sum_eq; have := z₂.sum_eq; omega

/-- **Semiconjugacy `eqn:psiplus` (Section 4, line 316)**: For `N = 2n - 1` (`2 ≤ n`),
`S_{F_{N+1}}(Ψ_+(z)) = Ψ_+(ψ_+(z))`. -/
theorem sumSqDigits_PsiPlus {n : ℕ} (hn : 2 ≤ n) (z : PairsPlus (2 * n - 1)) :
    sumSqDigits (Nat.fib (2 * n - 1 + 1)) (PsiPlus z) =
      PsiPlus (psiPlus (odd_two_mul_sub_one (by omega)) z) := by
  have hb : 2 ≤ Nat.fib (2 * n - 1 + 1) := by
    calc 2 ≤ Nat.fib 4 := by decide
    _ ≤ Nat.fib (2 * n - 1 + 1) := Nat.fib_mono (by omega)
  have hr : Nat.fib z.fst < Nat.fib (2 * n - 1 + 1) :=
    fib_lt_fib_of_lt_of_three_le (by have := z.sum_eq; omega) (by omega)
  have hs : Nat.fib z.snd < Nat.fib (2 * n - 1 + 1) :=
    fib_lt_fib_of_lt_of_three_le (by have := z.sum_eq; omega) (by omega)
  rw [PsiPlus_def, sumSqDigits_two_digits hb hr hs]
  have hsum := z.sum_eq
  have hsub : z.fst = 2 * n - 1 - z.snd := by omega
  have hmin : min z.snd (2 * n - 1 - z.snd) = min z.fst z.snd := by
    rw [min_comm]; congr 1; omega
  have hid := fibplus_identity_of_le (show 1 ≤ n by omega) (show z.snd ≤ 2 * n - 1 by omega)
  rw [hmin] at hid
  rw [PsiPlus_def, psiPlus_fst, psiPlus_snd]
  have hN1 : 2 * n - 1 + 1 = 2 * n := by omega
  rw [hN1]
  conv_lhs => rw [hsub]
  exact hid

/-! ### Type I orbit and fundamental cycle theorems (`thm:psiplus`–`thm:fibpluscycle`) -/

/-- Initial element `[0, N]` of the fundamental Type I `ψ_+`-orbit (`N = 2n - 1`, `1 ≤ n`). -/
def initPlus (n : ℕ) (hn : 1 ≤ n) : PairsPlus (2 * n - 1) :=
  ⟨0, 2 * n - 1, by omega, odd_two_mul_sub_one hn⟩

/-- Terminal element `[n, n - 1]` (`n` even) or `[n - 1, n]` (`n` odd) of the fundamental
Type I `ψ_+`-orbit (`N = 2n - 1`, `1 ≤ n`). -/
def termPlus (n : ℕ) (_hn : 1 ≤ n) : PairsPlus (2 * n - 1) :=
  ⟨if Even n then n else n - 1, if Even n then n - 1 else n, by
    split_ifs <;> omega, by
    split_ifs with hev
    · obtain ⟨k, hk⟩ := hev
      exact ⟨k - 1, by omega⟩
    · by_contra hodd
      exact hev (Nat.not_odd_iff_even.mp hodd)⟩

/-- Base case `n = 1` of **Theorem `thm:psiplus`**: `[0, 1]` is a fixed point of `ψ_+`. -/
theorem thm_psiplus_one :
    Function.IsFixedPt (psiPlus (odd_two_mul_sub_one le_rfl)) (initPlus 1 le_rfl) := by
  ext <;> decide

/-- **Theorem `thm:psiplus` (Section 4, line 321)**: For `N = 2n - 1` and `2 ≤ n`, the iterates
of `ψ_+` on `[0, N]` form a cycle of length at least `2` with initial element `[0, N]` and
terminal element `[n, n - 1]` (`n` even) or `[n - 1, n]` (`n` odd). -/
theorem thm_psiplus {n : ℕ} (hn : 2 ≤ n) :
    IsCycleWithTerminal (psiPlus (odd_two_mul_sub_one (by omega)))
      (initPlus n (by omega)) (termPlus n (by omega)) := by
  have hN := odd_two_mul_sub_one (show 1 ≤ n by omega)
  refine isCycleWithTerminal_of_bijective (psiPlus_bijective hN) ?_ ?_
  · intro hfix
    have h0 := congrArg PairsPlus.fst hfix
    dsimp [psiPlus, initPlus] at h0
    omega
  · ext
    · dsimp [psiPlus, termPlus, initPlus]
      split_ifs <;> omega
    · dsimp [psiPlus, termPlus, initPlus]
      split_ifs <;> omega

/-- **Corollary (Section 4, line 359)**: Every element of `𝒫_+(2n - 1)` (`1 ≤ n`) is either a
fixed point or lies in a cycle of `ψ_+`. -/
theorem cor_psiplus {n : ℕ} (hn : 1 ≤ n) (z : PairsPlus (2 * n - 1)) :
    Function.IsFixedPt (psiPlus (odd_two_mul_sub_one hn)) z ∨
      IsCycle (psiPlus (odd_two_mul_sub_one hn)) z := by
  set hN := odd_two_mul_sub_one hn
  rcases eq_or_ne (psiPlus hN z) z with hfix | hne
  · exact Or.inl hfix
  · right
    rw [isCycle_iff]
    have hmem : z ∈ Function.periodicPts (psiPlus hN) :=
      (psiPlus_bijective hN).injective.mem_periodicPts z
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hmem
    have hne1 : Function.minimalPeriod (psiPlus hN) z ≠ 1 := fun h1 ↦
      hne (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    omega

/-- **Theorem `thm:fullfibplus` (fixed points, Section 4, line 369)**: Fixed points of `ψ_+`
map under `Ψ_+` to fixed points of `S_{F_{N+1}}`. -/
theorem thm_fullfibplus_fixedPt {n : ℕ} (hn : 2 ≤ n) {z : PairsPlus (2 * n - 1)}
    (hz : Function.IsFixedPt (psiPlus (odd_two_mul_sub_one (by omega))) z) :
    Function.IsFixedPt (sumSqDigits (Nat.fib (2 * n - 1 + 1))) (PsiPlus z) := by
  dsimp [Function.IsFixedPt] at hz ⊢
  rw [sumSqDigits_PsiPlus hn z, hz]

/-- **Theorem `thm:fullfibplus` (cycles, Section 4, line 369)**: Cycles of `ψ_+` map under `Ψ_+`
to cycles of `S_{F_{N+1}}`. -/
theorem thm_fullfibplus_cycle {n : ℕ} (hn : 2 ≤ n) {z : PairsPlus (2 * n - 1)}
    (hz : IsCycle (psiPlus (odd_two_mul_sub_one (by omega))) z) :
    IsCycle (sumSqDigits (Nat.fib (2 * n - 1 + 1))) (PsiPlus z) :=
  hz.map_of_semiconj_inj (PsiPlus_injective hn) (fun w ↦ (sumSqDigits_PsiPlus hn w).symm)

/-- **Theorem `thm:fullfibplus` (cycles with terminal element, Section 4, line 369)**: Cycles
of `ψ_+` with specified terminal element map under `Ψ_+` to cycles of `S_{F_{N+1}}`. -/
theorem thm_fullfibplus_cycleWithTerminal {n : ℕ} (hn : 2 ≤ n)
    {a z : PairsPlus (2 * n - 1)}
    (hz : IsCycleWithTerminal (psiPlus (odd_two_mul_sub_one (by omega))) a z) :
    IsCycleWithTerminal (sumSqDigits (Nat.fib (2 * n - 1 + 1))) (PsiPlus a) (PsiPlus z) :=
  hz.map_of_semiconj_inj (PsiPlus_injective hn) (fun w ↦ (sumSqDigits_PsiPlus hn w).symm)

/-- **Theorem `thm:fibpluscycle` (Section 4, line 373)**: For `N = 2n - 1` and `2 ≤ n`, the
iterates of `S_b` (`b = F_{N + 1}`) on `F_0.F_N|_b` form a cycle with initial element
`F_0.F_N|_b` and terminal element `F_n.F_{n - 1}|_b` (`n` even) or `F_{n - 1}.F_n|_b`
(`n` odd). -/
theorem thm_fibpluscycle {n : ℕ} (hn : 2 ≤ n) :
    let N := 2 * n - 1
    IsCycleWithTerminal (sumSqDigits (Nat.fib (N + 1)))
      (Nat.fib 0 * Nat.fib (N + 1) + Nat.fib N)
      (if Even n then
        Nat.fib n * Nat.fib (N + 1) + Nat.fib (n - 1)
      else
        Nat.fib (n - 1) * Nat.fib (N + 1) + Nat.fib n) := by
  have hcyc := thm_fullfibplus_cycleWithTerminal hn (thm_psiplus hn)
  have hterm : PsiPlus (termPlus n (by omega)) =
      if Even n then
        Nat.fib n * Nat.fib (2 * n - 1 + 1) + Nat.fib (n - 1)
      else
        Nat.fib (n - 1) * Nat.fib (2 * n - 1 + 1) + Nat.fib n := by
    dsimp only [PsiPlus, termPlus]
    split_ifs <;> rfl
  rw [hterm] at hcyc
  exact hcyc

/-- **Introductory Example 1 (`tab:fibcycle-example-type-I`, Section 1.1, lines 65–86)**:
Step-by-step evaluation of the `6`-cycle `[89, 7921, 3026, 445, 178, 1157]` of `S_{144}` starting
at `F_{11} = 89` in base `b = F_{12} = 144`. -/
theorem example_fibpluscycle_11_steps :
    sumSqDigits 144 89 = 7921 ∧
    sumSqDigits 144 7921 = 3026 ∧
    sumSqDigits 144 3026 = 445 ∧
    sumSqDigits 144 445 = 178 ∧
    sumSqDigits 144 178 = 1157 ∧
    sumSqDigits 144 1157 = 89 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sumSqDigits_of_lt (by omega)]; norm_num
  · rw [show (7921 : ℕ) = 55 * 144 + 1 by norm_num,
      sumSqDigits_two_digits (by omega) (by omega) (by omega)]; norm_num
  · rw [show (3026 : ℕ) = 21 * 144 + 2 by norm_num,
      sumSqDigits_two_digits (by omega) (by omega) (by omega)]; norm_num
  · rw [show (445 : ℕ) = 3 * 144 + 13 by norm_num,
      sumSqDigits_two_digits (by omega) (by omega) (by omega)]; norm_num
  · rw [show (178 : ℕ) = 1 * 144 + 34 by norm_num,
      sumSqDigits_two_digits (by omega) (by omega) (by omega)]; norm_num
  · rw [show (1157 : ℕ) = 8 * 144 + 5 by norm_num,
      sumSqDigits_two_digits (by omega) (by omega) (by omega)]; norm_num

/-- **Introductory Example 1 (cycle certificate, Section 1.1)**: `89` generates a cycle of
`S_{144}` with terminal element `1157`. -/
theorem example_fibpluscycle_11 :
    IsCycleWithTerminal (sumSqDigits 144) 89 1157 := by
  have h := thm_fibpluscycle (n := 6) (by omega)
  have h11 : Nat.fib 11 = 89 := by decide
  have h12 : Nat.fib 12 = 144 := by decide
  have h6 : Nat.fib 6 = 8 := by decide
  have h5 : Nat.fib 5 = 5 := by decide
  have hev : Even 6 := ⟨3, rfl⟩
  simpa [h11, h12, h6, h5, hev] using h

/-! ### Type II Fibonacci identity (`thm:fibminus`) -/

private theorem fibminus_identity_of_pos_lt {n i : ℕ} (_hn : 1 ≤ n) (hi0 : 1 ≤ i)
    (hiN : i < 2 * n + 1) :
    Nat.fib (2 * n + 1 - i) ^ 2 + Nat.fib i ^ 2 =
      Nat.fib (2 * n + 1 - (2 * min i (2 * n + 1 - i) - 1)) * Nat.fib (2 * n) +
        Nat.fib (2 * min i (2 * n + 1 - i) - 1) := by
  set N := 2 * n + 1
  set j := min i (N - i)
  have hj1 : 1 ≤ j := by omega
  have hjn : j ≤ n := by omega
  have hswap : Nat.fib (N - i) ^ 2 + Nat.fib i ^ 2 = Nat.fib (N - j) ^ 2 + Nat.fib j ^ 2 := by
    by_cases hle : i ≤ N - i
    · have hj : j = i := min_eq_left hle
      rw [hj]
    · have hj : j = N - i := min_eq_right (by omega)
      have hNj : N - j = i := by omega
      rw [hNj, hj, add_comm]
  have hcat := fib_catalan (n := N - j) (r := j - 1) (by omega)
  have hadd : N - j + (j - 1) = 2 * n := by omega
  have hsub : N - j - (j - 1) = 2 * (n + 1 - j) := by omega
  have hev : (-1 : ℤ) ^ (2 * (n + 1 - j)) = 1 := by simp [pow_mul]
  rw [hadd, hsub, hev, one_mul] at hcat
  have hluc_nat := fib_lucas (j - 1)
  have h2j : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
  have hj_succ : j - 1 + 1 = j := by omega
  rw [h2j, hj_succ] at hluc_nat
  have hluc : (Nat.fib (2 * j - 1) : ℤ) = (Nat.fib j : ℤ) ^ 2 + (Nat.fib (j - 1) : ℤ) ^ 2 := by
    exact_mod_cast hluc_nat
  have hsub' : N - (2 * j - 1) = 2 * (n + 1 - j) := by omega
  rw [hswap, hsub']
  zify
  linear_combination hcat - hluc

/-- **Theorem `thm:fibminus` (`e:fibminus`, Section 5)**: For `N = 2n + 1` (`1 ≤ n`) and
`1 ≤ i ≤ n + 1` with `j = min i (N - i)`,
`F_{N - i}^2 + F_i^2 = F_{N - (2j - 1)} F_{N - 1} + F_{2j - 1}`. -/
theorem thm_fibminus {n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) :
    let N := 2 * n + 1
    let j := min i (N - i)
    Nat.fib (N - i) ^ 2 + Nat.fib i ^ 2 =
      Nat.fib (N - (2 * j - 1)) * Nat.fib (N - 1) + Nat.fib (2 * j - 1) := by
  dsimp only
  have h := fibminus_identity_of_pos_lt hn hi1 (show i < 2 * n + 1 by omega)
  rwa [show 2 * n + 1 - 1 = 2 * n by omega]

/-! ### Type II index-pair dynamics (`PairsMinus`, `psiMinus`, `PsiMinus`) -/

/-- The set `𝒫_-(N)` of positive pairs `(r, s)` with `0 < r`, `r + s = N`, and `s` odd
(Section 5, line 420; positivity `0 < r` excludes `[0, N]` so `1 ≤ min r s` and
`|𝒫_-(2n + 1)| = n`). -/
@[ext]
structure PairsMinus (N : ℕ) where
  /-- First index `r`. -/
  fst : ℕ
  /-- Second index `s`. -/
  snd : ℕ
  /-- Positivity `0 < r`. -/
  pos_fst : 0 < fst
  /-- Index sum `r + s = N`. -/
  sum_eq : fst + snd = N
  /-- Parity condition `Odd s`. -/
  odd_snd : Odd snd

/-- Explicit bijection `𝒫_-(2n + 1) ≃ Fin n` for `1 ≤ n`. -/
def pairsMinusEquivFin {n : ℕ} (_hn : 1 ≤ n) : PairsMinus (2 * n + 1) ≃ Fin n where
  toFun z := ⟨z.snd / 2, by
    obtain ⟨k, hk⟩ := z.odd_snd
    have := z.pos_fst
    have := z.sum_eq
    omega⟩
  invFun k := ⟨2 * n + 1 - (2 * k.1 + 1), 2 * k.1 + 1, by omega, by omega, ⟨k.1, rfl⟩⟩
  left_inv z := by
    ext <;> dsimp <;> obtain ⟨k, hk⟩ := z.odd_snd <;> have := z.sum_eq <;> omega
  right_inv k := by
    ext
    dsimp
    omega

noncomputable instance instFintypePairsMinus (N : ℕ) : Fintype (PairsMinus N) :=
  Fintype.ofInjective
    (fun z : PairsMinus N ↦
      ((⟨z.fst, by have := z.sum_eq; omega⟩ : Fin (N + 1)),
       (⟨z.snd, by have := z.sum_eq; omega⟩ : Fin (N + 1))))
    (fun z₁ z₂ h ↦ by
      have h1 : z₁.fst = z₂.fst := congrArg Fin.val (Prod.mk.inj h).1
      have h2 : z₁.snd = z₂.snd := congrArg Fin.val (Prod.mk.inj h).2
      exact PairsMinus.ext h1 h2)

/-- Cardinality `|𝒫_-(2n + 1)| = n` for `1 ≤ n` (Section 5, line 420). -/
theorem card_pairsMinus {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (PairsMinus (2 * n + 1)) = n := by
  rw [Fintype.card_congr (pairsMinusEquivFin hn), Fintype.card_fin]

/-- The Type II index-pair map `ψ_-([r, s]) = [N - (2t - 1), 2t - 1]` where `t = min r s`
(Section 5, line 422). -/
def psiMinus {N : ℕ} (hN : Odd N) (z : PairsMinus N) : PairsMinus N :=
  let t := min z.fst z.snd
  ⟨N - (2 * t - 1), 2 * t - 1, by
    have hr := z.pos_fst
    have hsum := z.sum_eq
    obtain ⟨a, ha⟩ := z.odd_snd
    obtain ⟨b, hb⟩ := hN
    omega, by
    have hr := z.pos_fst
    have hsum := z.sum_eq
    obtain ⟨a, ha⟩ := z.odd_snd
    obtain ⟨b, hb⟩ := hN
    omega, ⟨t - 1, by
    have hr := z.pos_fst
    obtain ⟨a, ha⟩ := z.odd_snd
    omega⟩⟩

@[simp]
theorem psiMinus_fst {N : ℕ} (hN : Odd N) (z : PairsMinus N) :
    (psiMinus hN z).fst = N - (2 * min z.fst z.snd - 1) := by
  dsimp only [psiMinus]

@[simp]
theorem psiMinus_snd {N : ℕ} (hN : Odd N) (z : PairsMinus N) :
    (psiMinus hN z).snd = 2 * min z.fst z.snd - 1 := by
  dsimp only [psiMinus]

/-- Explicit inverse of `ψ_-` on `𝒫_-(N)` (Section 5, proof of `thm:psiminus`, line 435). -/
def psiMinusInv {N : ℕ} (hN : Odd N) (z : PairsMinus N) : PairsMinus N :=
  if ht : Odd (z.snd / 2 + 1) then
    ⟨N - (z.snd / 2 + 1), z.snd / 2 + 1, by
      have hr := z.pos_fst
      have hsum := z.sum_eq
      obtain ⟨k, hk⟩ := z.odd_snd
      omega, by
      have hr := z.pos_fst
      have hsum := z.sum_eq
      obtain ⟨k, hk⟩ := z.odd_snd
      omega, ht⟩
  else
    ⟨z.snd / 2 + 1, N - (z.snd / 2 + 1), by omega, by
      have hr := z.pos_fst
      have hsum := z.sum_eq
      obtain ⟨k, hk⟩ := z.odd_snd
      omega, by
      have hr := z.pos_fst
      have hsum := z.sum_eq
      obtain ⟨k, hk⟩ := z.odd_snd
      obtain ⟨m, hm⟩ := hN
      obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp ht
      exact ⟨m - j, by omega⟩⟩

theorem psiMinus_leftInverse {N : ℕ} (hN : Odd N) :
    Function.LeftInverse (psiMinusInv hN) (psiMinus hN) := by
  intro z
  have hr := z.pos_fst
  have hsum := z.sum_eq
  have hev : Even z.fst := even_of_add_odd_eq_odd hsum z.odd_snd hN
  obtain ⟨k, hk⟩ := z.odd_snd
  dsimp only [psiMinusInv, psiMinus]
  have hdiv : (2 * min z.fst z.snd - 1) / 2 + 1 = min z.fst z.snd := by omega
  simp only [hdiv]
  split_ifs with hodd
  · ext
    · dsimp
      obtain ⟨a, ha⟩ := hev
      obtain ⟨b, hb⟩ := hodd
      have hmin : min z.fst z.snd = z.snd := by omega
      omega
    · dsimp
      obtain ⟨a, ha⟩ := hev
      obtain ⟨b, hb⟩ := hodd
      omega
  · ext
    · dsimp
      obtain ⟨a, ha⟩ := hev
      have hmin : min z.fst z.snd = z.fst := by
        by_contra hlt
        have h1 : z.snd < z.fst := by omega
        rw [min_eq_right (le_of_lt h1)] at hodd
        exact hodd ⟨k, hk⟩
      omega
    · dsimp
      obtain ⟨a, ha⟩ := hev
      have hmin : min z.fst z.snd = z.fst := by
        by_contra hlt
        have h1 : z.snd < z.fst := by omega
        rw [min_eq_right (le_of_lt h1)] at hodd
        exact hodd ⟨k, hk⟩
      omega

theorem psiMinus_rightInverse {N : ℕ} (hN : Odd N) :
    Function.RightInverse (psiMinusInv hN) (psiMinus hN) := by
  intro z
  have hr := z.pos_fst
  have hsum := z.sum_eq
  obtain ⟨k, hk⟩ := z.odd_snd
  dsimp only [psiMinusInv, psiMinus]
  have hdiv : z.snd / 2 + 1 = k + 1 := by omega
  simp only [hdiv]
  split_ifs <;> ext <;> dsimp <;> omega

/-- `ψ_-` is a bijection on `𝒫_-(N)` for every odd `N`. -/
theorem psiMinus_bijective {N : ℕ} (hN : Odd N) :
    Function.Bijective (psiMinus hN) :=
  ⟨(psiMinus_leftInverse hN).injective, (psiMinus_rightInverse hN).surjective⟩

/-- Evaluation map `Ψ_-([r, s]) = F_r · F_{N - 1} + F_s` in base `b = F_{N - 1}`
(Section 5, line 424). -/
def PsiMinus {N : ℕ} (z : PairsMinus N) : ℕ :=
  Nat.fib z.fst * Nat.fib (N - 1) + Nat.fib z.snd

theorem PsiMinus_def {N : ℕ} (z : PairsMinus N) :
    PsiMinus z = Nat.fib z.fst * Nat.fib (N - 1) + Nat.fib z.snd := by
  dsimp only [PsiMinus]

private theorem pairsMinus_snd_lt_sub_one {n : ℕ} (z : PairsMinus (2 * n + 1)) :
    z.snd < 2 * n := by
  have hr := z.pos_fst
  have hsum := z.sum_eq
  obtain ⟨a, ha⟩ := even_of_add_odd_eq_odd hsum z.odd_snd (odd_two_mul_add_one n)
  omega

/-- `Ψ_-` is injective on the digit-bounded locus `{ z : PairsMinus (2 * n + 1) | z.fst < 2 * n }`
for `2 ≤ n` (excluding only the boundary fixed point `[2n, 1]`, where `F_{2n} = b`). -/
theorem PsiMinus_injOn {n : ℕ} (hn : 2 ≤ n) :
    Set.InjOn (PsiMinus (N := 2 * n + 1)) { z | z.fst < 2 * n } := by
  set N := 2 * n + 1
  intro z₁ hz₁ z₂ hz₂ h
  have hs₁ : Nat.fib z₁.snd < Nat.fib (N - 1) :=
    fib_lt_fib_of_lt_of_three_le (by have := pairsMinus_snd_lt_sub_one z₁; omega) (by omega)
  have hs₂ : Nat.fib z₂.snd < Nat.fib (N - 1) :=
    fib_lt_fib_of_lt_of_three_le (by have := pairsMinus_snd_lt_sub_one z₂; omega) (by omega)
  have hfib1 : Nat.fib z₁.fst = Nat.fib z₂.fst := by
    have heq : Nat.fib z₁.fst * Nat.fib (N - 1) + Nat.fib z₁.snd =
        Nat.fib z₂.fst * Nat.fib (N - 1) + Nat.fib z₂.snd := h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : Nat.fib z₁.fst + 1 ≤ Nat.fib z₂.fst := hlt
      nlinarith
    · have : Nat.fib z₂.fst + 1 ≤ Nat.fib z₁.fst := hgt
      nlinarith
  have hev₁ : z₁.fst ≠ 1 := by
    obtain ⟨a, ha⟩ := even_of_add_odd_eq_odd z₁.sum_eq z₁.odd_snd (odd_two_mul_add_one n)
    omega
  have hev₂ : z₂.fst ≠ 1 := by
    obtain ⟨a, ha⟩ := even_of_add_odd_eq_odd z₂.sum_eq z₂.odd_snd (odd_two_mul_add_one n)
    omega
  have hr_eq : z₁.fst = z₂.fst := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (fib_lt_fib_of_lt_of_ne_one hlt (by omega) hev₁) hfib1
    · exact ne_of_gt (fib_lt_fib_of_lt_of_ne_one hgt (by omega) hev₂) hfib1
  ext
  · exact hr_eq
  · have := z₁.sum_eq; have := z₂.sum_eq; omega

/-- **Semiconjugacy `eqn:psiminus` (Section 5, line 425)**: For `N = 2n + 1` (`2 ≤ n`) and
`z : PairsMinus N` with `z.fst < 2n` (so both `F_r` and `F_s` are base-`F_{N - 1}` digits),
`S_{F_{N - 1}}(Ψ_-(z)) = Ψ_-(ψ_-(z))`. -/
theorem sumSqDigits_PsiMinus {n : ℕ} (hn : 2 ≤ n) {z : PairsMinus (2 * n + 1)}
    (hz : z.fst < 2 * n) :
    sumSqDigits (Nat.fib (2 * n + 1 - 1)) (PsiMinus z) =
      PsiMinus (psiMinus (odd_two_mul_add_one n) z) := by
  have hN1 : 2 * n + 1 - 1 = 2 * n := by omega
  have hb : 2 ≤ Nat.fib (2 * n) := by
    calc 2 ≤ Nat.fib 4 := by decide
    _ ≤ Nat.fib (2 * n) := Nat.fib_mono (by omega)
  have hr : Nat.fib z.fst < Nat.fib (2 * n) :=
    fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
  have hs : Nat.fib z.snd < Nat.fib (2 * n) :=
    fib_lt_fib_of_lt_of_three_le (by have := pairsMinus_snd_lt_sub_one z; omega) (by omega)
  rw [PsiMinus_def, hN1, sumSqDigits_two_digits hb hr hs]
  have hpos := z.pos_fst
  have hsum := z.sum_eq
  have hsub : z.fst = 2 * n + 1 - z.snd := by omega
  have hmin : min z.snd (2 * n + 1 - z.snd) = min z.fst z.snd := by
    rw [min_comm]; congr 1; omega
  have hid := fibminus_identity_of_pos_lt (show 1 ≤ n by omega)
    (show 1 ≤ z.snd by obtain ⟨k, hk⟩ := z.odd_snd; omega)
    (show z.snd < 2 * n + 1 by omega)
  rw [hmin] at hid
  rw [PsiMinus_def, psiMinus_fst, psiMinus_snd, hN1]
  conv_lhs => rw [hsub]
  exact hid

/-- At the boundary fixed point `[2n, 1] ∈ 𝒫_-(2n + 1)` (`2 ≤ n`), the leading coefficient
`F_{2n} = b` overflows a single base-`b` digit, so `S_b(Ψ_-([2n, 1])) = 2 ≠ b^2 + 1`. -/
theorem not_sumSqDigits_PsiMinus_boundary {n : ℕ} (hn : 2 ≤ n) :
    let z : PairsMinus (2 * n + 1) := ⟨2 * n, 1, by omega, by omega, ⟨0, rfl⟩⟩
    sumSqDigits (Nat.fib (2 * n + 1 - 1)) (PsiMinus z) ≠
      PsiMinus (psiMinus (odd_two_mul_add_one n) z) := by
  dsimp only
  set b := Nat.fib (2 * n)
  have hb3 : 3 ≤ b := by
    calc 3 = Nat.fib 4 := by decide
    _ ≤ Nat.fib (2 * n) := Nat.fib_mono (by omega)
  have hfix : psiMinus (odd_two_mul_add_one n)
      ⟨2 * n, 1, by omega, by omega, ⟨0, rfl⟩⟩ =
      ⟨2 * n, 1, by omega, by omega, ⟨0, rfl⟩⟩ := by
    ext <;> dsimp [psiMinus] <;> omega
  rw [hfix, PsiMinus_def]
  have hN1 : 2 * n + 1 - 1 = 2 * n := by omega
  rw [hN1]
  dsimp only [Nat.fib_one]
  have hexp : b * b + 1 = 1 * b ^ 2 + 0 * b + 1 := by ring
  rw [hexp, sumSqDigits_three_digits (by omega) (by omega) (by omega) (by omega)]
  nlinarith

/-! ### Type II orbit and fundamental cycle theorems (`thm:psiminus`–`thm:fibminuscycle`) -/

/-- Initial element `[2, N - 2]` of the fundamental Type II `ψ_-`-orbit (`N = 2n + 1`, `1 ≤ n`). -/
def initMinus (n : ℕ) (hn : 1 ≤ n) : PairsMinus (2 * n + 1) :=
  ⟨2, 2 * n - 1, by omega, by omega, odd_two_mul_sub_one hn⟩

/-- Terminal element `[n, n + 1]` (`n` even) or `[n + 1, n]` (`n` odd) of the fundamental
Type II `ψ_-`-orbit (`N = 2n + 1`, `1 ≤ n`). -/
def termMinus (n : ℕ) (_hn : 1 ≤ n) : PairsMinus (2 * n + 1) :=
  ⟨if Even n then n else n + 1, if Even n then n + 1 else n, by
    split_ifs <;> omega, by
    split_ifs <;> omega, by
    split_ifs with hev
    · obtain ⟨k, hk⟩ := hev
      exact ⟨k, by omega⟩
    · by_contra hodd
      exact hev (Nat.not_odd_iff_even.mp hodd)⟩

/-- Base cases `n = 1` and `n = 2` of **Theorem `thm:psiminus`**: `[2, N - 2]` is a fixed point
of `ψ_-`. -/
theorem thm_psiminus_one_or_two {n : ℕ} (hn : n = 1 ∨ n = 2) :
    Function.IsFixedPt (psiMinus (odd_two_mul_add_one n)) (initMinus n (by omega)) := by
  ext
  · dsimp [psiMinus, initMinus]; omega
  · dsimp [psiMinus, initMinus]; omega

/-- **Theorem `thm:psiminus` (Section 5, line 430)**: For `N = 2n + 1` and `3 ≤ n`, the iterates
of `ψ_-` on `[2, N - 2]` form a cycle of length at least `2` with initial element `[2, N - 2]` and
terminal element `[n, n + 1]` (`n` even) or `[n + 1, n]` (`n` odd). -/
theorem thm_psiminus {n : ℕ} (hn : 3 ≤ n) :
    IsCycleWithTerminal (psiMinus (odd_two_mul_add_one n))
      (initMinus n (by omega)) (termMinus n (by omega)) := by
  have hN := odd_two_mul_add_one n
  refine isCycleWithTerminal_of_bijective (psiMinus_bijective hN) ?_ ?_
  · intro hfix
    have h0 := congrArg PairsMinus.fst hfix
    dsimp [psiMinus, initMinus] at h0
    omega
  · ext
    · dsimp [psiMinus, termMinus, initMinus]
      split_ifs <;> omega
    · dsimp [psiMinus, termMinus, initMinus]
      split_ifs <;> omega

/-- **Corollary `cor:psiminus` (Section 5, line 476)**: Every element of `𝒫_-(2n + 1)` (`1 ≤ n`)
is either a fixed point or lies in a cycle of `ψ_-`. -/
theorem cor_psiminus {n : ℕ} (_hn : 1 ≤ n) (z : PairsMinus (2 * n + 1)) :
    Function.IsFixedPt (psiMinus (odd_two_mul_add_one n)) z ∨
      IsCycle (psiMinus (odd_two_mul_add_one n)) z := by
  set hN := odd_two_mul_add_one n
  rcases eq_or_ne (psiMinus hN z) z with hfix | hne
  · exact Or.inl hfix
  · right
    rw [isCycle_iff]
    have hmem : z ∈ Function.periodicPts (psiMinus hN) :=
      (psiMinus_bijective hN).injective.mem_periodicPts z
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hmem
    have hne1 : Function.minimalPeriod (psiMinus hN) z ≠ 1 := fun h1 ↦
      hne (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    omega

private def psiMinusSub {n : ℕ}
    (w : { z : PairsMinus (2 * n + 1) // z.fst < 2 * n }) :
    { z : PairsMinus (2 * n + 1) // z.fst < 2 * n } :=
  ⟨psiMinus (odd_two_mul_add_one n) w.1, by
    have hr := w.1.pos_fst
    have hsum := w.1.sum_eq
    have hw_lt := w.2
    obtain ⟨a, ha⟩ := even_of_add_odd_eq_odd hsum w.1.odd_snd (odd_two_mul_add_one n)
    have hmin : 2 ≤ min w.1.fst w.1.snd := by omega
    rw [psiMinus_fst]
    omega⟩

private def PsiMinusSub {n : ℕ}
    (w : { z : PairsMinus (2 * n + 1) // z.fst < 2 * n }) : ℕ :=
  PsiMinus w.1

private theorem semiconj_PsiMinusSub {n : ℕ} (hn : 2 ≤ n) :
    Function.Semiconj (PsiMinusSub (n := n)) (psiMinusSub (n := n))
      (sumSqDigits (Nat.fib (2 * n + 1 - 1))) := by
  intro w
  exact (sumSqDigits_PsiMinus hn w.2).symm

private theorem injective_PsiMinusSub {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (PsiMinusSub (n := n)) := by
  intro w₁ w₂ h
  exact Subtype.ext (PsiMinus_injOn hn w₁.2 w₂.2 h)

/-- **Theorem `thm:fullfibminus` (fixed points, Section 5, line 486)**: Fixed points of `ψ_-`
with `z.fst < 2n` (`2 ≤ n`) map under `Ψ_-` to fixed points of `S_{F_{N - 1}}`. -/
theorem thm_fullfibminus_fixedPt {n : ℕ} (hn : 2 ≤ n) {z : PairsMinus (2 * n + 1)}
    (hz_lt : z.fst < 2 * n)
    (hz : Function.IsFixedPt (psiMinus (odd_two_mul_add_one n)) z) :
    Function.IsFixedPt (sumSqDigits (Nat.fib (2 * n + 1 - 1))) (PsiMinus z) := by
  have hsc := sumSqDigits_PsiMinus hn hz_lt
  have hmap : PsiMinus (psiMinus (odd_two_mul_add_one n) z) = PsiMinus z := congrArg PsiMinus hz
  exact hsc.trans hmap

/-- **Theorem `thm:fullfibminus` (cycles, Section 5, line 486)**: Cycles of `ψ_-` on the
digit-bounded locus `z.fst < 2n` (`2 ≤ n`) map under `Ψ_-` to cycles of `S_{F_{N - 1}}`. -/
theorem thm_fullfibminus_cycle {n : ℕ} (hn : 2 ≤ n) {z : PairsMinus (2 * n + 1)}
    (hz_lt : z.fst < 2 * n)
    (hz : IsCycle (psiMinus (odd_two_mul_add_one n)) z) :
    IsCycle (sumSqDigits (Nat.fib (2 * n + 1 - 1))) (PsiMinus z) := by
  have hsub : IsCycle (psiMinusSub (n := n)) ⟨z, hz_lt⟩ := by
    rw [isCycle_iff] at hz ⊢
    have hmp : Function.minimalPeriod (psiMinusSub (n := n)) ⟨z, hz_lt⟩ =
        Function.minimalPeriod (psiMinus (odd_two_mul_add_one n)) z :=
      (minimalPeriod_map_of_semiconj_inj Subtype.val_injective (fun _ ↦ rfl) ⟨z, hz_lt⟩).symm
    rw [hmp]
    exact hz
  exact hsub.map_of_semiconj_inj (injective_PsiMinusSub hn) (semiconj_PsiMinusSub hn)

/-- **Theorem `thm:fullfibminus` (cycles with terminal element, Section 5, line 486)**: Cycles
of `ψ_-` with specified terminal element on `z.fst < 2n` (`2 ≤ n`) map under `Ψ_-` to cycles of
`S_{F_{N - 1}}`. -/
theorem thm_fullfibminus_cycleWithTerminal {n : ℕ} (hn : 2 ≤ n)
    {a z : PairsMinus (2 * n + 1)} (ha_lt : a.fst < 2 * n) (hz_lt : z.fst < 2 * n)
    (hz : IsCycleWithTerminal (psiMinus (odd_two_mul_add_one n)) a z) :
    IsCycleWithTerminal (sumSqDigits (Nat.fib (2 * n + 1 - 1))) (PsiMinus a) (PsiMinus z) := by
  have hsub : IsCycleWithTerminal (psiMinusSub (n := n)) ⟨a, ha_lt⟩ ⟨z, hz_lt⟩ := by
    refine isCycleWithTerminal_of_bijective ?_ ?_ ?_
    · refine ⟨fun w₁ w₂ h ↦ Subtype.ext
        ((psiMinus_bijective (odd_two_mul_add_one n)).injective (congrArg Subtype.val h)),
        fun w ↦ ?_⟩
      obtain ⟨u, hu⟩ := (psiMinus_bijective (odd_two_mul_add_one n)).surjective w.1
      have hu_lt : u.fst < 2 * n := by
        have hw_lt := w.2
        have hsum := u.sum_eq
        have h1 : (psiMinus (odd_two_mul_add_one n) u).fst = w.1.fst :=
          congrArg PairsMinus.fst hu
        dsimp [psiMinus] at h1
        omega
      exact ⟨⟨u, hu_lt⟩, Subtype.ext hu⟩
    · intro hfix
      have hfix0 : Function.IsFixedPt (psiMinus (odd_two_mul_add_one n)) a :=
        congrArg Subtype.val hfix
      have hmp1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix0
      have hge2 := (isCycleWithTerminal_iff.mp hz).1
      omega
    · exact Subtype.ext hz.map_terminal
  exact hsub.map_of_semiconj_inj (injective_PsiMinusSub hn) (semiconj_PsiMinusSub hn)

/-- Degenerate `n = 2` case of **Theorem `thm:fibminuscycle`**: for `n = 2` (`N = 5`,
`b = F_4 = 3`), `F_2.F_3|_3 = 5` is a fixed point of `S_3`. -/
theorem fibminuscycle_two_fixedPt :
    Function.IsFixedPt (sumSqDigits (Nat.fib 4))
      (Nat.fib 2 * Nat.fib 4 + Nat.fib 3) :=
  thm_fullfibminus_fixedPt (n := 2) le_rfl (by dsimp [initMinus]; omega)
    (thm_psiminus_one_or_two (Or.inr rfl))

/-- **Theorem `thm:fibminuscycle` (Section 5, line 490)**: For `N = 2n + 1` and `3 ≤ n`, the
iterates of `S_b` (`b = F_{2n} = F_{N - 1}`) on `F_2.F_{2n - 1}|_b` form a cycle of length at
least `2` with initial element `F_2.F_{N - 2}|_b` and terminal element `F_n.F_{n + 1}|_b`
(`n` even) or `F_{n + 1}.F_n|_b` (`n` odd). -/
theorem thm_fibminuscycle {n : ℕ} (hn : 3 ≤ n) :
    let N := 2 * n + 1
    IsCycleWithTerminal (sumSqDigits (Nat.fib (N - 1)))
      (Nat.fib 2 * Nat.fib (N - 1) + Nat.fib (N - 2))
      (if Even n then
        Nat.fib n * Nat.fib (N - 1) + Nat.fib (n + 1)
      else
        Nat.fib (n + 1) * Nat.fib (N - 1) + Nat.fib n) := by
  have ha_lt : (initMinus n (by omega)).fst < 2 * n := by dsimp [initMinus]; omega
  have hz_lt : (termMinus n (by omega)).fst < 2 * n := by
    dsimp [termMinus]; split_ifs <;> omega
  have hcyc := thm_fullfibminus_cycleWithTerminal (show 2 ≤ n by omega) ha_lt hz_lt
    (thm_psiminus hn)
  have hinit : PsiMinus (initMinus n (by omega)) =
      Nat.fib 2 * Nat.fib (2 * n + 1 - 1) + Nat.fib (2 * n + 1 - 2) := by
    dsimp only [PsiMinus, initMinus]
    have h2 : 2 * n - 1 = 2 * n + 1 - 2 := by omega
    rw [h2]
  have hterm : PsiMinus (termMinus n (by omega)) =
      if Even n then
        Nat.fib n * Nat.fib (2 * n + 1 - 1) + Nat.fib (n + 1)
      else
        Nat.fib (n + 1) * Nat.fib (2 * n + 1 - 1) + Nat.fib n := by
    dsimp only [PsiMinus, termMinus]
    split_ifs <;> rfl
  rw [hinit, hterm] at hcyc
  exact hcyc

/-- **Introductory Example 2 (Section 1.1, lines 88–98)**: Step-by-step evaluation of the
`5`-cycle `[233, 7922, 3029, 466, 1165]` (`F_2.F_{11}|_{144}`, `F_{10}.F_3|_{144}`,
`F_8.F_5|_{144}`, `F_4.F_9|_{144}`, `F_6.F_7|_{144}`) of `S_{144}` starting at `F_{13} = 233` in
base `b = F_{12} = 144`. -/
theorem example_fibminuscycle_13_steps :
    sumSqDigits 144 233 = 7922 ∧
    sumSqDigits 144 7922 = 3029 ∧
    sumSqDigits 144 3029 = 466 ∧
    sumSqDigits 144 466 = 1165 ∧
    sumSqDigits 144 1165 = 233 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (233 : ℕ) = 1 * 144 + 89 by norm_num,
      sumSqDigits_two_digits (by omega) (by omega) (by omega)]; norm_num
  · rw [show (7922 : ℕ) = 55 * 144 + 2 by norm_num,
      sumSqDigits_two_digits (by omega) (by omega) (by omega)]; norm_num
  · rw [show (3029 : ℕ) = 21 * 144 + 5 by norm_num,
      sumSqDigits_two_digits (by omega) (by omega) (by omega)]; norm_num
  · rw [show (466 : ℕ) = 3 * 144 + 34 by norm_num,
      sumSqDigits_two_digits (by omega) (by omega) (by omega)]; norm_num
  · rw [show (1165 : ℕ) = 8 * 144 + 13 by norm_num,
      sumSqDigits_two_digits (by omega) (by omega) (by omega)]; norm_num

/-- **Introductory Example 2 (cycle certificate, Section 1.1)**: `233` generates a cycle of
`S_{144}` with terminal element `F_6.F_7|_{144} = 1165`. -/
theorem example_fibminuscycle_13 :
    IsCycleWithTerminal (sumSqDigits 144) 233 1165 := by
  have h := thm_fibminuscycle (n := 6) (by omega)
  have h2 : Nat.fib 2 = 1 := by decide
  have h6 : Nat.fib 6 = 8 := by decide
  have h7 : Nat.fib 7 = 13 := by decide
  have h11 : Nat.fib 11 = 89 := by decide
  have h12 : Nat.fib 12 = 144 := by decide
  have hev : Even 6 := ⟨3, rfl⟩
  simpa [h2, h6, h7, h11, h12, hev] using h

end

end Papers.arxiv_2310_04439
