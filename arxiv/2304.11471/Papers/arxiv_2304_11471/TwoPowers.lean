module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, Thomas W. Müller,
   "The congruence properties of Romik's sequence of Taylor coefficients of Jacobi's theta
   function $\theta_3$", arXiv:2304.11471, https://arxiv.org/abs/2304.11471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11471.LagrangeMatrix
public import Papers.arxiv_2304_11471.TwoPowersV

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Periodicity of $v(n)$, $\mathbf{R}^{-1}$, and $d(n)$ Modulo Powers of $2$

This module formalizes Section 8 part 2 (`\ref{prop:2a}`) and Sections 9--10 (`\ref{thm:4}`,
`\ref{thm:11}`) of Krattenthaler and Müller (`arXiv:2304.11471`), proving pure periodicity modulo
powers of $2$ for $v_x(n)$ modulo $4$ (`genRecV`), $R_y^{-1}(k + 2n, k)$ (`romikRInvOf`,
`romikRInvShiftPoly`), and $d(n)$ (`romikD`), building on `TwoPowersV` under standard Lean axioms.

## Main declarations & source correspondence

* Theorem `\ref{prop:2a}` (`\eqref{eq:0-4}`, `\eqref{eq:binsum}`):
  `genRecV_odd`, `genRecV_mod_two`, `genRecV_mod_four`, `genRecV_mod_four_of_even`,
  `genRecV_periodic_four`, `exists_genRecV_two_not_modEq_three`, `romikV_odd`, `romikV_mod_two`,
  `romikV_mod_four`, `romikV_periodic_four`.
* Theorem `\ref{thm:4}` (`\eqref{eq:R^(-1)}`, `\eqref{eq:R^(-1)a}`):
  `romikRInvShiftPoly_periodic_two_pow`, `romikRInvOf_add_two_mul_periodic_two_pow`,
  `romikRInv_add_two_mul_periodic_two_pow`.
* Theorem `\ref{thm:11}` (`\eqref{eq:d-v-2^e}`):
  `romikD_periodic_two_pow`, `romikD_add_mul_two_pow_modEq`, `romikD_mod_four`,
  `romikD_periodic_four`, `romikD_mod_two`, `romikD_odd`.

## Formalization Notes

In `main.tex` (`arXiv:2304.11471`, Theorem `\ref{prop:2a}`, lines
3151--3162), only $x(0) = 1$ and $x(1)$ odd are assumed, omitting `Odd (x 2)` while asserting
`\eqref{eq:0-4}` (`1, x(1), 3, x(1) + 2, 1, \dots` mod $4$). The proof skips $n < 4$ (line 3172),
whereas $v_x(2) = 2 x(2) - 3 x(1)^2 \equiv 2 x(2) + 1 \pmod{4}$ equals $3 \pmod{4}$ iff $x(2)$ is
odd (for even $x(2)$, residues mod $4$ are $1, x(1), 1, x(1), \dots$). We formalize
`genRecV_mod_four` with `Odd (x 2)`, `genRecV_mod_four_of_even`, `genRecV_periodic_four` under
`Odd (x 1)` alone, and `exists_genRecV_two_not_modEq_three` at $x = (1, 1, 0, 0, \dots)$.
-/

public section

open scoped Finset Nat

namespace Papers.arxiv_2304_11471

section ArithmeticHelpers

private lemma modEq_finset_prod {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : (∏ i ∈ s, f i) ≡ (∏ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma modEq_finset_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma modEq_zero_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ 0 [ZMOD m]) : (∑ i ∈ s, f i) ≡ 0 [ZMOD m] := by
  simpa using modEq_finset_sum s h

private lemma odd_finset_prod (s : Finset ℕ) {g : ℕ → ℤ} (hg : ∀ i ∈ s, Odd (g i)) :
    Odd (∏ i ∈ s, g i) :=
  Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun i hi ↦ hg i hi

@[to_additive]
private lemma prod_Icc_extend {M : Type*} [CommMonoid M] {A B : ℕ} (hAB : A ≤ B)
    {c : ℕ →₀ ℕ} (hsupp : c.support ⊆ Finset.Icc 1 A) (f : ℕ → ℕ → M) (hf0 : ∀ i, f i 0 = 1) :
    ∏ i ∈ Finset.Icc 1 A, f i (c i) = ∏ i ∈ Finset.Icc 1 B, f i (c i) :=
  Finset.prod_subset (Finset.Icc_subset_Icc_right hAB) fun i _ hiA ↦ by
    rw [Finsupp.notMem_support_iff.mp fun hs ↦ hiA (hsupp hs), hf0]

private lemma modEq_of_odd_mul_modEq {u a b : ℤ} {e : ℕ} (hu : Odd u)
    (h : u * a ≡ u * b [ZMOD ((2 ^ e : ℕ) : ℤ)]) : a ≡ b [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  obtain ⟨k, rfl⟩ := hu
  have hcop : IsCoprime (2 * k + 1) ((2 ^ e : ℕ) : ℤ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact IsCoprime.pow_right ⟨1, -k, by ring⟩
  rw [Int.modEq_iff_dvd] at h ⊢; rw [← mul_sub] at h; exact hcop.symm.dvd_of_dvd_mul_left h

private lemma odd_sq_modEq_eight {u : ℤ} (hu : Odd u) : u ^ 2 ≡ 1 [ZMOD 8] := by
  obtain ⟨k, rfl⟩ := hu; obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact Int.modEq_iff_dvd.mpr ⟨-m, by linear_combination -4 * hm⟩

private lemma factorial_two_mul_eq (n : ℕ) :
    (2 * n)! = 2 ^ n * n ! * ∏ j ∈ Finset.Icc 1 n, (2 * j - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, ih,
      pow_succ', Nat.factorial_succ]; ring

private lemma cast_prod_odd_Icc (m : ℕ) :
    (((∏ j ∈ Finset.Icc 1 m, (2 * j - 1) : ℕ)) : ℤ) = ∏ j ∈ Finset.Icc 1 m, (2 * (j : ℤ) - 1) := by
  rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun j hj ↦ by
    have := (Finset.mem_Icc.mp hj).1; rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; rfl

end ArithmeticHelpers

section PeriodicityModFour

private lemma genRecV_one (x : ℕ → ℤ) : genRecV x 1 = x 1 := by
  have h := two_mul_genRecV x (by omega : 0 < 1); simp at h; linarith

private lemma genRecV_two (x : ℕ → ℤ) : genRecV x 2 = 2 * x 2 - 3 * x 1 ^ 2 := by
  have h := two_mul_genRecV x (by omega : 0 < 2)
  have hico : Finset.Ico 1 2 = {1} := rfl
  have hch : Nat.choose 4 2 = 6 := by decide
  rw [hico, Finset.sum_singleton, genRecV_one] at h; push_cast [hch] at h; linarith

private lemma genRecV_three (x : ℕ → ℤ) : genRecV x 3 = 4 * x 3 - 15 * x 1 * genRecV x 2 := by
  have h := two_mul_genRecV x (by omega : 0 < 3)
  have hico : Finset.Ico 1 3 = {1, 2} := rfl
  have hch1 : Nat.choose 6 2 = 15 := by decide
  have hch2 : Nat.choose 6 4 = 15 := by decide
  rw [hico, Finset.sum_pair (by decide), genRecV_one] at h; norm_num [hch1, hch2] at h; linarith

private lemma sum_even_choose {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.range (n + 1), ((2 * n).choose (2 * m) : ℤ)) = 2 ^ (2 * n - 1) := by
  have h1 := add_pow (1 : ℤ) 1 (2 * n)
  have h2 := add_pow (-1 : ℤ) 1 (2 * n)
  have h0 : (-1 + 1 : ℤ) ^ (2 * n) = 0 := by rw [neg_add_cancel, zero_pow (by omega)]
  have hpow : (1 + 1 : ℤ) ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
    rw [show (1 + 1 : ℤ) = 2 by rfl, ← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
  have hadd : (∑ k ∈ Finset.range (2 * n + 1), (1 + (-1 : ℤ) ^ k) * ((2 * n).choose k : ℤ)) =
      2 * 2 ^ (2 * n - 1) := by
    rw [hpow] at h1; rw [h0] at h2
    have heq : (∑ k ∈ Finset.range (2 * n + 1), (1 + (-1 : ℤ) ^ k) * ((2 * n).choose k : ℤ)) =
        (∑ k ∈ Finset.range (2 * n + 1),
            (1 : ℤ) ^ k * 1 ^ (2 * n - k) * ((2 * n).choose k : ℤ)) +
          ∑ k ∈ Finset.range (2 * n + 1),
            (-1 : ℤ) ^ k * 1 ^ (2 * n - k) * ((2 * n).choose k : ℤ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by simp [add_mul]
    linarith
  have hsub : (Finset.range (n + 1)).image (2 * ·) ⊆ Finset.range (2 * n + 1) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
  have hbij : (∑ m ∈ Finset.range (n + 1), 2 * ((2 * n).choose (2 * m) : ℤ)) =
      ∑ k ∈ Finset.range (2 * n + 1), (1 + (-1 : ℤ) ^ k) * ((2 * n).choose k : ℤ) := by
    rw [← Finset.sum_subset hsub, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [(even_two_mul m).neg_one_pow]; ring
    · intro k hk1 hk2
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hk_odd
      · exfalso; exact hk2 (Finset.mem_image.mpr
          ⟨m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk1; omega), by omega⟩)
      · rw [hk_odd.neg_one_pow]; ring
  rw [← Finset.mul_sum] at hbij; linarith

private lemma sum_choose_mul_modEq_two_mul {n : ℕ} {M : ℤ} (hM : M ∣ 4) {f g : ℕ → ℤ}
    (hodd : ∀ m ∈ Finset.Ico 1 n, Odd (f m) ∧ Odd (g m))
    (hfg : ∀ m ∈ Finset.Ico 1 n, f m ≡ g m [ZMOD M]) :
    (∑ m ∈ Finset.Ico 1 n, ((2 * n).choose (2 * m) : ℤ) * f m * f (n - m)) ≡
      (∑ m ∈ Finset.Ico 1 n, ((2 * n).choose (2 * m) : ℤ) * g m * g (n - m)) [ZMOD 2 * M] := by
  let term (h : ℕ → ℤ) (m : ℕ) : ℤ := ((2 * n).choose (2 * m) : ℤ) * h m * h (n - m)
  have hsymm : ∀ h : ℕ → ℤ,
      (∑ m ∈ (Finset.Ico 1 n).filter (fun m ↦ n < 2 * m), term h m) =
        ∑ m ∈ (Finset.Ico 1 n).filter (fun m ↦ 2 * m < n), term h m := fun h ↦
    Finset.sum_nbij (fun m ↦ n - m)
      (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢; omega)
      (fun a ha b hb hab ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
        dsimp only at hab; omega)
      (fun m hm ↦ ⟨n - m,
        by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hm ⊢; omega,
        by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hm; dsimp only; omega⟩)
      fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_Ico] at hm; dsimp only [term]
        rw [show n - (n - m) = m by omega, show (2 * n).choose (2 * m) =
          (2 * n).choose (2 * (n - m)) by
            conv_lhs => rw [← Nat.choose_symm (by omega : 2 * m ≤ 2 * n)]
            congr 1; omega]; ring
  have hsplit : ∀ h : ℕ → ℤ, ∑ m ∈ Finset.Ico 1 n, term h m =
      2 * (∑ m ∈ (Finset.Ico 1 n).filter (fun m ↦ 2 * m < n), term h m) +
        ∑ m ∈ (Finset.Ico 1 n).filter (fun m ↦ 2 * m = n), term h m := fun h ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 n) (fun m ↦ 2 * m = n),
      ← Finset.sum_filter_add_sum_filter_not ((Finset.Ico 1 n).filter (fun m ↦ ¬ 2 * m = n))
        (fun m ↦ 2 * m < n),
      show ((Finset.Ico 1 n).filter (fun m ↦ ¬ 2 * m = n)).filter (fun m ↦ 2 * m < n) =
        (Finset.Ico 1 n).filter (fun m ↦ 2 * m < n) by ext m; simp; omega,
      show ((Finset.Ico 1 n).filter (fun m ↦ ¬ 2 * m = n)).filter (fun m ↦ ¬ 2 * m < n) =
        (Finset.Ico 1 n).filter (fun m ↦ n < 2 * m) by ext m; simp; omega, hsymm h]; ring
  rw [hsplit f, hsplit g]
  have hpair : 2 * (∑ m ∈ (Finset.Ico 1 n).filter (fun m ↦ 2 * m < n), term f m) ≡
      2 * (∑ m ∈ (Finset.Ico 1 n).filter (fun m ↦ 2 * m < n), term g m) [ZMOD 2 * M] := by
    have hs : (∑ m ∈ (Finset.Ico 1 n).filter (fun m ↦ 2 * m < n), term f m) ≡
        (∑ m ∈ (Finset.Ico 1 n).filter (fun m ↦ 2 * m < n), term g m) [ZMOD M] :=
      modEq_finset_sum _ fun m hm ↦ by
        have hm_ico := (Finset.mem_filter.mp hm).1
        have hnm_ico : n - m ∈ Finset.Ico 1 n := by simp only [Finset.mem_Ico] at hm_ico ⊢; omega
        dsimp only [term]; rw [mul_assoc, mul_assoc]
        exact (Int.ModEq.refl _).mul ((hfg m hm_ico).mul (hfg (n - m) hnm_ico))
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hs; exact Int.modEq_iff_dvd.mpr ⟨c, by linarith⟩
  refine hpair.add (modEq_finset_sum _ fun m hm ↦ ?_)
  rcases Finset.mem_filter.mp hm with ⟨hm_ico, h2m⟩; obtain ⟨hf_o, hg_o⟩ := hodd m hm_ico
  dsimp only [term]; rw [show n - m = m by omega, mul_assoc, ← sq, mul_assoc, ← sq]
  have hdvd8 : 2 * M ∣ 8 := by obtain ⟨c, hc⟩ := hM; exact ⟨c, by linarith⟩
  exact (Int.ModEq.refl _).mul (((odd_sq_modEq_eight hf_o).trans
    (odd_sq_modEq_eight hg_o).symm).of_dvd hdvd8)

/-- When $x(1)$ is odd, every value $v_x(n)$ is odd (`Theorem \ref{prop:2a}`, part 1). -/
theorem genRecV_odd {x : ℕ → ℤ} (hx1 : Odd (x 1)) (n : ℕ) : Odd (genRecV x n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simpa [genRecV_one] using hx1
    · set m := k + 2
      have hconv := sum_choose_mul_modEq_two_mul (n := m) (M := 2) ⟨2, rfl⟩
        (f := genRecV x) (g := fun _ ↦ 1)
        (fun j hj ↦ ⟨ih j (Finset.mem_Ico.mp hj).2, odd_one⟩)
        (fun j hj ↦ by
          obtain ⟨r, hr⟩ := ih j (Finset.mem_Ico.mp hj).2
          exact Int.modEq_iff_dvd.mpr ⟨-r, by linarith⟩)
      have hones : (∑ j ∈ Finset.Ico 1 m, ((2 * m).choose (2 * j) : ℤ) * 1 * 1) =
          2 ^ (2 * m - 1) - 2 := by
        have htot := sum_even_choose (n := m) (by omega)
        rw [Finset.sum_range_succ, Nat.choose_self, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m),
          Nat.mul_zero, Nat.choose_zero_right] at htot
        simp only [mul_one, Nat.cast_one] at htot ⊢; linarith
      rw [show (2 : ℤ) * 2 = 4 by rfl, hones] at hconv
      have hpow4 : (4 : ℤ) ∣ 2 ^ m * x m - 2 ^ (2 * m - 1) :=
        dvd_sub (dvd_mul_of_dvd_left ⟨2 ^ k, by ring⟩ _) ⟨2 ^ (2 * k + 1), by
          rw [show 2 * m - 1 = (2 * k + 1) + 2 by omega, pow_add]; ring⟩
      obtain ⟨q₁, hq₁⟩ := Int.modEq_iff_dvd.mp hconv; obtain ⟨q₂, hq₂⟩ := hpow4
      have h2v := two_mul_genRecV x (n := m) (by omega)
      exact ⟨q₂ + q₁, by linarith⟩

/-- Modulo $2$, $(v_x(n))_{n \ge 0}$ is the all-$1$ sequence whenever $x(1)$ is odd. -/
theorem genRecV_mod_two {x : ℕ → ℤ} (hx1 : Odd (x 1)) (n : ℕ) : genRecV x n ≡ 1 [ZMOD 2] := by
  obtain ⟨k, hk⟩ := genRecV_odd hx1 n; exact Int.modEq_iff_dvd.mpr ⟨-k, by linarith⟩

private def fin8Mod (k : ℕ) : Fin 8 := ⟨k % 8, Nat.mod_lt k (by omega)⟩
private def pascalStep (f : Fin 8 → ZMod 8) (i : Fin 8) : ZMod 8 := f i + f (i + 1)
private def pascalStep4 (f : Fin 8 → ZMod 8) (i : Fin 8) : ZMod 8 :=
  f i + 4 * f (i + 1) + 6 * f (i + 2) + 4 * f (i + 3) + f (i + 4)
private def pascalStep8 (f : Fin 8 → ZMod 8) (i : Fin 8) : ZMod 8 :=
  2 * f i + 4 * f (i + 2) + 6 * f (i + 4) + 4 * f (i + 6)

private lemma sum_choose_pascalStep (N : ℕ) (f : Fin 8 → ZMod 8) (i : Fin 8) :
    (∑ k ∈ Finset.range (N + 1), (N.choose k : ZMod 8) * f (i + fin8Mod k)) =
      (pascalStep^[N] f) i := by
  induction N generalizing i with
  | zero => have h0 : fin8Mod 0 = 0 := rfl; simp [h0]
  | succ N ih =>
    have h0 : fin8Mod 0 = 0 := rfl
    have hshift : ∀ k : ℕ, i + fin8Mod (k + 1) = i + 1 + fin8Mod k := fun k ↦ by
      ext; simp only [fin8Mod, Fin.val_add]; omega
    rw [Function.iterate_succ_apply', pascalStep, ← ih i, ← ih (i + 1),
      Finset.sum_range_succ' _ (N + 1), Finset.sum_range_succ _ N,
      Finset.sum_range_succ' _ N, Finset.sum_range_succ _ N]
    simp only [Nat.choose_zero_right, Nat.choose_self, h0, add_zero, Nat.cast_one, one_mul]
    simp_rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, hshift]
    rw [Finset.sum_add_distrib]; abel

private lemma pascalStep_iterate_sixteen (f : Fin 8 → ZMod 8) : pascalStep^[16] f = 0 := by
  have h4 : ∀ g, pascalStep^[4] g = pascalStep4 g := fun g ↦ by
    ext i; fin_cases i <;> dsimp [Function.iterate_succ_apply', pascalStep, pascalStep4] <;> ring
  have h8 : ∀ g, pascalStep4 (pascalStep4 g) = pascalStep8 g := fun g ↦ by
    ext i; fin_cases i <;> dsimp [pascalStep4, pascalStep8] <;> ring_nf <;>
      simp only [show (8 : ZMod 8) = 0 from rfl, show (28 : ZMod 8) = 4 from rfl,
        show (56 : ZMod 8) = 0 from rfl, show (70 : ZMod 8) = 6 from rfl, mul_zero, add_zero]
  have h16 : ∀ g, pascalStep8 (pascalStep8 g) = 0 := fun g ↦ by
    ext i; fin_cases i <;> dsimp [pascalStep8] <;> ring_nf <;>
      simp only [show (72 : ZMod 8) = 0 from rfl, show (64 : ZMod 8) = 0 from rfl,
        show (56 : ZMod 8) = 0 from rfl, mul_zero, add_zero]
  calc
    pascalStep^[16] f = pascalStep^[4] (pascalStep^[4] (pascalStep^[4] (pascalStep^[4] f))) := by
      simp only [← Function.iterate_add_apply]
    _ = 0 := by rw [h4, h4, h8, h4, h4, h8, h16]

private lemma sum_choose_periodic_modEq_eight {w : ℕ → ℤ} (hper : ∀ m, w (m + 4) = w m)
    {n : ℕ} (hn : 8 ≤ n) :
    (∑ m ∈ Finset.range (n + 1), ((2 * n).choose (2 * m) : ℤ) * w m * w (n - m)) ≡ 0 [ZMOD 8] := by
  have hw_mod : ∀ k, w k = w (k % 4) := fun k ↦ by
    have hdiv : ∀ q r, w (r + 4 * q) = w r := fun q r ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
    conv_lhs => rw [show k = k % 4 + 4 * (k / 4) by have := Nat.div_add_mod k 4; omega]
    exact hdiv (k / 4) (k % 4)
  let f : Fin 8 → ZMod 8 := fun j ↦
    if j.1 % 2 = 0 then (w (j.1 / 2) * w ((n + 3 * (j.1 / 2)) % 4) : ZMod 8) else 0
  have hsub : (Finset.range (n + 1)).image (2 * ·) ⊆ Finset.range (2 * n + 1) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
  have hcast : (((∑ m ∈ Finset.range (n + 1),
      ((2 * n).choose (2 * m) : ℤ) * w m * w (n - m)) : ℤ) : ZMod 8) =
      ∑ k ∈ Finset.range (2 * n + 1), ((2 * n).choose k : ZMod 8) * f (0 + fin8Mod k) := by
    push_cast; rw [← Finset.sum_subset hsub, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ n := by have := Finset.mem_range.mp hm; omega
      have hfin : (0 + fin8Mod (2 * m)).1 = (2 * m) % 8 := by rw [zero_add]; rfl
      dsimp only [f]; rw [hfin, ite_eq_left (by omega), show (2 * m) % 8 / 2 = m % 4 by omega,
        show (n + 3 * (m % 4)) % 4 = (n - m) % 4 by omega, ← hw_mod m, ← hw_mod (n - m)]; ring
    · intro k hk1 hk2
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exfalso; exact hk2 (Finset.mem_image.mpr
          ⟨m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk1; omega), by omega⟩)
      · have hfin : (0 + fin8Mod (2 * m + 1)).1 % 2 = 1 := by
          rw [zero_add]; change (2 * m + 1) % 8 % 2 = 1; omega
        dsimp only [f]; rw [ite_eq_right (by omega), mul_zero]
  conv_rhs at hcast =>
    rw [sum_choose_pascalStep, show 2 * n = 16 + (2 * n - 16) by omega,
      Function.iterate_add_apply, pascalStep_iterate_sixteen, Pi.zero_apply]
  exact Int.modEq_zero_iff_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp hcast)

private lemma genRecV_mod_four_aux {x w : ℕ → ℤ} (hx1 : Odd (x 1))
    (hw0 : w 0 = 1) (hper : ∀ m, w (m + 4) = w m) (hw_odd : ∀ m, Odd (w m))
    (hbase : ∀ n < 4, genRecV x n ≡ w n [ZMOD 4])
    (hsmall : ∀ n, 4 ≤ n → n < 8 →
      (∑ m ∈ Finset.range (n + 1), ((2 * n).choose (2 * m) : ℤ) * w m * w (n - m)) ≡ 0 [ZMOD 8])
    (n : ℕ) : genRecV x n ≡ w n [ZMOD 4] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · exact hbase n hn4
    · have hconv := sum_choose_mul_modEq_two_mul (n := n) (M := 4) (dvd_refl 4)
        (f := genRecV x) (g := w) (fun m _ ↦ ⟨genRecV_odd hx1 m, hw_odd m⟩)
        (fun m hm ↦ ih m (Finset.mem_Ico.mp hm).2)
      rw [show (2 : ℤ) * 4 = 8 by rfl] at hconv
      have htot : (∑ m ∈ Finset.range (n + 1), ((2 * n).choose (2 * m) : ℤ) * w m * w (n - m)) ≡
          0 [ZMOD 8] := by
        rcases lt_or_ge n 8 with hn8 | hn8
        · exact hsmall n hn4 hn8
        · exact sum_choose_periodic_modEq_eight hper hn8
      have hends : (∑ m ∈ Finset.range (n + 1), ((2 * n).choose (2 * m) : ℤ) * w m * w (n - m)) =
          2 * w n + ∑ m ∈ Finset.Ico 1 n, ((2 * n).choose (2 * m) : ℤ) * w m * w (n - m) := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n), Nat.mul_zero, Nat.choose_zero_right,
          Nat.sub_zero, hw0]; push_cast; ring
      rw [hends] at htot
      have h2x : (8 : ℤ) ∣ 2 ^ n * x n := dvd_mul_of_dvd_left ⟨2 ^ (n - 3), by
        conv_lhs => rw [show n = (n - 3) + 3 by omega, pow_add]
        ring⟩ _
      obtain ⟨q₁, hq₁⟩ := Int.modEq_iff_dvd.mp hconv
      obtain ⟨q₂, hq₂⟩ := Int.modEq_zero_iff_dvd.mp htot
      obtain ⟨q₃, hq₃⟩ := h2x
      have h2v := two_mul_genRecV x (n := n) (by omega)
      exact Int.modEq_iff_dvd.mpr ⟨q₂ - q₃ - q₁, by linarith⟩

private lemma genRecV_mod_four_param {x : ℕ → ℤ} (hx1 : Odd (x 1)) {b₂ : ℤ}
    (hb₂ : b₂ = 1 ∨ b₂ = 3) (hv2 : genRecV x 2 ≡ b₂ [ZMOD 4]) (n : ℕ) :
    genRecV x n ≡
      (if n % 4 = 0 then 1 else if n % 4 = 1 then x 1
        else if n % 4 = 2 then b₂ else b₂ * x 1) [ZMOD 4] := by
  obtain ⟨k₁, hk₁⟩ := hx1
  obtain ⟨u₀, hu₀_val, hx1_u₀⟩ : ∃ u₀ : ℤ, (u₀ = 1 ∨ u₀ = 3) ∧ x 1 ≡ u₀ [ZMOD 4] := by
    rcases Int.even_or_odd k₁ with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨1, Or.inl rfl, Int.modEq_iff_dvd.mpr ⟨-r, by linarith⟩⟩
    · exact ⟨3, Or.inr rfl, Int.modEq_iff_dvd.mpr ⟨-r, by linarith⟩⟩
  let w : ℕ → ℤ := fun m ↦
    if m % 4 = 0 then 1 else if m % 4 = 1 then u₀ else if m % 4 = 2 then b₂ else b₂ * u₀
  have hw_mod : w n ≡
      (if n % 4 = 0 then 1 else if n % 4 = 1 then x 1
        else if n % 4 = 2 then b₂ else b₂ * x 1) [ZMOD 4] := by
    dsimp only [w]; split_ifs
    · rfl
    · exact hx1_u₀.symm
    · rfl
    · exact (Int.ModEq.refl b₂).mul hx1_u₀.symm
  refine (genRecV_mod_four_aux ⟨k₁, hk₁⟩ (by simp [w])
    (fun m ↦ by dsimp only [w]; rw [Nat.add_mod_right])
    (fun m ↦ by
      dsimp only [w]; rcases hu₀_val with h1 | h1 <;> rcases hb₂ with h2 | h2 <;>
        simp only [h1, h2] <;> split_ifs <;> decide)
    (fun m hm ↦ ?_) (fun m hm4 hm8 ↦ ?_) n).trans hw_mod
  · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
    · simp [w]
    · simpa [genRecV_one, w] using hx1_u₀
    · simpa [w] using hv2
    · rw [genRecV_three]; dsimp only [w]; norm_num
      have h15 : (4 * x 3 - 15 * x 1 * genRecV x 2) ≡ x 1 * genRecV x 2 [ZMOD 4] :=
        Int.modEq_iff_dvd.mpr ⟨4 * x 1 * genRecV x 2 - x 3, by ring⟩
      refine h15.trans ((hx1_u₀.mul hv2).trans ?_); rw [mul_comm]
  · rcases (by omega : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7) with rfl | rfl | rfl | rfl <;>
      rcases hu₀_val with h1 | h1 <;> rcases hb₂ with h2 | h2 <;> simp only [w, h1, h2] <;> decide

/-- Modulo $4$, when $x(1)$ and $x(2)$ are odd, $(v_x(n))_{n \ge 0}$ is purely periodic of period
$4$ with repeating values $1, x(1), 3, x(1) + 2$ (`Theorem \ref{prop:2a}` with restored `Odd (x 2)`
hypothesis). -/
theorem genRecV_mod_four {x : ℕ → ℤ} (hx1 : Odd (x 1)) (hx2 : Odd (x 2)) (n : ℕ) :
    genRecV x n ≡
      (if n % 4 = 0 then 1 else if n % 4 = 1 then x 1 else if n % 4 = 2 then 3 else x 1 + 2)
      [ZMOD 4] := by
  obtain ⟨k₁, hk₁⟩ := hx1; obtain ⟨k₂, hk₂⟩ := hx2
  have hv2 : genRecV x 2 ≡ 3 [ZMOD 4] := by
    rw [genRecV_two]
    exact Int.modEq_iff_dvd.mpr ⟨3 * k₁ ^ 2 + 3 * k₁ + 1 - k₂, by rw [hk₁, hk₂]; ring⟩
  refine (genRecV_mod_four_param ⟨k₁, hk₁⟩ (Or.inr rfl) hv2 n).trans ?_
  split_ifs <;> [rfl; rfl; rfl; exact Int.modEq_iff_dvd.mpr ⟨-k₁, by rw [hk₁]; ring⟩]

/-- Modulo $4$, when $x(1)$ is odd and $x(2)$ is even, $(v_x(n))_{n \ge 0}$ alternates
$1, x(1), 1, x(1), \dots$ with period $2$ (hence also period $4$). -/
theorem genRecV_mod_four_of_even {x : ℕ → ℤ} (hx1 : Odd (x 1)) (hx2 : Even (x 2)) (n : ℕ) :
    genRecV x n ≡ (if n % 2 = 0 then 1 else x 1) [ZMOD 4] := by
  obtain ⟨k₁, hk₁⟩ := hx1; obtain ⟨k₂, hk₂⟩ := hx2
  have hv2 : genRecV x 2 ≡ 1 [ZMOD 4] := by
    rw [genRecV_two]
    exact Int.modEq_iff_dvd.mpr ⟨3 * k₁ ^ 2 + 3 * k₁ + 1 - k₂, by rw [hk₁, hk₂]; ring⟩
  refine (genRecV_mod_four_param ⟨k₁, hk₁⟩ (Or.inl rfl) hv2 n).trans ?_
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    simp [h, show n % 2 = (n % 4) % 2 by omega]

/-- Pure periodicity of $v_x(n)$ modulo $4$ with period $4$ under `Odd (x 1)` alone. -/
theorem genRecV_periodic_four {x : ℕ → ℤ} (hx1 : Odd (x 1)) (n : ℕ) :
    genRecV x (n + 4) ≡ genRecV x n [ZMOD 4] := by
  rcases Int.even_or_odd (x 2) with hx2 | hx2
  · have h1 := genRecV_mod_four_of_even hx1 hx2 (n + 4)
    rw [show (n + 4) % 2 = n % 2 by omega] at h1
    exact h1.trans (genRecV_mod_four_of_even hx1 hx2 n).symm
  · have h1 := genRecV_mod_four hx1 hx2 (n + 4)
    rw [Nat.add_mod_right] at h1
    exact h1.trans (genRecV_mod_four hx1 hx2 n).symm

/-- Counterexample showing that `\eqref{eq:0-4}` in Theorem `\ref{prop:2a}` fails at $n = 2$ when
$x(2)$ is allowed to be even: for $x = (1, 1, 0, 0, \dots)$, $x(0) = 1$ and $x(1)$ is odd, yet
$v_x(2) = -3 \equiv 1 \not\equiv 3 \pmod{4}$. -/
theorem exists_genRecV_two_not_modEq_three :
    ∃ x : ℕ → ℤ, x 0 = 1 ∧ Odd (x 1) ∧ genRecV x 2 = -3 ∧ ¬ (genRecV x 2 ≡ 3 [ZMOD 4]) := by
  refine ⟨fun j ↦ if j ≤ 1 then 1 else 0, by decide, odd_one, ?_, ?_⟩ <;> rw [genRecV_two] <;>
    decide

/-- Every value $v(n)$ of Romik's auxiliary sequence is odd. -/
theorem romikV_odd (n : ℕ) : Odd (romikV n) := by
  rw [romikV_def]; obtain ⟨k, hk⟩ := odd_pi3 1; exact genRecV_odd ⟨k, by exact_mod_cast hk⟩ n

/-- Modulo $2$, $(v(n))_{n \ge 0}$ is the all-$1$ sequence. -/
theorem romikV_mod_two (n : ℕ) : romikV n ≡ 1 [ZMOD 2] := by
  obtain ⟨k, hk⟩ := romikV_odd n; exact Int.modEq_iff_dvd.mpr ⟨-k, by linarith⟩

/-- Modulo $4$, Romik's auxiliary sequence $(v(n))_{n \ge 0}$ has repeating values $1, 1, 3, 3$. -/
theorem romikV_mod_four (n : ℕ) :
    romikV n ≡ (if n % 4 = 0 ∨ n % 4 = 1 then 1 else 3) [ZMOD 4] := by
  rw [romikV_def]; obtain ⟨k₁, hk₁⟩ := odd_pi3 1; obtain ⟨k₂, hk₂⟩ := odd_pi3 2
  have hpi1 : ((pi3 1 : ℕ) : ℤ) = 1 := by simp [pi3_succ, pi3_zero]
  have h := genRecV_mod_four (x := fun j ↦ (pi3 j : ℤ))
    ⟨k₁, by exact_mod_cast hk₁⟩ ⟨k₂, by exact_mod_cast hk₂⟩ n
  rw [hpi1] at h
  refine h.trans ?_
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hr | hr | hr | hr <;>
    simp [hr]

/-- Pure periodicity of $v(n)$ modulo $4$ with period $4$. -/
theorem romikV_periodic_four (n : ℕ) : romikV (n + 4) ≡ romikV n [ZMOD 4] := by
  have h1 := romikV_mod_four (n + 4); rw [Nat.add_mod_right] at h1
  exact h1.trans (romikV_mod_four n).symm

end PeriodicityModFour

section PeriodicityRInv

private lemma factorial_mul_ringChoose_add_sub_one (N : ℕ) (z : ℤ) :
    (N ! : ℤ) * Ring.choose (z + (N : ℤ) - 1) N = ∏ r ∈ Finset.range N, (z + (r : ℤ)) := by
  induction N generalizing z with
  | zero => simp
  | succ N ih =>
    have hsmul := Ring.choose_smul_choose (z + (N : ℤ)) (Nat.le_succ N)
    rw [Nat.choose_succ_self_right, show N + 1 - N = 1 by omega, Ring.choose_one_right,
      nsmul_eq_mul, add_sub_cancel_right] at hsmul
    have harg : (z + 1) + (N : ℤ) - 1 = z + (N : ℤ) := by ring
    rw [Nat.factorial_succ, Nat.cast_mul,
      show z + ((N + 1 : ℕ) : ℤ) - 1 = z + (N : ℤ) by push_cast; ring,
      mul_comm ((N + 1 : ℕ) : ℤ) (N ! : ℤ), mul_assoc, hsmul, ← mul_assoc, ← harg,
      ih (z + 1), Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero]
    exact congrArg (· * z) (Finset.prod_congr rfl fun r _ ↦ by push_cast; ring)

private def shiftPolyG (d m : ℕ) (z : ℤ) : ℤ :=
  Ring.choose (z + ((2 * d + m : ℕ) : ℤ) - 1) d * ∏ r ∈ Finset.range (d + m), (z + (r : ℤ))

private lemma factorial_mul_shiftPolyG (d m : ℕ) (z : ℤ) :
    (d ! : ℤ) * shiftPolyG d m z = ∏ r ∈ Finset.range (2 * d + m), (z + (r : ℤ)) := by
  dsimp only [shiftPolyG]
  rw [← mul_assoc, show z + ((2 * d + m : ℕ) : ℤ) - 1 = z + ((d + m : ℕ) : ℤ) + (d : ℤ) - 1 by
    push_cast; ring, factorial_mul_ringChoose_add_sub_one, show 2 * d + m = (d + m) + d by omega,
    Finset.prod_range_add _ (d + m) d, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun r _ ↦ by push_cast; ring

private lemma ringChoose_mul_prod_range_eq (d m : ℕ) (z w : ℤ) :
    Ring.choose (w + ((2 * d + m : ℕ) : ℤ) - 1) d * (∏ r ∈ Finset.range (d + m), (z + (r : ℤ))) =
      Ring.choose (z + (d : ℤ) - 1) d * (∏ r ∈ Finset.range m, (z + ((d + r : ℕ) : ℤ))) *
        ∏ r ∈ Finset.range d, (w + ((d + m + r : ℕ) : ℤ)) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d) : (d ! : ℤ) ≠ 0)
  have h1 := factorial_mul_ringChoose_add_sub_one d (w + ((d + m : ℕ) : ℤ))
  have h2 := factorial_mul_ringChoose_add_sub_one d z
  rw [← mul_assoc, show w + ((2 * d + m : ℕ) : ℤ) - 1 = w + ((d + m : ℕ) : ℤ) + (d : ℤ) - 1 by
    push_cast; ring, h1, ← mul_assoc, ← mul_assoc, h2, Finset.prod_range_add _ d m, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun r _ ↦ by push_cast; ring

private lemma shiftPolyG_periodic_two_pow (d m e : ℕ) (z : ℤ) :
    shiftPolyG d m (z + ((2 ^ e : ℕ) : ℤ)) ≡ shiftPolyG d m z [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  set M : ℤ := ((2 ^ e : ℕ) : ℤ)
  have hzM : ∀ r : ℕ, z + M + (r : ℤ) ≡ z + (r : ℤ) [ZMOD M] := fun r ↦
    Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  have h1 : shiftPolyG d m (z + M) ≡
      Ring.choose (z + M + ((2 * d + m : ℕ) : ℤ) - 1) d *
        ∏ r ∈ Finset.range (d + m), (z + (r : ℤ)) [ZMOD M] :=
    (Int.ModEq.refl _).mul (modEq_finset_prod _ fun r _ ↦ hzM r)
  rw [ringChoose_mul_prod_range_eq d m z (z + M)] at h1
  have h2 : Ring.choose (z + (d : ℤ) - 1) d * (∏ r ∈ Finset.range m, (z + ((d + r : ℕ) : ℤ))) *
      (∏ r ∈ Finset.range d, (z + M + ((d + m + r : ℕ) : ℤ))) ≡
    Ring.choose (z + (d : ℤ) - 1) d * (∏ r ∈ Finset.range m, (z + ((d + r : ℕ) : ℤ))) *
      (∏ r ∈ Finset.range d, (z + ((d + m + r : ℕ) : ℤ))) [ZMOD M] :=
    (Int.ModEq.refl _).mul (modEq_finset_prod _ fun r _ ↦ hzM (d + m + r))
  rw [← ringChoose_mul_prod_range_eq d m z z] at h2
  exact h1.trans h2

@[to_additive sum_filter_zero_one_eq]
private lemma prod_filter_zero_one_eq {M : Type*} [CommMonoid M] {d m : ℕ} {c : ℕ →₀ ℕ}
    (hc : c ∈ (oddPartitionTuples (2 * d + m) m).filter (fun c ↦ c 1 = 0))
    (f : ℕ → ℕ → M) (hf0 : ∀ i, f i 0 = 1) :
    ∏ i ∈ Finset.Icc 1 (2 * d + m), f i (c i) = ∏ i ∈ Finset.Icc 1 (2 * d + 1), f i (c i) := by
  have hsupp : c.support ⊆ Finset.Icc 1 (min (2 * d + m) (2 * d + 1)) := fun i hi ↦ by
    rcases Finset.mem_filter.mp hc with ⟨hc_odd, hc1⟩
    have hi_m :=
      Finset.mem_Icc.mp ((mem_partitionTuples.mp (mem_oddPartitionTuples.mp hc_odd).1).1 hi)
    have hi_b := (oddPartitionTuples_zero_one_bound hc_odd hc1).1 i (Finsupp.mem_support_iff.mp hi)
    exact Finset.mem_Icc.mpr ⟨hi_m.1, le_min hi_m.2 hi_b.2⟩
  rw [← prod_Icc_extend (min_le_left _ _) hsupp f hf0,
    prod_Icc_extend (min_le_right _ _) hsupp f hf0]

@[to_additive sum_filter_zero_one_reindex]
private lemma prod_filter_zero_one_reindex {M : Type*} [CommMonoid M] {d m : ℕ} {c : ℕ →₀ ℕ}
    (hc : c ∈ (oddPartitionTuples (2 * d + m) m).filter (fun c ↦ c 1 = 0))
    (f : ℕ → ℕ → M) (hf0 : ∀ i, f i 0 = 1) :
    ∏ i ∈ Finset.Icc 1 (2 * d + 1), f i (c i) =
      ∏ j ∈ Finset.Icc 1 d, f (2 * j + 1) (c (2 * j + 1)) := by
  have hsub : (Finset.Icc 1 d).image (2 * · + 1) ⊆ Finset.Icc 1 (2 * d + 1) := fun i hi ↦ by
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.prod_subset hsub, Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
  intro i hi1 hi2
  rcases Finset.mem_filter.mp hc with ⟨hc_odd, hc1⟩
  rcases mem_oddPartitionTuples.mp hc_odd with ⟨hc_part, heven⟩
  have hsupp := (mem_partitionTuples.mp hc_part).1
  have hci : c i = 0 := by
    rcases Nat.even_or_odd i with hi_ev | ⟨j, rfl⟩
    · by_cases hs : i ∈ c.support
      · exact heven i (hsupp hs) hi_ev
      · exact Finsupp.notMem_support_iff.mp hs
    · rcases eq_or_ne j 0 with rfl | hj0
      · exact hc1
      · exfalso; apply hi2; exact Finset.mem_image.mpr
          ⟨j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_Icc.mp hi1; omega⟩, rfl⟩
  rw [hci, hf0]

/-- Pure periodicity of the polynomial extension `romikRInvShiftPoly y d z` modulo $2^e$ with
period $2^e$ across all integers $z \in \mathbb{Z}$ (`Theorem \ref{thm:4}`, `\eqref{eq:R^(-1)a}`,
and Section 10 integer extension). -/
theorem romikRInvShiftPoly_periodic_two_pow (y : ℕ → ℤ) (d e : ℕ) (z : ℤ) :
    romikRInvShiftPoly y d (z + ((2 ^ e : ℕ) : ℤ)) ≡
      romikRInvShiftPoly y d z [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  rw [romikRInvShiftPoly_def, romikRInvShiftPoly_def]
  refine modEq_finset_sum _ fun m _ ↦ modEq_finset_sum _ fun c hc ↦ ?_
  set D : ℕ := ∏ i ∈ Finset.Icc 1 (2 * d + 1), (i ! ^ c i * (c i)!)
  set Podd : ℕ := ∏ j ∈ Finset.Icc 1 d, (2 * j + 1) ^ c (2 * j + 1)
  set Dev : ℕ := ∏ j ∈ Finset.Icc 1 d, ((2 * j)! ^ c (2 * j + 1) * (c (2 * j + 1))!)
  set Od : ℕ := ∏ j ∈ Finset.Icc 1 d, (2 * j - 1)
  have hD_eq : D = Podd * Dev := by
    dsimp only [D, Podd, Dev]
    rw [prod_filter_zero_one_reindex hc (fun i r ↦ i ! ^ r * r !) (fun _ ↦ by simp),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.factorial_succ, mul_pow, mul_assoc]
  have hD_dvd : D ∣ (2 * d + m)! := by
    dsimp only [D]; rw [← prod_filter_zero_one_eq hc (fun i r ↦ i ! ^ r * r !) (fun _ ↦ by simp)]
    exact partitionProdFactorial_dvd
      (mem_partitionTuples.mp (mem_oddPartitionTuples.mp (Finset.mem_filter.mp hc).1).1).2.2
  have hDev_dvd : Dev ∣ (2 * d)! := by
    refine evenPartitionProdFactorial_dvd (c := fun j ↦ c (2 * j + 1)) ?_
    rcases mem_partitionTuples.mp (mem_oddPartitionTuples.mp (Finset.mem_filter.mp hc).1).1 with
      ⟨_, hsumK, hsumN⟩
    rw [sum_filter_zero_one_eq hc (fun _ r ↦ r) (fun _ ↦ rfl),
      sum_filter_zero_one_reindex hc (fun _ r ↦ r) (fun _ ↦ rfl)] at hsumK
    rw [sum_filter_zero_one_eq hc (fun i r ↦ i * r) (fun _ ↦ mul_zero _),
      sum_filter_zero_one_reindex hc (fun i r ↦ i * r) (fun _ ↦ mul_zero _)] at hsumN
    have hlin : 2 * (∑ j ∈ Finset.Icc 1 d, j * c (2 * j + 1)) +
        ∑ j ∈ Finset.Icc 1 d, c (2 * j + 1) =
        ∑ j ∈ Finset.Icc 1 d, (2 * j + 1) * c (2 * j + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    omega
  have hUc_odd : Odd ((Od * Podd : ℕ) : ℤ) := by
    rw [Nat.cast_mul, cast_prod_odd_Icc, Nat.cast_prod]
    exact (odd_finset_prod _ fun j _ ↦ ⟨(j : ℤ) - 1, by ring⟩).mul
      (odd_finset_prod _ fun j _ ↦ by
        rw [Nat.cast_pow]; exact Odd.pow ⟨(j : ℤ), by push_cast; ring⟩)
  rw [← Int.natCast_ediv]
  refine modEq_of_odd_mul_modEq hUc_odd ?_
  set Y : ℤ := (-1 : ℤ) ^ m * ∏ i ∈ Finset.Icc 1 (2 * d + 1), y ((i - 1) / 2) ^ c i
  have hrew : ∀ w : ℤ, ((Od * Podd : ℕ) : ℤ) *
      ((-1 : ℤ) ^ m * (2 ^ d : ℤ) * Ring.choose ((2 * d + m : ℤ) + w - 1) (2 * d + m) *
        (((2 * d + m)! / D : ℕ) : ℤ) *
        ∏ i ∈ Finset.Icc 1 (2 * d + 1), y ((i - 1) / 2) ^ c i) =
      (((2 * d)! / Dev : ℕ) : ℤ) * Y * shiftPolyG d m w := fun w ↦ by
    have hD_pos : 0 < D := Finset.prod_pos fun _ _ ↦
      Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) (Nat.factorial_pos _)
    suffices h : ((Od * Podd : ℕ) : ℤ) * ((2 ^ d : ℤ) * Ring.choose ((2 * d + m : ℤ) + w - 1)
        (2 * d + m) * (((2 * d + m)! / D : ℕ) : ℤ)) =
        (((2 * d)! / Dev : ℕ) : ℤ) * shiftPolyG d m w by
      calc _ = (((Od * Podd : ℕ) : ℤ) * ((2 ^ d : ℤ) * Ring.choose ((2 * d + m : ℤ) + w - 1)
              (2 * d + m) * (((2 * d + m)! / D : ℕ) : ℤ))) * Y := by dsimp only [Y]; ring
        _ = _ := by rw [h]; ring
    apply mul_left_cancel₀ (a := ((D * d ! : ℕ) : ℤ))
      (Nat.cast_ne_zero.mpr (Nat.mul_pos hD_pos (Nat.factorial_pos d)).ne')
    have h1 : ((D : ℕ) : ℤ) * (((2 * d + m)! / D : ℕ) : ℤ) = (((2 * d + m)! : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hD_dvd
    have h2 : (((2 * d + m)! : ℕ) : ℤ) * Ring.choose ((2 * d + m : ℤ) + w - 1) (2 * d + m) =
        ∏ r ∈ Finset.range (2 * d + m), (w + (r : ℤ)) := by
      rw [show (2 * d + m : ℤ) + w - 1 = w + ((2 * d + m : ℕ) : ℤ) - 1 by push_cast; ring]
      exact factorial_mul_ringChoose_add_sub_one (2 * d + m) w
    have h3 : (((2 * d)! : ℕ) : ℤ) = (2 ^ d : ℤ) * (d ! : ℤ) * (Od : ℤ) := by
      exact_mod_cast factorial_two_mul_eq d
    have hD_Dev : D * ((2 * d)! / Dev) = (2 * d)! * Podd := by
      rw [hD_eq, mul_assoc, Nat.mul_div_cancel' hDev_dvd, mul_comm]
    calc ((D * d ! : ℕ) : ℤ) * (((Od * Podd : ℕ) : ℤ) * ((2 ^ d : ℤ) *
            Ring.choose ((2 * d + m : ℤ) + w - 1) (2 * d + m) *
            (((2 * d + m)! / D : ℕ) : ℤ)))
        = ((2 ^ d : ℤ) * (d ! : ℤ) * (Od : ℤ)) * (Podd : ℤ) * ((((D : ℕ) : ℤ) *
            (((2 * d + m)! / D : ℕ) : ℤ)) *
            Ring.choose ((2 * d + m : ℤ) + w - 1) (2 * d + m)) := by push_cast; ring
      _ = (((2 * d)! * Podd : ℕ) : ℤ) * ∏ r ∈ Finset.range (2 * d + m), (w + (r : ℤ)) := by
          rw [← h3, h1, h2]; push_cast; ring
      _ = ((D * ((2 * d)! / Dev) : ℕ) : ℤ) * ((d ! : ℤ) * shiftPolyG d m w) := by
          rw [hD_Dev, factorial_mul_shiftPolyG]
      _ = ((D * d ! : ℕ) : ℤ) * ((((2 * d)! / Dev : ℕ) : ℤ) * shiftPolyG d m w) := by
          push_cast; ring
  rw [hrew (z + ((2 ^ e : ℕ) : ℤ)), hrew z]
  exact (Int.ModEq.refl _).mul (shiftPolyG_periodic_two_pow d m e z)

private lemma romikRInvShiftPoly_add_mul_two_pow_modEq (y : ℕ → ℤ) (d e : ℕ) (z a : ℤ) :
    romikRInvShiftPoly y d (z + a * ((2 ^ e : ℕ) : ℤ)) ≡
      romikRInvShiftPoly y d z [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  induction a using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, ← add_assoc]
    exact (romikRInvShiftPoly_periodic_two_pow y d e _).trans ih
  | pred k ih =>
    have h := romikRInvShiftPoly_periodic_two_pow y d e (z + (-(k : ℤ) - 1) * ((2 ^ e : ℕ) : ℤ))
    rw [show z + (-(k : ℤ) - 1) * ((2 ^ e : ℕ) : ℤ) + ((2 ^ e : ℕ) : ℤ) =
      z + (-(k : ℤ)) * ((2 ^ e : ℕ) : ℤ) by ring] at h
    exact h.symm.trans ih

/-- Pure periodicity of $R_y^{-1}(k + 2n, k)$ modulo $2^e$ with period $2^e$ (`Theorem \ref{thm:4}`,
stated for any sequence $y : \mathbb{N} \to \mathbb{Z}$). -/
theorem romikRInvOf_add_two_mul_periodic_two_pow (y : ℕ → ℤ) (n e k : ℕ) :
    romikRInvOf y (k + 2 ^ e + 2 * n) (k + 2 ^ e) ≡
      romikRInvOf y (k + 2 * n) k [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  rw [romikRInvOf_add_two_mul, romikRInvOf_add_two_mul, Nat.cast_add]
  exact romikRInvShiftPoly_periodic_two_pow y n e (k : ℤ)

/-- Pure periodicity of Romik's inverse-matrix entries $R^{-1}(k + 2n, k)$ modulo $2^e$ with period
$2^e$ (`Theorem \ref{thm:4}` specialized to $y = u$). -/
theorem romikRInv_add_two_mul_periodic_two_pow (n e k : ℕ) :
    romikRInv (k + 2 ^ e + 2 * n) (k + 2 ^ e) ≡
      romikRInv (k + 2 * n) k [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  rw [romikRInv_def, romikRInv_def]; exact romikRInvOf_add_two_mul_periodic_two_pow romikU n e k

end PeriodicityRInv

section PeriodicityRomikD

private lemma two_pow_dvd_romikRInvShiftPoly (y : ℕ → ℤ) {e j : ℕ} (hej : e ≤ j) (z : ℤ) :
    ((2 ^ e : ℕ) : ℤ) ∣ romikRInvShiftPoly y j z := by
  rw [romikRInvShiftPoly_def]
  refine Finset.dvd_sum fun m _ ↦ Finset.dvd_sum fun _ _ ↦ ?_
  have h2 : ((2 ^ e : ℕ) : ℤ) ∣ (2 ^ j : ℤ) := by push_cast; exact pow_dvd_pow 2 hej
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right h2 _) _) _) _

private lemma romikD_modEq_sum_range (e : ℕ) {vExt : ℤ → ℤ}
    (hv : ∀ m : ℕ, romikV m ≡ vExt (m : ℤ) [ZMOD ((2 ^ e : ℕ) : ℤ)]) (n : ℕ) :
    romikD n ≡ ∑ j ∈ Finset.range e,
      romikRInvShiftPoly romikU j (2 * (n : ℤ) - 2 * (j : ℤ)) * vExt ((n : ℤ) - (j : ℤ))
      [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  let g (j : ℕ) : ℤ :=
    romikRInvShiftPoly romikU j (2 * (n : ℤ) - 2 * (j : ℤ)) * vExt ((n : ℤ) - (j : ℤ))
  have hbase : romikD n ≡ ∑ j ∈ Finset.range (n + 1), g j [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
    rw [romikD_eq_sum_romikRInv_mul_romikV,
      ← Finset.sum_range_reflect (fun k ↦ romikRInv (2 * n) (2 * k) * romikV k) (n + 1)]
    simp only [Nat.add_sub_cancel]; refine modEq_finset_sum _ fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [romikRInv_def, show 2 * n = 2 * (n - j) + 2 * j by omega, romikRInvOf_add_two_mul,
      show ((2 * (n - j) : ℕ) : ℤ) = 2 * (n : ℤ) - 2 * (j : ℤ) by omega]
    exact (Int.ModEq.refl _).mul ((hv (n - j)).trans
      (by rw [show ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) by omega]))
  refine hbase.trans ?_
  rcases le_or_gt (n + 1) e with hle | hgt
  · rw [Finset.sum_subset (Finset.range_mono hle) fun j _ hjn ↦ by
      have hnj : n < j := by rw [Finset.mem_range] at hjn; omega
      dsimp only [g]
      rw [romikRInvShiftPoly_eq_zero_of_neg romikU j (by omega) (by omega), zero_mul]]
  · rw [← Finset.sum_range_add_sum_Ico g (by omega : e ≤ n + 1)]
    have h0 : ∑ j ∈ Finset.Ico e (n + 1), g j ≡ 0 [ZMOD ((2 ^ e : ℕ) : ℤ)] :=
      modEq_zero_finset_sum _ fun j hj ↦ Int.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (two_pow_dvd_romikRInvShiftPoly romikU (Finset.mem_Ico.mp hj).1 _) _)
    have hadd := (Int.ModEq.refl (∑ j ∈ Finset.range e, g j)).add h0
    rwa [add_zero] at hadd

/-- Pure periodicity of Romik's Taylor-coefficient sequence $d(n)$ modulo $2^e$ with period
$2^{e-1}$ for every $e \ge 3$ (`Theorem \ref{thm:11}`, part 1, and `Theorem \ref{thm:main}`,
part 3). -/
theorem romikD_periodic_two_pow {e : ℕ} (he : 3 ≤ e) (n : ℕ) :
    romikD (n + 2 ^ (e - 1)) ≡ romikD n [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  set P : ℕ := 2 ^ (e - 1)
  let vExt (z : ℤ) : ℤ := romikV (z % (P : ℤ)).toNat
  have hv : ∀ m : ℕ, romikV m ≡ vExt (m : ℤ) [ZMOD ((2 ^ e : ℕ) : ℤ)] := fun m ↦ by
    dsimp only [vExt]; rw [← Int.natCast_emod, Int.toNat_natCast]
    have hm_eq : m = m % P + (m / P) * P := by have := Nat.div_add_mod m P; linarith
    obtain ⟨k₁, hk₁⟩ := odd_pi3 1; obtain ⟨k₂, hk₂⟩ := odd_pi3 2
    conv_lhs => rw [hm_eq, romikV_def]
    simpa [romikV_def] using genRecV_add_mul_two_pow_modEq (x := fun j ↦ (pi3 j : ℤ))
      (by simp) ⟨k₁, by exact_mod_cast hk₁⟩ ⟨k₂, by exact_mod_cast hk₂⟩ he (m % P) (m / P)
  refine (romikD_modEq_sum_range e hv (n + P)).trans
    ((modEq_finset_sum _ fun j _ ↦ ?_).trans (romikD_modEq_sum_range e hv n).symm)
  have hv_shift : vExt (((n + P : ℕ) : ℤ) - (j : ℤ)) = vExt ((n : ℤ) - (j : ℤ)) := by
    dsimp only [vExt]
    rw [show ((n + P : ℕ) : ℤ) - (j : ℤ) = ((n : ℤ) - (j : ℤ)) + (P : ℤ) by push_cast; ring,
      Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]
  have h2P : 2 * (P : ℤ) = ((2 ^ e : ℕ) : ℤ) := by
    dsimp only [P]; exact_mod_cast
      (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)] : 2 * 2 ^ (e - 1) = 2 ^ e)
  have harg : 2 * ((n + P : ℕ) : ℤ) - 2 * (j : ℤ) =
      (2 * (n : ℤ) - 2 * (j : ℤ)) + ((2 ^ e : ℕ) : ℤ) := by rw [Nat.cast_add]; linarith
  rw [hv_shift, harg]
  exact (romikRInvShiftPoly_periodic_two_pow romikU j e _).mul (Int.ModEq.refl _)

/-- Multi-period form of `romikD_periodic_two_pow`: $d(n + a 2^{e-1}) \equiv d(n) \pmod{2^e}$ for
all $e \ge 3$ and $n, a \ge 0$. -/
theorem romikD_add_mul_two_pow_modEq {e : ℕ} (he : 3 ≤ e) (n a : ℕ) :
    romikD (n + a * 2 ^ (e - 1)) ≡ romikD n [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, ← add_assoc]; exact (romikD_periodic_two_pow he _).trans ih

private lemma romikD_modEq_romikV_four (n : ℕ) : romikD n ≡ romikV n [ZMOD 4] := by
  let vExt (z : ℤ) : ℤ := romikV (z % 4).toNat
  have hv : ∀ m : ℕ, romikV m ≡ vExt (m : ℤ) [ZMOD ((2 ^ 2 : ℕ) : ℤ)] := fun m ↦ by
    dsimp only [vExt]
    rw [show ((m : ℤ) % (4 : ℤ)).toNat = m % 4 by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, ← Int.natCast_emod, Int.toNat_natCast],
      show ((2 ^ 2 : ℕ) : ℤ) = 4 by rfl]
    have h2 := romikV_mod_four (m % 4); rw [Nat.mod_mod] at h2
    exact (romikV_mod_four m).trans h2.symm
  have hd := romikD_modEq_sum_range 2 hv n
  rw [show ((2 ^ 2 : ℕ) : ℤ) = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_one] at hd
  have hj0 : romikRInvShiftPoly romikU 0 (2 * (n : ℤ) - 2 * ((0 : ℕ) : ℤ)) *
      vExt ((n : ℤ) - ((0 : ℕ) : ℤ)) ≡ romikV n [ZMOD 4] := by
    have hr0 : romikRInvShiftPoly romikU 0 (2 * (n : ℤ) - 2 * ((0 : ℕ) : ℤ)) = 1 := by
      have := romikRInvOf_add_two_mul romikU 0 (2 * n)
      rw [mul_zero, add_zero, romikRInvOf_self] at this; simpa using this.symm
    rw [hr0, one_mul, Nat.cast_zero, sub_zero]; exact (hv n).symm
  have hr1 : romikRInvShiftPoly romikU 1 (2 * (n : ℤ) - 2 * ((1 : ℕ) : ℤ)) ≡ 0 [ZMOD 4] := by
    rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hper := romikRInvShiftPoly_add_mul_two_pow_modEq romikU 1 2 (-2) (q : ℤ)
      rw [romikRInvShiftPoly_eq_zero_of_neg romikU 1 (k := -2) (by omega) (by omega),
        show ((2 ^ 2 : ℕ) : ℤ) = 4 by rfl] at hper
      rwa [show 2 * ((q + q : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) = -2 + (q : ℤ) * 4 by push_cast; ring]
    · have hper := romikRInvShiftPoly_add_mul_two_pow_modEq romikU 1 2 0 (q : ℤ)
      rw [romikRInvShiftPoly_eq_zero_of_nonpos romikU (le_refl 1) (k := 0) (by omega) (le_refl 0),
        show ((2 ^ 2 : ℕ) : ℤ) = 4 by rfl] at hper
      rwa [show 2 * ((2 * q + 1 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) = 0 + (q : ℤ) * 4 by
        push_cast; ring]
  have h := hd.trans (hj0.add (by simpa using hr1.mul (Int.ModEq.refl _)))
  rwa [add_zero] at h

/-- Modulo $4$, Romik's sequence $(d(n))_{n \ge 0}$ has repeating residue pattern $1, 1, 3, 3$
(`Theorem \ref{thm:11}`, part 2). -/
theorem romikD_mod_four (n : ℕ) :
    romikD n ≡ (if n % 4 = 0 ∨ n % 4 = 1 then 1 else 3) [ZMOD 4] :=
  (romikD_modEq_romikV_four n).trans (romikV_mod_four n)

/-- Pure periodicity of $d(n)$ modulo $4$ with period $4$ (`Theorem \ref{thm:11}`, part 2). -/
theorem romikD_periodic_four (n : ℕ) : romikD (n + 4) ≡ romikD n [ZMOD 4] := by
  have h1 := romikD_mod_four (n + 4); rw [Nat.add_mod_right] at h1
  exact h1.trans (romikD_mod_four n).symm

/-- Modulo $2$, $(d(n))_{n \ge 0}$ is the all-$1$ sequence. -/
theorem romikD_mod_two (n : ℕ) : romikD n ≡ 1 [ZMOD 2] :=
  ((romikD_modEq_romikV_four n).of_dvd ⟨2, rfl⟩).trans (romikV_mod_two n)

/-- Every Taylor coefficient $d(n)$ in Romik's sequence is odd. -/
theorem romikD_odd (n : ℕ) : Odd (romikD n) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (romikD_mod_two n); exact ⟨-k, by linarith⟩

end PeriodicityRomikD

end Papers.arxiv_2304_11471

end
