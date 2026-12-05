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
public import Papers.arxiv_2304_11471.TwoAdicValuations

/-!
# Periodicity of $v(n)$ Modulo Powers of $2$ ($e \ge 3$)

This module formalizes the first part of Section 8 of Krattenthaler and Müller
(`arXiv:2304.11471`), proving pure periodicity modulo $2^e$ ($e \ge 3$) with period $2^{e-1}$ for
the generalized sequence $v_{\mathbf{x}}(n)$ (`genRecV`) and Romik's auxiliary sequence $v(n)$
(`romikV`) under standard Lean axioms.

## Main declarations

* `genRecV_add_mul_two_pow_modEq`: multi-period congruence
  $v_{\mathbf{x}}(n + a 2^{e-1}) \equiv v_{\mathbf{x}}(n) \pmod{2^e}$ when $x(0) = 1$, $x(1)$ and
  $x(2)$ are odd, and $e \ge 3$.
* `genRecV_periodic_two_pow`: pure periodicity of $v_{\mathbf{x}}(n)$ modulo $2^e$ with period
  $2^{e-1}$ for $e \ge 3$.
* `romikV_periodic_two_pow`: pure periodicity of Romik's auxiliary sequence $v(n)$ modulo $2^e$
  with period $2^{e-1}$ for $e \ge 3$.

## Source correspondence

* `main.tex` (`arXiv:2304.11471`, Section 8 `\label{sec:6}`):
  * Theorem `\ref{prop:2}` (`\eqref{eq:cong1}`--`\eqref{eq:cong4}`):
    `genRecV_add_mul_two_pow_modEq`, `genRecV_periodic_two_pow`, `romikV_periodic_two_pow`.

## Formalization Notes

None.
-/

public section

open scoped Finset Nat

namespace Papers.arxiv_2304_11471

section TwoAdicArithmetic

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

private lemma even_mul_two_pow_pred {e : ℕ} (he : 2 ≤ e) (a : ℕ) : Even (a * 2 ^ (e - 1)) := by
  rw [show e - 1 = (e - 2) + 1 by omega, pow_succ']; exact (even_two_mul _).mul_left a

private lemma four_le_two_pow_pred {e : ℕ} (he : 3 ≤ e) : 4 ≤ 2 ^ (e - 1) := by
  have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ e - 1); omega

private lemma odd_sq_modEq_eight {u : ℤ} (hu : Odd u) : u ^ 2 ≡ 1 [ZMOD 8] := by
  obtain ⟨k, rfl⟩ := hu; obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact Int.modEq_iff_dvd.mpr ⟨-m, by linear_combination -4 * hm⟩

private lemma odd_pow_mul_two_pow_modEq_one {u : ℤ} (hu : Odd u) {e : ℕ} (he : 3 ≤ e) (a : ℕ) :
    u ^ (a * 2 ^ (e - 1)) ≡ 1 [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  have hsub : ∀ d : ℕ, u ^ (2 ^ (d + 1)) ≡ 1 [ZMOD ((2 ^ (d + 3) : ℕ) : ℤ)] := fun d ↦ by
    induction d with
    | zero => simpa using odd_sq_modEq_eight hu
    | succ d ih =>
      obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp ih
      rw [pow_succ 2 (d + 1), pow_mul,
        show u ^ 2 ^ (d + 1) = 1 - ((2 ^ (d + 3) : ℕ) : ℤ) * c by linarith]
      refine Int.modEq_iff_dvd.mpr ⟨c - c ^ 2 * ((2 ^ (d + 2) : ℕ) : ℤ), ?_⟩
      push_cast; rw [show d + 1 + 3 = (d + 2) + 2 by omega, show d + 3 = (d + 2) + 1 by omega]; ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [show a * 2 ^ (3 + d - 1) = 2 ^ (d + 1) * (2 * a) by
    rw [show 3 + d - 1 = (d + 1) + 1 by omega, pow_succ]; ring, pow_mul]
  simpa [add_comm 3 d] using (hsub d).pow (2 * a)

private lemma prod_odd_range_zero_modEq_one {e : ℕ} (he : 3 ≤ e) :
    (∏ j ∈ Finset.range (2 ^ (e - 1)), (2 * (j : ℤ) + 1)) ≡ 1 [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  induction d with
  | zero => decide
  | succ d ih =>
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp (ih (Nat.le_add_right 3 d))
    set M : ℕ := 2 ^ (3 + d); set P : ℕ := 2 ^ (3 + d - 1)
    have h2P : 2 * (P : ℤ) = (M : ℤ) := by
      exact_mod_cast (by rw [← pow_succ', show 3 + d - 1 + 1 = 3 + d by omega] : 2 * P = M)
    have hM2 : ((2 ^ (3 + (d + 1)) : ℕ) : ℤ) = 2 * (M : ℤ) := by
      exact_mod_cast (by rw [show 3 + (d + 1) = (3 + d) + 1 by omega, pow_succ'] :
        2 ^ (3 + (d + 1)) = 2 * M)
    rw [show 2 ^ (3 + (d + 1) - 1) = P + P by
      dsimp only [P]; rw [show 3 + (d + 1) - 1 = (3 + d - 1) + 1 by omega, pow_succ', two_mul],
      Finset.prod_range_add]
    have hprod2 := modEq_finset_prod (Finset.range P) fun j _ ↦ (Int.modEq_iff_dvd.mpr
      ⟨(j : ℤ), by rw [hM2]; push_cast; linear_combination -h2P⟩ :
      2 * ((P + j : ℕ) : ℤ) + 1 ≡ (2 * (j : ℤ) + 1) * (1 + (M : ℤ))
        [ZMOD ((2 ^ (3 + (d + 1)) : ℕ) : ℤ)])
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod2
    have h1M_P : (1 + (M : ℤ)) ^ P ≡ 1 [ZMOD ((2 ^ (3 + (d + 1)) : ℕ) : ℤ)] := by
      have hsq : (1 + (M : ℤ)) ^ 2 ≡ 1 [ZMOD ((2 ^ (3 + (d + 1)) : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨-1 - ((2 ^ (2 + d) : ℕ) : ℤ), by
          dsimp only [M]; push_cast
          rw [show 3 + (d + 1) = (2 + d) + 2 by omega, show 3 + d = (2 + d) + 1 by omega]; ring⟩
      rw [show P = 2 * 2 ^ (1 + d) by
        dsimp only [P]; rw [show 3 + d - 1 = (1 + d) + 1 by omega, pow_succ'], pow_mul]
      simpa using hsq.pow (2 ^ (1 + d))
    have hPe_sq : (∏ j ∈ Finset.range P, (2 * (j : ℤ) + 1)) ^ 2 ≡ 1
        [ZMOD ((2 ^ (3 + (d + 1)) : ℕ) : ℤ)] := by
      rw [show (∏ j ∈ Finset.range P, (2 * (j : ℤ) + 1)) = 1 - (M : ℤ) * c by linarith]
      refine Int.modEq_iff_dvd.mpr ⟨c - c ^ 2 * ((2 ^ (2 + d) : ℕ) : ℤ), ?_⟩
      dsimp only [M]; push_cast
      rw [show 3 + (d + 1) = (2 + d) + 2 by omega, show 3 + d = (2 + d) + 1 by omega]; ring
    refine ((Int.ModEq.refl _).mul hprod2).trans ?_
    rw [← mul_assoc, ← sq]; simpa using hPe_sq.mul h1M_P

private lemma prod_odd_range_modEq_one {e : ℕ} (he : 3 ≤ e) (m : ℤ) :
    (∏ j ∈ Finset.range (2 ^ (e - 1)), (2 * (m + (j : ℤ)) + 1)) ≡ 1 [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  have hshift : ∀ z : ℤ,
      (∏ j ∈ Finset.range (2 ^ (e - 1)), (2 * (z + 1 + (j : ℤ)) + 1)) ≡
        (∏ j ∈ Finset.range (2 ^ (e - 1)), (2 * (z + (j : ℤ)) + 1)) [ZMOD ((2 ^ e : ℕ) : ℤ)] :=
    fun z ↦ by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_pos (by omega : 0 < 2) (e - 1)).ne'
      rw [hr, Finset.prod_range_succ, Finset.prod_range_succ' (fun j ↦ 2 * (z + (j : ℤ)) + 1) r,
        show (∏ j ∈ Finset.range r, (2 * (z + 1 + (j : ℤ)) + 1)) =
          ∏ j ∈ Finset.range r, (2 * (z + ((j + 1 : ℕ) : ℤ)) + 1) from
          Finset.prod_congr rfl fun j _ ↦ by push_cast; ring]
      refine (Int.ModEq.refl _).mul (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
      have h2r : 2 * ((r + 1 : ℕ) : ℤ) = ((2 ^ e : ℕ) : ℤ) := by
        rw [← hr]; exact_mod_cast
          (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)] : 2 * 2 ^ (e - 1) = 2 ^ e)
      push_cast at h2r ⊢; linear_combination -h2r
  induction m using Int.induction_on with
  | zero => simpa using prod_odd_range_zero_modEq_one he
  | succ k ih => exact (hshift k).trans ih
  | pred k ih => have h := hshift (-↑k - 1); rw [sub_add_cancel] at h; exact h.symm.trans ih

private lemma prod_odd_Icc_add_mul_two_pow {e : ℕ} (he : 3 ≤ e) (k a : ℕ) :
    (∏ j ∈ Finset.Icc 1 (k + a * 2 ^ (e - 1)), (2 * (j : ℤ) - 1)) ≡
      (∏ j ∈ Finset.Icc 1 k, (2 * (j : ℤ) - 1)) [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hsplit : ∀ A B : ℕ,
        Finset.Icc 1 (A + B) = Finset.Icc 1 A ∪ Finset.Ico (A + 1) (A + 1 + B) :=
      fun A B ↦ by ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    rw [Nat.succ_mul, ← add_assoc, hsplit,
      Finset.prod_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega),
      Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left,
      show (∏ j ∈ Finset.range (2 ^ (e - 1)), (2 * ((k + a * 2 ^ (e - 1) + 1 + j : ℕ) : ℤ) - 1)) =
        ∏ j ∈ Finset.range (2 ^ (e - 1)), (2 * (((k + a * 2 ^ (e - 1) : ℕ) : ℤ) + (j : ℤ)) + 1) from
        Finset.prod_congr rfl fun j _ ↦ by push_cast; ring]
    simpa using ih.mul (prod_odd_range_modEq_one he ((k + a * 2 ^ (e - 1) : ℕ) : ℤ))

private lemma prod_odd_Icc_pred_mul_neg_one {e : ℕ} (he : 3 ≤ e) {a : ℕ} (ha : 1 ≤ a) :
    (∏ j ∈ Finset.Icc 1 (a * 2 ^ (e - 1) - 1), (2 * (j : ℤ) - 1)) * (-1 : ℤ) ≡ 1
      [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  set P := 2 ^ (e - 1)
  have haP : 1 ≤ a * P := le_trans (by omega) (Nat.mul_le_mul ha (four_le_two_pow_pred he))
  have hfull := prod_odd_Icc_add_mul_two_pow he 0 a
  rw [zero_add, show Finset.Icc 1 0 = ∅ by decide, Finset.prod_empty] at hfull
  have hsp : (∏ j ∈ Finset.Icc 1 (a * P), (2 * (j : ℤ) - 1)) =
      (∏ j ∈ Finset.Icc 1 (a * P - 1), (2 * (j : ℤ) - 1)) * (2 * (a : ℤ) * (P : ℤ) - 1) := by
    conv_lhs => rw [show a * P = (a * P - 1) + 1 by omega, Finset.prod_Icc_succ_top (by omega)]
    push_cast; rw [Nat.cast_sub haP]; push_cast; ring
  have hlast : (2 * (a : ℤ) * (P : ℤ) - 1) ≡ -1 [ZMOD ((2 ^ e : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-(a : ℤ), by
      have h2P : 2 * (P : ℤ) = ((2 ^ e : ℕ) : ℤ) := by
        exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)] : 2 * P = 2 ^ e)
      linear_combination -(a : ℤ) * h2P⟩
  exact ((Int.ModEq.refl _).mul hlast).symm.trans (hsp ▸ hfull)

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

private lemma factorial_eq_mul_prod_Ioc {a b : ℕ} (hab : a ≤ b) :
    b ! = a ! * ∏ i ∈ Finset.Ioc a b, i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega, Nat.factorial_succ, ih (Nat.le_add_right a d),
      Finset.prod_Ioc_succ_top (Nat.le_add_right a d)]; ring

private lemma padicValNat_two_le_of_lt_pow {i r : ℕ} (hi1 : 1 ≤ i) (hi_lt : i < 2 ^ r) :
    padicValNat 2 i ≤ r := by
  by_contra! hgt
  have hdvd : 2 ^ padicValNat 2 i ∣ i := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two]; exact Nat.ordProj_dvd i 2
  have := Nat.le_of_dvd (by omega) hdvd; have := Nat.pow_lt_pow_right (by omega : 1 < 2) hgt; omega

private lemma odd_div_pow_padicValNat_two {i : ℕ} (hi : 1 ≤ i) :
    Odd (i / 2 ^ padicValNat 2 i) := by
  have hv : padicValNat 2 i = i.factorization 2 := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two]
  by_contra hnot; obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot; rw [hv] at hm
  have hdvd_succ : 2 ^ (i.factorization 2 + 1) ∣ i := by
    refine ⟨m, ?_⟩
    have hmul := Nat.div_mul_cancel (Nat.ordProj_dvd i 2)
    rw [hm] at hmul
    calc i = (m + m) * 2 ^ i.factorization 2 := hmul.symm
      _ = 2 ^ (i.factorization 2 + 1) * m := by rw [pow_succ]; ring
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdvd_succ; omega

end TwoAdicArithmetic

section PeriodicityGenV

private noncomputable def pairTuple (m b : ℕ) : ℕ →₀ ℕ :=
  Finsupp.single 1 (m - 2 * b) + Finsupp.single 2 b

private noncomputable def isBoundaryB (m : ℕ) (c : ℕ →₀ ℕ) : Bool :=
  decide (c = pairTuple m 0) || (decide (2 ≤ m) && decide (c = pairTuple m 1)) ||
    (decide (4 ≤ m) && decide (c = pairTuple m 2))

private lemma pairTuple_zero (m : ℕ) : pairTuple m 0 = Finsupp.single 1 m := by simp [pairTuple]

private lemma isBoundaryB_eq_true_iff (m : ℕ) (c : ℕ →₀ ℕ) :
    isBoundaryB m c = true ↔
      c = pairTuple m 0 ∨ (2 ≤ m ∧ c = pairTuple m 1) ∨ (4 ≤ m ∧ c = pairTuple m 2) := by
  simp [isBoundaryB, or_assoc]

private lemma not_isBoundaryB_iff_not_exc {m : ℕ} {c : ℕ →₀ ℕ} :
    isBoundaryB m c = false ↔
      c ≠ Finsupp.single 1 m ∧ ¬ (2 ≤ m ∧ c = Finsupp.single 1 (m - 2) + Finsupp.single 2 1) ∧
        ¬ (4 ≤ m ∧ c = Finsupp.single 1 (m - 4) + Finsupp.single 2 2) := by
  rw [Bool.eq_false_iff, ne_eq, isBoundaryB_eq_true_iff, pairTuple_zero]
  simp only [pairTuple, Nat.mul_one]; tauto

private lemma pairTuple_spec {m b : ℕ} (hm : 1 ≤ m) (hmb : 2 * b ≤ m) :
    pairTuple m b ∈ partitionTuples m (m - b) ∧
      (∏ i ∈ Finset.Icc 1 m, ((2 * i)! ^ pairTuple m b i * (pairTuple m b i)!) =
        2 ^ (m - 2 * b) * (m - 2 * b)! * (24 ^ b * b !)) ∧
      ∀ x : ℕ → ℤ, ∏ i ∈ Finset.Icc 1 m, x i ^ pairTuple m b i = x 1 ^ (m - 2 * b) * x 2 ^ b := by
  rcases eq_or_ne b 0 with rfl | hb
  · have h1 : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
    rw [pairTuple_zero]
    refine ⟨mem_partitionTuples.mpr ⟨Finsupp.support_single_subset.trans
      (Finset.singleton_subset_iff.mpr h1),
      by rw [Finset.sum_eq_single 1 (fun i _ hi ↦ by simp [hi]) (absurd h1)]; simp,
      by rw [Finset.sum_eq_single 1 (fun i _ hi ↦ by simp [hi]) (absurd h1)]; simp⟩,
      by rw [Finset.prod_eq_single 1 (fun i _ hi ↦ by simp [hi]) (absurd h1)]
         norm_num [Nat.factorial],
      fun x ↦ by rw [Finset.prod_eq_single 1 (fun i _ hi ↦ by simp [hi]) (absurd h1)]; simp⟩
  · have h12 : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 m := fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hi ⊢; omega
    have hzero : ∀ i ∉ ({1, 2} : Finset ℕ), pairTuple m b i = 0 := fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [pairTuple, hi.1, hi.2]
    have hsupp : (pairTuple m b).support ⊆ Finset.Icc 1 m := fun i hi ↦ by
      by_contra hni; exact (Finsupp.mem_support_iff.mp hi) (hzero i fun h ↦ hni (h12 h))
    have h2f : 2 ! = 2 := by decide
    have h4f : 4 ! = 24 := by decide
    refine ⟨mem_partitionTuples.mpr ⟨hsupp, ?_, ?_⟩, ?_, fun x ↦ ?_⟩
    · rw [← Finset.sum_subset h12 (fun i _ hni ↦ hzero i hni), Finset.sum_pair (by decide)]
      simp only [pairTuple, Finsupp.add_apply]; simp; omega
    · rw [← Finset.sum_subset h12 (fun i _ hni ↦ by simp [hzero i hni]),
        Finset.sum_pair (by decide)]; simp only [pairTuple, Finsupp.add_apply]; simp; omega
    · rw [← Finset.prod_subset h12 (fun i _ hni ↦ by simp [hzero i hni]),
        Finset.prod_pair (by decide)]; simp [pairTuple, h2f, h4f]
    · rw [← Finset.prod_subset h12 (fun i _ hni ↦ by simp [hzero i hni]),
        Finset.prod_pair (by decide)]; simp [pairTuple]

private lemma mem_partitionTuples_add_single_one {n k M : ℕ} (hn1 : 1 ≤ n)
    {c : ℕ →₀ ℕ} (hc : c ∈ partitionTuples n k) :
    (c + Finsupp.single 1 M).support ⊆ Finset.Icc 1 n ∧
      c + Finsupp.single 1 M ∈ partitionTuples (n + M) (k + M) := by
  obtain ⟨hsupp, hsumK, hsumN⟩ := mem_partitionTuples.mp hc
  have h1n : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩
  have hsupp' : (c + Finsupp.single 1 M).support ⊆ Finset.Icc 1 n := fun i hi ↦
    (Finset.mem_union.mp (Finsupp.support_add hi)).elim (fun h ↦ hsupp h)
      fun h ↦ (Finset.mem_singleton.mp (Finsupp.support_single_subset h)) ▸ h1n
  have hs1K : ∑ i ∈ Finset.Icc 1 n, (Finsupp.single 1 M : ℕ →₀ ℕ) i = M := by
    rw [Finset.sum_eq_single 1 (fun i _ hi ↦ by simp [hi]) (absurd h1n)]; simp
  have hs1N : ∑ i ∈ Finset.Icc 1 n, i * (Finsupp.single 1 M : ℕ →₀ ℕ) i = M := by
    rw [Finset.sum_eq_single 1 (fun i _ hi ↦ by simp [hi]) (absurd h1n)]; simp
  refine ⟨hsupp', mem_partitionTuples.mpr
    ⟨hsupp'.trans (Finset.Icc_subset_Icc_right (Nat.le_add_right n M)), ?_, ?_⟩⟩
  · rw [← sum_Icc_extend (Nat.le_add_right n M) hsupp' (fun _ r ↦ r) (fun _ ↦ rfl)]
    simp_rw [Finsupp.add_apply, Finset.sum_add_distrib, hsumK, hs1K]
  · rw [← sum_Icc_extend (Nat.le_add_right n M) hsupp' (fun i r ↦ i * r) (fun _ ↦ mul_zero _)]
    simp_rw [Finsupp.add_apply, mul_add, Finset.sum_add_distrib, hsumN, hs1N]

private lemma prod_Icc_add_single_one {n N M : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {c : ℕ →₀ ℕ} (hsupp : (c + Finsupp.single 1 M).support ⊆ Finset.Icc 1 n)
    {α : Type*} [CommMonoid α] (f : ℕ → ℕ → α) (hf0 : ∀ i, f i 0 = 1) :
    f 1 (c 1) * ∏ i ∈ Finset.Icc 1 N, f i ((c + Finsupp.single 1 M : ℕ →₀ ℕ) i) =
      f 1 (c 1 + M) * ∏ i ∈ Finset.Icc 1 n, f i (c i) := by
  have h1n : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩
  rw [← prod_Icc_extend hnN hsupp f hf0, ← Finset.mul_prod_erase (Finset.Icc 1 n) _ h1n,
    ← Finset.mul_prod_erase (Finset.Icc 1 n) (fun i ↦ f i (c i)) h1n]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  have her : ∏ i ∈ (Finset.Icc 1 n).erase 1, f i (c i + (Finsupp.single 1 M : ℕ →₀ ℕ) i) =
      ∏ i ∈ (Finset.Icc 1 n).erase 1, f i (c i) := Finset.prod_congr rfl fun i hi ↦ by
    simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
  rw [her, mul_left_comm]

private lemma sum_partitionTuples_split_boundary {m : ℕ} (hm : 1 ≤ m) (f : ℕ → (ℕ →₀ ℕ) → ℤ) :
    (∑ k ∈ Finset.Icc 1 m, ∑ c ∈ partitionTuples m k, f k c) =
      f m (pairTuple m 0) + (if 2 ≤ m then f (m - 1) (pairTuple m 1) else 0) +
        (if 4 ≤ m then f (m - 2) (pairTuple m 2) else 0) +
        ∑ k ∈ Finset.Icc 1 m,
          ∑ c ∈ (partitionTuples m k).filter (fun c ↦ !isBoundaryB m c), f k c := by
  have hsplit : (∑ k ∈ Finset.Icc 1 m, ∑ c ∈ partitionTuples m k, f k c) =
      (∑ k ∈ Finset.Icc 1 m, ∑ c ∈ (partitionTuples m k).filter (fun c ↦ isBoundaryB m c), f k c) +
        ∑ k ∈ Finset.Icc 1 m,
          ∑ c ∈ (partitionTuples m k).filter (fun c ↦ !isBoundaryB m c), f k c := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
      simpa using (Finset.sum_filter_add_sum_filter_not (partitionTuples m k)
        (fun c ↦ isBoundaryB m c = true) (f k)).symm
  rw [hsplit]; congr 1
  let s0 : Finset (Σ _ : ℕ, ℕ →₀ ℕ) := {⟨m, pairTuple m 0⟩}
  let s1 : Finset (Σ _ : ℕ, ℕ →₀ ℕ) := if 2 ≤ m then {⟨m - 1, pairTuple m 1⟩} else ∅
  let s2 : Finset (Σ _ : ℕ, ℕ →₀ ℕ) := if 4 ≤ m then {⟨m - 2, pairTuple m 2⟩} else ∅
  have hsig :
      (Finset.Icc 1 m).sigma (fun k ↦ (partitionTuples m k).filter (fun c ↦ isBoundaryB m c)) =
        (s0 ∪ s1) ∪ s2 := by
    ext ⟨k, c⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, isBoundaryB_eq_true_iff,
      Finset.mem_union, s0, s1, s2]
    have hmem_ite : ∀ (P : Prop) [Decidable P] (a x : Σ _ : ℕ, ℕ →₀ ℕ),
        x ∈ (if P then ({a} : Finset _) else ∅) ↔ P ∧ x = a := fun P _ a x ↦ by
      split_ifs <;> simp [*]
    rw [hmem_ite, hmem_ite, Finset.mem_singleton]; constructor
    · rintro ⟨_, hc, rfl | ⟨hm2, rfl⟩ | ⟨hm4, rfl⟩⟩
      · have hkm := (mem_partitionTuples.mp hc).2.1.symm.trans
          (mem_partitionTuples.mp (pairTuple_spec hm (b := 0) (by omega)).1).2.1
        simp only [Nat.sub_zero] at hkm; exact Or.inl (Or.inl (by subst hkm; rfl))
      · have hkm := (mem_partitionTuples.mp hc).2.1.symm.trans
          (mem_partitionTuples.mp (pairTuple_spec hm (b := 1) (by omega)).1).2.1
        exact Or.inl (Or.inr ⟨hm2, by subst hkm; rfl⟩)
      · have hkm := (mem_partitionTuples.mp hc).2.1.symm.trans
          (mem_partitionTuples.mp (pairTuple_spec hm (b := 2) (by omega)).1).2.1
        exact Or.inr ⟨hm4, by subst hkm; rfl⟩
    · rintro ((h | ⟨hm2, h⟩) | ⟨hm4, h⟩) <;> cases h
      · exact ⟨⟨hm, le_rfl⟩, by simpa using (pairTuple_spec hm (b := 0) (by omega)).1, Or.inl rfl⟩
      · exact ⟨⟨by omega, by omega⟩, (pairTuple_spec hm (b := 1) (by omega)).1,
          Or.inr (Or.inl ⟨hm2, rfl⟩)⟩
      · exact ⟨⟨by omega, by omega⟩, (pairTuple_spec hm (b := 2) (by omega)).1,
          Or.inr (Or.inr ⟨hm4, rfl⟩)⟩
  have hd01 : Disjoint s0 s1 := Finset.disjoint_left.mpr fun ⟨k, c⟩ h0 h1 ↦ by
    dsimp only [s0, s1] at h0 h1; split_ifs at h1 <;> simp at h0 h1; omega
  have hd012 : Disjoint (s0 ∪ s1) s2 := Finset.disjoint_left.mpr fun ⟨k, c⟩ h01 h2 ↦ by
    dsimp only [s0, s1, s2] at h01 h2
    split_ifs at h2 with hm4
    · simp only [Finset.mem_singleton, Sigma.mk.inj_iff] at h2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · simp only [Finset.mem_singleton, Sigma.mk.inj_iff] at h0; omega
      · split_ifs at h1 with hm2
        · simp only [Finset.mem_singleton, Sigma.mk.inj_iff] at h1; omega
        · simp at h1
    · simp at h2
  rw [Finset.sum_sigma', hsig, Finset.sum_union hd012, Finset.sum_union hd01]
  dsimp only [s0, s1, s2]; split_ifs <;> simp

private lemma genVTerm_modEq_zero_of_lt (x : ℕ → ℤ) {e n k a : ℕ} (he : 3 ≤ e) (ha : 1 ≤ a)
    {c : ℕ →₀ ℕ} (hc : c ∈ partitionTuples (n + a * 2 ^ (e - 1)) k)
    (hnb : isBoundaryB (n + a * 2 ^ (e - 1)) c = false) (hlt : c 1 < a * 2 ^ (e - 1)) :
    genVTerm x (n + a * 2 ^ (e - 1)) k c ≡ 0 [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  set P := 2 ^ (e - 1); set N := n + a * P
  have hN1 : 1 ≤ N := le_trans (by omega)
    (le_trans (Nat.mul_le_mul ha (four_le_two_pow_pred he)) (Nat.le_add_left _ n))
  obtain ⟨he1, he2, he3⟩ := not_isBoundaryB_iff_not_exc.mp hnb
  have hv_ge : e - 1 ≤ padicValNat 2 (a * P) := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp ⟨a, mul_comm a P⟩
  have hsup_ge : e ≤ 1 + (Finset.Ioc (c 1) N).sup (padicValNat 2) := by
    have := Finset.le_sup (s := Finset.Ioc (c 1) N) (f := padicValNat 2)
      (Finset.mem_Ioc.mpr ⟨hlt, Nat.le_add_left (a * P) n⟩); omega
  obtain ⟨q, hq⟩ := (pow_dvd_pow 2 hsup_ge).trans
    (pow_max_padicValNat_dvd_evenPartition_quotient hN1 hc he1 he2 he3)
  rw [Int.modEq_zero_iff_dvd, genVTerm_def, ← Int.natCast_ediv]
  have hqz : (2 ^ (N - k) : ℤ) *
      (((2 * N)! / ∏ i ∈ Finset.Icc 1 N, ((2 * i)! ^ c i * (c i)!) : ℕ) : ℤ) =
      ((2 ^ e : ℕ) : ℤ) * (q : ℤ) := by exact_mod_cast hq
  exact ⟨(-1 : ℤ) ^ (k - 1) * (∏ j ∈ Finset.Icc 1 (k - 1), (2 * (j : ℤ) - 1)) * (q : ℤ) *
    ∏ i ∈ Finset.Icc 1 N, x i ^ c i, by
    linear_combination ((-1 : ℤ) ^ (k - 1) * (∏ j ∈ Finset.Icc 1 (k - 1), (2 * (j : ℤ) - 1)) *
      ∏ i ∈ Finset.Icc 1 N, x i ^ c i) * hqz⟩

private lemma genVTerm_pairTuple_zero_eq (x : ℕ → ℤ) {m : ℕ} (hm : 1 ≤ m) :
    genVTerm x m m (pairTuple m 0) =
      (-1 : ℤ) ^ (m - 1) * (∏ j ∈ Finset.Icc 1 (m - 1), (2 * (j : ℤ) - 1)) *
        (∏ j ∈ Finset.Icc 1 m, (2 * (j : ℤ) - 1)) * x 1 ^ m := by
  obtain ⟨_, hp1, hp2⟩ := pairTuple_spec hm (b := 0) (by omega)
  simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, Nat.factorial_zero, mul_one] at hp1 hp2
  have hdiv : (2 * m)! / (2 ^ m * m !) = ∏ j ∈ Finset.Icc 1 m, (2 * j - 1) := by
    rw [factorial_two_mul_eq m,
      Nat.mul_div_cancel_left _ (mul_pos (pow_pos (by omega) m) (Nat.factorial_pos m))]
  rw [genVTerm_def, ← Int.natCast_ediv, Nat.sub_self, pow_zero, mul_one, hp1, hp2 x, hdiv,
    cast_prod_odd_Icc]

private lemma genVTerm_pairTuple_zero_modEq {x : ℕ → ℤ} (hx1 : Odd (x 1)) {e n a : ℕ}
    (he : 3 ≤ e) (ha : 1 ≤ a) :
    genVTerm x (n + a * 2 ^ (e - 1)) (n + a * 2 ^ (e - 1)) (pairTuple (n + a * 2 ^ (e - 1)) 0) ≡
      (if n = 0 then 1 else genVTerm x n n (pairTuple n 0)) [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  set P := 2 ^ (e - 1)
  have haP4 : 4 ≤ a * P := by simpa using Nat.mul_le_mul ha (four_le_two_pow_pred he)
  have hev : Even (a * P) := even_mul_two_pow_pred (by omega : 2 ≤ e) a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_add, ite_eq_left rfl, genVTerm_pairTuple_zero_eq x (by omega)]
    obtain ⟨r, hr⟩ := hev; rw [Odd.neg_one_pow ⟨r - 1, by omega⟩]
    have hfull := prod_odd_Icc_add_mul_two_pow he 0 a
    rw [zero_add, show Finset.Icc 1 0 = ∅ by decide, Finset.prod_empty] at hfull
    have hprev := prod_odd_Icc_pred_mul_neg_one he ha; rw [mul_comm] at hprev
    simpa using (hprev.mul hfull).mul (odd_pow_mul_two_pow_modEq_one hx1 he a)
  · rw [ite_eq_right hn.ne', genVTerm_pairTuple_zero_eq x (by omega),
      genVTerm_pairTuple_zero_eq x hn, show n + a * P - 1 = (n - 1) + a * P by omega,
      pow_add, hev.neg_one_pow, mul_one]
    have hx_pow : x 1 ^ (n + a * P) ≡ x 1 ^ n [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
      rw [pow_add]
      simpa using (Int.ModEq.refl (x 1 ^ n)).mul (odd_pow_mul_two_pow_modEq_one hx1 he a)
    exact (((Int.ModEq.refl _).mul (prod_odd_Icc_add_mul_two_pow he (n - 1) a)).mul
      (prod_odd_Icc_add_mul_two_pow he n a)).mul hx_pow

private lemma genVTerm_shift_modEq (x : ℕ → ℤ) (hx1 : Odd (x 1)) {e n k a : ℕ}
    (he : 3 ≤ e) (hn1 : 1 ≤ n) (hnP : n < 2 ^ (e - 1)) (hk : k ∈ Finset.Icc 1 n)
    {c : ℕ →₀ ℕ} (hc : c ∈ partitionTuples n k) (hnb : isBoundaryB n c = false) :
    genVTerm x (n + a * 2 ^ (e - 1)) (k + a * 2 ^ (e - 1))
        (c + Finsupp.single 1 (a * 2 ^ (e - 1))) ≡
      genVTerm x n k c [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos; · simp
  set P := 2 ^ (e - 1); set N := n + a * P; set c' : ℕ →₀ ℕ := c + Finsupp.single 1 (a * P)
  obtain ⟨_, _, hsumN⟩ := mem_partitionTuples.mp hc
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have h1n : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩
  have hc1_le : c 1 ≤ n := by
    have := Finset.single_le_sum (f := fun i ↦ i * c i) (fun _ _ ↦ Nat.zero_le _) h1n; omega
  obtain ⟨hsupp', hmem_N⟩ := mem_partitionTuples_add_single_one (M := a * P) hn1 hc
  set D := ∏ i ∈ Finset.Icc 1 n, ((2 * i)! ^ c i * (c i)!)
  set D' := ∏ i ∈ Finset.Icc 1 N, ((2 * i)! ^ c' i * (c' i)!)
  set Q := (2 * n)! / D; set Q' := (2 * N)! / D'
  have hdvd_n : D ∣ (2 * n)! := evenPartitionProdFactorial_dvd hsumN
  have hdvd_N : D' ∣ (2 * N)! := evenPartitionProdFactorial_dvd (mem_partitionTuples.mp hmem_N).2.2
  have hD_rel : (c 1)! * D' = 2 ^ (a * P) * (c 1 + a * P)! * D := by
    have h := prod_Icc_add_single_one hn1 (Nat.le_add_right n (a * P)) hsupp'
      (fun i r ↦ (2 * i)! ^ r * r !) (fun _ ↦ by simp)
    have h2 : (2 * 1)! = 2 := by decide
    simp only [h2, pow_add] at h
    apply Nat.mul_left_cancel (pow_pos (by omega : 0 < 2) (c 1))
    dsimp only [D, D', c']; linarith
  let u : ℕ → ℕ := fun i ↦ i / 2 ^ padicValNat 2 i
  let v : ℕ → ℕ := fun i ↦ u i + a * 2 ^ (e - 1 - padicValNat 2 i)
  have hi_decomp : ∀ i ∈ Finset.Ioc (c 1) n,
      i = 2 ^ padicValNat 2 i * u i ∧ i + a * P = 2 ^ padicValNat 2 i * v i := fun i hi ↦ by
    have hdvd_i : 2 ^ padicValNat 2 i ∣ i := by
      rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two]; exact Nat.ordProj_dvd i 2
    have hv_lt := padicValNat_two_le_of_lt_pow (by have := (Finset.mem_Ioc.mp hi).1; omega)
      ((Finset.mem_Ioc.mp hi).2.trans_lt hnP)
    have hmul_i : 2 ^ padicValNat 2 i * u i = i := mul_comm _ (u i) ▸ Nat.div_mul_cancel hdvd_i
    refine ⟨hmul_i.symm, ?_⟩
    dsimp only [v, P]; rw [mul_add, hmul_i, mul_left_comm (2 ^ padicValNat 2 i) a,
      ← pow_add, Nat.add_sub_of_le hv_lt]
  set P2 := ∏ i ∈ Finset.Ioc (c 1) n, 2 ^ padicValNat 2 i
  have hQ_rel : Q' * (∏ j ∈ Finset.Icc 1 n, (2 * j - 1)) * (∏ i ∈ Finset.Ioc (c 1) n, u i) =
      Q * (∏ j ∈ Finset.Icc 1 N, (2 * j - 1)) * (∏ i ∈ Finset.Ioc (c 1) n, v i) := by
    have hD_pos : 0 < D := Finset.prod_pos fun _ _ ↦
      mul_pos (pow_pos (Nat.factorial_pos _) _) (Nat.factorial_pos _)
    refine Nat.mul_left_cancel (n := (2 ^ (a * P) * (c 1 + a * P)! * D) * (2 ^ n * (c 1)!) * P2)
      (by positivity) ?_
    have hpi : P2 * ∏ i ∈ Finset.Ioc (c 1) n, u i = ∏ i ∈ Finset.Ioc (c 1) n, i := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i hi ↦ (hi_decomp i hi).1.symm
    have hpv : P2 * ∏ i ∈ Finset.Ioc (c 1) n, v i = ∏ i ∈ Finset.Ioc (c 1) n, (i + a * P) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i hi ↦ (hi_decomp i hi).2.symm
    have hN_fac : N ! = (c 1 + a * P)! * ∏ i ∈ Finset.Ioc (c 1) n, (i + a * P) := by
      change (n + a * P)! = _
      rw [factorial_eq_mul_prod_Ioc (Nat.add_le_add_right hc1_le (a * P))]
      congr 1; exact (Finset.prod_nbij (· + a * P)
        (fun i hi ↦ by simp only [Finset.mem_Ioc] at hi ⊢; omega)
        (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
        (fun j hj ↦ ⟨j - a * P, by simp only [Finset.mem_coe, Finset.mem_Ioc] at hj ⊢; omega,
          Nat.sub_add_cancel (by simp only [Finset.mem_coe, Finset.mem_Ioc] at hj; omega)⟩)
        fun _ _ ↦ rfl).symm
    have hQD : Q * D = 2 ^ n * n ! * ∏ j ∈ Finset.Icc 1 n, (2 * j - 1) :=
      (Nat.div_mul_cancel hdvd_n).trans (factorial_two_mul_eq n)
    have hQ'D' : Q' * (2 ^ (a * P) * (c 1 + a * P)! * D) =
        (c 1)! * (2 ^ n * 2 ^ (a * P) * N ! * ∏ j ∈ Finset.Icc 1 N, (2 * j - 1)) := by
      rw [← hD_rel, ← mul_assoc, mul_comm Q' _, mul_assoc, Nat.div_mul_cancel hdvd_N,
        factorial_two_mul_eq N, show 2 ^ N = 2 ^ n * 2 ^ (a * P) by rw [← pow_add]]
    calc (2 ^ (a * P) * (c 1 + a * P)! * D * (2 ^ n * (c 1)!) * P2) *
          (Q' * (∏ j ∈ Finset.Icc 1 n, (2 * j - 1)) * ∏ i ∈ Finset.Ioc (c 1) n, u i)
        = (Q' * (2 ^ (a * P) * (c 1 + a * P)! * D)) * 2 ^ n *
            ((c 1)! * (P2 * ∏ i ∈ Finset.Ioc (c 1) n, u i)) *
            ∏ j ∈ Finset.Icc 1 n, (2 * j - 1) := by
          ring
      _ = (c 1)! * (2 ^ n * 2 ^ (a * P) * N ! * ∏ j ∈ Finset.Icc 1 N, (2 * j - 1)) *
            (2 ^ n * n ! * ∏ j ∈ Finset.Icc 1 n, (2 * j - 1)) := by
          rw [hQ'D', hpi, ← factorial_eq_mul_prod_Ioc hc1_le]; ring
      _ = (c 1)! * (2 ^ n * 2 ^ (a * P) * ((c 1 + a * P)! * (P2 * ∏ i ∈ Finset.Ioc (c 1) n, v i)) *
            ∏ j ∈ Finset.Icc 1 N, (2 * j - 1)) * (Q * D) := by rw [hQD, hN_fac, hpv]
      _ = _ := by ring
  set Uodd : ℤ := (∏ j ∈ Finset.Icc 1 n, (2 * (j : ℤ) - 1)) * ∏ i ∈ Finset.Ioc (c 1) n, (u i : ℤ)
  have hU_odd : Odd Uodd := Odd.mul (odd_finset_prod _ fun j _ ↦ ⟨(j : ℤ) - 1, by ring⟩)
    (odd_finset_prod _ fun i hi ↦ by
      obtain ⟨m, hm⟩ := odd_div_pow_padicValNat_two (i := i)
        (by have := (Finset.mem_Ioc.mp hi).1; omega)
      exact ⟨(m : ℤ), by dsimp only [u]; exact_mod_cast hm⟩)
  refine modEq_of_odd_mul_modEq hU_odd ?_
  have hQ_cast : (Q' : ℤ) * Uodd = (Q : ℤ) * (∏ j ∈ Finset.Icc 1 N, (2 * (j : ℤ) - 1)) *
      ∏ i ∈ Finset.Ioc (c 1) n, (v i : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) hQ_rel
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, cast_prod_odd_Icc,
      cast_prod_odd_Icc, Nat.cast_prod, Nat.cast_prod] at h; dsimp only [Uodd]; linarith
  have hx_prod : ∏ i ∈ Finset.Icc 1 N, x i ^ c' i =
      x 1 ^ (a * P) * ∏ i ∈ Finset.Icc 1 n, x i ^ c i := by
    have h := prod_Icc_add_single_one hn1 (Nat.le_add_right n (a * P)) hsupp'
      (fun i r ↦ x i ^ r) (fun _ ↦ pow_zero _)
    have hx1_ne : x 1 ^ c 1 ≠ 0 := pow_ne_zero _ fun h0 ↦ Int.not_odd_zero (h0 ▸ hx1)
    apply mul_left_cancel₀ hx1_ne; rw [pow_add] at h; dsimp only [c']; rw [h]; ring
  set W : ℤ := (2 ^ (n - k) : ℤ) * (Q : ℤ) * ∏ i ∈ Finset.Icc 1 n, x i ^ c i
  have hLHS : Uodd * genVTerm x N (k + a * P) c' =
      ((-1 : ℤ) ^ (k - 1) * (∏ j ∈ Finset.Icc 1 (k + a * P - 1), (2 * (j : ℤ) - 1)) *
        x 1 ^ (a * P) * (∏ j ∈ Finset.Icc 1 N, (2 * (j : ℤ) - 1))) *
        ((∏ i ∈ Finset.Ioc (c 1) n, (v i : ℤ)) * W) := by
    rw [genVTerm_def, ← Int.natCast_ediv, show N - (k + a * P) = n - k by omega,
      show k + a * P - 1 = (k - 1) + a * P by omega, pow_add (-1 : ℤ),
      (even_mul_two_pow_pred (by omega : 2 ≤ e) a).neg_one_pow, mul_one, hx_prod]
    change Uodd * ((-1 : ℤ) ^ (k - 1) * (∏ j ∈ Finset.Icc 1 (k - 1 + a * P), (2 * (j : ℤ) - 1)) *
      (2 ^ (n - k) : ℤ) * (Q' : ℤ) * (x 1 ^ (a * P) * ∏ i ∈ Finset.Icc 1 n, x i ^ c i)) = _
    dsimp only [W]
    linear_combination ((-1 : ℤ) ^ (k - 1) * (∏ j ∈ Finset.Icc 1 (k - 1 + a * P),
      (2 * (j : ℤ) - 1)) * (2 ^ (n - k) : ℤ) * x 1 ^ (a * P) *
      ∏ i ∈ Finset.Icc 1 n, x i ^ c i) * hQ_cast
  have hRHS : Uodd * genVTerm x n k c =
      ((-1 : ℤ) ^ (k - 1) * (∏ j ∈ Finset.Icc 1 (k - 1), (2 * (j : ℤ) - 1)) * 1 *
        (∏ j ∈ Finset.Icc 1 n, (2 * (j : ℤ) - 1))) *
        ((∏ i ∈ Finset.Ioc (c 1) n, (u i : ℤ)) * W) := by
    rw [genVTerm_def, ← Int.natCast_ediv]; dsimp only [Uodd, W]; ring
  rw [hLHS, hRHS]
  set Msup := (Finset.Ioc (c 1) n).sup (padicValNat 2)
  have hM_le : Msup ≤ e - 1 := Finset.sup_le fun i hi ↦
    padicValNat_two_le_of_lt_pow (by have := (Finset.mem_Ioc.mp hi).1; omega)
      ((Finset.mem_Ioc.mp hi).2.trans_lt hnP)
  obtain ⟨he1, he2, he3⟩ := not_isBoundaryB_iff_not_exc.mp hnb
  obtain ⟨q, hq⟩ := pow_max_padicValNat_dvd_evenPartition_quotient hn1 hc he1 he2 he3
  have hdvd_W : ((2 ^ (1 + Msup) : ℕ) : ℤ) ∣ W := by
    have hqz : (2 ^ (n - k) : ℤ) * (Q : ℤ) = ((2 ^ (1 + Msup) : ℕ) : ℤ) * (q : ℤ) := by
      exact_mod_cast hq
    exact ⟨(q : ℤ) * ∏ i ∈ Finset.Icc 1 n, x i ^ c i, by
      dsimp only [W]; linear_combination (∏ i ∈ Finset.Icc 1 n, x i ^ c i) * hqz⟩
  have hv_mod : (∏ i ∈ Finset.Ioc (c 1) n, (v i : ℤ)) ≡
      (∏ i ∈ Finset.Ioc (c 1) n, (u i : ℤ)) [ZMOD ((2 ^ (e - 1 - Msup) : ℕ) : ℤ)] :=
    modEq_finset_prod _ fun i hi ↦ by
      have hi_le : padicValNat 2 i ≤ Msup := Finset.le_sup (f := padicValNat 2) hi
      obtain ⟨r, hr⟩ : 2 ^ (e - 1 - Msup) ∣ a * 2 ^ (e - 1 - padicValNat 2 i) :=
        dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) a
      have hrz : ((a * 2 ^ (e - 1 - padicValNat 2 i) : ℕ) : ℤ) =
          ((2 ^ (e - 1 - Msup) : ℕ) : ℤ) * (r : ℤ) := by exact_mod_cast hr
      exact Int.modEq_iff_dvd.mpr ⟨-(r : ℤ), by dsimp only [v]; push_cast at hrz ⊢; linarith⟩
  obtain ⟨r₁, hr₁⟩ := Int.modEq_iff_dvd.mp hv_mod; obtain ⟨r₂, hr₂⟩ := hdvd_W
  have hW_mod : (∏ i ∈ Finset.Ioc (c 1) n, (v i : ℤ)) * W ≡
      (∏ i ∈ Finset.Ioc (c 1) n, (u i : ℤ)) * W [ZMOD ((2 ^ e : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨r₁ * r₂, by
      have hexp : ((2 ^ (e - 1 - Msup) : ℕ) : ℤ) * ((2 ^ (1 + Msup) : ℕ) : ℤ) =
          ((2 ^ e : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, show e - 1 - Msup + (1 + Msup) = e by omega]
      rw [← sub_mul, hr₁, hr₂, ← hexp]; ring⟩
  have hp_k : (∏ j ∈ Finset.Icc 1 (k + a * P - 1), (2 * (j : ℤ) - 1)) ≡
      (∏ j ∈ Finset.Icc 1 (k - 1), (2 * (j : ℤ) - 1)) [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
    rw [show k + a * P - 1 = (k - 1) + a * P by omega]
    exact prod_odd_Icc_add_mul_two_pow he (k - 1) a
  exact ((((Int.ModEq.refl _).mul hp_k).mul (odd_pow_mul_two_pow_modEq_one hx1 he a)).mul
    (prod_odd_Icc_add_mul_two_pow he n a)).mul hW_mod

private def quarticHalf (z : ℤ) : ℤ := z * (z - 1) * (z - 2) * (z - 3) / 2

private lemma two_mul_quarticHalf (z : ℤ) :
    2 * quarticHalf z = z * (z - 1) * (z - 2) * (z - 3) := by
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self z
  exact Int.mul_ediv_cancel' ⟨m * (z - 2) * (z - 3), by linear_combination (z - 2) * (z - 3) * hm⟩

private lemma quarticHalf_add_two_mul (z Q : ℤ) :
    quarticHalf (z + 2 * Q) - quarticHalf z =
      2 * Q * (2 * z ^ 3 - 9 * z ^ 2 + 11 * z - 3) +
        2 * Q ^ 2 * (6 * z ^ 2 - 18 * z + 11) + 4 * Q ^ 3 * (4 * z - 6) + 8 * Q ^ 4 := by
  have h : 2 * (quarticHalf (z + 2 * Q) - quarticHalf z) =
      2 * (2 * Q * (2 * z ^ 3 - 9 * z ^ 2 + 11 * z - 3) +
        2 * Q ^ 2 * (6 * z ^ 2 - 18 * z + 11) + 4 * Q ^ 3 * (4 * z - 6) + 8 * Q ^ 4) := by
    linear_combination two_mul_quarticHalf (z + 2 * Q) - two_mul_quarticHalf z
  linarith

private lemma three_mul_genVTerm_pairTuple_one (x : ℕ → ℤ) {m : ℕ} (hm : 2 ≤ m) :
    3 * genVTerm x m (m - 1) (pairTuple m 1) =
      (-1 : ℤ) ^ m * (∏ j ∈ Finset.Icc 1 (m - 2), (2 * (j : ℤ) - 1)) *
        (∏ j ∈ Finset.Icc 1 m, (2 * (j : ℤ) - 1)) * ((m : ℤ) * ((m : ℤ) - 1)) *
        x 1 ^ (m - 2) * x 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨_, hp1, hp2⟩ := pairTuple_spec (by omega : 1 ≤ 2 + r) (b := 1) (by omega)
  simp only [Nat.mul_one, Nat.add_sub_cancel_left, pow_one, Nat.factorial_one] at hp1 hp2 ⊢
  set Q := (2 * (2 + r))! / (2 ^ r * r ! * 24)
  have hQ_eq : 6 * Q = (2 + r) * (1 + r) * ∏ j ∈ Finset.Icc 1 (2 + r), (2 * j - 1) := by
    have hdvd := two_factorial_pow_mul_four_factorial_pow_dvd (n := 2 + r) (c₂ := 1) (by omega)
    have h2 : 2 ! = 2 := by decide
    have h4 : 4 ! = 24 := by decide
    simp only [Nat.mul_one, Nat.add_sub_cancel_left, pow_one, Nat.factorial_one, h2, h4] at hdvd
    refine Nat.mul_left_cancel (n := 2 ^ r * r ! * 4) (by positivity) ?_
    calc (2 ^ r * r ! * 4) * (6 * Q) = Q * (2 ^ r * r ! * 24) := by ring
      _ = (2 * (2 + r))! := Nat.div_mul_cancel hdvd
      _ = _ := by
          rw [factorial_two_mul_eq (2 + r), pow_add,
            show (2 + r)! = (r + 2) * ((r + 1) * r !) by
              rw [show 2 + r = r + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]]; ring
  have hQ_cast : (6 : ℤ) * (Q : ℤ) = ((2 + r : ℕ) : ℤ) * (((2 + r : ℕ) : ℤ) - 1) *
      ∏ j ∈ Finset.Icc 1 (2 + r), (2 * (j : ℤ) - 1) := by
    have h := congrArg (Nat.cast (R := ℤ)) hQ_eq
    simp only [Nat.cast_mul, cast_prod_odd_Icc] at h; push_cast at h ⊢; linarith
  have hsign : (-1 : ℤ) ^ (2 + r - 1 - 1) = (-1 : ℤ) ^ (2 + r) := by
    rw [show 2 + r - 1 - 1 = r by omega, pow_add (-1 : ℤ) 2 r]; ring
  rw [genVTerm_def, ← Int.natCast_ediv, show 2 + r - (2 + r - 1) = 1 by omega, pow_one, hp1, hp2 x,
    hsign, show 2 + r - 1 - 1 = r by omega]
  change 3 * ((-1 : ℤ) ^ (2 + r) * (∏ j ∈ Finset.Icc 1 r, (2 * (j : ℤ) - 1)) * 2 * (Q : ℤ) *
    (x 1 ^ r * x 2)) = _
  linear_combination ((-1 : ℤ) ^ (2 + r) * (∏ j ∈ Finset.Icc 1 r, (2 * (j : ℤ) - 1)) *
    x 1 ^ r * x 2) * hQ_cast

private lemma nine_mul_genVTerm_pairTuple_two (x : ℕ → ℤ) {m : ℕ} (hm : 4 ≤ m) :
    9 * genVTerm x m (m - 2) (pairTuple m 2) =
      -((-1 : ℤ) ^ m * (∏ j ∈ Finset.Icc 1 (m - 3), (2 * (j : ℤ) - 1)) *
        (∏ j ∈ Finset.Icc 1 m, (2 * (j : ℤ) - 1)) * quarticHalf (m : ℤ) *
        x 1 ^ (m - 4) * x 2 ^ 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨_, hp1, hp2⟩ := pairTuple_spec (by omega : 1 ≤ 4 + r) (b := 2) (by omega)
  have h24_2 : 24 ^ 2 * 2 ! = 1152 := by decide
  rw [show 2 * 2 = 4 by rfl, Nat.add_sub_cancel_left, h24_2] at hp1
  rw [show 2 * 2 = 4 by rfl, Nat.add_sub_cancel_left] at hp2
  set Q := (2 * (4 + r))! / (2 ^ r * r ! * 1152)
  have hQ_eq : 72 * Q =
      (4 + r) * (3 + r) * (2 + r) * (1 + r) * ∏ j ∈ Finset.Icc 1 (4 + r), (2 * j - 1) := by
    have hdvd := two_factorial_pow_mul_four_factorial_pow_dvd (n := 4 + r) (c₂ := 2) (by omega)
    have h2 : 2 ! = 2 := by decide
    have h4 : 4 ! = 24 := by decide
    rw [show 2 * 2 = 4 by rfl, Nat.add_sub_cancel_left, h2, h4] at hdvd; norm_num at hdvd
    refine Nat.mul_left_cancel (n := 2 ^ r * r ! * 16) (by positivity) ?_
    calc (2 ^ r * r ! * 16) * (72 * Q) = Q * (2 ^ r * r ! * 1152) := by ring
      _ = (2 * (4 + r))! := Nat.div_mul_cancel hdvd
      _ = _ := by rw [factorial_two_mul_eq (4 + r), pow_add,
          show (4 + r)! = (r + 4) * ((r + 3) * ((r + 2) * ((r + 1) * r !))) by
            rw [show 4 + r = r + 4 by omega, Nat.factorial_succ, Nat.factorial_succ,
              Nat.factorial_succ, Nat.factorial_succ]]; ring
  have hQ_cast : (36 : ℤ) * (Q : ℤ) =
      quarticHalf ((4 + r : ℕ) : ℤ) * ∏ j ∈ Finset.Icc 1 (4 + r), (2 * (j : ℤ) - 1) := by
    have h := congrArg (Nat.cast (R := ℤ)) hQ_eq; simp only [Nat.cast_mul, cast_prod_odd_Icc] at h
    have hq := two_mul_quarticHalf ((4 + r : ℕ) : ℤ); push_cast at h hq ⊢
    have h2 : 2 * (36 * (Q : ℤ)) =
        2 * (quarticHalf (4 + (r : ℤ)) * ∏ j ∈ Finset.Icc 1 (4 + r), (2 * (j : ℤ) - 1)) := by
      linear_combination h - (∏ j ∈ Finset.Icc 1 (4 + r), (2 * (j : ℤ) - 1)) * hq
    linarith
  have hsign : (-1 : ℤ) ^ (4 + r - 2 - 1) = -((-1 : ℤ) ^ (4 + r)) := by
    rw [show 4 + r - 2 - 1 = r + 1 by omega, show 4 + r = (r + 1) + 3 by omega,
      pow_add (-1 : ℤ) (r + 1) 3]; ring
  rw [genVTerm_def, ← Int.natCast_ediv, show 4 + r - (4 + r - 2) = 2 by omega,
    Nat.add_sub_cancel_left, hp1, hp2 x, hsign, show 4 + r - 2 - 1 = 4 + r - 3 by omega]
  change 9 * (-((-1 : ℤ) ^ (4 + r)) * (∏ j ∈ Finset.Icc 1 (4 + r - 3), (2 * (j : ℤ) - 1)) *
    (2 ^ 2 : ℤ) * (Q : ℤ) * (x 1 ^ r * x 2 ^ 2)) = _
  linear_combination -((-1 : ℤ) ^ (4 + r) * (∏ j ∈ Finset.Icc 1 (4 + r - 3), (2 * (j : ℤ) - 1)) *
    x 1 ^ r * x 2 ^ 2) * hQ_cast

private def exc23Prefactor (x : ℕ → ℤ) (e m : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * (∏ j ∈ Finset.Icc 1 (m + 2 ^ (e - 1) - 3), (2 * (j : ℤ) - 1)) *
    (∏ j ∈ Finset.Icc 1 m, (2 * (j : ℤ) - 1)) * x 1 ^ (m + 2 ^ (e - 1) - 4)

private def exc23Poly (x : ℕ → ℤ) (z : ℤ) : ℤ :=
  3 * (2 * z - 5) * z * (z - 1) * x 1 ^ 2 * x 2 - quarticHalf z * x 2 ^ 2

private lemma nine_mul_exc23_modEq_prefactor_mul {x : ℕ → ℤ} (hx1 : Odd (x 1)) {e : ℕ}
    (he : 3 ≤ e) (m : ℕ) :
    9 * ((if 2 ≤ m then genVTerm x m (m - 1) (pairTuple m 1) else 0) +
        (if 4 ≤ m then genVTerm x m (m - 2) (pairTuple m 2) else 0)) ≡
      exc23Prefactor x e m * exc23Poly x (m : ℤ) [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  set P := 2 ^ (e - 1); have hP4 : 4 ≤ P := four_le_two_pow_pred he; rw [mul_add]
  have hp_sub3 : ∀ k, 3 ≤ k → (∏ j ∈ Finset.Icc 1 (k + P - 3), (2 * (j : ℤ) - 1)) ≡
      (∏ j ∈ Finset.Icc 1 (k - 3), (2 * (j : ℤ) - 1)) [ZMOD ((2 ^ e : ℕ) : ℤ)] := fun k hk ↦ by
    rw [show k + P - 3 = (k - 3) + 1 * P by omega]
    exact prod_odd_Icc_add_mul_two_pow he (k - 3) 1
  have hterm1 : 9 * (if 2 ≤ m then genVTerm x m (m - 1) (pairTuple m 1) else 0) ≡
      exc23Prefactor x e m * (3 * (2 * (m : ℤ) - 5) * (m : ℤ) * ((m : ℤ) - 1) * x 1 ^ 2 * x 2)
      [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
    rcases lt_or_ge m 2 with hm2 | hm2
    · rw [ite_eq_right (by omega), mul_zero]
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp [exc23Prefactor]
    · rw [ite_eq_left hm2,
        show (9 : ℤ) * genVTerm x m (m - 1) (pairTuple m 1) =
          3 * (3 * genVTerm x m (m - 1) (pairTuple m 1)) by ring,
        three_mul_genVTerm_pairTuple_one x hm2]
      dsimp only [exc23Prefactor]
      rcases eq_or_lt_of_le hm2 with rfl | hm3
      · rw [show 2 + P - 3 = P - 1 by omega, show 2 + P - 4 = P - 2 by omega]
        have hneg := prod_odd_Icc_pred_mul_neg_one he (a := 1) le_rfl; rw [one_mul] at hneg
        have hxP : x 1 ^ (P - 2) * x 1 ^ 2 = x 1 ^ (1 * P) := by
          rw [← pow_add, show P - 2 + 2 = 1 * P by omega]
        have h12 : (∏ j ∈ Finset.Icc (1 : ℕ) 2, (2 * (j : ℤ) - 1)) = 3 := by decide
        have h00 : (∏ j ∈ Finset.Icc (1 : ℕ) (2 - 2), (2 * (j : ℤ) - 1)) = 1 := by decide
        rw [h12, h00, Nat.cast_ofNat,
          show 3 * ((-1 : ℤ) ^ 2 * 1 * 3 * (2 * (2 - 1)) * x 1 ^ (2 - 2) * x 2) =
            1 * 1 * (18 * x 2) by ring,
          show (-1 : ℤ) ^ 2 * (∏ j ∈ Finset.Icc 1 (P - 1), (2 * (j : ℤ) - 1)) * 3 *
              x 1 ^ (P - 2) * (3 * (2 * 2 - 5) * 2 * (2 - 1) * x 1 ^ 2 * x 2) =
            ((∏ j ∈ Finset.Icc 1 (P - 1), (2 * (j : ℤ) - 1)) * (-1 : ℤ)) *
              (x 1 ^ (P - 2) * x 1 ^ 2) * (18 * x 2) by ring, hxP]
        exact (hneg.symm.mul (odd_pow_mul_two_pow_modEq_one hx1 he 1).symm).mul (Int.ModEq.refl _)
      · have hp_shift : (∏ j ∈ Finset.Icc 1 (m + P - 3), (2 * (j : ℤ) - 1)) * (2 * (m : ℤ) - 5) ≡
            (∏ j ∈ Finset.Icc 1 (m - 2), (2 * (j : ℤ) - 1)) [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
          rw [show ∏ j ∈ Finset.Icc 1 (m - 2), (2 * (j : ℤ) - 1) =
            (∏ j ∈ Finset.Icc 1 (m - 3), (2 * (j : ℤ) - 1)) * (2 * (m : ℤ) - 5) by
              conv_lhs =>
                rw [show m - 2 = (m - 3) + 1 by omega, Finset.prod_Icc_succ_top (by omega)]
              push_cast; rw [Nat.cast_sub (by omega : 3 ≤ m)]; ring]
          exact (hp_sub3 m hm3).mul (Int.ModEq.refl _)
        have hx_shift : x 1 ^ (m + P - 4) * x 1 ^ 2 ≡ x 1 ^ (m - 2) [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
          rw [← pow_add, show m + P - 4 + 2 = (m - 2) + 1 * P by omega, pow_add]
          simpa using (Int.ModEq.refl (x 1 ^ (m - 2))).mul (odd_pow_mul_two_pow_modEq_one hx1 he 1)
        set tail := 3 * (-1 : ℤ) ^ m * (∏ j ∈ Finset.Icc 1 m, (2 * (j : ℤ) - 1)) *
          ((m : ℤ) * ((m : ℤ) - 1)) * x 2
        have hL1 : 3 * ((-1 : ℤ) ^ m * (∏ j ∈ Finset.Icc 1 (m - 2), (2 * (j : ℤ) - 1)) *
            (∏ j ∈ Finset.Icc 1 m, (2 * (j : ℤ) - 1)) * ((m : ℤ) * ((m : ℤ) - 1)) *
            x 1 ^ (m - 2) * x 2) =
            (∏ j ∈ Finset.Icc 1 (m - 2), (2 * (j : ℤ) - 1)) * x 1 ^ (m - 2) * tail := by
          dsimp only [tail]; ring
        have hR1 : (-1 : ℤ) ^ m * (∏ j ∈ Finset.Icc 1 (m + P - 3), (2 * (j : ℤ) - 1)) *
            (∏ j ∈ Finset.Icc 1 m, (2 * (j : ℤ) - 1)) * x 1 ^ (m + P - 4) *
            (3 * (2 * (m : ℤ) - 5) * (m : ℤ) * ((m : ℤ) - 1) * x 1 ^ 2 * x 2) =
            ((∏ j ∈ Finset.Icc 1 (m + P - 3), (2 * (j : ℤ) - 1)) * (2 * (m : ℤ) - 5)) *
              (x 1 ^ (m + P - 4) * x 1 ^ 2) * tail := by dsimp only [tail]; ring
        rw [hL1, hR1]; exact (hp_shift.symm.mul hx_shift.symm).mul (Int.ModEq.refl _)
  have hterm2 : 9 * (if 4 ≤ m then genVTerm x m (m - 2) (pairTuple m 2) else 0) ≡
      -(exc23Prefactor x e m * (quarticHalf (m : ℤ) * x 2 ^ 2)) [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
    rcases lt_or_ge m 4 with hm4 | hm4
    · rw [ite_eq_right (by omega), mul_zero]
      have hq0 : quarticHalf (m : ℤ) = 0 := by
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> decide
      rw [hq0, zero_mul, mul_zero, neg_zero]
    · rw [ite_eq_left hm4, nine_mul_genVTerm_pairTuple_two x hm4]; dsimp only [exc23Prefactor]
      have hx_shift : x 1 ^ (m + P - 4) ≡ x 1 ^ (m - 4) [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
        rw [show m + P - 4 = (m - 4) + 1 * P by omega, pow_add]
        simpa using (Int.ModEq.refl (x 1 ^ (m - 4))).mul (odd_pow_mul_two_pow_modEq_one hx1 he 1)
      set tail := -((-1 : ℤ) ^ m * (∏ j ∈ Finset.Icc 1 m, (2 * (j : ℤ) - 1)) *
        quarticHalf (m : ℤ) * x 2 ^ 2)
      have hL2 : -((-1 : ℤ) ^ m * (∏ j ∈ Finset.Icc 1 (m - 3), (2 * (j : ℤ) - 1)) *
          (∏ j ∈ Finset.Icc 1 m, (2 * (j : ℤ) - 1)) * quarticHalf (m : ℤ) * x 1 ^ (m - 4) *
          x 2 ^ 2) = (∏ j ∈ Finset.Icc 1 (m - 3), (2 * (j : ℤ) - 1)) * x 1 ^ (m - 4) * tail := by
        dsimp only [tail]; ring
      have hR2 : -((-1 : ℤ) ^ m * (∏ j ∈ Finset.Icc 1 (m + P - 3), (2 * (j : ℤ) - 1)) *
          (∏ j ∈ Finset.Icc 1 m, (2 * (j : ℤ) - 1)) * x 1 ^ (m + P - 4) *
          (quarticHalf (m : ℤ) * x 2 ^ 2)) =
          (∏ j ∈ Finset.Icc 1 (m + P - 3), (2 * (j : ℤ) - 1)) * x 1 ^ (m + P - 4) * tail := by
        dsimp only [tail]; ring
      rw [hL2, hR2]; exact ((hp_sub3 m (by omega)).symm.mul hx_shift.symm).mul (Int.ModEq.refl _)
  refine (hterm1.add hterm2).trans ?_
  rw [show exc23Prefactor x e m *
        (3 * (2 * (m : ℤ) - 5) * (m : ℤ) * ((m : ℤ) - 1) * x 1 ^ 2 * x 2) +
      -(exc23Prefactor x e m * (quarticHalf (m : ℤ) * x 2 ^ 2)) =
    exc23Prefactor x e m * exc23Poly x (m : ℤ) by dsimp only [exc23Poly]; ring]

private lemma genVTerm_exc23_modEq {x : ℕ → ℤ} (hx1 : Odd (x 1)) (hx2 : Odd (x 2))
    {e n a : ℕ} (he : 3 ≤ e) (ha : 1 ≤ a) :
    genVTerm x (n + a * 2 ^ (e - 1)) (n + a * 2 ^ (e - 1) - 1)
        (pairTuple (n + a * 2 ^ (e - 1)) 1) +
      genVTerm x (n + a * 2 ^ (e - 1)) (n + a * 2 ^ (e - 1) - 2)
        (pairTuple (n + a * 2 ^ (e - 1)) 2) ≡
      (if 2 ≤ n then genVTerm x n (n - 1) (pairTuple n 1) else 0) +
        (if 4 ≤ n then genVTerm x n (n - 2) (pairTuple n 2) else 0)
      [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  set P := 2 ^ (e - 1); have hP4 : 4 ≤ P := four_le_two_pow_pred he
  have haP4 : 4 ≤ a * P := by simpa using Nat.mul_le_mul ha hP4
  refine modEq_of_odd_mul_modEq (⟨4, by ring⟩ : Odd (9 : ℤ)) ?_
  have hL := nine_mul_exc23_modEq_prefactor_mul hx1 he (n + a * P)
  rw [ite_eq_left (by omega : 2 ≤ n + a * P), ite_eq_left (by omega : 4 ≤ n + a * P)] at hL
  have hpref : exc23Prefactor x e (n + a * P) ≡ exc23Prefactor x e n [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
    dsimp only [exc23Prefactor]
    rw [pow_add (-1 : ℤ), (even_mul_two_pow_pred (by omega : 2 ≤ e) a).neg_one_pow, mul_one,
      show n + a * P + P - 3 = (n + P - 3) + a * P by omega,
      show n + a * P + P - 4 = (n + P - 4) + a * P by omega, pow_add]
    exact (((Int.ModEq.refl _).mul (prod_odd_Icc_add_mul_two_pow he (n + P - 3) a)).mul
      (prod_odd_Icc_add_mul_two_pow he n a)).mul
      (by simpa using (Int.ModEq.refl _).mul (odd_pow_mul_two_pow_modEq_one hx1 he a))
  have hpoly : exc23Poly x ((n + a * P : ℕ) : ℤ) ≡ exc23Poly x (n : ℤ)
      [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
    set Q : ℤ := (a : ℤ) * ((2 ^ (e - 2) : ℕ) : ℤ); set z : ℤ := (n : ℤ)
    have h2Q : 2 * Q = (a : ℤ) * (P : ℤ) := by
      dsimp only [Q, P]; rw [show e - 1 = (e - 2) + 1 by omega, pow_succ']; push_cast; ring
    have h2P : 2 * (P : ℤ) = ((2 ^ e : ℕ) : ℤ) := by
      exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)] : 2 * P = 2 ^ e)
    have hq₀ : 2 * Q ^ 2 = ((2 ^ e : ℕ) : ℤ) * ((a : ℤ) ^ 2 * ((2 ^ (e - 3) : ℕ) : ℤ)) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
      dsimp only [Q]; simp only [show 3 + d - 2 = d + 1 by omega, show 3 + d - 3 = d by omega]
      push_cast; ring
    obtain ⟨r₁, hr₁⟩ : Odd (3 * (6 * z ^ 2 - 14 * z + 5) * x 1 ^ 2 * x 2) :=
      Odd.mul (Odd.mul (Odd.mul ⟨1, by ring⟩ ⟨3 * z ^ 2 - 7 * z + 2, by ring⟩) hx1.pow) hx2
    obtain ⟨r₂, hr₂⟩ : Odd ((2 * z ^ 3 - 9 * z ^ 2 + 11 * z - 3) * x 2 ^ 2) := by
      obtain ⟨m, hm⟩ := Int.even_mul_pred_self z
      exact Odd.mul ⟨z ^ 3 - 5 * z ^ 2 + 6 * z - 2 + m, by linear_combination hm⟩ hx2.pow
    set tail := x 1 ^ 2 * x 2 * (36 * z - 42 + 24 * Q) -
      x 2 ^ 2 * (6 * z ^ 2 - 18 * z + 11 + 2 * Q * (4 * z - 6) + 4 * Q ^ 2)
    have hsub : exc23Poly x (z + 2 * Q) - exc23Poly x z =
        (3 * (6 * z ^ 2 - 14 * z + 5) * x 1 ^ 2 * x 2 -
          (2 * z ^ 3 - 9 * z ^ 2 + 11 * z - 3) * x 2 ^ 2) * (2 * Q) + tail * (2 * Q ^ 2) := by
      dsimp only [exc23Poly, tail]; linear_combination -x 2 ^ 2 * quarticHalf_add_two_mul z Q
    rw [hr₁, hr₂] at hsub
    have hmul_M : exc23Poly x (z + 2 * Q) - exc23Poly x z = ((2 ^ e : ℕ) : ℤ) *
        ((r₁ - r₂) * (a : ℤ) + tail * ((a : ℤ) ^ 2 * ((2 ^ (e - 3) : ℕ) : ℤ))) := by
      rw [hsub, show ((2 * r₁ + 1) - (2 * r₂ + 1)) * (2 * Q) = (r₁ - r₂) * (2 * (2 * Q)) by ring,
        h2Q, show 2 * ((a : ℤ) * (P : ℤ)) = (2 * (P : ℤ)) * (a : ℤ) by ring, h2P, hq₀]; ring
    rw [show ((n + a * P : ℕ) : ℤ) = z + 2 * Q by push_cast; linarith, Int.modEq_iff_dvd]
    exact ⟨-((r₁ - r₂) * (a : ℤ) + tail * ((a : ℤ) ^ 2 * ((2 ^ (e - 3) : ℕ) : ℤ))), by
      linear_combination -hmul_M⟩
  exact hL.trans ((hpref.mul hpoly).trans (nine_mul_exc23_modEq_prefactor_mul hx1 he n).symm)

private lemma isBoundaryB_add_single_iff {n M : ℕ} (c : ℕ →₀ ℕ) :
    isBoundaryB (n + M) (c + Finsupp.single 1 M) = isBoundaryB n c := by
  apply Bool.eq_iff_iff.mpr; rw [isBoundaryB_eq_true_iff, isBoundaryB_eq_true_iff]
  have hb : ∀ b : ℕ, (2 * b ≤ n + M ∧ c + Finsupp.single 1 M = pairTuple (n + M) b) ↔
      (2 * b ≤ n ∧ c = pairTuple n b) := fun b ↦ ⟨fun ⟨_, h⟩ ↦ by
    have h1 := congrArg (· 1) h
    simp only [pairTuple, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : ℕ) ≠ 2), add_zero] at h1
    refine ⟨by omega, Finsupp.ext fun i ↦ ?_⟩
    have hi := congrArg (· i) h
    rcases eq_or_ne i 1 with rfl | hne
    · simp only [pairTuple, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : ℕ) ≠ 2), add_zero] at hi ⊢
      omega
    · simp only [pairTuple, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero, zero_add]
        at hi ⊢
      exact hi, fun ⟨hbn, h⟩ ↦ ⟨by omega, Finsupp.ext fun i ↦ by
    subst h
    rcases eq_or_ne i 1 with rfl | hne
    · simp only [pairTuple, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : ℕ) ≠ 2), add_zero]
      omega
    · simp only [pairTuple, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]⟩⟩
  simpa using or_congr (by simpa using hb 0) (or_congr (hb 1) (hb 2))

private lemma nonBoundary_shift_bijection {e n a : ℕ} (hn1 : 1 ≤ n) (f : ℕ → (ℕ →₀ ℕ) → ℤ) :
    (∑ k ∈ Finset.Icc 1 (n + a * 2 ^ (e - 1)),
        ∑ c ∈ ((partitionTuples (n + a * 2 ^ (e - 1)) k).filter
            (fun c ↦ !isBoundaryB (n + a * 2 ^ (e - 1)) c)).filter
          (fun c ↦ a * 2 ^ (e - 1) ≤ c 1), f k c) =
      ∑ k ∈ Finset.Icc 1 n, ∑ c ∈ (partitionTuples n k).filter (fun c ↦ !isBoundaryB n c),
        f (k + a * 2 ^ (e - 1)) (c + Finsupp.single 1 (a * 2 ^ (e - 1))) := by
  set M := a * 2 ^ (e - 1); set N := n + M
  have h1N : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [← Finset.sum_subset (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega :
      Finset.Icc (1 + M) (n + M) ⊆ Finset.Icc 1 N) fun k hk1 hk2 ↦ Finset.sum_eq_zero fun c hc ↦ by
    exfalso; simp only [Finset.mem_filter, Finset.mem_Icc] at hc hk1 hk2
    rcases mem_partitionTuples.mp hc.1.1 with ⟨_, hsumK, hsumN⟩
    have hc1_le : c 1 ≤ k := hsumK ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h1N
    have hrest : ∑ i ∈ (Finset.Icc 1 N).erase 1, c i = 0 := by
      have := Finset.add_sum_erase (Finset.Icc 1 N) c h1N; omega
    have hrestN : ∑ i ∈ (Finset.Icc 1 N).erase 1, i * c i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [Finset.sum_eq_zero_iff.mp hrest i hi]
    have := Finset.add_sum_erase (Finset.Icc 1 N) (fun i ↦ i * c i) h1N; omega]
  refine (Finset.sum_nbij (· + M) (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
    (fun k hk ↦ ⟨k - M, by simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega,
      Nat.sub_add_cancel (by simp only [Finset.mem_coe, Finset.mem_Icc] at hk; omega)⟩)
    fun k _ ↦ ?_).symm
  refine Finset.sum_nbij (· + Finsupp.single 1 M)
    (fun c hc ↦ by
      simp only [Finset.mem_filter, Bool.not_eq_true'] at hc ⊢
      exact ⟨⟨(mem_partitionTuples_add_single_one hn1 hc.1).2,
        by rw [isBoundaryB_add_single_iff]; exact hc.2⟩, by simp⟩)
    (fun _ _ _ _ h ↦ add_right_cancel h) (fun c' hc' ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_coe, Finset.mem_filter, Bool.not_eq_true'] at hc'
  rcases hc' with ⟨⟨hc'_mem, hnb'⟩, hge⟩
  rcases mem_partitionTuples.mp hc'_mem with ⟨hsupp', hsumK', hsumN'⟩
  let c₀ : ℕ →₀ ℕ := c'.update 1 (c' 1 - M)
  have hadd : c₀ + Finsupp.single 1 M = c' := by
    ext i; simp only [c₀, Finsupp.add_apply, Finsupp.update_apply]
    rcases eq_or_ne i 1 with rfl | hi1 <;> [simp [Nat.sub_add_cancel hge]; simp [hi1]]
  have hs1K : ∑ i ∈ Finset.Icc 1 N, (Finsupp.single 1 M : ℕ →₀ ℕ) i = M := by
    rw [Finset.sum_eq_single 1 (fun i _ hi ↦ by simp [hi]) (absurd h1N)]; simp
  have hs1N : ∑ i ∈ Finset.Icc 1 N, i * (Finsupp.single 1 M : ℕ →₀ ℕ) i = M := by
    rw [Finset.sum_eq_single 1 (fun i _ hi ↦ by simp [hi]) (absurd h1N)]; simp
  have hsumN0 : ∑ i ∈ Finset.Icc 1 N, i * c₀ i = n := by
    rw [← hadd] at hsumN'
    simp_rw [Finsupp.add_apply, mul_add, Finset.sum_add_distrib, hs1N] at hsumN'
    omega
  have hsumK0 : ∑ i ∈ Finset.Icc 1 N, c₀ i = k := by
    rw [← hadd] at hsumK'
    simp_rw [Finsupp.add_apply, Finset.sum_add_distrib, hs1K] at hsumK'
    omega
  have hsupp0 : c₀.support ⊆ Finset.Icc 1 n := fun i hi ↦ by
    have hci0 : c₀ i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hiN : i ∈ Finset.Icc 1 N := hsupp' (Finsupp.mem_support_iff.mpr fun h0 ↦ hci0 (by
      have h1 := congrArg (· i) hadd; simp only [Finsupp.add_apply] at h1; omega))
    have hle1 : i ≤ i * c₀ i := Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero hci0)
    have hle2 : i * c₀ i ≤ n :=
      hsumN0 ▸ Finset.single_le_sum (f := fun j ↦ j * c₀ j) (fun _ _ ↦ Nat.zero_le _) hiN
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hiN).1, le_trans hle1 hle2⟩
  refine ⟨c₀, ?_, hadd⟩
  simp only [Finset.mem_coe, Finset.mem_filter, Bool.not_eq_true']
  exact ⟨mem_partitionTuples.mpr ⟨hsupp0,
    (sum_Icc_extend (Nat.le_add_right n M) hsupp0 (fun _ r ↦ r) (fun _ ↦ rfl)).trans hsumK0,
    (sum_Icc_extend (Nat.le_add_right n M) hsupp0 (fun i r ↦ i * r)
      (fun _ ↦ mul_zero _)).trans hsumN0⟩,
    by rwa [← isBoundaryB_add_single_iff (M := M), hadd]⟩

private lemma genRecV_base_add_mul_two_pow_modEq {x : ℕ → ℤ} (hx0 : x 0 = 1) (hx1 : Odd (x 1))
    (hx2 : Odd (x 2)) {e n : ℕ} (he : 3 ≤ e) (hnP : n < 2 ^ (e - 1)) (a : ℕ) :
    genRecV x (n + a * 2 ^ (e - 1)) ≡ genRecV x n [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos; · simp
  set P := 2 ^ (e - 1); set N := n + a * P
  have haP4 : 4 ≤ a * P := by simpa using Nat.mul_le_mul ha_pos (four_le_two_pow_pred he)
  rw [genRecV_eq_sum_partitionTuples hx0 (by omega : 1 ≤ N),
    sum_partitionTuples_split_boundary (by omega : 1 ≤ N),
    ite_eq_left (by omega : 2 ≤ N), ite_eq_left (by omega : 4 ≤ N)]
  have hsplit_aP : ∀ k ∈ Finset.Icc 1 N,
      (∑ c ∈ (partitionTuples N k).filter (fun c ↦ !isBoundaryB N c), genVTerm x N k c) =
        (∑ c ∈ ((partitionTuples N k).filter (fun c ↦ !isBoundaryB N c)).filter
            (fun c ↦ c 1 < a * P), genVTerm x N k c) +
          ∑ c ∈ ((partitionTuples N k).filter (fun c ↦ !isBoundaryB N c)).filter
            (fun c ↦ a * P ≤ c 1), genVTerm x N k c := fun k _ ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun c : ℕ →₀ ℕ ↦ c 1 < a * P)]
    congr 1; exact Finset.sum_congr (by ext c; simp) fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hsplit_aP, Finset.sum_add_distrib]
  have hzero_lt : (∑ k ∈ Finset.Icc 1 N, ∑ c ∈ ((partitionTuples N k).filter
        (fun c ↦ !isBoundaryB N c)).filter (fun c ↦ c 1 < a * P), genVTerm x N k c) ≡ 0
      [ZMOD ((2 ^ e : ℕ) : ℤ)] :=
    modEq_zero_finset_sum _ fun k _ ↦ modEq_zero_finset_sum _ fun c hc ↦ by
      rcases Finset.mem_filter.mp hc with ⟨hc1, hlt⟩
      exact genVTerm_modEq_zero_of_lt x he ha_pos (Finset.mem_filter.mp hc1).1
        (by simpa using (Finset.mem_filter.mp hc1).2) hlt
  have hcong2 := genVTerm_pairTuple_zero_modEq (x := x) hx1 he ha_pos (n := n)
  have hcong4 := genVTerm_exc23_modEq (x := x) hx1 hx2 he ha_pos (n := n)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [ite_eq_left rfl] at hcong2
    rw [ite_eq_right (by decide : ¬ 2 ≤ 0), ite_eq_right (by decide : ¬ 4 ≤ 0), add_zero] at hcong4
    have hempty_ge : (∑ k ∈ Finset.Icc 1 N, ∑ c ∈ ((partitionTuples N k).filter
          (fun c ↦ !isBoundaryB N c)).filter (fun c ↦ a * P ≤ c 1), genVTerm x N k c) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c hc ↦ by
        exfalso; rcases Finset.mem_filter.mp hc with ⟨hc1, hge⟩
        rcases Finset.mem_filter.mp hc1 with ⟨hc_mem, hnb⟩
        rcases mem_partitionTuples.mp hc_mem with ⟨hsupp, _, hsumN⟩
        have h1N : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hc1_le : c 1 ≤ N := by
          have h1 : 1 * c 1 ≤ ∑ i ∈ Finset.Icc 1 N, i * c i :=
            Finset.single_le_sum (f := fun i ↦ i * c i) (fun _ _ ↦ Nat.zero_le _) h1N
          omega
        have h_erase := Finset.add_sum_erase (Finset.Icc 1 N) (fun i ↦ i * c i) h1N
        have hrest : ∑ i ∈ (Finset.Icc 1 N).erase 1, i * c i = 0 := by
          rw [hsumN, one_mul] at h_erase; have hN0 : N = a * P := zero_add _; omega
        apply (not_isBoundaryB_iff_not_exc.mp (by simpa using hnb)).1
        refine Finsupp.ext fun i ↦ ?_
        rcases eq_or_ne i 1 with rfl | hi1
        · rw [Finsupp.single_eq_same]; dsimp only [N] at hc1_le ⊢; omega
        · rw [Finsupp.single_eq_of_ne hi1]; by_cases hi_icc : i ∈ Finset.Icc 1 N
          · have h0 := Finset.sum_eq_zero_iff.mp hrest i (Finset.mem_erase.mpr ⟨hi1, hi_icc⟩)
            have := (Finset.mem_Icc.mp hi_icc).1
            rcases Nat.mul_eq_zero.mp h0 with _ | hci <;> omega
          · exact Finsupp.notMem_support_iff.mp fun hs ↦ hi_icc (hsupp hs)
    rw [hempty_ge, add_zero, genRecV_zero]
    simpa [add_assoc, N, P] using (hcong2.add hcong4).add hzero_lt
  · rw [ite_eq_right hn_pos.ne'] at hcong2
    rw [nonBoundary_shift_bijection hn_pos (genVTerm x N),
      genRecV_eq_sum_partitionTuples hx0 hn_pos, sum_partitionTuples_split_boundary hn_pos]
    have hcong3 :
        (∑ k ∈ Finset.Icc 1 n, ∑ c ∈ (partitionTuples n k).filter (fun c ↦ !isBoundaryB n c),
          genVTerm x N (k + a * P) (c + Finsupp.single 1 (a * P))) ≡
        (∑ k ∈ Finset.Icc 1 n, ∑ c ∈ (partitionTuples n k).filter (fun c ↦ !isBoundaryB n c),
          genVTerm x n k c) [ZMOD ((2 ^ e : ℕ) : ℤ)] :=
      modEq_finset_sum _ fun k hk ↦ modEq_finset_sum _ fun c hc ↦
        genVTerm_shift_modEq x hx1 he hn_pos hnP hk (Finset.mem_filter.mp hc).1
          (by simpa using (Finset.mem_filter.mp hc).2)
    simpa [add_assoc, N, P] using (hcong2.add hcong4).add (hzero_lt.add hcong3)

/-- Multi-period congruence for $v_x(n)$ modulo $2^e$: when $x(0) = 1$, $x(1)$ and $x(2)$ are odd,
and $e \ge 3$, $v_x(n + a 2^{e-1}) \equiv v_x(n) \pmod{2^e}$ for all $n, a \ge 0$. -/
theorem genRecV_add_mul_two_pow_modEq {x : ℕ → ℤ} (hx0 : x 0 = 1) (hx1 : Odd (x 1))
    (hx2 : Odd (x 2)) {e : ℕ} (he : 3 ≤ e) (n a : ℕ) :
    genRecV x (n + a * 2 ^ (e - 1)) ≡ genRecV x n [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  set P := 2 ^ (e - 1); have hr_lt : n % P < P := Nat.mod_lt n (pow_pos (by omega) _)
  have hn_eq : n = n % P + (n / P) * P := by have := Nat.div_add_mod n P; linarith
  have hna_eq : n + a * P = n % P + (n / P + a) * P := by linear_combination hn_eq
  rw [hna_eq]; conv_rhs => rw [hn_eq]
  exact (genRecV_base_add_mul_two_pow_modEq hx0 hx1 hx2 he hr_lt (n / P + a)).trans
    (genRecV_base_add_mul_two_pow_modEq hx0 hx1 hx2 he hr_lt (n / P)).symm

/-- Pure periodicity of $v_x(n)$ modulo $2^e$ with period $2^{e-1}$ for all $e \ge 3$, when
$x(0) = 1$ and $x(1), x(2)$ are odd. -/
theorem genRecV_periodic_two_pow {x : ℕ → ℤ} (hx0 : x 0 = 1) (hx1 : Odd (x 1))
    (hx2 : Odd (x 2)) {e : ℕ} (he : 3 ≤ e) (n : ℕ) :
    genRecV x (n + 2 ^ (e - 1)) ≡ genRecV x n [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  simpa using genRecV_add_mul_two_pow_modEq hx0 hx1 hx2 he n 1

/-- Pure periodicity of Romik's auxiliary sequence $v(n)$ modulo $2^e$ with period $2^{e-1}$ for
all $e \ge 3$. -/
theorem romikV_periodic_two_pow {e : ℕ} (he : 3 ≤ e) (n : ℕ) :
    romikV (n + 2 ^ (e - 1)) ≡ romikV n [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  rw [romikV_def, romikV_def]
  obtain ⟨k₁, hk₁⟩ := odd_pi3 1; obtain ⟨k₂, hk₂⟩ := odd_pi3 2
  exact genRecV_periodic_two_pow (by simp) ⟨k₁, by exact_mod_cast hk₁⟩
    ⟨k₂, by exact_mod_cast hk₂⟩ he n

end PeriodicityGenV

end Papers.arxiv_2304_11471

end
