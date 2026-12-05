module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Zaïmi, "On Salem numbers which are
   exceptional units", arXiv:2309.07723, https://arxiv.org/abs/2309.07723. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AlgebraicIntegers.SalemTrace
public import PaperLib.NumberTheory.UnitEquation.ExceptionalUnit
public import Papers.arxiv_2309_07723.CyclotomicTrace
public import Papers.arxiv_2309_07723.TraceConstruction

import PaperLib.NumberTheory.Diophantine.ConsecutivePowers

/-!
# Main Theorems on Salem Numbers with Unit Powers

This module formalizes the main existence theorems (Theorems 1 and 2) and their corollaries on
Salem numbers `α` of prescribed even degree `2 * t` for which `α ^ n - 1` is an algebraic unit,
following Toufik Zaïmi's preprint *On Salem numbers which are exceptional units*
(`arXiv:2309.07723v1`, `main.tex`, lines 99–103, 137–140, 155–203,
and 634–731).

## Main declarations

* `Real.IsSalem.isExceptionalUnit_integralClosure_pow_iff`,
  `Real.IsSalem.isExceptionalUnit_integralClosure_iff`,
  `Real.IsSalem.isExceptionalUnit_integralClosure_sq_iff`:
  characterizations of when a power `α ^ n`, `α` itself, or `α ^ 2` is an exceptional unit in
  `integralClosure ℤ ℝ` (unramified Salem numbers in the sense of Gross and McMullen).
* `Real.infinite_salem_pow_sub_one_unit_of_odd` (Theorem 1(i)),
  `Real.infinite_salem_pow_sub_one_unit_of_mod_four_eq_two` (Theorem 1(ii)),
  `Real.infinite_salem_pow_sub_one_unit_of_two_pow` (Theorem 1(iii)),
  `Real.infinite_salem_pow_sub_one_unit_of_mod_eight_eq_four` (Theorem 1(iv)),
  `Real.theorem_1`:
  infinitude of Salem numbers `α` of degree `2 * t` with `IsAlgebraicUnit (α ^ n - 1)` in each of
  the four congruence and degree regimes of Theorem 1, together with small-exponent specializations
  for `n ∈ {1, 2, 4, 6}`.
* `Real.infinite_degrees_infinite_salem_pow_sub_one_unit` (Theorem 2):
  for every `1 ≤ n`, existence of an infinite set `N : Set ℕ` of half-degrees `t` for which
  infinitely many Salem numbers `α` of degree `2 * t` satisfy `IsAlgebraicUnit (α ^ n - 1)`.
* `Real.exists_infinite_even_degrees_forall_mem_pow_sub_one_unit`,
  `Real.exists_infinite_even_degrees_forall_Icc_pow_sub_one_unit`,
  `Real.infinite_salem_pow_twelve_sub_one_unit`:
  simultaneous unit-power corollary for arbitrary finite sets `F : Finset ℕ` of positive exponents
  and explicit arithmetic progression `18 + 4 * v` (`¬ (3 ∣ v)`) of degrees for `n = 12`.

## Source correspondence

* `main.tex`:
  * Lines 99–103, 137–140: `Real.IsSalem.isExceptionalUnit_integralClosure_pow_iff`,
    `Real.IsSalem.isExceptionalUnit_integralClosure_iff`,
    `Real.IsSalem.isExceptionalUnit_integralClosure_sq_iff`.
  * Lines 155–169, 634–709 (Theorem 1):
    `Real.infinite_salem_pow_sub_one_unit_of_odd`,
    `Real.infinite_salem_pow_sub_one_unit_of_mod_four_eq_two`,
    `Real.infinite_salem_pow_sub_one_unit_of_two_pow`,
    `Real.infinite_salem_pow_sub_one_unit_of_mod_eight_eq_four`,
    `Real.theorem_1`.
  * Lines 104–105, 133–135, 172–178:
    `Real.infinite_salem_exceptionalUnit`, `Real.infinite_unramified_salem`,
    `Real.infinite_salem_pow_four_sub_one_unit`, `Real.infinite_salem_pow_six_sub_one_unit`.
  * Lines 184–188, 717–731 (Theorem 2):
    `Real.infinite_degrees_infinite_salem_pow_sub_one_unit`.
  * Lines 192–203 (Corollaries of Theorem 2):
    `Real.exists_infinite_even_degrees_forall_mem_pow_sub_one_unit`,
    `Real.exists_infinite_even_degrees_forall_Icc_pow_sub_one_unit`,
    `Real.infinite_salem_pow_twelve_sub_one_unit`.
-/

@[expose] public section

namespace Papers.arxiv_2309_07723

open _root_.Polynomial _root_.Real

namespace Real

section ExceptionalUnitCharacterizations

/-- For a Salem number `α` and any natural exponent `n`, the algebraic integer `α ^ n` is an
exceptional unit in `integralClosure ℤ ℝ` if and only if `α ^ n - 1` is an algebraic unit. -/
theorem IsSalem.isExceptionalUnit_integralClosure_pow_iff {α : ℝ} (hα : α.IsSalem) (n : ℕ) :
    Ring.IsExceptionalUnit (⟨α ^ n, hα.isIntegral.pow n⟩ : integralClosure ℤ ℝ) ↔
      IsAlgebraicUnit (α ^ n - 1) := by
  rw [Ring.isExceptionalUnit_integralClosure_iff (hα.isIntegral.pow n)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hα.isAlgebraicUnit.pow n, h⟩⟩

/-- A Salem number `α` is an exceptional unit in `integralClosure ℤ ℝ` if and only if `α - 1` is
an algebraic unit. -/
theorem IsSalem.isExceptionalUnit_integralClosure_iff {α : ℝ} (hα : α.IsSalem) :
    Ring.IsExceptionalUnit (⟨α, hα.isIntegral⟩ : integralClosure ℤ ℝ) ↔
      IsAlgebraicUnit (α - 1) := by
  simpa using IsSalem.isExceptionalUnit_integralClosure_pow_iff hα 1

/-- A Salem number `α` is unramified (`α ^ 2 - 1` is an algebraic unit) if and only if `α ^ 2` is
an exceptional unit in `integralClosure ℤ ℝ`. -/
theorem IsSalem.isExceptionalUnit_integralClosure_sq_iff {α : ℝ} (hα : α.IsSalem) :
    Ring.IsExceptionalUnit (⟨α ^ 2, hα.isIntegral.pow 2⟩ : integralClosure ℤ ℝ) ↔
      IsAlgebraicUnit (α ^ 2 - 1) :=
  IsSalem.isExceptionalUnit_integralClosure_pow_iff hα 2

end ExceptionalUnitCharacterizations

section TheoremOne

/-- **Theorem 1(i)**: if `n` is odd and `(n + 3) / 2 ≤ t`, then there exist infinitely many Salem
numbers `α` of degree `2 * t` such that `α ^ n - 1` is an algebraic unit. -/
theorem infinite_salem_pow_sub_one_unit_of_odd {n t : ℕ} (hn_odd : Odd n) (ht : (n + 3) / 2 ≤ t) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α ^ n - 1)} := by
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn_odd; omega
  have hn4 : ¬ (4 ∣ n) := fun h4 ↦ by obtain ⟨k, rfl⟩ := hn_odd; omega
  set d : ℕ := t - (n + 3) / 2
  exact infinite_salem_of_traceConstruction_odd hn1 hn_odd ht
    (Polynomial.monic_chebyshevTracePoly d)
    (Polynomial.separable_map_rat_chebyshevTracePoly d)
    (Polynomial.natDegree_chebyshevTracePoly d)
    (fun _ hz ↦ Polynomial.im_eq_zero_and_re_mem_Ioo_of_aeval_chebyshevTracePoly d hz)
    (Polynomial.isCoprime_map_rat_chebyshevTracePoly_cyclotomicTracePoly hn1 hn4 d)

/-- **Theorem 1(ii)**: if `n % 4 = 2`, `t` is odd, and `(n + 4) / 2 ≤ t`, then there exist
infinitely many Salem numbers `α` of degree `2 * t` such that `α ^ n - 1` is an algebraic unit. -/
theorem infinite_salem_pow_sub_one_unit_of_mod_four_eq_two {n t : ℕ} (hn : n % 4 = 2)
    (ht_odd : Odd t) (ht : (n + 4) / 2 ≤ t) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α ^ n - 1)} := by
  have hn1 : 1 ≤ n := by omega
  have hn_even : Even n := Nat.even_iff.mpr (by omega)
  have hn4 : ¬ (4 ∣ n) := by omega
  set d : ℕ := (t - (n + 4) / 2) / 2
  have hD_deg : (Polynomial.chebyshevTracePoly (2 * d)).natDegree = t - (n + 4) / 2 := by
    rw [Polynomial.natDegree_chebyshevTracePoly]
    obtain ⟨m, rfl⟩ := ht_odd
    omega
  exact infinite_salem_of_traceConstruction_even hn1 hn_even ht_odd ht
    (Polynomial.monic_chebyshevTracePoly (2 * d))
    (Polynomial.separable_map_rat_chebyshevTracePoly (2 * d))
    hD_deg
    (fun _ hz ↦ Polynomial.im_eq_zero_and_re_mem_Ioo_of_aeval_chebyshevTracePoly (2 * d) hz)
    (Polynomial.isCoprime_map_rat_chebyshevTracePoly_cyclotomicTracePoly hn1 hn4 (2 * d))

/-- **Theorem 1(iii)**: if `n = 2 ^ s` with `2 ≤ s`, `t` is odd, and `(2 ^ s + 6) / 2 ≤ t`, then
there exist infinitely many Salem numbers `α` of degree `2 * t` such that `α ^ (2 ^ s) - 1` is an
algebraic unit. -/
theorem infinite_salem_pow_sub_one_unit_of_two_pow {s t : ℕ} (hs : 2 ≤ s) (ht_odd : Odd t)
    (ht : (2 ^ s + 6) / 2 ≤ t) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α ^ (2 ^ s) - 1)} := by
  have hdvd4 : 4 ∣ 2 ^ s := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [pow_add]
    exact ⟨2 ^ k, by ring⟩
  obtain ⟨q, hq⟩ := hdvd4
  have hn1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hn_even : Even (2 ^ s) := Nat.even_iff.mpr (by omega)
  have ht4 : (2 ^ s + 4) / 2 ≤ t := by rw [hq] at ht ⊢; omega
  set d : ℕ := (t - (2 ^ s + 6) / 2) / 2
  have hm_odd : Odd (4 * d + 3) := ⟨2 * d + 1, by omega⟩
  have hm1 : 1 ≤ 4 * d + 3 := by omega
  have hD_deg : (Polynomial.cyclotomicTracePoly (4 * d + 3)).natDegree = t - (2 ^ s + 4) / 2 := by
    rw [Polynomial.natDegree_cyclotomicTracePoly_of_odd hm_odd]
    obtain ⟨m, rfl⟩ := ht_odd
    dsimp only [d]
    rw [hq] at ht ⊢
    omega
  have hcop : Nat.Coprime (4 * d + 3) (2 ^ s) := (Nat.coprime_two_right.mpr hm_odd).pow_right s
  have hD_cop : IsCoprime ((Polynomial.cyclotomicTracePoly (4 * d + 3)).map (Int.castRingHom ℚ))
      ((Polynomial.cyclotomicTracePoly (2 ^ s)).map (Int.castRingHom ℚ)) :=
    (Polynomial.isCoprime_map_rat_cyclotomicTracePoly_iff hm1 hn1).mpr (Or.inl hcop.gcd_eq_one)
  exact infinite_salem_of_traceConstruction_even hn1 hn_even ht_odd ht4
    (Polynomial.monic_cyclotomicTracePoly hm1)
    (Polynomial.separable_map_rat_cyclotomicTracePoly hm1)
    hD_deg
    (fun _ hz ↦ Polynomial.im_eq_zero_and_re_mem_Ioo_of_aeval_cyclotomicTracePoly hm1 hz)
    hD_cop

/-- **Theorem 1(iv)**: if `n % 8 = 4`, `¬ (3 ∣ n)`, `t` is odd, and `(n + 6) / 2 ≤ t`, then there
exist infinitely many Salem numbers `α` of degree `2 * t` such that `α ^ n - 1` is an algebraic
unit. -/
theorem infinite_salem_pow_sub_one_unit_of_mod_eight_eq_four {n t : ℕ} (hn8 : n % 8 = 4)
    (hn3 : ¬ (3 ∣ n)) (ht_odd : Odd t) (ht : (n + 6) / 2 ≤ t) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α ^ n - 1)} := by
  have hn1 : 1 ≤ n := by omega
  have hn_even : Even n := Nat.even_iff.mpr (by omega)
  have ht4 : (n + 4) / 2 ≤ t := by omega
  set d : ℕ := (t - (n + 6) / 2) / 2
  obtain ⟨hD_mon, _, hD_sep, hD_deg, hD_roots, hD_cop, _⟩ :=
    Polynomial.X_sub_one_mul_chebyshevTracePoly_aux hn1 hn8 hn3 d
  have hD_deg' : ((X - 1 : ℤ[X]) * Polynomial.chebyshevTracePoly (2 * d)).natDegree =
      t - (n + 4) / 2 := by
    rw [hD_deg]
    obtain ⟨m, rfl⟩ := ht_odd
    omega
  exact infinite_salem_of_traceConstruction_even hn1 hn_even ht_odd ht4 hD_mon hD_sep hD_deg'
    hD_roots hD_cop

/-- **Theorem 1** (combined statement): for all `n, t : ℕ` satisfying any of the four conditions
(i)–(iv), there exist infinitely many Salem numbers `α` of degree `2 * t` such that `α ^ n - 1` is
an algebraic unit. -/
theorem theorem_1 {n t : ℕ}
    (hcond :
      (Odd n ∧ (n + 3) / 2 ≤ t) ∨
      (n % 4 = 2 ∧ Odd t ∧ (n + 4) / 2 ≤ t) ∨
      (∃ s : ℕ, 2 ≤ s ∧ n = 2 ^ s ∧ Odd t ∧ (n + 6) / 2 ≤ t) ∨
      (n % 8 = 4 ∧ ¬ (3 ∣ n) ∧ Odd t ∧ (n + 6) / 2 ≤ t)) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α ^ n - 1)} := by
  rcases hcond with ⟨hn_odd, ht⟩ | ⟨hn4, ht_odd, ht⟩ | ⟨s, hs, rfl, ht_odd, ht⟩ |
    ⟨hn8, hn3, ht_odd, ht⟩
  · exact infinite_salem_pow_sub_one_unit_of_odd hn_odd ht
  · exact infinite_salem_pow_sub_one_unit_of_mod_four_eq_two hn4 ht_odd ht
  · exact infinite_salem_pow_sub_one_unit_of_two_pow hs ht_odd ht
  · exact infinite_salem_pow_sub_one_unit_of_mod_eight_eq_four hn8 hn3 ht_odd ht

/-- For every `2 ≤ t`, there exist infinitely many Salem numbers `α` of degree `2 * t` that are
exceptional units (`α - 1` is an algebraic unit). -/
theorem infinite_salem_exceptionalUnit {t : ℕ} (ht : 2 ≤ t) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α - 1)} := by
  simpa using infinite_salem_pow_sub_one_unit_of_odd (n := 1) odd_one ht

/-- For every odd `t` with `3 ≤ t`, there exist infinitely many unramified Salem numbers `α` of
degree `2 * t` (`α ^ 2 - 1` is an algebraic unit). -/
theorem infinite_unramified_salem {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α ^ 2 - 1)} :=
  infinite_salem_pow_sub_one_unit_of_mod_four_eq_two (n := 2) (by decide) ht_odd ht

/-- For every odd `t` with `5 ≤ t`, there exist infinitely many Salem numbers `α` of degree `2 * t`
such that `α ^ 4 - 1` is an algebraic unit. -/
theorem infinite_salem_pow_four_sub_one_unit {t : ℕ} (ht_odd : Odd t) (ht : 5 ≤ t) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α ^ 4 - 1)} := by
  simpa using infinite_salem_pow_sub_one_unit_of_two_pow (s := 2) (by decide) ht_odd ht

/-- For every odd `t` with `5 ≤ t`, there exist infinitely many Salem numbers `α` of degree `2 * t`
such that `α ^ 6 - 1` is an algebraic unit. -/
theorem infinite_salem_pow_six_sub_one_unit {t : ℕ} (ht_odd : Odd t) (ht : 5 ≤ t) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α ^ 6 - 1)} :=
  infinite_salem_pow_sub_one_unit_of_mod_four_eq_two (n := 6) (by decide) ht_odd ht

end TheoremOne

section TheoremTwoAndCorollaries

/-- **Theorem 2**: for every positive natural number `1 ≤ n`, there exists an infinite set
`N : Set ℕ` of half-degrees `t` such that for each `t ∈ N`, there exist infinitely many Salem
numbers `α` of degree `2 * t` for which `α ^ n - 1` is an algebraic unit. -/
theorem infinite_degrees_infinite_salem_pow_sub_one_unit {n : ℕ} (hn : 1 ≤ n) :
    ∃ N : Set ℕ, N.Infinite ∧
      ∀ t ∈ N, Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
        IsAlgebraicUnit (α ^ n - 1)} := by
  by_cases h4 : 4 ∣ n
  · obtain ⟨q, rfl⟩ := h4
    have hn_even : Even (4 * q) := ⟨2 * q, by omega⟩
    let P : Set ℕ := {p : ℕ | p.Prime ∧ ∃ k : ℕ, 0 < k ∧ p = 3 + 4 * k} \ Set.Iic (4 * q)
    have hP_inf : P.Infinite :=
      (Nat.infinite_setOf_prime_add_mul (a := 3) (b := 4) (by decide) (by decide)).sdiff
        (Set.finite_Iic (4 * q))
    let g : ℕ → ℕ := fun p ↦ (p - 3) / 2 + 3 + (4 * q) / 2
    have hg_inj : Set.InjOn g P := by
      rintro p₁ ⟨⟨_, k₁, _, rfl⟩, _⟩ p₂ ⟨⟨_, k₂, _, rfl⟩, _⟩ hgp
      dsimp only [g] at hgp
      omega
    refine ⟨g '' P, hP_inf.image hg_inj, ?_⟩
    rintro t ⟨p, ⟨⟨hp_prime, k, _, hp_eq⟩, hp_not_le⟩, rfl⟩
    have hm_odd : Odd (4 * k + 3) := ⟨2 * k + 1, by omega⟩
    have hm1 : 1 ≤ 4 * k + 3 := by omega
    have hg_eq : g p = 2 * (k + q + 1) + 1 := by dsimp only [g]; rw [hp_eq]; omega
    have ht_odd : Odd (g p) := ⟨k + q + 1, hg_eq⟩
    have ht4 : (4 * q + 4) / 2 ≤ g p := by dsimp only [g]; rw [hp_eq]; omega
    have hD_deg : (Polynomial.cyclotomicTracePoly (4 * k + 3)).natDegree =
        g p - (4 * q + 4) / 2 := by
      rw [Polynomial.natDegree_cyclotomicTracePoly_of_odd hm_odd]
      dsimp only [g]
      rw [hp_eq]
      omega
    have hp_prime' : (4 * k + 3).Prime := by
      have heq : 4 * k + 3 = p := by omega
      rwa [heq]
    have hnot_dvd : ¬ ((4 * k + 3) ∣ 4 * q) := by
      refine Nat.not_dvd_of_pos_of_lt hn ?_
      rw [Set.mem_Iic, not_le] at hp_not_le
      omega
    have hcop : Nat.Coprime (4 * k + 3) (4 * q) := hp_prime'.coprime_iff_not_dvd.mpr hnot_dvd
    have hD_cop : IsCoprime ((Polynomial.cyclotomicTracePoly (4 * k + 3)).map (Int.castRingHom ℚ))
        ((Polynomial.cyclotomicTracePoly (4 * q)).map (Int.castRingHom ℚ)) :=
      (Polynomial.isCoprime_map_rat_cyclotomicTracePoly_iff hm1 hn).mpr (Or.inl hcop.gcd_eq_one)
    exact infinite_salem_of_traceConstruction_even hn hn_even ht_odd ht4
      (Polynomial.monic_cyclotomicTracePoly hm1)
      (Polynomial.separable_map_rat_cyclotomicTracePoly hm1)
      hD_deg
      (fun _ hz ↦ Polynomial.im_eq_zero_and_re_mem_Ioo_of_aeval_cyclotomicTracePoly hm1 hz)
      hD_cop
  · rcases Nat.even_or_odd n with hn_even | hn_odd
    · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn_even
      have hn4 : (2 * m) % 4 = 2 := by omega
      refine ⟨{t : ℕ | Odd t ∧ (2 * m + 4) / 2 ≤ t}, ?_, fun t ht ↦
        infinite_salem_pow_sub_one_unit_of_mod_four_eq_two hn4 ht.1 ht.2⟩
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + (2 * m + 4) / 2)
        (fun a b hab ↦ by dsimp only at hab; omega) fun k ↦ ?_
      refine ⟨⟨k + (m + 1) / 2, by omega⟩, by omega⟩
    · refine ⟨Set.Ici ((n + 3) / 2), ?_, fun t ht ↦
        infinite_salem_pow_sub_one_unit_of_odd hn_odd ht⟩
      exact Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (n + 3) / 2 + k)
        (fun a b hab ↦ by dsimp only at hab; omega) fun k ↦ by simp

/-- **Corollary of Theorem 2**: for any finite set `F : Finset ℕ` of positive exponents, there
exists an infinite set `N : Set ℕ` of even degrees such that for each `d ∈ N`, there exist
infinitely many Salem numbers `α` of degree `d` for which `α ^ k - 1` is an algebraic unit for
every `k ∈ F`. -/
theorem exists_infinite_even_degrees_forall_mem_pow_sub_one_unit
    (F : Finset ℕ) (hF : ∀ k ∈ F, 1 ≤ k) :
    ∃ N : Set ℕ, N.Infinite ∧ (∀ d ∈ N, Even d) ∧
      ∀ d ∈ N, Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = d ∧
        ∀ k ∈ F, IsAlgebraicUnit (α ^ k - 1)} := by
  let n : ℕ := ∏ k ∈ F, k
  have hn1 : 1 ≤ n := Finset.one_le_prod hF
  obtain ⟨N₀, hN₀_inf, hN₀⟩ := infinite_degrees_infinite_salem_pow_sub_one_unit hn1
  refine ⟨(fun t ↦ 2 * t) '' N₀, hN₀_inf.image (fun a b hab ↦ by omega), ?_, ?_⟩
  · rintro d ⟨t, _, rfl⟩
    exact even_two_mul t
  · rintro d ⟨t, ht, rfl⟩
    refine (hN₀ t ht).mono ?_
    rintro α ⟨hα, hdeg, hunit⟩
    exact ⟨hα, hdeg, fun k hk ↦
      hunit.pow_sub_one_of_dvd hα.isIntegral (Finset.dvd_prod_of_mem _ hk)⟩

/-- Specialization of the finite-set corollary to initial segments `{1, ..., M}`: for every
`M : ℕ`, there exist infinitely many even degrees `d` for which infinitely many Salem numbers `α`
of degree `d` satisfy `IsAlgebraicUnit (α ^ k - 1)` for all `1 ≤ k ≤ M`. -/
theorem exists_infinite_even_degrees_forall_Icc_pow_sub_one_unit (M : ℕ) :
    ∃ N : Set ℕ, N.Infinite ∧ (∀ d ∈ N, Even d) ∧
      ∀ d ∈ N, Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = d ∧
        ∀ k ∈ Finset.Icc 1 M, IsAlgebraicUnit (α ^ k - 1)} :=
  exists_infinite_even_degrees_forall_mem_pow_sub_one_unit (Finset.Icc 1 M) fun _ hk ↦
    (Finset.mem_Icc.mp hk).1

/-- **Explicit `n = 12` corollary**: for every `v : ℕ` not divisible by `3`, there exist
infinitely many Salem numbers `α` of degree `18 + 4 * v` such that `α ^ 12 - 1` is an algebraic
unit. -/
theorem infinite_salem_pow_twelve_sub_one_unit {v : ℕ} (hv : ¬ (3 ∣ v)) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 18 + 4 * v ∧
      IsAlgebraicUnit (α ^ 12 - 1)} := by
  have hm_odd : Odd (4 * v + 3) := ⟨2 * v + 1, by omega⟩
  have hm1 : 1 ≤ 4 * v + 3 := by omega
  have ht_odd : Odd (9 + 2 * v) := ⟨4 + v, by omega⟩
  have ht4 : (12 + 4) / 2 ≤ 9 + 2 * v := by omega
  have hD_deg : (Polynomial.cyclotomicTracePoly (4 * v + 3)).natDegree =
      (9 + 2 * v) - (12 + 4) / 2 := by
    rw [Polynomial.natDegree_cyclotomicTracePoly_of_odd hm_odd]
    omega
  have hcop4 : Nat.Coprime (4 * v + 3) 4 := (Nat.coprime_two_right.mpr hm_odd).pow_right 2
  have hcop3 : Nat.Coprime (4 * v + 3) 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3 ↦ hv (by omega)).symm
  have hcop12 : Nat.Coprime (4 * v + 3) 12 := by
    simpa [show (4 * 3 : ℕ) = 12 by decide] using hcop4.mul_right hcop3
  have hD_cop : IsCoprime ((Polynomial.cyclotomicTracePoly (4 * v + 3)).map (Int.castRingHom ℚ))
      ((Polynomial.cyclotomicTracePoly 12).map (Int.castRingHom ℚ)) :=
    (Polynomial.isCoprime_map_rat_cyclotomicTracePoly_iff hm1 (by decide : 1 ≤ 12)).mpr
      (Or.inl hcop12.gcd_eq_one)
  have hinf := infinite_salem_of_traceConstruction_even (by decide : 1 ≤ 12) (by decide : Even 12)
    ht_odd ht4
    (Polynomial.monic_cyclotomicTracePoly hm1)
    (Polynomial.separable_map_rat_cyclotomicTracePoly hm1)
    hD_deg
    (fun _ hz ↦ Polynomial.im_eq_zero_and_re_mem_Ioo_of_aeval_cyclotomicTracePoly hm1 hz)
    hD_cop
  simpa [show 2 * (9 + 2 * v) = 18 + 4 * v by omega] using hinf

end TheoremTwoAndCorollaries

end Real

end Papers.arxiv_2309_07723
