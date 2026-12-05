module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09204.Defs
public import Papers.arxiv_2303_09204.HenselMoll
public import Papers.arxiv_2303_09204.PAsymmetry
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# Example 1 (`exam-rec-1`, Section 4)

This module formalizes Example 1 (`exam-rec-1`, `main.tex:689-735`) of
Kenison, Nosan, Shirmohammadi, and Worrell (`arXiv:2303.09204`), showing that
`f(x) = (x^2 + 1)(x^2 - 2)` and `g(x) = x^4 - 2x^2 + 9` share the splitting field `ℚ(√2, i)`
yet are `7`-asymmetric with explicit `7`-adic valuation bounds.

## Main results

- `Papers.arxiv_2303_09204.exam_rec_1`: Example 1 (`main.tex:689-735`).
-/

namespace Papers.arxiv_2303_09204

open Polynomial

public section

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      norm_num; linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) h1
  rwa [Real.log_exp] at this

private lemma zmod7_sq_add_one_ne_zero : ∀ y : ZMod 7, y ^ 2 + 1 ≠ 0 := by decide

private lemma zmod7_quartic_ne_zero : ∀ y : ZMod 7, y ^ 4 - 2 * y ^ 2 + 9 ≠ 0 := by decide

private lemma zmod7_four_sub_three_ne_zero : ((4 : ZMod 7) - (3 : ZMod 7)) ≠ 0 := by decide


/-! ### Part 4: Example 1 (`exam-rec-1`, `main.tex:689-735`) -/

/-- **Example 1 (`exam-rec-1`, `main.tex:689-735`)**: for `f(x) = (x^2 + 1)(x^2 - 2)` and
`g(x) = x^4 - 2x^2 + 9`:
1. `f` and `g` have the **same** splitting field over `ℚ` (`ℚ(√2, i)`),
2. `7` is a Hensel prime for `f * g`, `numRootsMod f 7 = 2`, `numRootsMod g 7 = 0`, so `(f, g)` is
   `7`-asymmetric,
3. `f(k) ≠ 0` for all `k : ℕ`, `v_7(monicSeq g n) = 0` for all `n : ℕ`, and for all `n ≥ 2` and
   `1 ≤ k ≤ n`, `|f(k)| ≤ n^4`, and
4. for every `n ≥ 2`, `2 n / 6 - 10 log n / log 7 ≤ v_7(monicSeq f n)` (`main.tex:731`). -/
theorem exam_rec_1 :
    let f : ℤ[X] := (X ^ 2 + 1) * (X ^ 2 - 2)
    let g : ℤ[X] := X ^ 4 - 2 * X ^ 2 + 9
    polySplittingField f = polySplittingField g ∧
    IsPAsymmetric f g 7 ∧
    numRootsMod f 7 = 2 ∧
    numRootsMod g 7 = 0 ∧
    (∀ k : ℕ, f.eval (k : ℤ) ≠ 0) ∧
    (∀ n : ℕ, padicValInt 7 (monicSeq g n) = 0) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ n → (f.eval (k : ℤ)).natAbs ≤ n ^ 4) ∧
    (∀ n : ℕ, 2 ≤ n →
      (2 : ℝ) * (n : ℝ) / 6 - 10 * Real.log (n : ℝ) / Real.log 7 ≤
        (padicValInt 7 (monicSeq f n) : ℝ)) := by
  intro f g
  have hp7 : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hp7⟩
  -- 1. Equal splitting fields `ℚ(√2, i)`.
  have hsplit_eq : polySplittingField f = polySplittingField g := by
    rw [polySplittingField_eq_adjoin, polySplittingField_eq_adjoin]
    set Qbar := AlgebraicClosure ℚ
    have hf_ne : f.map (Int.castRingHom Qbar) ≠ 0 := by
      intro h0
      have := congr_arg (fun P : Qbar[X] ↦ P.eval 0) h0
      simp [f] at this
    have hg_ne : g.map (Int.castRingHom Qbar) ≠ 0 := by
      intro h0
      have := congr_arg (fun P : Qbar[X] ↦ P.eval 0) h0
      simp [g] at this
    -- Pick a root `i` of `X^2 + 1` and a root `r` of `X^2 - 2` in `Qbar`.
    have hne1 : (X ^ 2 + 1 : Qbar[X]) ≠ 0 := by
      intro h0
      have := congr_arg (fun P : Qbar[X] ↦ P.eval 0) h0
      simp at this
    have hne2 : (X ^ 2 - 2 : Qbar[X]) ≠ 0 := by
      intro h0
      have := congr_arg (fun P : Qbar[X] ↦ P.eval 0) h0
      simp at this
    obtain ⟨i, hi⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : Qbar[X]) (by
      rw [Polynomial.degree_eq_natDegree hne1]
      have hd : (X ^ 2 + 1 : Qbar[X]).natDegree = 2 := Polynomial.natDegree_X_pow_add_C
      rw [hd]; decide)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ 2 - 2 : Qbar[X]) (by
      rw [Polynomial.degree_eq_natDegree hne2]
      have hd : (X ^ 2 - C (2 : Qbar) : Qbar[X]).natDegree = 2 :=
        Polynomial.natDegree_X_pow_sub_C (n := 2) (2 : Qbar)
      have hC2 : (C (2 : Qbar) : Qbar[X]) = 2 := map_ofNat C 2
      rw [hC2] at hd
      rw [hd]; decide)
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] at hi hr
    have hi_sq : i ^ 2 = -1 := by linear_combination hi
    have hr_sq : r ^ 2 = 2 := by linear_combination hr
    have hmem_f_i : i ∈ (f.map (Int.castRingHom Qbar)).rootSet Qbar := by
      rw [Polynomial.mem_rootSet_of_ne hf_ne]
      simp [f, Polynomial.aeval_def, hi_sq]
    have hmem_f_r : r ∈ (f.map (Int.castRingHom Qbar)).rootSet Qbar := by
      rw [Polynomial.mem_rootSet_of_ne hf_ne]
      simp [f, Polynomial.aeval_def, hr_sq]
    have hmem_g_add : r + i ∈ (g.map (Int.castRingHom Qbar)).rootSet Qbar := by
      rw [Polynomial.mem_rootSet_of_ne hg_ne]
      simp only [g, Polynomial.aeval_def, Polynomial.map_add,
        Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
      rw [show (r + i) ^ 4 = ((r + i) ^ 2) ^ 2 by ring,
        show (r + i) ^ 2 = r ^ 2 + 2 * r * i + i ^ 2 by ring, hr_sq, hi_sq]
      ring_nf
      rw [hr_sq, hi_sq]; ring
    have hmem_g_sub : r - i ∈ (g.map (Int.castRingHom Qbar)).rootSet Qbar := by
      rw [Polynomial.mem_rootSet_of_ne hg_ne]
      simp only [g, Polynomial.aeval_def, Polynomial.map_add,
        Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
      rw [show (r - i) ^ 4 = ((r - i) ^ 2) ^ 2 by ring,
        show (r - i) ^ 2 = r ^ 2 - 2 * r * i + i ^ 2 by ring, hr_sq, hi_sq]
      ring_nf
      rw [hr_sq, hi_sq]; ring
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Polynomial.mem_rootSet_of_ne hf_ne] at hz
      have hprod0 : (z ^ 2 + 1) * (z ^ 2 - 2) = 0 := by
        simpa [f, Polynomial.aeval_def, Polynomial.eval₂_map] using hz
      have h1 : r + i ∈ IntermediateField.adjoin ℚ ((g.map (Int.castRingHom Qbar)).rootSet Qbar) :=
        IntermediateField.subset_adjoin _ _ hmem_g_add
      have h2 : r - i ∈ IntermediateField.adjoin ℚ ((g.map (Int.castRingHom Qbar)).rootSet Qbar) :=
        IntermediateField.subset_adjoin _ _ hmem_g_sub
      have hr_in :
          r ∈ IntermediateField.adjoin ℚ ((g.map (Int.castRingHom Qbar)).rootSet Qbar) := by
        have hsum := add_mem h1 h2
        have hhalf : (2 : Qbar)⁻¹ * ((r + i) + (r - i)) = r := by ring
        rw [← hhalf]
        exact mul_mem (inv_mem (ofNat_mem _ 2)) hsum
      have hi_in :
          i ∈ IntermediateField.adjoin ℚ ((g.map (Int.castRingHom Qbar)).rootSet Qbar) := by
        have hsub := sub_mem h1 h2
        have hhalf : (2 : Qbar)⁻¹ * ((r + i) - (r - i)) = i := by ring
        rw [← hhalf]
        exact mul_mem (inv_mem (ofNat_mem _ 2)) hsub
      rcases mul_eq_zero.mp hprod0 with hzi | hzr
      · have hfac : (z - i) * (z + i) = 0 := by linear_combination hzi - hi
        rcases mul_eq_zero.mp hfac with h | h
        · rw [sub_eq_zero.mp h]; exact hi_in
        · rw [eq_neg_of_add_eq_zero_left h]; exact neg_mem hi_in
      · have hfac : (z - r) * (z + r) = 0 := by linear_combination hzr - hr
        rcases mul_eq_zero.mp hfac with h | h
        · rw [sub_eq_zero.mp h]; exact hr_in
        · rw [eq_neg_of_add_eq_zero_left h]; exact neg_mem hr_in
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Polynomial.mem_rootSet_of_ne hg_ne] at hz
      have hg0 : z ^ 4 - 2 * z ^ 2 + 9 = 0 := by
        simpa [g, Polynomial.aeval_def, Polynomial.eval₂_map] using hz
      have hfac : (z - (r + i)) * (z - (r - i)) * (z + (r + i)) * (z + (r - i)) = 0 := by
        have hid : (z - (r + i)) * (z - (r - i)) * (z + (r + i)) * (z + (r - i)) =
            z ^ 4 - 2 * (r ^ 2 + i ^ 2) * z ^ 2 + (r ^ 2 - i ^ 2) ^ 2 := by ring
        rw [hid, hr_sq, hi_sq]
        linear_combination hg0
      have hi_in : i ∈ IntermediateField.adjoin ℚ ((f.map (Int.castRingHom Qbar)).rootSet Qbar) :=
        IntermediateField.subset_adjoin _ _ hmem_f_i
      have hr_in : r ∈ IntermediateField.adjoin ℚ ((f.map (Int.castRingHom Qbar)).rootSet Qbar) :=
        IntermediateField.subset_adjoin _ _ hmem_f_r
      rcases mul_eq_zero.mp hfac with h123 | h4
      · rcases mul_eq_zero.mp h123 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · rw [sub_eq_zero.mp h1]; exact add_mem hr_in hi_in
          · rw [sub_eq_zero.mp h2]; exact sub_mem hr_in hi_in
        · rw [eq_neg_of_add_eq_zero_left h3]; exact neg_mem (add_mem hr_in hi_in)
      · rw [eq_neg_of_add_eq_zero_left h4]; exact neg_mem (sub_mem hr_in hi_in)
  -- 2. Separability and roots modulo 7.
  set φ := Int.castRingHom (ZMod 7)
  have h7zero : (7 : (ZMod 7)[X]) = 0 := by
    rw [← map_ofNat (C : ZMod 7 →+* (ZMod 7)[X]) 7, ← Nat.cast_ofNat (R := ZMod 7),
      ZMod.natCast_self 7, map_zero]
  have hC2 : (C (2 : ℤ) : ℤ[X]) = 2 := map_ofNat C 2
  have hC4 : (C (4 : ℤ) : ℤ[X]) = 4 := map_ofNat C 4
  have hf_sep : (f.map φ).Separable := by
    refine ⟨4 * X ^ 2 + 3, 6 * X ^ 3 + 5 * X, ?_⟩
    have hZ : (4 * X ^ 2 + 3 : ℤ[X]) * f + (6 * X ^ 3 + 5 * X) * Polynomial.derivative f =
        1 + 7 * (4 * X ^ 6 + X ^ 4 - 3 * X ^ 2 - 1) := by
      simp only [f, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
        Polynomial.derivative_X_pow, Polynomial.derivative_one, Polynomial.derivative_ofNat,
        Nat.cast_ofNat, hC2]
      ring
    have hm := congrArg (Polynomial.map φ) hZ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, ← Polynomial.derivative_map,
      h7zero, zero_mul, add_zero] at hm
    exact hm
  have hg_sep : (g.map φ).Separable := by
    refine ⟨4 * X ^ 2 + 4, 6 * X ^ 3, ?_⟩
    have hZ : (4 * X ^ 2 + 4 : ℤ[X]) * g + (6 * X ^ 3) * Polynomial.derivative g =
        1 + 7 * (4 * X ^ 6 - 4 * X ^ 4 + 4 * X ^ 2 + 5) := by
      simp only [g, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_X_pow, Polynomial.derivative_ofNat, Nat.cast_ofNat, hC2, hC4]
      ring
    have hm := congrArg (Polynomial.map φ) hZ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, ← Polynomial.derivative_map,
      h7zero, zero_mul, add_zero] at hm
    exact hm
  have hf_roots : numRootsMod f 7 = 2 := by
    rw [numRootsMod_of_prime]
    have hfac7 : f.map φ = (X ^ 2 + 1) * ((X - C (3 : ZMod 7)) * (X - C (4 : ZMod 7))) := by
      have hZ : f - (X ^ 2 + 1) * ((X - 3) * (X - 4)) =
          7 * ((X ^ 2 + 1) * (X - 2)) := by simp only [f]; ring
      have hm := congrArg (Polynomial.map φ) hZ
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat,
        h7zero, zero_mul, sub_eq_zero] at hm
      simpa only [map_ofNat] using hm
    have h1_ne : (X ^ 2 + 1 : (ZMod 7)[X]) ≠ 0 := by
      intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
    have h1_roots : (X ^ 2 + 1 : (ZMod 7)[X]).roots = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      rw [Polynomial.mem_roots h1_ne] at hx
      exact zmod7_sq_add_one_ne_zero x (by simpa using hx)
    have h3_ne : (X - C (3 : ZMod 7) : (ZMod 7)[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h4_ne : (X - C (4 : ZMod 7) : (ZMod 7)[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    rw [hfac7, Polynomial.roots_mul (mul_ne_zero h1_ne (mul_ne_zero h3_ne h4_ne)),
      Polynomial.roots_mul (mul_ne_zero h3_ne h4_ne), h1_roots, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]
    simp
  have hg_roots : numRootsMod g 7 = 0 := by
    rw [numRootsMod_of_prime]
    have hg0 : (g.map φ).roots = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      rw [Polynomial.mem_roots hg_sep.ne_zero] at hx
      exact zmod7_quartic_ne_zero x (by simpa [g, φ] using hx)
    rw [hg0]; simp
  -- 3. `7` is a Hensel prime for `f * g`.
  have hfg_hensel : IsHenselPrime (f * g) 7 := by
    rw [isHenselPrime_iff]
    refine ⟨hp7, by rw [Polynomial.map_mul]; exact mul_ne_zero hf_sep.ne_zero hg_sep.ne_zero, ?_⟩
    intro q _hq_irr hq_dvd hd_discr
    have hq_sep : (q.map φ).Separable := by
      have hfg_sep : ((f * g).map φ).Separable := by
        rw [Polynomial.map_mul]
        have : IsCoprime (f.map φ) (g.map φ) := by
          refine ⟨2 * X ^ 2 + 4, 5 * X ^ 2 + 1, ?_⟩
          have hZ : (2 * X ^ 2 + 4 : ℤ[X]) * f + (5 * X ^ 2 + 1) * g =
              1 + 7 * (X ^ 6 - X ^ 4 + 5 * X ^ 2) := by
            simp only [f, g]; ring
          have hm := congrArg (Polynomial.map φ) hZ
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat,
            h7zero, zero_mul, add_zero] at hm
          exact hm
        exact Polynomial.Separable.mul hf_sep hg_sep this
      exact Polynomial.Separable.of_dvd hfg_sep (Polynomial.map_dvd φ hq_dvd)
    have hfg_monic : (f * g).Monic := by
      have hfM : f.Monic :=
        (Polynomial.monic_X_pow_add_C 1 (by decide)).mul
          (Polynomial.monic_X_pow_sub_C 2 (by decide))
      have hgM : g.Monic := by
        have : g = X ^ 4 + (-2 * X ^ 2 + 9) := by simp only [g]; ring
        rw [this]
        apply (Polynomial.monic_X_pow 4).add_of_left
        rw [Polynomial.degree_X_pow]
        have h1 : (-2 * X ^ 2 : ℤ[X]).degree ≤ 2 := by
          have : (-2 * X ^ 2 : ℤ[X]) = C (-2) * X ^ 2 := by simp
          rw [this]; exact Polynomial.degree_C_mul_X_pow_le 2 (-2)
        have h2 : (9 : ℤ[X]).degree ≤ 0 := by
          have : (9 : ℤ[X]) = C 9 := by simp
          rw [this]; exact Polynomial.degree_C_le
        exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
          (max_lt (lt_of_le_of_lt h1 (by decide)) (lt_of_le_of_lt h2 (by decide)))
      exact hfM.mul hgM
    have hq_lc_unit : IsUnit q.leadingCoeff := by
      rcases hq_dvd with ⟨r, hr⟩
      have hlc := congr_arg Polynomial.leadingCoeff hr
      rw [hfg_monic.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc
      exact isUnit_of_dvd_one ⟨r.leadingCoeff, hlc⟩
    have hq_lc_ndvd : ¬ (7 : ℤ) ∣ q.leadingCoeff := by
      rcases Int.isUnit_iff.mp hq_lc_unit with h1 | hm1
      · rw [h1]; decide
      · rw [hm1]; decide
    exact ((Polynomial.separable_map_zmod_iff_not_dvd_discr q 7 hq_lc_ndvd).mp hq_sep) hd_discr
  -- 4. Positivity / non-vanishing / valuation properties.
  have hf_nz : ∀ k : ℕ, f.eval (k : ℤ) ≠ 0 := by
    intro k h0
    simp only [f, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · nlinarith
    · have : k ^ 2 = 2 := by exact_mod_cast (by linarith : ((k : ℤ) ^ 2) = 2)
      have hlt : k < 2 := by nlinarith
      interval_cases k <;> omega
  have hg_val0 : ∀ n : ℕ, padicValInt 7 (monicSeq g n) = 0 := by
    intro n
    apply padicValInt.eq_zero_of_not_dvd
    rw [monicSeq_eq_prod]
    intro hd
    have h7_prime : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp hp7
    have hex_dvd : ∀ s : Finset ℕ, (7 : ℤ) ∣ ∏ k ∈ s, g.eval (k : ℤ) →
        ∃ k ∈ s, (7 : ℤ) ∣ g.eval (k : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; rw [Finset.prod_empty] at h; exact absurd h (by decide)
      | insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha] at h
        rcases h7_prime.dvd_or_dvd h with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · rcases ih h2 with ⟨k, hk, hkd⟩
          exact ⟨k, Finset.mem_insert_of_mem hk, hkd⟩
    obtain ⟨k, _, hk⟩ := hex_dvd (Finset.Icc 1 n) hd
    have hroot : (g.map φ).eval (k : ZMod 7) = 0 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hk
      simpa [φ, Polynomial.eval_map, Polynomial.eval₂_at_intCast] using hz
    have hmem : (k : ZMod 7) ∈ (g.map φ).roots :=
      (Polynomial.mem_roots hg_sep.ne_zero).mpr hroot
    have hcard_pos : 0 < (g.map φ).roots.card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨(k : ZMod 7), hmem⟩
    rw [← numRootsMod_of_prime, hg_roots] at hcard_pos
    omega
  have hf_bound : ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ n → (f.eval (k : ℤ)).natAbs ≤ n ^ 4 := by
    intro n hn k hk1 hkn
    have hev : f.eval (k : ℤ) = ((k : ℤ) ^ 2 + 1) * ((k : ℤ) ^ 2 - 2) := by
      simp [f]
    rw [hev]
    by_cases hk1' : k = 1
    · subst hk1'
      rw [Nat.cast_one]
      have : (((1 : ℤ) ^ 2 + 1) * ((1 : ℤ) ^ 2 - 2)).natAbs = 2 := by decide
      rw [this]
      calc 2 ≤ 2 ^ 4 := by decide
        _ ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
    · have hk2 : 2 ≤ k := by omega
      have hk2z : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk2
      have hpos : 0 ≤ ((k : ℤ) ^ 2 + 1) * ((k : ℤ) ^ 2 - 2) :=
        mul_nonneg (by positivity) (by nlinarith)
      have hle_z : ((k : ℤ) ^ 2 + 1) * ((k : ℤ) ^ 2 - 2) ≤ (n : ℤ) ^ 4 := by
        have hk_le : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hkn
        have hk4 : (k : ℤ) ^ 4 ≤ (n : ℤ) ^ 4 := pow_le_pow_left₀ (by positivity) hk_le 4
        nlinarith
      have hcast : (((((k : ℤ) ^ 2 + 1) * ((k : ℤ) ^ 2 - 2)).natAbs : ℕ) : ℤ) ≤
        ((n ^ 4 : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hpos]; simpa using hle_z
      exact_mod_cast hcast
  -- 5. Direct Moll lower bound `2 n / 6 - 10 log n / log 7 ≤ v_7(y_n)` for all `n ≥ 2`.
  have hmoll_ex1 : ∀ n : ℕ, 2 ≤ n →
      (2 : ℝ) * (n : ℝ) / 6 - 10 * Real.log (n : ℝ) / Real.log 7 ≤
        (padicValInt 7 (monicSeq f n) : ℝ) := by
    intro n hn
    have hlog7_pos : 0 < Real.log (7 : ℝ) := Real.log_pos (by norm_num)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    by_cases hn_small : n ≤ 6
    · have hlog2_le : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      have hlog7_lt : Real.log (7 : ℝ) < 2 := by
        have h7 : (7 : ℝ) < Real.exp 2 := by
          have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        have := Real.log_lt_log (by norm_num) h7; rwa [Real.log_exp] at this
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
      have hneg : (2 : ℝ) * (n : ℝ) / 6 - 10 * Real.log (n : ℝ) / Real.log 7 ≤ 0 := by
        have hn6 : (n : ℝ) ≤ 6 := by exact_mod_cast hn_small
        have hratio : (5 / 2 : ℝ) ≤ 10 * Real.log (n : ℝ) / Real.log 7 := by
          rw [le_div_iff₀ hlog7_pos]; nlinarith
        linarith
      exact le_trans hneg (Nat.cast_nonneg _)
    · push Not at hn_small
      -- For `n ≥ 7`, bound `v_7(monicSeq f n) ≥ v_7(monicSeq (X^2 - 2) n)` by lifting the two
      -- roots `3, 4` of `X^2 - 2 (mod 7)` via Hensel's lemma to modulus `7^e` with
      -- `e = Nat.log 7 (n^2 + 2) + 1`.
      set q : ℤ[X] := X ^ 2 - 2
      have hq_nz : ∀ k : ℕ, 1 ≤ k → q.eval (k : ℤ) ≠ 0 := fun k _ h0 ↦
        hf_nz k (by simp only [f, Polynomial.eval_mul, show q =
          X ^ 2 - 2 from rfl] at h0 ⊢; rw [h0, mul_zero])
      have hval_ge : padicValInt 7 (monicSeq q n) ≤ padicValInt 7 (monicSeq f n) := by
        have hfac_m : monicSeq f n = monicSeq (X ^ 2 + 1) n * monicSeq q n := by
          rw [monicSeq_eq_prod, monicSeq_eq_prod, monicSeq_eq_prod, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k _ ↦ by simp [f, q]
        have hne1 : monicSeq (X ^ 2 + 1) n ≠ 0 := monicSeq_ne_zero
          (fun k h0 ↦ hf_nz k (by simp only [f, Polynomial.eval_mul]; rw [h0, zero_mul])) n
        have hne2 : monicSeq q n ≠ 0 := by
          rw [monicSeq_eq_prod]; exact Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hq_nz k (Finset.mem_Icc.mp hk).1
        rw [hfac_m, padicValInt.mul hne1 hne2]; omega
      -- Lift the two roots `3` and `4` of `X^2 - 2` modulo `7^e` using `hensel_lemma`!
      set e : ℕ := Nat.log 7 (n ^ 2 + 2) + 1
      have he_pos : 0 < e := Nat.succ_pos _
      have h7e_gt : n ^ 2 + 2 < 7 ^ e := Nat.lt_pow_succ_log_self (by decide) _
      have hlift_root : ∀ r₀ : ℕ, r₀ = 3 ∨ r₀ = 4 →
          ∃ b : ℤ, (b : ZMod 7) = (r₀ : ZMod 7) ∧
            ∀ j ∈ Finset.Icc 1 e, ∀ k ∈ Finset.Icc 1 n,
              (7 : ℤ) ^ j ∣ ((k : ℤ) - b) → (7 : ℤ) ^ j ∣ q.eval (k : ℤ) := by
        intro r₀ hr₀
        set g0 : ℤ[X] := X - C (r₀ : ℤ)
        set h0 : ℤ[X] := X + C (r₀ : ℤ)
        have hcop : IsCoprime (g0.map φ) (h0.map φ) := by
          rcases hr₀ with rfl | rfl
          · refine ⟨1, -1, ?_⟩
            have hZ : (1 : ℤ[X]) * g0 + (-1) * h0 = 1 - 7 := by simp only [g0, h0]; norm_num; ring
            have hm := congrArg (Polynomial.map φ) hZ
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
              Polynomial.map_neg, Polynomial.map_one, Polynomial.map_ofNat, h7zero, sub_zero] at hm
            exact hm
          · refine ⟨-1, 1, ?_⟩
            have hZ : (-1 : ℤ[X]) * g0 + 1 * h0 = 1 + 7 := by simp only [g0, h0]; norm_num; ring
            have hm := congrArg (Polynomial.map φ) hZ
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg,
              Polynomial.map_one, Polynomial.map_ofNat, h7zero, add_zero] at hm
            exact hm
        have hfac0 : q.map φ = (g0 * h0).map φ := by
          rcases hr₀ with rfl | rfl
          · have hZ : q = g0 * h0 + 7 := by simp only [q, g0, h0]; norm_num; ring
            have hm := congrArg (Polynomial.map φ) hZ
            simp only [Polynomial.map_add, Polynomial.map_ofNat, h7zero, add_zero] at hm
            exact hm
          · have hZ : q = g0 * h0 + 7 * 2 := by simp only [q, g0, h0]; norm_num; ring
            have hm := congrArg (Polynomial.map φ) hZ
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, h7zero,
              zero_mul, add_zero] at hm
            rw [Polynomial.map_mul]
            exact hm
        obtain ⟨g₁, h₁, hg₁_m, hg₁_d, hg₁_p, _, h7e⟩ :=
          hensel_lemma hp7 (Polynomial.monic_X_sub_C _) hcop hfac0 he_pos
        have hg₁_d1 : g₁.natDegree = 1 := by rw [hg₁_d]; exact Polynomial.natDegree_X_sub_C _
        set b : ℤ := -g₁.coeff 0
        have hg₁_eq : g₁ = X - C b := by
          have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hg₁_d1)
          have hlc1 : g₁.coeff 1 = 1 := by
            have := hg₁_m.leadingCoeff; rwa [Polynomial.leadingCoeff, hg₁_d1] at this
          rw [hlc1, map_one, one_mul] at h1
          rw [h1]; simp only [b, map_neg, sub_neg_eq_add]
        refine ⟨b, ?_, fun j hj k _ hdvd ↦ ?_⟩
        · have hc0 := congr_arg (fun P : (ZMod 7)[X] ↦ P.coeff 0) hg₁_p
          rw [hg₁_eq] at hc0
          simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
            Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
            zero_sub, Int.coe_castRingHom] at hc0
          exact neg_inj.mp hc0
        · have hj_le : j ≤ e := (Finset.mem_Icc.mp hj).2
          have hsub_mod : ((q.eval (k : ℤ) - (g₁ * h₁).eval (k : ℤ) : ℤ) : ZMod (7 ^ e)) = 0 := by
            have h1 := congr_arg (Polynomial.eval ((k : ℤ) : ZMod (7 ^ e))) h7e
            rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_at_intCast,
              Polynomial.eval₂_at_intCast] at h1
            rw [Int.cast_sub, sub_eq_zero]; exact h1
          have h7e_dvd : ((7 ^ e : ℕ) : ℤ) ∣ q.eval (k : ℤ) - ((k : ℤ) - b) * h₁.eval (k : ℤ) := by
            have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub_mod
            simpa [hg₁_eq, Polynomial.eval_mul] using h1
          have h7j_dvd : (7 : ℤ) ^ j ∣ q.eval (k : ℤ) - ((k : ℤ) - b) * h₁.eval (k : ℤ) :=
            dvd_trans (by simpa using pow_dvd_pow (7 : ℤ) hj_le) h7e_dvd
          have hprod_dvd : (7 : ℤ) ^ j ∣ ((k : ℤ) - b) * h₁.eval (k : ℤ) :=
            dvd_mul_of_dvd_left hdvd _
          have heq : q.eval (k : ℤ) =
              (q.eval (k : ℤ) - ((k : ℤ) - b) * h₁.eval (k : ℤ)) +
                ((k : ℤ) - b) * h₁.eval (k : ℤ) := by ring
          rw [heq]; exact dvd_add h7j_dvd hprod_dvd
      obtain ⟨b3, hb3_mod, hb3_dvd⟩ := hlift_root 3 (Or.inl rfl)
      obtain ⟨b4, hb4_mod, hb4_dvd⟩ := hlift_root 4 (Or.inr rfl)
      -- Count `v_7(monicSeq q n) ≥ ∑_{j=1}^e (#{k : 7^j ∣ k - b3} + #{k : 7^j ∣ k - b4})`.
      have hdisj : ∀ j ∈ Finset.Icc 1 e,
          Disjoint ((Finset.Icc 1 n).filter (fun k : ℕ ↦ (7 : ℤ) ^ j ∣ ((k : ℤ) - b3)))
            ((Finset.Icc 1 n).filter (fun k : ℕ ↦ (7 : ℤ) ^ j ∣ ((k : ℤ) - b4))) := by
        intro j hj
        rw [Finset.disjoint_left]
        intro k hk3 hk4
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have h7_3 : (7 : ℤ) ∣ ((k : ℤ) - b3) :=
          dvd_trans (dvd_pow_self (7 : ℤ) (by omega)) (Finset.mem_filter.mp hk3).2
        have h7_4 : (7 : ℤ) ∣ ((k : ℤ) - b4) :=
          dvd_trans (dvd_pow_self (7 : ℤ) (by omega)) (Finset.mem_filter.mp hk4).2
        have hdiff : (7 : ℤ) ∣ (b4 - b3) := by
          have : b4 - b3 = ((k : ℤ) - b3) - ((k : ℤ) - b4) := by ring
          rw [this]; exact dvd_sub h7_3 h7_4
        have hmod0 : ((b4 - b3 : ℤ) : ZMod 7) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hdiff
        rw [Int.cast_sub, hb4_mod, hb3_mod] at hmod0
        exact zmod7_four_sub_three_ne_zero hmod0
      have hval_sum : padicValInt 7 (monicSeq q n) =
          ∑ k ∈ Finset.Icc 1 n, padicValInt 7 (q.eval (k : ℤ)) := by
        have haux : ∀ m : ℕ, m ≤ n → padicValInt 7 (monicSeq q m) =
            ∑ k ∈ Finset.Icc 1 m, padicValInt 7 (q.eval (k : ℤ)) := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            rw [monicSeq_succ, Finset.sum_Icc_succ_top (Nat.succ_pos m)]
            have h1 := hq_nz (m + 1) (Nat.succ_pos m)
            have h2 : monicSeq q m ≠ 0 := by
              rw [monicSeq_eq_prod]; exact Finset.prod_ne_zero_iff.mpr fun k hk ↦
                hq_nz k (Finset.mem_Icc.mp hk).1
            rw [padicValInt.mul h1 h2, ih (by omega), add_comm]
        exact haux n le_rfl
      have hval_lb : ∑ j ∈ Finset.Icc 1 e,
          (((Finset.Icc 1 n).filter (fun k : ℕ ↦ (7 : ℤ) ^ j ∣ ((k : ℤ) - b3))).card +
            ((Finset.Icc 1 n).filter (fun k : ℕ ↦ (7 : ℤ) ^ j ∣ ((k : ℤ) - b4))).card) ≤
          padicValInt 7 (monicSeq q n) := by
        rw [hval_sum]
        have hterm_ge : ∀ k ∈ Finset.Icc 1 n,
            (∑ j ∈ Finset.Icc 1 e,
              ((if (7 : ℤ) ^ j ∣ ((k : ℤ) - b3) then 1 else 0) +
                (if (7 : ℤ) ^ j ∣ ((k : ℤ) - b4) then 1 else 0))) ≤
              padicValInt 7 (q.eval (k : ℤ)) := by
          intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hkn := (Finset.mem_Icc.mp hk).2
          have hq_ne := hq_nz k hk1
          have hq_lt : (q.eval (k : ℤ)).natAbs < 7 ^ e := by
            have h1 : (q.eval (k : ℤ)).natAbs ≤ k ^ 2 + 2 := by
              have h2 := Int.natAbs_sub_le ((k : ℤ) ^ 2) 2
              have hev : q.eval (k : ℤ) = (k : ℤ) ^ 2 - 2 := by simp [q]
              have hk2 : ((k : ℤ) ^ 2).natAbs = k ^ 2 := by
                rw [Int.natAbs_pow, Int.natAbs_natCast]
              rw [hev]; omega
            have h2 : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hkn 2
            omega
          have hv_lt : padicValInt 7 (q.eval (k : ℤ)) < e := by
            by_contra hge; push Not at hge
            have hd1 : (7 : ℤ) ^ e ∣ q.eval (k : ℤ) :=
              dvd_trans (pow_dvd_pow (7 : ℤ) hge) (padicValInt_dvd _)
            have hd1' : ((7 ^ e : ℕ) : ℤ) ∣ q.eval (k : ℤ) := by simpa using hd1
            have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hq_ne) (Int.natCast_dvd.mp hd1')
            omega
          have hsub : (Finset.Icc 1 e).filter (fun j ↦ (7 : ℤ) ^ j ∣ ((k : ℤ) - b3) ∨
              (7 : ℤ) ^ j ∣ ((k : ℤ) - b4)) ⊆
              Finset.Icc 1 (padicValInt 7 (q.eval (k : ℤ))) := by
            intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjI, hd3 | hd4⟩
            · have h7j : (7 : ℤ) ^ j ∣ q.eval (k : ℤ) := hb3_dvd j hjI k hk hd3
              have hle := ((padicValInt_dvd_iff j (q.eval (k : ℤ))).mp h7j).resolve_left hq_ne
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjI).1, hle⟩
            · have h7j : (7 : ℤ) ^ j ∣ q.eval (k : ℤ) := hb4_dvd j hjI k hk hd4
              have hle := ((padicValInt_dvd_iff j (q.eval (k : ℤ))).mp h7j).resolve_left hq_ne
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjI).1, hle⟩
          have hsum_eq : ∑ j ∈ Finset.Icc 1 e,
              ((if (7 : ℤ) ^ j ∣ ((k : ℤ) - b3) then 1 else 0) +
                (if (7 : ℤ) ^ j ∣ ((k : ℤ) - b4) then 1 else 0)) =
              ((Finset.Icc 1 e).filter (fun j ↦ (7 : ℤ) ^ j ∣ ((k : ℤ) - b3) ∨
                (7 : ℤ) ^ j ∣ ((k : ℤ) - b4))).card := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hnb : ¬ ((7 : ℤ) ^ j ∣ ((k : ℤ) - b3) ∧ (7 : ℤ) ^ j ∣ ((k : ℤ) - b4)) := by
              rintro ⟨h3, h4⟩
              exact Finset.disjoint_left.mp (hdisj j hj)
                (Finset.mem_filter.mpr ⟨hk, h3⟩) (Finset.mem_filter.mpr ⟨hk, h4⟩)
            by_cases h3 : (7 : ℤ) ^ j ∣ ((k : ℤ) - b3) <;>
              by_cases h4 : (7 : ℤ) ^ j ∣ ((k : ℤ) - b4) <;> simp [h3, h4] at hnb ⊢
          rw [hsum_eq]
          calc _ ≤ (Finset.Icc 1 (padicValInt 7 (q.eval (k : ℤ)))).card := Finset.card_le_card hsub
            _ = padicValInt 7 (q.eval (k : ℤ)) := by simp [Nat.card_Icc]
        calc ∑ j ∈ Finset.Icc 1 e,
              (((Finset.Icc 1 n).filter (fun k : ℕ ↦ (7 : ℤ) ^ j ∣ ((k : ℤ) - b3))).card +
                ((Finset.Icc 1 n).filter (fun k : ℕ ↦ (7 : ℤ) ^ j ∣ ((k : ℤ) - b4))).card)
            = ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 e,
                ((if (7 : ℤ) ^ j ∣ ((k : ℤ) - b3) then 1 else 0) +
                  (if (7 : ℤ) ^ j ∣ ((k : ℤ) - b4) then 1 else 0)) := by
              simp_rw [Finset.card_filter, ← Finset.sum_add_distrib]
              rw [Finset.sum_comm]
          _ ≤ ∑ k ∈ Finset.Icc 1 n, padicValInt 7 (q.eval (k : ℤ)) := Finset.sum_le_sum hterm_ge
      -- Lower bound each AP cardinality `#{k ∈ Icc 1 n : 7^j ∣ k - b} ≥ n / 7^j - 1`.
      have hap_lb : ∀ (b : ℤ) (j : ℕ),
          (n : ℝ) / ((7 : ℝ) ^ j) - 1 ≤
            (((Finset.Icc 1 n).filter (fun k : ℕ ↦ (7 : ℤ) ^ j ∣ ((k : ℤ) - b))).card : ℝ) := by
        intro b j
        set M : ℕ := 7 ^ j
        have hM_pos : 0 < M := pow_pos (by decide) j
        set r : ℕ := (b % (M : ℤ)).toNat
        have hr_lt : r < M := by
          have h1 := Int.emod_lt_of_pos b (Nat.cast_pos.mpr hM_pos)
          have h0 := Int.emod_nonneg b (Nat.cast_ne_zero.mpr hM_pos.ne')
          omega
        have hr_cast : (r : ℤ) = b % (M : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg b (Nat.cast_ne_zero.mpr hM_pos.ne'))
        set r' : ℕ := if r = 0 then M else r
        have hr'_pos : 1 ≤ r' := by simp only [r']; split_ifs <;> omega
        have hr'_le : r' ≤ M := by simp only [r']; split_ifs <;> omega
        have hcard_ge : n / M ≤
            ((Finset.Icc 1 n).filter (fun k : ℕ ↦ (7 : ℤ) ^ j ∣ ((k : ℤ) - b))).card := by
          let f_ap : ℕ → ℕ := fun t ↦ t * M + r'
          have hinj : Set.InjOn f_ap (Finset.range (n / M)) := fun t₁ _ t₂ _ heq ↦
            Nat.eq_of_mul_eq_mul_right hM_pos (by dsimp only [f_ap] at heq; omega)
          have hsub : (Finset.range (n / M)).image f_ap ⊆
              (Finset.Icc 1 n).filter (fun k : ℕ ↦ (7 : ℤ) ^ j ∣ ((k : ℤ) - b)) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
            have ht_lt : t < n / M := Finset.mem_range.mp ht
            have hle : t * M + r' ≤ n := by
              have h1 : (t + 1) * M ≤ (n / M) * M := Nat.mul_le_mul_right M ht_lt
              have h2 : (n / M) * M ≤ n := by rw [mul_comm]; exact Nat.mul_div_le n M
              nlinarith
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨le_trans hr'_pos (Nat.le_add_left r' (t * M)), hle⟩, ?_⟩
            have hmod_r' : (r' : ℤ) % (M : ℤ) = b % (M : ℤ) := by
              rw [← hr_cast]
              simp only [r']; split_ifs with h0
              · rw [h0]; simp
              · exact_mod_cast Nat.mod_eq_of_lt hr_lt
            have hmod : (((t * M + r' : ℕ) : ℤ) - b) % (M : ℤ) = 0 := by
              rw [Int.sub_emod, Nat.cast_add, Nat.cast_mul, Int.add_emod, Int.mul_emod_left,
                zero_add, Int.emod_emod, hmod_r', sub_self, Int.zero_emod]
            dsimp only [f_ap]
            simpa [M] using Int.dvd_of_emod_eq_zero hmod
          calc n / M = (Finset.range (n / M)).card := (Finset.card_range _).symm
            _ = ((Finset.range (n / M)).image f_ap).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ _ := Finset.card_le_card hsub
        have hdiv : (n : ℝ) / ((7 : ℝ) ^ j) - 1 ≤ ((n / M : ℕ) : ℝ) := by
          have hlt : n < (n / M + 1) * M := by
            have := Nat.div_add_mod n M; have := Nat.mod_lt n hM_pos; nlinarith
          have hr_lt : (n : ℝ) < (((n / M : ℕ) : ℝ) + 1) * ((7 : ℝ) ^ j) := by
            simpa [M] using (show (n : ℝ) < (((n / M + 1) * M : ℕ) : ℝ) by exact_mod_cast hlt)
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
          linarith
        exact le_trans hdiv (by exact_mod_cast hcard_ge)
      have hgeom : ∑ j ∈ Finset.Icc 1 e, (1 : ℝ) / ((7 : ℝ) ^ j) =
          (1 - 1 / ((7 : ℝ) ^ e)) / 6 := by
        clear h7e_gt hval_lb hdisj hb3_dvd hb4_dvd
        induction e with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]
          field_simp [(pow_pos (by norm_num : (0 : ℝ) < 7) m).ne']
          ring
      have hsum_real : (2 : ℝ) * (n : ℝ) / 6 - (2 : ℝ) * (n : ℝ) / (6 * (7 : ℝ) ^ e) -
          2 * (e : ℝ) ≤ (padicValInt 7 (monicSeq q n) : ℝ) := by
        have h1 : (∑ j ∈ Finset.Icc 1 e, (2 * ((n : ℝ) / ((7 : ℝ) ^ j) - 1))) ≤
            (padicValInt 7 (monicSeq q n) : ℝ) := by
          have hcast : ((∑ j ∈ Finset.Icc 1 e,
              (((Finset.Icc 1 n).filter (fun k : ℕ ↦ (7 : ℤ) ^ j ∣ ((k : ℤ) - b3))).card +
                ((Finset.Icc 1 n).filter (fun k : ℕ ↦ (7 : ℤ) ^ j ∣ ((k : ℤ) - b4))).card) : ℕ) :
              ℝ) ≤ (padicValInt 7 (monicSeq q n) : ℝ) := by exact_mod_cast hval_lb
          refine le_trans ?_ hcast
          push_cast
          refine Finset.sum_le_sum fun j _ ↦ ?_
          linarith [hap_lb b3 j, hap_lb b4 j]
        have h2 : ∑ j ∈ Finset.Icc 1 e, (2 * ((n : ℝ) / ((7 : ℝ) ^ j) - 1)) =
            (2 : ℝ) * (n : ℝ) / 6 - (2 : ℝ) * (n : ℝ) / (6 * (7 : ℝ) ^ e) - 2 * (e : ℝ) := by
          have hsplit : ∀ j ∈ Finset.Icc 1 e,
              2 * ((n : ℝ) / ((7 : ℝ) ^ j) - 1) =
                2 * (n : ℝ) * (1 / ((7 : ℝ) ^ j)) - 2 := fun j _ ↦ by ring
          rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hgeom]
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
        linarith
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 7 := by
        rw [one_le_div hlog7_pos]
        exact Real.log_le_log (by norm_num) (by exact_mod_cast hn_small)
      have he_ub : (e : ℝ) ≤ 3 * Real.log (n : ℝ) / Real.log 7 + 1 := by
        have hpow_le : 7 ^ (e - 1) ≤ n ^ 2 + 2 := by
          simp only [e, Nat.add_sub_cancel]
          exact Nat.pow_log_le_self 7 (by omega)
        have hn3 : n ^ 2 + 2 ≤ n ^ 3 := by
          have : 7 ≤ n := hn_small
          nlinarith
        have hlog_e := Real.log_le_log (by positivity : (0 : ℝ) < ((7 ^ (e - 1) : ℕ) : ℝ))
          (by exact_mod_cast le_trans hpow_le hn3 : ((7 ^ (e - 1) : ℕ) : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ))
        rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat,
          Nat.cast_ofNat] at hlog_e
        have he1 : ((e - 1 : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) / Real.log 7 := by
          rw [le_div_iff₀ hlog7_pos]; linarith
        have hcast_e : (e : ℝ) = ((e - 1 : ℕ) : ℝ) + 1 := by
          have : e = (e - 1) + 1 := by omega
          exact_mod_cast this
        linarith
      have htail_le1 : (2 : ℝ) * (n : ℝ) / (6 * (7 : ℝ) ^ e) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h7e_ge_n : (n : ℝ) ≤ (7 : ℝ) ^ e := by
          have : n ≤ n ^ 2 + 2 := by nlinarith
          exact_mod_cast le_of_lt (lt_of_le_of_lt this h7e_gt)
        linarith
      have hval_ge_r : (padicValInt 7 (monicSeq q n) : ℝ) ≤ (padicValInt 7 (monicSeq f n) : ℝ) := by
        exact_mod_cast hval_ge
      have h10 : 2 * (3 * Real.log (n : ℝ) / Real.log 7 + 1) + 1 ≤
          10 * Real.log (n : ℝ) / Real.log 7 := by
        have h1 : 3 ≤ 4 * (Real.log (n : ℝ) / Real.log 7) := by linarith
        linarith [show 3 * Real.log (n : ℝ) / Real.log 7 = 3 * (Real.log (n : ℝ) / Real.log 7) by
            ring,
          show 10 * Real.log (n : ℝ) / Real.log 7 = 10 * (Real.log (n : ℝ) / Real.log 7) by ring]
      linarith
  exact ⟨hsplit_eq, (isPAsymmetric_iff f g 7).mpr ⟨hfg_hensel, by rw [hf_roots, hg_roots]; decide⟩,
    hf_roots, hg_roots, hf_nz, hg_val0, hf_bound, hmoll_ex1⟩

end

end Papers.arxiv_2303_09204
