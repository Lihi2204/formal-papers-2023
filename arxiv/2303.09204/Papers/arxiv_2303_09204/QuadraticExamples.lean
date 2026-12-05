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
public import Papers.arxiv_2303_09204.QuadraticRoots
public import Papers.arxiv_2303_09204.QuadraticValuation
public import Papers.arxiv_2303_09204.QuadraticDecidability

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Worked Example 2 (`ex:example2`) and Intended-Domain Non-Vacuity Witnesses

This module formalizes Example 2 (`ex:example2`, `main.tex:1053-1119`) of
Kenison–Nosan–Shirmohammadi–Worrell (`arXiv:2303.09204`) and provides intended-domain joint
non-vacuity witnesses for the main decidability theorems:

- **Example 2 (`ex_example2`)**: for `f(x) = x² - x - 1`, `g(x) = x² + 2x - 4`, `u₀ = 1`,
  `t = 11 / 59`, `n = 61`, `p = 1481`, and `θ' = 38` in `ℤ[(√5 - 1)/2]`:
  - `f` and `g` are monic, valid, and split over the quadratic extension
    `ℚ(√5) ⊆ AlgebraicClosure ℚ`;
  - `(1, 1) ≺ (2, 0) ≺ (-2, -2) ≺ (-1, 0)` with least unbalanced class `C₀ = {(1, 1)}`;
  - `p = 1481` is prime, `p > 3 · 4 · 61`, `p ∣ 77² - 5`, and `(P1)`–`(P3)` hold with
    `φ(1, 1) = 39`, `φ(2, 0) = 76`, `φ(-2, -2) = 1403`, `φ(-1, 0) = 1443`;
  - `v_1481(monicSeq f 61) = 1`, `v_1481(monicSeq g 61) = 0`, and `u_61 ≠ 11 / 59`.

## Main results

* `ex_example2`: Example 2 (`main.tex:1053-1119`).
* `quad_split_nonvacuity`: intended-domain non-vacuity for `IsValid ∧ IsMonicQuadraticSplit`
  exhibiting both `HasTarget` and `¬ HasTarget`.
-/

public section

namespace Papers.arxiv_2303_09204

open Polynomial QuadraticAlgebra

/-- **Example 2 (`ex:example2`, `main.tex:1053-1119`)**: complete verification of the worked
quadratic example `f(x) = x² - x - 1`, `g(x) = x² + 2x - 4`, `u₀ = 1`, `t = 11/59`, `n = 61`,
`p = 1481`, `θ' = 38`. -/
theorem ex_example2 :
    let f : ℤ[X] := X ^ 2 - X - 1
    let g : ℤ[X] := X ^ 2 + 2 * X - 4
    let inst : HypergeometricInput := ⟨f, g, 1, 11 / 59⟩
    inst.IsValid ∧
    IsMonicQuadraticSplit f g ∧
    Nat.Prime 1481 ∧
    3 * 4 * 61 < 1481 ∧
    (1481 : ℤ) ∣ 77 ^ 2 - 5 ∧
    ((38 : ZMod 1481) ^ 2 + 38 - 1 = 0) ∧
    quadOrderLt (1, 1) (2, 0) = true ∧
    quadOrderLt (2, 0) (-2, -2) = true ∧
    quadOrderLt (-2, -2) (-1, 0) = true ∧
    quadPhi 1481 38 (1, 1) = 39 ∧
    quadPhi 1481 38 (2, 0) = 76 ∧
    quadPhi 1481 38 (-2, -2) = 1403 ∧
    quadPhi 1481 38 (-1, 0) = 1443 ∧
    (monicSeq f 61).natAbs.factorization 1481 = 1 ∧
    (monicSeq g 61).natAbs.factorization 1481 = 0 ∧
    inst.seq 61 ≠ 11 / 59 := by
  set f : ℤ[X] := X ^ 2 - X - 1
  set g : ℤ[X] := X ^ 2 + 2 * X - 4
  set inst : HypergeometricInput := ⟨f, g, 1, 11 / 59⟩
  have h5_nsq : ¬ IsSquare (5 : ℤ) := by
    rintro ⟨r, hr⟩
    have habs : r.natAbs * r.natAbs = 5 := by
      have := congrArg Int.natAbs hr; simpa [Int.natAbs_mul] using this.symm
    have hle : r.natAbs ≤ 5 := by nlinarith
    interval_cases h : r.natAbs <;> omega
  have : Fact (¬ IsSquare (5 : ℤ)) := ⟨h5_nsq⟩
  have hf_nz : ∀ k : ℕ, f.eval (k : ℤ) ≠ 0 := by
    intro k h0
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at h0
    have hsq : (2 * (k : ℤ) - 1) ^ 2 = 5 := by linear_combination 4 * h0
    exact h5_nsq ⟨2 * (k : ℤ) - 1, by rw [← sq, hsq]⟩
  have hg_nz : ∀ k : ℕ, 0 < k → g.eval (k : ℤ) ≠ 0 := by
    intro k _ h0
    simp only [g, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] at h0
    have hsq : ((k : ℤ) + 1) ^ 2 = 5 := by linear_combination h0
    exact h5_nsq ⟨(k : ℤ) + 1, by rw [← sq, hsq]⟩
  have hvalid : inst.IsValid := (HypergeometricInput.isValid_iff inst).mpr hf_nz
  -- Factorizations in ℤ[θ] = QuadraticAlgebra ℤ 1 (-1) (since quadRingParam 5 = (1, -1)).
  set A := QuadraticAlgebra ℤ (quadRingParam 5).1 (quadRingParam 5).2
  have hparam : quadRingParam 5 = (1, -1) := by
    rw [quadRingParam_of_mod_four_eq_one (by decide : (5 : ℤ) % 4 = 1)]
    norm_num
  have hf_fac : f.map (algebraMap ℤ A) =
      ([(1, 1), (-1, 0)].map fun ab ↦ X - C (quadToAlg 5 ab)).prod := by
    simp only [f, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    have hadd : quadToAlg 5 (1, 1) + quadToAlg 5 (-1, 0) = 1 := by
      ext <;> simp [quadToAlg_re, quadToAlg_im]
    have hmul : quadToAlg 5 (1, 1) * quadToAlg 5 (-1, 0) = -1 := by
      ext <;> simp [quadToAlg_re, quadToAlg_im, hparam]
    calc (X : A[X]) ^ 2 - X - 1
        = X ^ 2 - C (1 : A) * X + C (-1 : A) := by simp; ring
      _ = X ^ 2 - C (quadToAlg 5 (1, 1) + quadToAlg 5 (-1, 0)) * X +
            C (quadToAlg 5 (1, 1) * quadToAlg 5 (-1, 0)) := by rw [hadd, hmul]
      _ = (X - C (quadToAlg 5 (1, 1))) * (X - C (quadToAlg 5 (-1, 0))) := by
            rw [map_add, map_mul]; ring
  have hg_fac : g.map (algebraMap ℤ A) =
      ([(2, 0), (-2, -2)].map fun ab ↦ X - C (quadToAlg 5 ab)).prod := by
    simp only [g, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat]
    have hadd : quadToAlg 5 (2, 0) + quadToAlg 5 (-2, -2) = -2 := by
      ext <;> simp [quadToAlg_re, quadToAlg_im]
    have hmul : quadToAlg 5 (2, 0) * quadToAlg 5 (-2, -2) = -4 := by
      ext <;> simp [quadToAlg_re, quadToAlg_im, hparam]
    calc (X : A[X]) ^ 2 + 2 * X - 4
        = X ^ 2 - C (-2 : A) * X + C (-4 : A) := by simp only [map_neg, map_ofNat]; ring
      _ = X ^ 2 - C (quadToAlg 5 (2, 0) + quadToAlg 5 (-2, -2)) * X +
            C (quadToAlg 5 (2, 0) * quadToAlg 5 (-2, -2)) := by rw [hadd, hmul]
      _ = (X - C (quadToAlg 5 (2, 0))) * (X - C (quadToAlg 5 (-2, -2))) := by
            rw [map_add, map_mul]; ring
  -- Show IsMonicQuadraticSplit f g by embedding QuadraticAlgebra ℚ 5 0 into AlgebraicClosure ℚ!
  have hquad_split : IsMonicQuadraticSplit f g := by
    have hf_mon : f.Monic := by
      have hdeg : (-X - 1 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
        have h1 : (-X : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
          rw [degree_neg, degree_X, degree_X_pow]; decide
        have h2 : (1 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
          rw [degree_one, degree_X_pow]; decide
        exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt h1 h2)
      have heq : f = X ^ 2 + (-X - 1) := by simp [f]; ring
      rw [heq]; exact (monic_X_pow 2).add_of_left hdeg
    have hg_mon : g.Monic := by
      have hdeg : (2 * X - 4 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
        have h1 : (2 * X : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
          have : (2 * X : ℤ[X]) = C 2 * X := by simp
          rw [this, degree_C_mul (by decide : (2 : ℤ) ≠ 0), degree_X, degree_X_pow]; decide
        have h2 : (4 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
          have : (4 : ℤ[X]) = C 4 := by simp
          rw [this]; exact lt_of_le_of_lt degree_C_le (by rw [degree_X_pow]; decide)
        exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt h1 h2)
      have heq : g = X ^ 2 + (2 * X - 4) := by simp [g]; ring
      rw [heq]; exact (monic_X_pow 2).add_of_left hdeg
    rw [isMonicQuadraticSplit_iff]
    refine ⟨hf_mon, hg_mon, ?_⟩
    set K₀ := QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0
    have : Algebra.IsAlgebraic ℚ K₀ := Algebra.IsAlgebraic.of_finite ℚ K₀
    let emb : K₀ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    set K : IntermediateField ℚ (AlgebraicClosure ℚ) := emb.fieldRange
    let eK : K₀ ≃ₐ[ℚ] K := AlgEquiv.ofInjectiveField emb
    have hfrK : Module.finrank ℚ K = 2 := by
      rw [← eK.toLinearEquiv.finrank_eq]
      exact NumberField.finrank_rat_eq_two QuadraticAlgebra.minpoly_integralSqrt_omega
        QuadraticAlgebra.adjoin_integralSqrt_omega
    have hsplits_of : ∀ (h : ℤ[X]) (roots : List (ℤ × ℤ)),
        h.map (algebraMap ℤ A) = (roots.map fun ab ↦ X - C (quadToAlg 5 ab)).prod →
        (h.map (Int.castRingHom K)).Splits := by
      intro h roots hfac
      have hcomp : (eK.toRingHom.comp (quadIntToRat 5)).comp (algebraMap ℤ A) =
          Int.castRingHom K := RingHom.ext_int _ _
      rw [← hcomp, ← Polynomial.map_map, hfac]
      clear hfac
      induction roots with
      | nil => simp
      | cons ab rest ih =>
        simp only [List.map_cons, List.prod_cons, Polynomial.map_mul, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_C]
        exact (Polynomial.Splits.X_sub_C _).mul ih
    exact ⟨K, hfrK, hsplits_of f _ hf_fac, hsplits_of g _ hg_fac⟩
  have hp1481 : Nat.Prime 1481 := by norm_num
  have hP1 : ((38 : ZMod 1481) ^ 2) =
      ((quadRingParam 5).1 : ZMod 1481) + ((quadRingParam 5).2 : ZMod 1481) * (38 : ZMod 1481) := by
    rw [hparam]; decide
  have hcoordF : ∀ ab ∈ ([(1, 1), (-1, 0)] : List (ℤ × ℤ)), ab.1.natAbs ≤ 4 ∧ ab.2.natAbs ≤ 4 ∧
      (quadToAlg 5 ab).trace.natAbs ≤ 4 ∧ (quadToAlg 5 ab).norm.natAbs ≤ 4 := by
    intro ab hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl <;>
      simp [quadToAlg_re, quadToAlg_im, QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def,
        hparam]
  have hcoordG : ∀ ab ∈ ([(2, 0), (-2, -2)] : List (ℤ × ℤ)), ab.1.natAbs ≤ 4 ∧ ab.2.natAbs ≤ 4 ∧
      (quadToAlg 5 ab).trace.natAbs ≤ 4 ∧ (quadToAlg 5 ab).norm.natAbs ≤ 4 := by
    intro ab hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl <;>
      simp [quadToAlg_re, quadToAlg_im, QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def,
        hparam]
  have hnoF : ∀ ab ∈ ([(1, 1), (-1, 0)] : List (ℤ × ℤ)), ¬ (ab.1 = 0 ∧ 0 < ab.2) := by
    intro ab hab; simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl <;> decide
  have hnoG : ∀ ab ∈ ([(2, 0), (-2, -2)] : List (ℤ × ℤ)), ¬ (ab.1 = 0 ∧ 0 < ab.2) := by
    intro ab hab; simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl <;> decide
  have hphi11 : quadPhi 1481 38 (1, 1) = 39 := by rw [quadPhi_of_pos (by decide)]; decide
  have hphi20 : quadPhi 1481 38 (2, 0) = 76 := by rw [quadPhi_of_pos (by decide)]; decide
  have hphim2 : quadPhi 1481 38 (-2, -2) = 1403 := by rw [quadPhi_of_nonpos (by decide)]; decide
  have hphim1 : quadPhi 1481 38 (-1, 0) = 1443 := by rw [quadPhi_of_nonpos (by decide)]; decide
  have hprod_fac : ∀ (h : ℤ[X]), (∀ k : ℕ, 0 < k → h.eval (k : ℤ) ≠ 0) →
      (monicSeq h 61).natAbs.factorization 1481 =
        ∑ k ∈ Finset.Icc (1 : ℕ) 61, (h.eval (k : ℤ)).natAbs.factorization 1481 := by
    intro h hnz
    rw [monicSeq_eq_prod]
    have habs : ∀ s : Finset ℕ,
        (∏ k ∈ s, h.eval (k : ℤ)).natAbs = ∏ k ∈ s, (h.eval (k : ℤ)).natAbs := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, Int.natAbs_mul, ih]
    rw [habs, Nat.factorization_prod (fun k hk ↦ Int.natAbs_ne_zero.mpr (hnz k
      (Finset.mem_Icc.mp hk).1))]
    have hsum : ∀ s : Finset ℕ,
        (∑ k ∈ s, (h.eval (k : ℤ)).natAbs.factorization) 1481 =
          ∑ k ∈ s, (h.eval (k : ℤ)).natAbs.factorization 1481 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]
    exact hsum _
  have hvalF : (monicSeq f 61).natAbs.factorization 1481 = 1 := by
    rw [hprod_fac f (fun k _ ↦ hf_nz k), sum_factorization_eq_count_quadPhi h5_nsq hf_fac hnoF
      (M := 4) (n := 61) (by decide) (by decide) hp1481 (by decide) (by decide) (by decide)
      hcoordF hP1]
    simp only [List.filter_cons, List.filter_nil, hphi11, hphim1]
    decide
  have hvalG : (monicSeq g 61).natAbs.factorization 1481 = 0 := by
    rw [hprod_fac g hg_nz, sum_factorization_eq_count_quadPhi h5_nsq hg_fac hnoG (M := 4)
      (n := 61) (by decide) (by decide) hp1481 (by decide) (by decide) (by decide) hcoordG hP1]
    simp only [List.filter_cons, List.filter_nil, hphi20, hphim2]
    decide
  have hseq_ne : inst.seq 61 ≠ 11 / 59 := by
    intro heq
    rw [HypergeometricInput.seq_eq_u₀_mul_monicSeq_div] at heq
    change (1 : ℚ) * (((monicSeq g 61 : ℤ) : ℚ) / ((monicSeq f 61 : ℤ) : ℚ)) = 11 / 59 at heq
    rw [one_mul] at heq
    have hf61 : monicSeq f 61 ≠ 0 := by
      rw [monicSeq_eq_prod]
      exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hf_nz k
    have hg61 : monicSeq g 61 ≠ 0 := by
      rw [monicSeq_eq_prod]
      exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ hg_nz k (Finset.mem_Icc.mp hk).1
    have hfq : (monicSeq f 61 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hf61
    have hmul_q : ((59 * monicSeq g 61 : ℤ) : ℚ) = ((11 * monicSeq f 61 : ℤ) : ℚ) := by
      push_cast
      have h1 := congrArg (fun x : ℚ ↦ x * (59 : ℚ) * (monicSeq f 61 : ℚ)) heq
      field_simp [hfq] at h1
      linarith
    have hmul_z : 59 * monicSeq g 61 = 11 * monicSeq f 61 := by exact_mod_cast hmul_q
    have hmul_n : 59 * (monicSeq g 61).natAbs = 11 * (monicSeq f 61).natAbs := by
      have h := congrArg Int.natAbs hmul_z
      rw [Int.natAbs_mul, Int.natAbs_mul] at h
      exact h
    have hfac := congrArg (fun k : ℕ ↦ k.factorization 1481) hmul_n
    rw [Nat.factorization_mul (by decide) (Int.natAbs_ne_zero.mpr hg61),
      Nat.factorization_mul (by decide) (Int.natAbs_ne_zero.mpr hf61),
      Finsupp.add_apply, Finsupp.add_apply, hvalF, hvalG] at hfac
    have h59 : (59 : ℕ).factorization 1481 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    have h11 : (11 : ℕ).factorization 1481 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  exact ⟨hvalid, hquad_split, hp1481, by decide, by decide, by decide,
    (quadOrderLt_iff _ _).mpr (by decide), (quadOrderLt_iff _ _).mpr (by decide),
    (quadOrderLt_iff _ _).mpr (by decide), hphi11, hphi20, hphim2, hphim1,
    hvalF, hvalG, hseq_ne⟩

/-- Intended-domain joint non-vacuity witness for Theorem 13 (`theo_decide_quad`): there exist
non-trivial valid monic quadratic-split hypergeometric instances satisfying `HasTarget` and
instances satisfying `¬ HasTarget`. -/
theorem quad_split_nonvacuity :
    (∃ inst : HypergeometricInput, inst.IsValid ∧ IsMonicQuadraticSplit inst.f inst.g ∧
      inst.f.natDegree = 2 ∧ inst.HasTarget) ∧
    (∃ inst : HypergeometricInput, inst.IsValid ∧ IsMonicQuadraticSplit inst.f inst.g ∧
      inst.f.natDegree = 2 ∧ ¬ inst.HasTarget) := by
  have h5_nsq : ¬ IsSquare (5 : ℤ) := by
    rintro ⟨r, hr⟩
    have habs : r.natAbs * r.natAbs = 5 := by
      have := congrArg Int.natAbs hr; simpa [Int.natAbs_mul] using this.symm
    have hle : r.natAbs ≤ 5 := by nlinarith
    interval_cases h : r.natAbs <;> omega
  set f : ℤ[X] := X ^ 2 - X - 1
  have hvalid : ∀ k : ℕ, f.eval (k : ℤ) ≠ 0 := by
    intro k h0
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at h0
    exact h5_nsq ⟨2 * (k : ℤ) - 1, by rw [← sq]; linear_combination -4 * h0⟩
  have hquad_ff : IsMonicQuadraticSplit f f := by
    rcases (isMonicQuadraticSplit_iff _ _).mp ex_example2.2.1 with ⟨hf_mon, _, K, hK, hf_sp, _⟩
    exact (isMonicQuadraticSplit_iff _ _).mpr ⟨hf_mon, hf_mon, K, hK, hf_sp, hf_sp⟩
  have hdeg : f.natDegree = 2 := by
    have hdeg1 : (-X - 1 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
      have h1 : (-X : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
        rw [degree_neg, degree_X, degree_X_pow]; decide
      have h2 : (1 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
        rw [degree_one, degree_X_pow]; decide
      exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt h1 h2)
    have heq : f = X ^ 2 + (-X - 1) := by simp [f]; ring
    rw [heq, natDegree_add_eq_left_of_degree_lt hdeg1, natDegree_X_pow]
  have hseq_const : ∀ (t : ℚ) (n : ℕ), (HypergeometricInput.mk f f 1 t).seq n = 1 := by
    intro t n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [HypergeometricInput.seq_succ, ih, mul_one]
      have hne : ((f.eval ((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) ≠ 0 := by
        exact_mod_cast hvalid (k + 1)
      exact div_self hne
  refine ⟨⟨⟨f, f, 1, 1⟩, (HypergeometricInput.isValid_iff _).mpr hvalid, hquad_ff, hdeg,
      (HypergeometricInput.hasTarget_iff _).mpr ⟨0, by simp⟩⟩,
    ⟨⟨f, f, 1, 2⟩, (HypergeometricInput.isValid_iff _).mpr hvalid, hquad_ff, hdeg, ?_⟩⟩
  intro htar
  rcases (HypergeometricInput.hasTarget_iff _).mp htar with ⟨n, hn⟩
  rw [hseq_const 2 n] at hn
  norm_num at hn

end Papers.arxiv_2303_09204
