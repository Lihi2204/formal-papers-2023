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

import PaperLib.Algebra.Polynomial.JoukowskyLift

/-!
# Degree-Six Salem Numbers of Order Five

This module formalizes the degree-six order-five construction and lower-degree characterization from
Toufik Zaïmi's preprint *On Salem numbers which are exceptional units*
(`main.tex`, lines 537–625).

## Main declarations

* **Trace-polynomial criterion for $\alpha^5 - 1$**:
  `Real.IsSalem.isAlgebraicUnit_pow_five_sub_one_iff_trace` reduces `IsAlgebraicUnit (α ^ 5 - 1)`
  for a Salem number `α` to `(salemTracePoly α).eval 2 = -1` and
  `(salemTracePoly α).resultant (X ^ 2 + X - 1) ∈ {1, -1}`.
* **Quartic impossibility**:
  `Real.IsSalem.not_isAlgebraicUnit_pow_five_sub_one_of_deg_four` proves that no quartic Salem
  number `α` has `α ^ 5 - 1` as an algebraic unit.
* **Cubic trace family $P_{(a, b)}$**:
  `Polynomial.orderFiveCubicTrace`, `Polynomial.orderFiveCubicTrace_def`,
  `Polynomial.monic_orderFiveCubicTrace`, `Polynomial.natDegree_orderFiveCubicTrace`,
  `Polynomial.eval_two_orderFiveCubicTrace`, `Polynomial.resultant_orderFiveCubicTrace_eq`,
  `Polynomial.resultant_orderFiveCubicTrace` (Mathlib's `f.resultant g` evaluates `g` at the roots
  of `f`, giving `1`), `Polynomial.resultant_comm_orderFiveCubicTrace` (the reversed/Sylvester
  order `((X ^ 2 + X - 1) * (X - 2)).resultant P`, giving `-1` via the `(-1) ^ (3 * 3)` sign
  factor), `Polynomial.resultant_orderFiveCubicTrace_ne_neg_one`,
  `Real.IsSalem.exists_orderFiveCubicTrace_of_deg_six_pow_five_sub_one_unit`, and
  `Real.IsSalem.isAlgebraicUnit_pow_five_sub_one_of_orderFiveCubicTrace`.
* **Vieta-jumping sequence**:
  `Real.orderFivePairSeq`, `Real.orderFiveA`, `Real.orderFiveB`, their `_def`/`_zero`/`_succ`
  APIs, `Real.exists_int_orderFivePairSeq`, `Real.orderFivePairSeq_eq_zero_quad`,
  `Real.strictAnti_orderFiveA`, `Real.strictMono_orderFiveB`, and concrete values at `n = 0, 1, 2`.
* **Infinite degree-six family and characterization**:
  `Real.irreducible_map_rat_orderFiveCubicTrace`, `Real.splits_map_real_orderFiveCubicTrace`,
  `Real.existsUnique_isSalem_orderFiveCubicTrace`,
  `Real.infinite_salem_deg_six_pow_five_sub_one_unit`,
  `Real.eq_three_of_le_three_of_isSalem_pow_five_sub_one_unit`,
  `Real.eq_three_of_le_three_of_infinite_salem_pow_five_sub_one_unit`, and
  `Real.infinite_salem_pow_five_sub_one_unit_iff_eq_three`.

## Source correspondence

* `main.tex`, lines 537–625:
  * Lines 550–558: `Real.IsSalem.not_isAlgebraicUnit_pow_five_sub_one_of_deg_four`,
    `Real.eq_three_of_le_three_of_isSalem_pow_five_sub_one_unit`.
  * Lines 560–573 (Eq. (16)): `Polynomial.orderFiveCubicTrace`,
    `Polynomial.resultant_orderFiveCubicTrace`, `Polynomial.resultant_comm_orderFiveCubicTrace`,
    `Real.IsSalem.exists_orderFiveCubicTrace_of_deg_six_pow_five_sub_one_unit`,
    `Real.IsSalem.isAlgebraicUnit_pow_five_sub_one_of_orderFiveCubicTrace`.
  * Lines 574–607 (Eqs. (17)–(18)): `Real.orderFivePairSeq`, `Real.orderFiveA`, `Real.orderFiveB`,
    `Real.exists_int_orderFivePairSeq`, `Real.orderFivePairSeq_eq_zero_quad`,
    `Real.strictAnti_orderFiveA`, `Real.strictMono_orderFiveB`, `Real.orderFivePairSeq_zero_eq`,
    `Real.orderFivePairSeq_one_eq`, `Real.orderFivePairSeq_two_eq`.
  * Lines 609–625 (Proposition 4): `Real.irreducible_map_rat_orderFiveCubicTrace`,
    `Real.splits_map_real_orderFiveCubicTrace`, `Real.existsUnique_isSalem_orderFiveCubicTrace`,
    `Real.infinite_salem_deg_six_pow_five_sub_one_unit`,
    `Real.eq_three_of_le_three_of_infinite_salem_pow_five_sub_one_unit`,
    `Real.infinite_salem_pow_five_sub_one_unit_iff_eq_three`.
-/

@[expose] public section

namespace Papers.arxiv_2309_07723

open _root_.Polynomial _root_.Real

section ResultantBridge

private noncomputable def fiveRootPos : ℂ :=
  (((-1 + Real.sqrt 5) / 2 : ℝ) : ℂ)

private noncomputable def fiveRootNeg : ℂ :=
  (((-1 - Real.sqrt 5) / 2 : ℝ) : ℂ)

private lemma fiveRootPos_add_fiveRootNeg : fiveRootPos + fiveRootNeg = -1 := by
  dsimp [fiveRootPos, fiveRootNeg]
  push_cast
  ring

private lemma fiveRootPos_mul_fiveRootNeg : fiveRootPos * fiveRootNeg = -1 := by
  have h5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  dsimp [fiveRootPos, fiveRootNeg]
  push_cast
  linear_combination -h5 / 4

private lemma map_int_complex_X_sq_add_X_sub_one :
    (X ^ 2 + X - 1 : ℤ[X]).map (Int.castRingHom ℂ) =
      (X - C fiveRootPos) * (X - C fiveRootNeg) := by
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one]
  calc (X ^ 2 + X - 1 : ℂ[X])
      = X ^ 2 - C (fiveRootPos + fiveRootNeg) * X + C (fiveRootPos * fiveRootNeg) := by
          rw [fiveRootPos_add_fiveRootNeg, fiveRootPos_mul_fiveRootNeg, map_neg, map_one]
          ring
    _ = (X - C fiveRootPos) * (X - C fiveRootNeg) := by
          rw [map_add, map_mul]
          ring

private lemma fiveRootPos_sq : fiveRootPos ^ 2 = 1 - fiveRootPos := by
  have h0 : ((X ^ 2 + X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).eval fiveRootPos = 0 := by
    rw [map_int_complex_X_sq_add_X_sub_one]; simp
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, eval_sub, eval_add, eval_pow, eval_X, eval_one] at h0
  linear_combination h0

private lemma fiveRootNeg_sq : fiveRootNeg ^ 2 = 1 - fiveRootNeg := by
  have h0 : ((X ^ 2 + X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).eval fiveRootNeg = 0 := by
    rw [map_int_complex_X_sq_add_X_sub_one]; simp
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, eval_sub, eval_add, eval_pow, eval_X, eval_one] at h0
  linear_combination h0

private lemma resultant_eq_of_natDegree_eq {R : Type*} [CommRing R] {f g : R[X]} {m n : ℕ}
    (hm : f.natDegree = m) (hn : g.natDegree = n) :
    f.resultant g = f.resultant g m n := by
  subst hm hn
  rfl

private lemma cast_resultant_X_sq_add_X_sub_one {f : ℤ[X]} {m : ℕ} (hf : f.natDegree ≤ m) :
    ((f.resultant (X ^ 2 + X - 1) m 2 : ℤ) : ℂ) =
      (f.map (Int.castRingHom ℂ)).eval fiveRootPos *
        (f.map (Int.castRingHom ℂ)).eval fiveRootNeg := by
  rw [resultant_comm, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]
  change (Int.castRingHom ℂ) ((X ^ 2 + X - 1 : ℤ[X]).resultant f 2 m) = _
  rw [← resultant_map_map (X ^ 2 + X - 1) f 2 m (Int.castRingHom ℂ),
    map_int_complex_X_sq_add_X_sub_one,
    show (2 : ℕ) = (X - C fiveRootPos).natDegree + (X - C fiveRootNeg).natDegree by
      rw [natDegree_X_sub_C, natDegree_X_sub_C],
    resultant_mul_left _ _ _ m (natDegree_map_le.trans hf),
    natDegree_X_sub_C, natDegree_X_sub_C,
    resultant_X_sub_C_left (g := f.map (Int.castRingHom ℂ)) (n := m) (r := fiveRootPos)
      (natDegree_map_le.trans hf),
    resultant_X_sub_C_left (g := f.map (Int.castRingHom ℂ)) (n := m) (r := fiveRootNeg)
      (natDegree_map_le.trans hf)]

private lemma resultant_reciprocalLift_X_pow_five_sub_one {m : ℕ} {T : ℤ[X]}
    (hdeg : T.natDegree = m) :
    (reciprocalLift m T).resultant (X ^ 5 - 1) =
      T.eval 2 * (T.resultant (X ^ 2 + X - 1)) ^ 2 := by
  set S := reciprocalLift m T
  have hS_deg : S.natDegree = 2 * m := natDegree_reciprocalLift hdeg
  set P5 : ℤ[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
  have hP5_deg : P5.natDegree = 4 := by dsimp [P5]; compute_degree!
  have hX1_deg : (X - 1 : ℤ[X]).natDegree = 1 := by compute_degree!
  have h5_deg : (X ^ 5 - 1 : ℤ[X]).natDegree = 5 := by compute_degree!
  have hfac : (X ^ 5 - 1 : ℤ[X]) = P5 * (X - 1) := by dsimp [P5]; ring
  rw [resultant_eq_of_natDegree_eq hS_deg h5_deg, hfac,
    show (5 : ℕ) = P5.natDegree + (X - 1 : ℤ[X]).natDegree by rw [hP5_deg, hX1_deg],
    resultant_mul_right S P5 (X - 1) (2 * m) hS_deg.le, hP5_deg, hX1_deg]
  have hX1_res : S.resultant (X - 1) (2 * m) 1 = T.eval 2 := by
    rw [show (X - 1 : ℤ[X]) = X - C 1 by simp,
      resultant_X_sub_C_right (f := S) (r := 1) (m := 2 * m) hS_deg.le,
      pow_mul, neg_one_sq, one_pow, one_mul]
    simpa using eval_reciprocalLift_of_mul_eq_one hdeg.le (mul_one (1 : ℤ))
  rw [hX1_res, mul_comm (T.eval 2)]
  congr 1
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_pow, show ((S.resultant P5 (2 * m) 4 : ℤ) : ℂ) =
      (S.map (Int.castRingHom ℂ)).resultant (P5.map (Int.castRingHom ℂ)) (2 * m) 4 from
      (resultant_map_map S P5 (2 * m) 4 (Int.castRingHom ℂ)).symm]
  have hP5_lift : P5 = reciprocalLift 2 (X ^ 2 + X - 1) := by
    rw [reciprocalLift_two]
    have hc2 : (X ^ 2 + X - 1 : ℤ[X]).coeff 2 = 1 := by
      simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one]; norm_num
    have hc1 : (X ^ 2 + X - 1 : ℤ[X]).coeff 1 = 1 := by
      simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one]; norm_num
    have hc0 : (X ^ 2 + X - 1 : ℤ[X]).coeff 0 = -1 := by
      simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one]; norm_num
    rw [hc2, hc1, hc0]
    norm_num
    ring
  have hP5_c : P5.map (Int.castRingHom ℂ) =
      reciprocalLift 1 (X - C fiveRootPos) * reciprocalLift 1 (X - C fiveRootNeg) := by
    rw [hP5_lift, reciprocalLift_map, map_int_complex_X_sq_add_X_sub_one,
      ← reciprocalLift_mul (natDegree_X_sub_C_le fiveRootPos) (natDegree_X_sub_C_le fiveRootNeg)]
  have hquad_res : ∀ u : ℂ,
      (S.map (Int.castRingHom ℂ)).resultant (reciprocalLift 1 (X - C u)) (2 * m) 2 =
        ((T.map (Int.castRingHom ℂ)).eval u) ^ 2 := fun u ↦ by
    obtain ⟨ζ, hζ0, hsum, _⟩ := exists_joukowsky_preimage u
    have hinv : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
    have hlift_fac : reciprocalLift 1 (X - C u) = (X - C ζ) * (X - C ζ⁻¹) := by
      rw [reciprocalLift_one]
      have hc1 : (X - C u : ℂ[X]).coeff 1 = 1 := by simp
      have hc0 : (X - C u : ℂ[X]).coeff 0 = -u := by simp
      rw [hc1, hc0, C_1, one_mul, ← C_1, ← hsum, ← hinv, map_neg, map_add, map_mul]
      ring
    have hS_c_deg : (S.map (Int.castRingHom ℂ)).natDegree ≤ 2 * m :=
      natDegree_map_le.trans hS_deg.le
    have hT_c_deg : (T.map (Int.castRingHom ℂ)).natDegree ≤ m :=
      natDegree_map_le.trans hdeg.le
    have hmul_res := resultant_mul_right (S.map (Int.castRingHom ℂ)) (X - C ζ) (X - C ζ⁻¹)
      (2 * m) hS_c_deg
    rw [natDegree_X_sub_C, natDegree_X_sub_C] at hmul_res
    rw [hlift_fac, hmul_res,
      resultant_X_sub_C_right (f := S.map (Int.castRingHom ℂ)) (r := ζ) (m := 2 * m) hS_c_deg,
      resultant_X_sub_C_right (f := S.map (Int.castRingHom ℂ)) (r := ζ⁻¹) (m := 2 * m) hS_c_deg]
    simp only [pow_mul, neg_one_sq, one_pow, one_mul]
    rw [show S.map (Int.castRingHom ℂ) = reciprocalLift m (T.map (Int.castRingHom ℂ)) from
        reciprocalLift_map _ m T,
      eval_reciprocalLift_of_mul_eq_one hT_c_deg hinv,
      eval_reciprocalLift_of_mul_eq_one hT_c_deg (mul_comm ζ ζ⁻¹ ▸ hinv),
      add_comm ζ⁻¹ ζ, hsum]
    calc (ζ ^ m * (T.map (Int.castRingHom ℂ)).eval u) *
            ((ζ⁻¹) ^ m * (T.map (Int.castRingHom ℂ)).eval u)
        = (ζ * ζ⁻¹) ^ m * ((T.map (Int.castRingHom ℂ)).eval u) ^ 2 := by
            rw [mul_pow]; ring
      _ = ((T.map (Int.castRingHom ℂ)).eval u) ^ 2 := by rw [hinv, one_pow, one_mul]
  have h1 : (reciprocalLift 1 (X - C fiveRootPos : ℂ[X])).natDegree = 2 :=
    natDegree_reciprocalLift (natDegree_X_sub_C fiveRootPos)
  have h2 : (reciprocalLift 1 (X - C fiveRootNeg : ℂ[X])).natDegree = 2 :=
    natDegree_reciprocalLift (natDegree_X_sub_C fiveRootNeg)
  have hmul_p5 := resultant_mul_right (S.map (Int.castRingHom ℂ))
    (reciprocalLift 1 (X - C fiveRootPos)) (reciprocalLift 1 (X - C fiveRootNeg)) (2 * m)
    (natDegree_map_le.trans hS_deg.le)
  rw [h1, h2] at hmul_p5
  rw [hP5_c, hmul_p5, hquad_res fiveRootPos, hquad_res fiveRootNeg]
  have hT5_deg : (X ^ 2 + X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  rw [resultant_eq_of_natDegree_eq hdeg hT5_deg, cast_resultant_X_sq_add_X_sub_one hdeg.le,
    mul_pow]

end ResultantBridge

namespace Real

section OrderFiveTraceCriterionAndQuartic

/-- For a Salem number `α`, `α ^ 5 - 1` is an algebraic unit if and only if
`(salemTracePoly α).eval 2 = -1` and `(salemTracePoly α).resultant (X ^ 2 + X - 1) ∈ {1, -1}`. -/
theorem IsSalem.isAlgebraicUnit_pow_five_sub_one_iff_trace {α : ℝ} (hα : α.IsSalem) :
    IsAlgebraicUnit (α ^ 5 - 1) ↔
      (salemTracePoly α).eval 2 = -1 ∧
        ((salemTracePoly α).resultant (X ^ 2 + X - 1) = 1 ∨
          (salemTracePoly α).resultant (X ^ 2 + X - 1) = -1) := by
  rw [hα.isAlgebraicUnit_pow_sub_one_iff_norm (by decide : 1 ≤ 5),
    hα.norm_pow_sub_one_eq_resultant (by decide : 1 ≤ 5)]
  have hcast : ((minpoly ℤ α).resultant (X ^ 5 - 1) : ℚ) = -1 ↔
      (minpoly ℤ α).resultant (X ^ 5 - 1) = -1 := by
    exact_mod_cast Iff.rfl
  rw [hcast, ← hα.reciprocalLift_salemTracePoly, ← hα.natDegree_salemTracePoly,
    resultant_reciprocalLift_X_pow_five_sub_one rfl]
  set e := (salemTracePoly α).eval 2
  set r := (salemTracePoly α).resultant (X ^ 2 + X - 1)
  constructor
  · intro h
    have hr_sq : r ^ 2 = 1 := by
      by_contra hne
      have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0] at h; norm_num at h
      have hr_ge : r ≤ -2 ∨ 2 ≤ r := by
        by_contra hnot
        have hlt : -1 ≤ r ∧ r ≤ 1 := by omega
        rcases (by omega : r = -1 ∨ r = 0 ∨ r = 1) with hr | hr | hr <;>
          rw [hr] at hne hr0 <;> simp_all
      have hsq_ge : 4 ≤ r ^ 2 := by
        rcases hr_ge with hr2 | hr2 <;> nlinarith
      have h1 : e = -1 ∨ e = 1 := by
        rcases le_or_gt e (-1) with he | he
        · rcases eq_or_lt_of_le he with he1 | he1
          · exact Or.inl he1
          · nlinarith
        · rcases le_or_gt 1 e with he2 | he2
          · rcases eq_or_lt_of_le he2 with he3 | he3
            · exact Or.inr he3.symm
            · nlinarith
          · have he0 : e = 0 := by omega
            rw [he0, zero_mul] at h
            norm_num at h
      rcases h1 with he1 | he1 <;> rw [he1] at h <;> linarith
    have he_eq : e = -1 := by rw [hr_sq, mul_one] at h; exact h
    exact ⟨he_eq, sq_eq_one_iff.mp hr_sq⟩
  · rintro ⟨he_eq, hr | hr⟩ <;> rw [he_eq, hr] <;> norm_num

/-- No quartic Salem number `α` has `α ^ 5 - 1` as an algebraic unit. -/
theorem IsSalem.not_isAlgebraicUnit_pow_five_sub_one_of_deg_four {α : ℝ} (hα : α.IsSalem)
    (hdeg : (minpoly ℤ α).natDegree = 4) : ¬ IsAlgebraicUnit (α ^ 5 - 1) := by
  intro hu
  rw [IsSalem.isAlgebraicUnit_pow_five_sub_one_iff_trace hα] at hu
  obtain ⟨heval2, hres⟩ := hu
  set T := salemTracePoly α
  have hT_mon : T.Monic := hα.monic_salemTracePoly
  have hT_deg : T.natDegree = 2 := by rw [hα.natDegree_salemTracePoly, hdeg]
  have hTc2 : T.coeff 2 = 1 := by rw [← hT_deg, ← leadingCoeff, hT_mon.leadingCoeff]
  set a : ℤ := T.coeff 1
  set b : ℤ := T.coeff 0
  have hT_eq : T = X ^ 2 + C a * X + C b := by
    have hrhs_deg : (X ^ 2 + C a * X + C b : ℤ[X]).natDegree = 2 := by compute_degree!
    ext (_ | _ | _ | k)
    · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num [b]
    · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num [a]
    · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, hTc2]; norm_num
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hb_eq : b = -5 - 2 * a := by
    rw [hT_eq] at heval2
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C] at heval2
    linarith
  have hres_val : T.resultant (X ^ 2 + X - 1) = 5 * a ^ 2 + 20 * a + 11 := by
    apply Int.cast_injective (α := ℂ)
    rw [resultant_eq_of_natDegree_eq hT_deg (by compute_degree! :
        (X ^ 2 + X - 1 : ℤ[X]).natDegree = 2),
      cast_resultant_X_sq_add_X_sub_one hT_deg.le, hT_eq, hb_eq,
      eval_map, eval_map, show Int.castRingHom ℂ = algebraMap ℤ ℂ from rfl,
      ← aeval_def, ← aeval_def]
    simp only [map_add, map_pow, map_mul, aeval_X, aeval_C]
    simp only [eq_intCast]
    rw [fiveRootPos_sq, fiveRootNeg_sq]
    push_cast
    calc ((1 - fiveRootPos + (a : ℂ) * fiveRootPos + (-5 - 2 * (a : ℂ))) *
            (1 - fiveRootNeg + (a : ℂ) * fiveRootNeg + (-5 - 2 * (a : ℂ))))
        = ((a : ℂ) - 1) ^ 2 * (fiveRootPos * fiveRootNeg) -
            ((a : ℂ) - 1) * (2 * (a : ℂ) + 4) * (fiveRootPos + fiveRootNeg) +
            (2 * (a : ℂ) + 4) ^ 2 := by ring
      _ = 5 * (a : ℂ) ^ 2 + 20 * (a : ℂ) + 11 := by
          rw [fiveRootPos_mul_fiveRootNeg, fiveRootPos_add_fiveRootNeg]
          ring
  rw [hres_val] at hres
  rcases hres with h1 | hm1
  · have hsq : (a + 2) ^ 2 = 2 := by linarith
    have hcases : a ≤ -4 ∨ a = -3 ∨ a = -2 ∨ a = -1 ∨ 0 ≤ a := by omega
    rcases hcases with ha | ha | ha | ha | ha
    · nlinarith
    · rw [ha] at hsq; norm_num at hsq
    · rw [ha] at hsq; norm_num at hsq
    · rw [ha] at hsq; norm_num at hsq
    · nlinarith
  · omega

end OrderFiveTraceCriterionAndQuartic

end Real

namespace Polynomial

section OrderFiveCubicFamily

/-- The cubic trace family
$P_{(a, b)}(x) = (x^2 + x - 1)(x - 2) + ax^2 + bx - (1 + 2b + 4a)$ in $\mathbb{Z}[X]$. -/
noncomputable def orderFiveCubicTrace (a b : ℤ) : ℤ[X] :=
  (X ^ 2 + X - 1) * (X - 2) + C a * X ^ 2 + C b * X - C (1 + 2 * b + 4 * a)

/-- Definitional expansion of `Polynomial.orderFiveCubicTrace`. -/
theorem orderFiveCubicTrace_def (a b : ℤ) :
    orderFiveCubicTrace a b =
      (X ^ 2 + X - 1) * (X - 2) + C a * X ^ 2 + C b * X - C (1 + 2 * b + 4 * a) := rfl

private lemma orderFiveCubicTrace_eq_expanded (a b : ℤ) :
    orderFiveCubicTrace a b =
      X ^ 3 + C (a - 1) * X ^ 2 + C (b - 3) * X + C (1 - 2 * b - 4 * a) := by
  rw [orderFiveCubicTrace_def]
  simp only [C_sub, C_add, C_mul, C_1, C_ofNat]
  ring

/-- For every `a, b : ℤ`, `Polynomial.orderFiveCubicTrace a b` is monic. -/
theorem monic_orderFiveCubicTrace (a b : ℤ) : (orderFiveCubicTrace a b).Monic := by
  rw [orderFiveCubicTrace_eq_expanded]
  monicity!

/-- For every `a, b : ℤ`, `(Polynomial.orderFiveCubicTrace a b).natDegree = 3`. -/
theorem natDegree_orderFiveCubicTrace (a b : ℤ) : (orderFiveCubicTrace a b).natDegree = 3 := by
  rw [orderFiveCubicTrace_eq_expanded]
  compute_degree!

/-- Evaluating `Polynomial.orderFiveCubicTrace a b` at `2` gives `-1`. -/
@[simp]
theorem eval_two_orderFiveCubicTrace (a b : ℤ) : (orderFiveCubicTrace a b).eval 2 = -1 := by
  rw [orderFiveCubicTrace_def]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one, eval_C]
  ring

/-- Evaluating `Polynomial.orderFiveCubicTrace a b` at `0` gives `1 - 2 * b - 4 * a`. -/
theorem eval_zero_orderFiveCubicTrace (a b : ℤ) :
    (orderFiveCubicTrace a b).eval 0 = 1 - 2 * b - 4 * a := by
  rw [orderFiveCubicTrace_eq_expanded]
  simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X]
  ring

/-- Evaluating `Polynomial.orderFiveCubicTrace a b` at `1` gives `-2 - 3 * a - b`. -/
theorem eval_one_orderFiveCubicTrace (a b : ℤ) :
    (orderFiveCubicTrace a b).eval 1 = -2 - 3 * a - b := by
  rw [orderFiveCubicTrace_eq_expanded]
  simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X]
  ring

/-- The degree-`2` coefficient of `Polynomial.orderFiveCubicTrace a b` is `a - 1`. -/
theorem coeff_two_orderFiveCubicTrace (a b : ℤ) :
    (orderFiveCubicTrace a b).coeff 2 = a - 1 := by
  rw [orderFiveCubicTrace_eq_expanded]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private lemma eval_map_complex_fiveRootPos (a b : ℤ) :
    ((orderFiveCubicTrace a b).map (Int.castRingHom ℂ)).eval fiveRootPos =
      ((b - a : ℤ) : ℂ) * fiveRootPos - ((1 + 2 * b + 3 * a : ℤ) : ℂ) := by
  rw [orderFiveCubicTrace_eq_expanded, eval_map,
    show Int.castRingHom ℂ = algebraMap ℤ ℂ from rfl, ← aeval_def]
  simp only [map_add, map_pow, map_mul, aeval_X, aeval_C]
  simp only [eq_intCast]
  have h3 : fiveRootPos ^ 3 = 2 * fiveRootPos - 1 := by
    calc fiveRootPos ^ 3 = fiveRootPos * fiveRootPos ^ 2 := by ring
      _ = fiveRootPos * (1 - fiveRootPos) := by rw [fiveRootPos_sq]
      _ = fiveRootPos - fiveRootPos ^ 2 := by ring
      _ = 2 * fiveRootPos - 1 := by rw [fiveRootPos_sq]; ring
  rw [h3, fiveRootPos_sq]
  push_cast
  ring

private lemma eval_map_complex_fiveRootNeg (a b : ℤ) :
    ((orderFiveCubicTrace a b).map (Int.castRingHom ℂ)).eval fiveRootNeg =
      ((b - a : ℤ) : ℂ) * fiveRootNeg - ((1 + 2 * b + 3 * a : ℤ) : ℂ) := by
  rw [orderFiveCubicTrace_eq_expanded, eval_map,
    show Int.castRingHom ℂ = algebraMap ℤ ℂ from rfl, ← aeval_def]
  simp only [map_add, map_pow, map_mul, aeval_X, aeval_C]
  simp only [eq_intCast]
  have h3 : fiveRootNeg ^ 3 = 2 * fiveRootNeg - 1 := by
    calc fiveRootNeg ^ 3 = fiveRootNeg * fiveRootNeg ^ 2 := by ring
      _ = fiveRootNeg * (1 - fiveRootNeg) := by rw [fiveRootNeg_sq]
      _ = fiveRootNeg - fiveRootNeg ^ 2 := by ring
      _ = 2 * fiveRootNeg - 1 := by rw [fiveRootNeg_sq]; ring
  rw [h3, fiveRootNeg_sq]
  push_cast
  ring

/-- The resultant of `Polynomial.orderFiveCubicTrace a b` and `X ^ 2 + X - 1` equals
`5 * (a ^ 2 + b ^ 2 + a + b + 3 * a * b) + 1`. -/
theorem resultant_orderFiveCubicTrace_X_sq_add_X_sub_one (a b : ℤ) :
    (orderFiveCubicTrace a b).resultant (X ^ 2 + X - 1) =
      5 * (a ^ 2 + b ^ 2 + a + b + 3 * a * b) + 1 := by
  apply Int.cast_injective (α := ℂ)
  rw [resultant_eq_of_natDegree_eq (natDegree_orderFiveCubicTrace a b)
      (by compute_degree! : (X ^ 2 + X - 1 : ℤ[X]).natDegree = 2),
    cast_resultant_X_sq_add_X_sub_one (natDegree_orderFiveCubicTrace a b).le,
    eval_map_complex_fiveRootPos, eval_map_complex_fiveRootNeg]
  push_cast
  calc (((b : ℂ) - (a : ℂ)) * fiveRootPos - (1 + 2 * (b : ℂ) + 3 * (a : ℂ))) *
          (((b : ℂ) - (a : ℂ)) * fiveRootNeg - (1 + 2 * (b : ℂ) + 3 * (a : ℂ)))
      = ((b : ℂ) - (a : ℂ)) ^ 2 * (fiveRootPos * fiveRootNeg) -
          ((b : ℂ) - (a : ℂ)) * (1 + 2 * (b : ℂ) + 3 * (a : ℂ)) * (fiveRootPos + fiveRootNeg) +
          (1 + 2 * (b : ℂ) + 3 * (a : ℂ)) ^ 2 := by ring
    _ = 5 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (a : ℂ) + (b : ℂ) + 3 * (a : ℂ) * (b : ℂ)) + 1 := by
        rw [fiveRootPos_mul_fiveRootNeg, fiveRootPos_add_fiveRootNeg]
        ring

/-- Exact formula for `(orderFiveCubicTrace a b).resultant ((X ^ 2 + X - 1) * (X - 2))`. -/
theorem resultant_orderFiveCubicTrace_eq (a b : ℤ) :
    (orderFiveCubicTrace a b).resultant ((X ^ 2 + X - 1) * (X - 2)) =
      5 * (a ^ 2 + b ^ 2 + a + b + 3 * a * b) + 1 := by
  have h1 : (X ^ 2 + X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have h2 : (X - 2 : ℤ[X]).natDegree = 1 := by compute_degree!
  have h3 : ((X ^ 2 + X - 1) * (X - 2) : ℤ[X]).natDegree = 3 := by compute_degree!
  have hres_mul := resultant_mul_right (orderFiveCubicTrace a b) (X ^ 2 + X - 1) (X - 2) 3
    (natDegree_orderFiveCubicTrace a b).le
  rw [h1, h2] at hres_mul
  rw [resultant_eq_of_natDegree_eq (natDegree_orderFiveCubicTrace a b) h3, hres_mul,
    show (X - 2 : ℤ[X]) = X - C 2 by simp,
    resultant_X_sub_C_right (f := orderFiveCubicTrace a b) (r := 2) (m := 3)
      (natDegree_orderFiveCubicTrace a b).le,
    eval_two_orderFiveCubicTrace]
  have hres := resultant_orderFiveCubicTrace_X_sq_add_X_sub_one a b
  rw [resultant_eq_of_natDegree_eq (natDegree_orderFiveCubicTrace a b) h1] at hres
  rw [hres]
  norm_num

/-- When `a ^ 2 + b ^ 2 + a + b + 3 * a * b = 0`, the resultant
`(orderFiveCubicTrace a b).resultant ((X ^ 2 + X - 1) * (X - 2))` equals `1`. -/
theorem resultant_orderFiveCubicTrace {a b : ℤ}
    (h : a ^ 2 + b ^ 2 + a + b + 3 * a * b = 0) :
    (orderFiveCubicTrace a b).resultant ((X ^ 2 + X - 1) * (X - 2)) = 1 := by
  rw [resultant_orderFiveCubicTrace_eq, h]
  norm_num

/-- When `a ^ 2 + b ^ 2 + a + b + 3 * a * b = 0`, the commuted resultant
`((X ^ 2 + X - 1) * (X - 2)).resultant (orderFiveCubicTrace a b)` equals `-1`. -/
theorem resultant_comm_orderFiveCubicTrace {a b : ℤ}
    (h : a ^ 2 + b ^ 2 + a + b + 3 * a * b = 0) :
    ((X ^ 2 + X - 1) * (X - 2) : ℤ[X]).resultant (orderFiveCubicTrace a b) = -1 := by
  have h3 : ((X ^ 2 + X - 1) * (X - 2) : ℤ[X]).natDegree = 3 := by compute_degree!
  rw [resultant_eq_of_natDegree_eq h3 (natDegree_orderFiveCubicTrace a b), resultant_comm]
  have h1 := resultant_orderFiveCubicTrace h
  rw [resultant_eq_of_natDegree_eq (natDegree_orderFiveCubicTrace a b) h3] at h1
  rw [h1]
  norm_num

/-- Under Mathlib's resultant ordering,
`(orderFiveCubicTrace a b).resultant ((X ^ 2 + X - 1) * (X - 2))` is congruent to `1` modulo `5`,
and hence never equals `-1`. -/
theorem resultant_orderFiveCubicTrace_ne_neg_one (a b : ℤ) :
    (orderFiveCubicTrace a b).resultant ((X ^ 2 + X - 1) * (X - 2)) ≠ -1 := by
  rw [resultant_orderFiveCubicTrace_eq]
  omega

end OrderFiveCubicFamily

end Polynomial

namespace Real

section OrderFiveDegreeSixBridge

/-- Every degree-`6` Salem number `α` with `IsAlgebraicUnit (α ^ 5 - 1)` has trace polynomial
`Polynomial.orderFiveCubicTrace a b` for some `a, b : ℤ` satisfying
`a ^ 2 + b ^ 2 + a + b + 3 * a * b = 0`. -/
theorem IsSalem.exists_orderFiveCubicTrace_of_deg_six_pow_five_sub_one_unit {α : ℝ}
    (hα : α.IsSalem) (hdeg : (minpoly ℤ α).natDegree = 6)
    (hu : IsAlgebraicUnit (α ^ 5 - 1)) :
    ∃ a b : ℤ, a ^ 2 + b ^ 2 + a + b + 3 * a * b = 0 ∧
      salemTracePoly α = Polynomial.orderFiveCubicTrace a b := by
  rw [IsSalem.isAlgebraicUnit_pow_five_sub_one_iff_trace hα] at hu
  obtain ⟨heval2, hres⟩ := hu
  set T := salemTracePoly α
  have hT_mon : T.Monic := hα.monic_salemTracePoly
  have hT_deg : T.natDegree = 3 := by rw [hα.natDegree_salemTracePoly, hdeg]
  set R : ℤ[X] := T - (X ^ 2 + X - 1) * (X - 2)
  have hbase_deg : ((X ^ 2 + X - 1) * (X - 2) : ℤ[X]).natDegree = 3 := by compute_degree!
  have hbase_c3 : ((X ^ 2 + X - 1) * (X - 2) : ℤ[X]).coeff 3 = 1 := by
    rw [← hbase_deg, ← leadingCoeff]; monicity!
  have hTc3 : T.coeff 3 = 1 := by rw [← hT_deg, ← leadingCoeff, hT_mon.leadingCoeff]
  have hR_deg : R.natDegree ≤ 2 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_sub]
    rcases eq_or_ne k 3 with rfl | hk3
    · rw [hTc3, hbase_c3, sub_self]
    · have hkgt : 3 < k := by omega
      rw [coeff_eq_zero_of_natDegree_lt (hT_deg.symm ▸ hkgt),
        coeff_eq_zero_of_natDegree_lt (hbase_deg.symm ▸ hkgt), sub_zero]
  set a : ℤ := R.coeff 2
  set b : ℤ := R.coeff 1
  set c : ℤ := R.coeff 0
  have hR_eq : R = C a * X ^ 2 + C b * X + C c := by
    have hrhs_deg : (C a * X ^ 2 + C b * X + C c : ℤ[X]).natDegree ≤ 2 := by compute_degree!
    ext (_ | _ | _ | k)
    · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num [c]
    · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num [b]
    · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num [a]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hT_form : T = (X ^ 2 + X - 1) * (X - 2) + C a * X ^ 2 + C b * X + C c := by
    calc T = (X ^ 2 + X - 1) * (X - 2) + R := by dsimp [R]; ring
      _ = (X ^ 2 + X - 1) * (X - 2) + C a * X ^ 2 + C b * X + C c := by rw [hR_eq]; ring
  have hc_eq : c = -(1 + 2 * b + 4 * a) := by
    rw [hT_form] at heval2
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat, eval_C]
      at heval2
    linarith
  have hT_eq : T = Polynomial.orderFiveCubicTrace a b := by
    rw [hT_form, hc_eq, Polynomial.orderFiveCubicTrace_def]
    simp only [C_neg, sub_eq_add_neg]
  rw [hT_eq, Polynomial.resultant_orderFiveCubicTrace_X_sq_add_X_sub_one] at hres
  refine ⟨a, b, ?_, hT_eq⟩
  rcases hres with h1 | hm1 <;> omega

/-- If a Salem number `α` has trace polynomial `Polynomial.orderFiveCubicTrace a b` with
`a ^ 2 + b ^ 2 + a + b + 3 * a * b = 0`, then `α ^ 5 - 1` is an algebraic unit. -/
theorem IsSalem.isAlgebraicUnit_pow_five_sub_one_of_orderFiveCubicTrace {α : ℝ}
    (hα : α.IsSalem) {a b : ℤ} (hT : salemTracePoly α = Polynomial.orderFiveCubicTrace a b)
    (hab : a ^ 2 + b ^ 2 + a + b + 3 * a * b = 0) : IsAlgebraicUnit (α ^ 5 - 1) := by
  rw [IsSalem.isAlgebraicUnit_pow_five_sub_one_iff_trace hα, hT,
    Polynomial.eval_two_orderFiveCubicTrace,
    Polynomial.resultant_orderFiveCubicTrace_X_sq_add_X_sub_one, hab]
  exact ⟨rfl, Or.inl (by norm_num)⟩

end OrderFiveDegreeSixBridge

section VietaJumpingSequence

/-- Vieta-jumping pair sequence `(a_n, b_n)` in `ℝ × ℝ` defined recursively by `a_0 = 0`,
`b_n = (-(1 + 3 * a_n) + Real.sqrt (5 * a_n ^ 2 + 2 * a_n + 1)) / 2`, and
`a_{n+1} = (-(1 + 3 * b_n) - Real.sqrt (5 * b_n ^ 2 + 2 * b_n + 1)) / 2`. -/
noncomputable def orderFivePairSeq : ℕ → ℝ × ℝ
  | 0 => (0, (-(1 + 3 * 0) + Real.sqrt (5 * 0 ^ 2 + 2 * 0 + 1)) / 2)
  | n + 1 =>
    let bPrev := (orderFivePairSeq n).2
    let aNext := (-(1 + 3 * bPrev) - Real.sqrt (5 * bPrev ^ 2 + 2 * bPrev + 1)) / 2
    (aNext, (-(1 + 3 * aNext) + Real.sqrt (5 * aNext ^ 2 + 2 * aNext + 1)) / 2)

/-- First coordinate `a_n` of `Real.orderFivePairSeq n`. -/
noncomputable def orderFiveA (n : ℕ) : ℝ := (orderFivePairSeq n).1

/-- Second coordinate `b_n` of `Real.orderFivePairSeq n`. -/
noncomputable def orderFiveB (n : ℕ) : ℝ := (orderFivePairSeq n).2

/-- Definitional expansion of `Real.orderFivePairSeq`. -/
theorem orderFivePairSeq_def (n : ℕ) :
    orderFivePairSeq n =
      match n with
      | 0 => (0, (-(1 + 3 * 0) + Real.sqrt (5 * 0 ^ 2 + 2 * 0 + 1)) / 2)
      | k + 1 =>
        let bPrev := (orderFivePairSeq k).2
        let aNext := (-(1 + 3 * bPrev) - Real.sqrt (5 * bPrev ^ 2 + 2 * bPrev + 1)) / 2
        (aNext, (-(1 + 3 * aNext) + Real.sqrt (5 * aNext ^ 2 + 2 * aNext + 1)) / 2) := by
  cases n <;> rfl

/-- Base value of `Real.orderFivePairSeq` at `0`. -/
theorem orderFivePairSeq_zero :
    orderFivePairSeq 0 = (0, (-(1 + 3 * 0) + Real.sqrt (5 * 0 ^ 2 + 2 * 0 + 1)) / 2) := rfl

/-- Step recurrence of `Real.orderFivePairSeq` at `n + 1`. -/
theorem orderFivePairSeq_succ (n : ℕ) :
    orderFivePairSeq (n + 1) =
      let bPrev := (orderFivePairSeq n).2
      let aNext := (-(1 + 3 * bPrev) - Real.sqrt (5 * bPrev ^ 2 + 2 * bPrev + 1)) / 2
      (aNext, (-(1 + 3 * aNext) + Real.sqrt (5 * aNext ^ 2 + 2 * aNext + 1)) / 2) := rfl

/-- Definitional expansion of `Real.orderFiveA`. -/
theorem orderFiveA_def (n : ℕ) : orderFiveA n = (orderFivePairSeq n).1 := rfl

/-- Definitional expansion of `Real.orderFiveB`. -/
theorem orderFiveB_def (n : ℕ) : orderFiveB n = (orderFivePairSeq n).2 := rfl

/-- Initial value `orderFiveA 0 = 0`. -/
@[simp]
theorem orderFiveA_zero : orderFiveA 0 = 0 := rfl

/-- Explicit `Real.sqrt` formula for `orderFiveB n` in terms of `orderFiveA n`. -/
theorem orderFiveB_eq (n : ℕ) :
    orderFiveB n =
      (-(1 + 3 * orderFiveA n) + Real.sqrt (5 * orderFiveA n ^ 2 + 2 * orderFiveA n + 1)) / 2 := by
  cases n <;> rfl

/-- Explicit `Real.sqrt` step formula for `orderFiveA (n + 1)` in terms of `orderFiveB n`. -/
theorem orderFiveA_succ (n : ℕ) :
    orderFiveA (n + 1) =
      (-(1 + 3 * orderFiveB n) - Real.sqrt (5 * orderFiveB n ^ 2 + 2 * orderFiveB n + 1)) / 2 :=
  rfl

/-- Explicit `Real.sqrt` formula for `orderFiveB (n + 1)` in terms of `orderFiveA (n + 1)`. -/
theorem orderFiveB_succ (n : ℕ) :
    orderFiveB (n + 1) =
      (-(1 + 3 * orderFiveA (n + 1)) +
        Real.sqrt (5 * orderFiveA (n + 1) ^ 2 + 2 * orderFiveA (n + 1) + 1)) / 2 := rfl

private lemma orderFive_disc_pos (x : ℝ) : 0 < 5 * x ^ 2 + 2 * x + 1 := by
  nlinarith [sq_nonneg (5 * x + 1)]

private lemma orderFive_three_mul_sqrt_gt (x : ℝ) :
    |5 * x + 1| < 3 * Real.sqrt (5 * x ^ 2 + 2 * x + 1) := by
  have hsq : |5 * x + 1| ^ 2 < (3 * Real.sqrt (5 * x ^ 2 + 2 * x + 1)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (orderFive_disc_pos x).le]
    nlinarith [sq_nonneg (2 * x + 1)]
  exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp hsq

private lemma orderFive_quad_of_b {a b : ℝ}
    (hb : b = (-(1 + 3 * a) + Real.sqrt (5 * a ^ 2 + 2 * a + 1)) / 2) :
    a ^ 2 + b ^ 2 + a + b + 3 * a * b = 0 := by
  have hsq : Real.sqrt (5 * a ^ 2 + 2 * a + 1) ^ 2 = 5 * a ^ 2 + 2 * a + 1 :=
    Real.sq_sqrt (orderFive_disc_pos a).le
  have hlin : (2 * b + 1 + 3 * a) ^ 2 = Real.sqrt (5 * a ^ 2 + 2 * a + 1) ^ 2 := by
    rw [hb]; ring
  rw [hsq] at hlin
  linarith

private lemma orderFive_quad_of_a {a b : ℝ}
    (ha : a = (-(1 + 3 * b) - Real.sqrt (5 * b ^ 2 + 2 * b + 1)) / 2) :
    a ^ 2 + b ^ 2 + a + b + 3 * a * b = 0 := by
  have hsq : Real.sqrt (5 * b ^ 2 + 2 * b + 1) ^ 2 = 5 * b ^ 2 + 2 * b + 1 :=
    Real.sq_sqrt (orderFive_disc_pos b).le
  have hlin : (2 * a + 1 + 3 * b) ^ 2 = Real.sqrt (5 * b ^ 2 + 2 * b + 1) ^ 2 := by
    rw [ha]; ring
  rw [hsq] at hlin
  linarith

/-- For every `n : ℕ`, `(orderFiveA n, orderFiveB n)` satisfies
`a ^ 2 + b ^ 2 + a + b + 3 * a * b = 0`. -/
theorem orderFivePairSeq_eq_zero_quad (n : ℕ) :
    orderFiveA n ^ 2 + orderFiveB n ^ 2 + orderFiveA n + orderFiveB n +
      3 * orderFiveA n * orderFiveB n = 0 :=
  orderFive_quad_of_b (orderFiveB_eq n)

/-- Strict step decrease: `orderFiveA (n + 1) < orderFiveA n` for every `n : ℕ`. -/
theorem orderFiveA_succ_lt (n : ℕ) : orderFiveA (n + 1) < orderFiveA n := by
  have hbd := orderFive_three_mul_sqrt_gt (orderFiveA n)
  have hle : 5 * orderFiveA n + 1 ≤ |5 * orderFiveA n + 1| := le_abs_self _
  have h1 : -(1 + 3 * orderFiveB n) / 2 < orderFiveA n := by
    rw [orderFiveB_eq n]
    linarith
  have hsqrt : 0 < Real.sqrt (5 * orderFiveB n ^ 2 + 2 * orderFiveB n + 1) :=
    Real.sqrt_pos.mpr (orderFive_disc_pos (orderFiveB n))
  rw [orderFiveA_succ n]
  linarith

/-- Strict step increase: `orderFiveB n < orderFiveB (n + 1)` for every `n : ℕ`. -/
theorem orderFiveB_lt_succ (n : ℕ) : orderFiveB n < orderFiveB (n + 1) := by
  have hbd := orderFive_three_mul_sqrt_gt (orderFiveB n)
  have hle : -(5 * orderFiveB n + 1) ≤ |5 * orderFiveB n + 1| := neg_le_abs _
  have h1 : orderFiveB n < -(1 + 3 * orderFiveA (n + 1)) / 2 := by
    rw [orderFiveA_succ n]
    linarith
  have hsqrt : 0 < Real.sqrt (5 * orderFiveA (n + 1) ^ 2 + 2 * orderFiveA (n + 1) + 1) :=
    Real.sqrt_pos.mpr (orderFive_disc_pos (orderFiveA (n + 1)))
  rw [orderFiveB_succ n]
  linarith

/-- Vieta linear step relation for `orderFiveA (n + 1)`. -/
theorem orderFiveA_succ_eq_sub (n : ℕ) :
    orderFiveA (n + 1) = -1 - 3 * orderFiveB n - orderFiveA n := by
  have hq1 := orderFivePairSeq_eq_zero_quad n
  have hq2 := orderFive_quad_of_a (orderFiveA_succ n)
  have hprod : (orderFiveA n - orderFiveA (n + 1)) *
      (orderFiveA n + orderFiveA (n + 1) + 1 + 3 * orderFiveB n) = 0 := by
    linarith
  have hne : orderFiveA n - orderFiveA (n + 1) ≠ 0 :=
    sub_ne_zero.mpr (orderFiveA_succ_lt n).ne'
  have hsum := (mul_eq_zero.mp hprod).resolve_left hne
  linarith

/-- Vieta linear step relation for `orderFiveB (n + 1)`. -/
theorem orderFiveB_succ_eq_sub (n : ℕ) :
    orderFiveB (n + 1) = -1 - 3 * orderFiveA (n + 1) - orderFiveB n := by
  have hq1 := orderFive_quad_of_a (orderFiveA_succ n)
  have hq2 := orderFivePairSeq_eq_zero_quad (n + 1)
  have hprod : (orderFiveB (n + 1) - orderFiveB n) *
      (orderFiveB (n + 1) + orderFiveB n + 1 + 3 * orderFiveA (n + 1)) = 0 := by
    linarith
  have hne : orderFiveB (n + 1) - orderFiveB n ≠ 0 :=
    sub_ne_zero.mpr (orderFiveB_lt_succ n).ne'
  have hsum := (mul_eq_zero.mp hprod).resolve_left hne
  linarith

/-- Concrete value `orderFiveB 0 = 0`. -/
@[simp]
theorem orderFiveB_zero : orderFiveB 0 = 0 := by
  rw [orderFiveB_eq 0, orderFiveA_zero]
  norm_num

/-- Concrete pair value at `n = 0`: `orderFivePairSeq 0 = (0, 0)`. -/
theorem orderFivePairSeq_zero_eq : orderFivePairSeq 0 = (0, 0) :=
  Prod.ext orderFiveA_zero orderFiveB_zero

/-- Concrete pair value at `n = 1`: `orderFivePairSeq 1 = (-1, 2)`. -/
theorem orderFivePairSeq_one_eq : orderFivePairSeq 1 = (-1, 2) := by
  have ha1 : orderFiveA 1 = -1 := by
    rw [orderFiveA_succ_eq_sub 0, orderFiveA_zero, orderFiveB_zero]; norm_num
  have hb1 : orderFiveB 1 = 2 := by
    rw [orderFiveB_succ_eq_sub 0, ha1, orderFiveB_zero]; norm_num
  exact Prod.ext ha1 hb1

/-- Concrete pair value at `n = 2`: `orderFivePairSeq 2 = (-6, 15)`. -/
theorem orderFivePairSeq_two_eq : orderFivePairSeq 2 = (-6, 15) := by
  have ha1 : orderFiveA 1 = -1 := congrArg Prod.fst orderFivePairSeq_one_eq
  have hb1 : orderFiveB 1 = 2 := congrArg Prod.snd orderFivePairSeq_one_eq
  have ha2 : orderFiveA 2 = -6 := by
    rw [orderFiveA_succ_eq_sub 1, ha1, hb1]; norm_num
  have hb2 : orderFiveB 2 = 15 := by
    rw [orderFiveB_succ_eq_sub 1, ha2, hb1]; norm_num
  exact Prod.ext ha2 hb2

/-- Every pair `(orderFiveA n, orderFiveB n)` consists of integers. -/
theorem exists_int_orderFivePairSeq (n : ℕ) :
    ∃ a b : ℤ, orderFiveA n = a ∧ orderFiveB n = b := by
  induction n with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb⟩ := ih
    refine ⟨-1 - 3 * b - a, -1 - 3 * (-1 - 3 * b - a) - b, ?_, ?_⟩
    · rw [orderFiveA_succ_eq_sub, ha, hb]
      push_cast
      ring
    · rw [orderFiveB_succ_eq_sub, orderFiveA_succ_eq_sub, ha, hb]
      push_cast
      ring

/-- `Real.orderFiveA` is strictly antitone on `ℕ`. -/
theorem strictAnti_orderFiveA : StrictAnti orderFiveA :=
  strictAnti_nat_of_succ_lt orderFiveA_succ_lt

/-- `Real.orderFiveB` is strictly monotone on `ℕ`. -/
theorem strictMono_orderFiveB : StrictMono orderFiveB :=
  strictMono_nat_of_lt_succ orderFiveB_lt_succ

/-- For every `n : ℕ`, `orderFiveA n ≤ 0`. -/
theorem orderFiveA_nonpos (n : ℕ) : orderFiveA n ≤ 0 := by
  simpa using strictAnti_orderFiveA.antitone (Nat.zero_le n)

/-- For every `n : ℕ`, `0 ≤ orderFiveB n`. -/
theorem orderFiveB_nonneg (n : ℕ) : 0 ≤ orderFiveB n := by
  simpa using strictMono_orderFiveB.monotone (Nat.zero_le n)

end VietaJumpingSequence

section SalemVerificationAndProposition4

private lemma exists_root_Ioo_of_neg_pos {p : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hu : p.eval u < 0) (hv : 0 < p.eval v) :
    ∃ r ∈ Set.Ioo u v, p.eval r = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Ioo (p.eval u) (p.eval v) := ⟨hu, hv⟩
  exact intermediate_value_Ioo huv.le p.continuous.continuousOn hmem

private lemma exists_root_Ioo_of_pos_neg {p : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hu : 0 < p.eval u) (hv : p.eval v < 0) :
    ∃ r ∈ Set.Ioo u v, p.eval r = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Ioo (p.eval v) (p.eval u) := ⟨hv, hu⟩
  exact intermediate_value_Ioo' huv.le p.continuous.continuousOn hmem

private lemma eval_map_real_eq {p : ℤ[X]} (x : ℝ) :
    (p.map (Int.castRingHom ℝ)).eval x = aeval x p := by
  rw [eval_map, aeval_def]
  congr 1

private lemma eval_map_real_intCast (p : ℤ[X]) (k : ℤ) :
    (p.map (Int.castRingHom ℝ)).eval (k : ℝ) = ((p.eval k : ℤ) : ℝ) := by
  rw [eval_map]
  exact (Polynomial.hom_eval₂ p (RingHom.id ℤ) (Int.castRingHom ℝ) k).symm

/-- For `2 ≤ n`, the cubic trace polynomial `orderFiveCubicTrace a_n b_n` has roots in `(0, 1)`,
`(1, 2)`, and `(2, ∞)`. -/
theorem exists_roots_orderFiveCubicTrace_of_ge_two {n : ℕ} (hn : 2 ≤ n) {a b : ℤ}
    (ha : (a : ℝ) = orderFiveA n) (hb : (b : ℝ) = orderFiveB n) :
    let P := Polynomial.orderFiveCubicTrace a b
    (∃ r₁ ∈ Set.Ioo (0 : ℝ) 1, aeval r₁ P = 0) ∧
      (∃ r₂ ∈ Set.Ioo (1 : ℝ) 2, aeval r₂ P = 0) ∧
      (∃ r₃ : ℝ, 2 < r₃ ∧ aeval r₃ P = 0) := by
  intro P
  set Pr : ℝ[X] := P.map (Int.castRingHom ℝ)
  have ha_le : (a : ℝ) ≤ -6 := by
    have h2 : orderFiveA 2 = -6 := congrArg Prod.fst orderFivePairSeq_two_eq
    exact ha ▸ (strictAnti_orderFiveA.antitone hn).trans h2.le
  have hb_nn : 0 ≤ (b : ℝ) := hb ▸ orderFiveB_nonneg n
  have hb_eq : (b : ℝ) =
      (-(1 + 3 * (a : ℝ)) + Real.sqrt (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ) + 1)) / 2 := by
    rw [ha, hb]; exact orderFiveB_eq n
  have hsq : Real.sqrt (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ) + 1) ^ 2 =
      5 * (a : ℝ) ^ 2 + 2 * (a : ℝ) + 1 :=
    Real.sq_sqrt (orderFive_disc_pos (a : ℝ)).le
  have hP0 : Pr.eval 0 < 0 := by
    have he0 : Pr.eval 0 = 1 - 2 * (b : ℝ) - 4 * (a : ℝ) := by
      have hz := eval_map_real_intCast P 0
      rw [Int.cast_zero, Polynomial.eval_zero_orderFiveCubicTrace] at hz
      push_cast at hz
      exact hz
    have hsqrt_gt : 2 - (a : ℝ) < Real.sqrt (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ) + 1) := by
      have hsq_lt : (2 - (a : ℝ)) ^ 2 < Real.sqrt (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ) + 1) ^ 2 := by
        rw [hsq]; nlinarith
      exact (sq_lt_sq₀ (by linarith) (Real.sqrt_nonneg _)).mp hsq_lt
    rw [he0, hb_eq]
    linarith
  have hP1 : 0 < Pr.eval 1 := by
    have he1 : Pr.eval 1 = -2 - 3 * (a : ℝ) - (b : ℝ) := by
      have hz := eval_map_real_intCast P 1
      rw [Int.cast_one, Polynomial.eval_one_orderFiveCubicTrace] at hz
      push_cast at hz
      exact hz
    have hsqrt_lt : Real.sqrt (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ) + 1) < 3 * (-(a : ℝ) - 1) := by
      have hsq_lt : Real.sqrt (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ) + 1) ^ 2 <
          (3 * (-(a : ℝ) - 1)) ^ 2 := by
        rw [hsq]; nlinarith
      exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp hsq_lt
    rw [he1, hb_eq]
    linarith
  have hP2 : Pr.eval 2 < 0 := by
    have he2 : Pr.eval 2 = -1 := by
      have hz := eval_map_real_intCast P 2
      rw [Int.cast_ofNat, Polynomial.eval_two_orderFiveCubicTrace] at hz
      push_cast at hz
      exact hz
    linarith
  set M : ℝ := 3 - (a : ℝ) + (b : ℝ)
  have h2M : 2 < M := by dsimp [M]; linarith
  have hPM : 0 < Pr.eval M := by
    have hfac : P = (X - 2) * (X ^ 2 + C (a + 1) * X + C (2 * a + b - 1)) - 1 := by
      rw [show P = Polynomial.orderFiveCubicTrace a b from rfl, Polynomial.orderFiveCubicTrace_def]
      simp only [C_add, C_sub, C_mul, C_1, C_ofNat]
      ring
    have heM : Pr.eval M =
        (M - 2) * (M * (M + ((a : ℝ) + 1)) + (2 * (a : ℝ) + (b : ℝ) - 1)) - 1 := by
      rw [eval_map_real_eq, hfac]
      simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_C, map_ofNat, map_one]
      simp only [eq_intCast]
      ring
    rw [heM]
    have hM0 : 0 ≤ M := by dsimp [M]; linarith
    have hM1 : 7 ≤ M - 2 := by dsimp [M]; linarith
    have hM2 : 4 ≤ M + ((a : ℝ) + 1) := by dsimp [M]; linarith
    have hM3 : 4 * M + (2 * (a : ℝ) + (b : ℝ) - 1) ≤
        M * (M + ((a : ℝ) + 1)) + (2 * (a : ℝ) + (b : ℝ) - 1) := by nlinarith
    have hM4 : 23 ≤ M * (M + ((a : ℝ) + 1)) + (2 * (a : ℝ) + (b : ℝ) - 1) := by
      dsimp [M] at hM3 ⊢; linarith
    nlinarith
  obtain ⟨r₁, hr₁_mem, hr₁_eval⟩ := exists_root_Ioo_of_neg_pos zero_lt_one hP0 hP1
  obtain ⟨r₂, hr₂_mem, hr₂_eval⟩ := exists_root_Ioo_of_pos_neg one_lt_two hP1 hP2
  obtain ⟨r₃, hr₃_mem, hr₃_eval⟩ := exists_root_Ioo_of_neg_pos h2M hP2 hPM
  simp only [Pr, eval_map_real_eq] at hr₁_eval hr₂_eval hr₃_eval
  exact ⟨⟨r₁, hr₁_mem, hr₁_eval⟩, ⟨r₂, hr₂_mem, hr₂_eval⟩, ⟨r₃, hr₃_mem.1, hr₃_eval⟩⟩

private lemma exists_roots_orderFiveCubicTrace_of_int_signs {a b : ℤ}
    (hm2 : (Polynomial.orderFiveCubicTrace a b).eval (-2) < 0)
    (h0 : 0 < (Polynomial.orderFiveCubicTrace a b).eval 0)
    (h1 : (Polynomial.orderFiveCubicTrace a b).eval 1 < 0)
    (h2 : (Polynomial.orderFiveCubicTrace a b).eval 2 < 0)
    (h3 : 0 < (Polynomial.orderFiveCubicTrace a b).eval 3) :
    let P := Polynomial.orderFiveCubicTrace a b
    ∃ r₁ r₂ r₃ : ℝ, r₁ ∈ Set.Ioo (-2 : ℝ) 2 ∧ r₂ ∈ Set.Ioo (-2 : ℝ) 2 ∧ r₁ < r₂ ∧ 2 < r₃ ∧
      aeval r₁ P = 0 ∧ aeval r₂ P = 0 ∧ aeval r₃ P = 0 := by
  set P := Polynomial.orderFiveCubicTrace a b
  set Pr : ℝ[X] := P.map (Int.castRingHom ℝ)
  have hPm2 : Pr.eval (-2) < 0 := by
    have hz := eval_map_real_intCast P (-2); push_cast at hz; rw [hz]; exact_mod_cast hm2
  have hP0 : 0 < Pr.eval 0 := by
    have hz := eval_map_real_intCast P 0; push_cast at hz; rw [hz]; exact_mod_cast h0
  have hP1 : Pr.eval 1 < 0 := by
    have hz := eval_map_real_intCast P 1; push_cast at hz; rw [hz]; exact_mod_cast h1
  have hP2 : Pr.eval 2 < 0 := by
    have hz := eval_map_real_intCast P 2; push_cast at hz; rw [hz]; exact_mod_cast h2
  have hP3 : 0 < Pr.eval 3 := by
    have hz := eval_map_real_intCast P 3; push_cast at hz; rw [hz]; exact_mod_cast h3
  obtain ⟨r₁, hr₁, he₁⟩ := exists_root_Ioo_of_neg_pos (by norm_num : (-2 : ℝ) < 0) hPm2 hP0
  obtain ⟨r₂, hr₂, he₂⟩ := exists_root_Ioo_of_pos_neg zero_lt_one hP0 hP1
  obtain ⟨r₃, hr₃, he₃⟩ := exists_root_Ioo_of_neg_pos (by norm_num : (2 : ℝ) < 3) hP2 hP3
  simp only [Pr, eval_map_real_eq] at he₁ he₂ he₃
  exact ⟨r₁, r₂, r₃, ⟨hr₁.1, by linarith [hr₁.2]⟩, ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩,
    hr₁.2.trans hr₂.1, hr₃.1, he₁, he₂, he₃⟩

private lemma pair_eq_zero_of_zero {a b : ℤ} (ha : (a : ℝ) = orderFiveA 0)
    (hb : (b : ℝ) = orderFiveB 0) : a = 0 ∧ b = 0 := by
  have ha0 : (a : ℝ) = (0 : ℤ) := by simpa [orderFiveA_zero] using ha
  have hb0 : (b : ℝ) = (0 : ℤ) := by simpa [orderFiveB_zero] using hb
  exact ⟨Int.cast_injective ha0, Int.cast_injective hb0⟩

private lemma pair_eq_one_of_one {a b : ℤ} (ha : (a : ℝ) = orderFiveA 1)
    (hb : (b : ℝ) = orderFiveB 1) : a = -1 ∧ b = 2 := by
  have ha1' : orderFiveA 1 = -1 := congrArg Prod.fst orderFivePairSeq_one_eq
  have hb1' : orderFiveB 1 = 2 := congrArg Prod.snd orderFivePairSeq_one_eq
  have ha1 : (a : ℝ) = ((-1 : ℤ) : ℝ) := by rw [ha, ha1']; norm_num
  have hb1 : (b : ℝ) = ((2 : ℤ) : ℝ) := by rw [hb, hb1']; norm_num
  exact ⟨Int.cast_injective ha1, Int.cast_injective hb1⟩

/-- For every `n : ℕ`, the cubic trace polynomial `Polynomial.orderFiveCubicTrace a_n b_n` has
two distinct real roots in `(-2, 2)` and one real root greater than `2`. -/
theorem exists_roots_orderFiveCubicTrace (n : ℕ) {a b : ℤ}
    (ha : (a : ℝ) = orderFiveA n) (hb : (b : ℝ) = orderFiveB n) :
    let P := Polynomial.orderFiveCubicTrace a b
    ∃ r₁ r₂ r₃ : ℝ, r₁ ∈ Set.Ioo (-2 : ℝ) 2 ∧ r₂ ∈ Set.Ioo (-2 : ℝ) 2 ∧ r₁ < r₂ ∧ 2 < r₃ ∧
      aeval r₁ P = 0 ∧ aeval r₂ P = 0 ∧ aeval r₃ P = 0 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · obtain rfl : n = 0 := by omega
    obtain ⟨rfl, rfl⟩ := pair_eq_zero_of_zero ha hb
    refine exists_roots_orderFiveCubicTrace_of_int_signs ?_ ?_ ?_ ?_ ?_ <;>
      · rw [Polynomial.orderFiveCubicTrace_def]; norm_num
  · obtain ⟨rfl, rfl⟩ := pair_eq_one_of_one ha hb
    refine exists_roots_orderFiveCubicTrace_of_int_signs ?_ ?_ ?_ ?_ ?_ <;>
      · rw [Polynomial.orderFiveCubicTrace_def]; norm_num
  · obtain ⟨⟨r₁, hr₁, he₁⟩, ⟨r₂, hr₂, he₂⟩, ⟨r₃, hr₃, he₃⟩⟩ :=
      exists_roots_orderFiveCubicTrace_of_ge_two hn1 ha hb
    exact ⟨r₁, r₂, r₃, ⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩,
      ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩, hr₁.2.trans hr₂.1, hr₃, he₁, he₂, he₃⟩

private lemma splits_and_root_mem_of_three_roots {a b : ℤ} {r₁ r₂ r₃ : ℝ}
    (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (he₁ : aeval r₁ (Polynomial.orderFiveCubicTrace a b) = 0)
    (he₂ : aeval r₂ (Polynomial.orderFiveCubicTrace a b) = 0)
    (he₃ : aeval r₃ (Polynomial.orderFiveCubicTrace a b) = 0) :
    let P := Polynomial.orderFiveCubicTrace a b
    (P.map (Int.castRingHom ℝ)).Splits ∧
      ∀ w : ℝ, aeval w P = 0 → w = r₁ ∨ w = r₂ ∨ w = r₃ := by
  classical
  intro P
  set Pr : ℝ[X] := P.map (Int.castRingHom ℝ)
  have hPr_mon : Pr.Monic := (Polynomial.monic_orderFiveCubicTrace a b).map _
  have hPr_deg : Pr.natDegree = 3 := by
    rw [(Polynomial.monic_orderFiveCubicTrace a b).natDegree_map (Int.castRingHom ℝ),
      Polynomial.natDegree_orderFiveCubicTrace]
  have hne12 : r₁ ≠ r₂ := h12.ne
  have hne13 : r₁ ≠ r₃ := (h12.trans h23).ne
  have hne23 : r₂ ≠ r₃ := h23.ne
  let s : Finset ℝ := {r₁, r₂, r₃}
  have hs_card : s.card = Pr.natDegree := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton, hPr_deg]
  have hs_roots : ∀ x ∈ s, Pr.IsRoot x := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Polynomial.IsRoot.def, eval_map_real_eq]
    rcases hx with rfl | rfl | rfl <;> assumption
  obtain ⟨hsp, _, hcls⟩ :=
    Polynomial.splits_real_and_separable_of_card_roots hPr_mon.ne_zero hs_roots hs_card
  refine ⟨hsp, fun w hw ↦ ?_⟩
  have hwc : aeval (w : ℂ) Pr = 0 := by
    have hw_r : aeval w Pr = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      change (Pr.map (RingHom.id ℝ)).eval w = 0
      rw [Polynomial.map_id, eval_map_real_eq]
      exact hw
    change aeval (algebraMap ℝ ℂ w) Pr = 0
    rw [aeval_algebraMap_apply ℂ w Pr, hw_r, map_zero]
  obtain ⟨x, hx, hxw⟩ := hcls (w : ℂ) hwc
  obtain rfl : x = w := Complex.ofReal_injective hxw
  simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
  exact hx

/-- For every `n : ℕ`, `(Polynomial.orderFiveCubicTrace a_n b_n).map (Int.castRingHom ℝ)` splits
over `ℝ`. -/
theorem splits_map_real_orderFiveCubicTrace (n : ℕ) {a b : ℤ}
    (ha : (a : ℝ) = orderFiveA n) (hb : (b : ℝ) = orderFiveB n) :
    ((Polynomial.orderFiveCubicTrace a b).map (Int.castRingHom ℝ)).Splits := by
  obtain ⟨r₁, r₂, r₃, _, hr₂, h12, h23, he₁, he₂, he₃⟩ :=
    exists_roots_orderFiveCubicTrace n ha hb
  exact (splits_and_root_mem_of_three_roots h12 (hr₂.2.trans h23) he₁ he₂ he₃).1

/-- For every `n : ℕ`, `(Polynomial.orderFiveCubicTrace a_n b_n).map (Int.castRingHom ℚ)` is
irreducible over `ℚ`. -/
theorem irreducible_map_rat_orderFiveCubicTrace (n : ℕ) {a b : ℤ}
    (ha : (a : ℝ) = orderFiveA n) (hb : (b : ℝ) = orderFiveB n) :
    Irreducible ((Polynomial.orderFiveCubicTrace a b).map (Int.castRingHom ℚ)) := by
  set P := Polynomial.orderFiveCubicTrace a b
  have hP_mon : P.Monic := Polynomial.monic_orderFiveCubicTrace a b
  have hP_deg : P.natDegree = 3 := Polynomial.natDegree_orderFiveCubicTrace a b
  rw [← hP_mon.irreducible_int_iff_map_rat, hP_mon.irreducible_cubic_int_iff hP_deg]
  intro r hdvd hr_eval
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · obtain rfl : n = 0 := by omega
    obtain ⟨rfl, rfl⟩ := pair_eq_zero_of_zero ha hb
    have hc0 : P.coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, Polynomial.eval_zero_orderFiveCubicTrace]; norm_num
    rw [hc0] at hdvd
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with rfl | rfl <;>
      · simp only [P, Polynomial.orderFiveCubicTrace_def, eval_sub, eval_add, eval_mul, eval_pow,
          eval_X, eval_one, eval_ofNat, eval_C] at hr_eval
        norm_num at hr_eval
  · obtain ⟨rfl, rfl⟩ := pair_eq_one_of_one ha hb
    have hc0 : P.coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, Polynomial.eval_zero_orderFiveCubicTrace]; norm_num
    rw [hc0] at hdvd
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with rfl | rfl <;>
      · simp only [P, Polynomial.orderFiveCubicTrace_def, eval_sub, eval_add, eval_mul, eval_pow,
          eval_X, eval_one, eval_ofNat, eval_C] at hr_eval
        norm_num at hr_eval
  · obtain ⟨⟨r₁, hr₁, he₁⟩, ⟨r₂, hr₂, he₂⟩, ⟨r₃, hr₃, he₃⟩⟩ :=
      exists_roots_orderFiveCubicTrace_of_ge_two hn1 ha hb
    have hcls := (splits_and_root_mem_of_three_roots (hr₁.2.trans hr₂.1) (hr₂.2.trans hr₃)
      he₁ he₂ he₃).2
    have hr_aeval : aeval (r : ℝ) P = 0 := by
      rw [← eval_map_real_eq, eval_map_real_intCast, hr_eval, Int.cast_zero]
    have hr_eq : (r : ℝ) = r₃ := by
      rcases hcls (r : ℝ) hr_aeval with h | h | h
      · have hmem : (0 : ℝ) < r ∧ (r : ℝ) < 1 := h ▸ hr₁
        have hlt : (0 : ℤ) < r ∧ r < 1 := by exact_mod_cast hmem
        omega
      · have hmem : (1 : ℝ) < r ∧ (r : ℝ) < 2 := h ▸ hr₂
        have hlt : (1 : ℤ) < r ∧ r < 2 := by exact_mod_cast hmem
        omega
      · exact h
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hr_eval
    have hQ_mon : Q.Monic := (monic_X_sub_C r).of_mul_monic_left (hPQ ▸ hP_mon)
    have hQ_deg : Q.natDegree = 2 := by
      have hd := hP_deg
      rw [hPQ, (monic_X_sub_C r).natDegree_mul hQ_mon, natDegree_X_sub_C] at hd
      omega
    set Pr : ℝ[X] := P.map (Int.castRingHom ℝ)
    set Qr : ℝ[X] := Q.map (Int.castRingHom ℝ)
    have hQr_mon : Qr.Monic := hQ_mon.map _
    have hQr_deg : Qr.natDegree = 2 := by
      rw [hQ_mon.natDegree_map (Int.castRingHom ℝ), hQ_deg]
    have hPr_fac : Pr = (X - C (r : ℝ)) * Qr := by
      simp only [Pr, Qr, hPQ, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
      rfl
    have hQr1 : Qr.eval r₁ = 0 := by
      have he : Pr.eval r₁ = 0 := by rwa [eval_map_real_eq]
      rw [hPr_fac, eval_mul, eval_sub, eval_X, eval_C] at he
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by linarith [hr₁.2, hr₃, hr_eq]))
    have hQr2 : Qr.eval r₂ = 0 := by
      have he : Pr.eval r₂ = 0 := by rwa [eval_map_real_eq]
      rw [hPr_fac, eval_mul, eval_sub, eval_X, eval_C] at he
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by linarith [hr₂.2, hr₃, hr_eq]))
    have hcop : IsCoprime (X - C r₁) (X - C r₂) := by
      have hne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr (hr₁.2.trans hr₂.1).ne
      refine ⟨-C (r₁ - r₂)⁻¹, C (r₁ - r₂)⁻¹, ?_⟩
      calc -C (r₁ - r₂)⁻¹ * (X - C r₁) + C (r₁ - r₂)⁻¹ * (X - C r₂)
          = C ((r₁ - r₂)⁻¹ * (r₁ - r₂)) := by rw [C_mul, C_sub]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hne, C_1]
    have hdvd_Qr : (X - C r₁) * (X - C r₂) ∣ Qr :=
      hcop.mul_dvd (dvd_iff_isRoot.mpr hQr1) (dvd_iff_isRoot.mpr hQr2)
    have hlin_mon : ((X - C r₁) * (X - C r₂)).Monic :=
      (monic_X_sub_C r₁).mul (monic_X_sub_C r₂)
    have hlin_deg : ((X - C r₁) * (X - C r₂)).natDegree = 2 := by
      rw [(monic_X_sub_C r₁).natDegree_mul (monic_X_sub_C r₂), natDegree_X_sub_C,
        natDegree_X_sub_C]
    have hQr_eq : Qr = (X - C r₁) * (X - C r₂) :=
      eq_of_monic_of_dvd_of_natDegree_le hlin_mon hQr_mon hdvd_Qr
        (hQr_deg.trans hlin_deg.symm).le
    have hev1 : ((Q.eval 1 : ℤ) : ℝ) = (1 - r₁) * (1 - r₂) := by
      have hz := eval_map_real_intCast Q 1
      rw [Int.cast_one] at hz
      rw [← hz]
      change Qr.eval 1 = (1 - r₁) * (1 - r₂)
      rw [hQr_eq, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C]
    have hlt1 : (-1 : ℝ) < (1 - r₁) * (1 - r₂) ∧ (1 - r₁) * (1 - r₂) < 0 :=
      ⟨by nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2], by nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]⟩
    have hZ : (-1 : ℤ) < Q.eval 1 ∧ Q.eval 1 < 0 := by exact_mod_cast (hev1 ▸ hlt1)
    omega

/-- For every `n : ℕ`, the cubic trace polynomial `Polynomial.orderFiveCubicTrace a_n b_n` is the
trace polynomial of a unique Salem number `α : ℝ`. -/
theorem existsUnique_isSalem_orderFiveCubicTrace (n : ℕ) {a b : ℤ}
    (ha : (a : ℝ) = orderFiveA n) (hb : (b : ℝ) = orderFiveB n) :
    ∃! α : ℝ, α.IsSalem ∧ salemTracePoly α = Polynomial.orderFiveCubicTrace a b := by
  obtain ⟨r₁, r₂, r₃, hr₁, hr₂, h12, h23, he₁, he₂, he₃⟩ :=
    exists_roots_orderFiveCubicTrace n ha hb
  obtain ⟨hsp, hcls⟩ := splits_and_root_mem_of_three_roots h12 (hr₂.2.trans h23) he₁ he₂ he₃
  refine existsUnique_isSalem_of_tracePoly (Polynomial.monic_orderFiveCubicTrace a b)
    (by rw [Polynomial.natDegree_orderFiveCubicTrace]; decide)
    (irreducible_map_rat_orderFiveCubicTrace n ha hb) hsp h23 he₃ fun w hw_ne hw_eval ↦ ?_
  rcases hcls w hw_eval with rfl | rfl | rfl
  · exact hr₁
  · exact hr₂
  · exact (hw_ne rfl).elim

/-- For every `n : ℕ`, there exists a degree-`6` Salem number `α` with `IsAlgebraicUnit (α ^ 5 - 1)`
and `salemTracePoly α = Polynomial.orderFiveCubicTrace a_n b_n`. -/
theorem isSalem_deg_six_pow_five_sub_one_unit_of_orderFivePairSeq (n : ℕ) {a b : ℤ}
    (ha : (a : ℝ) = orderFiveA n) (hb : (b : ℝ) = orderFiveB n) :
    ∃ α : ℝ, α.IsSalem ∧ (minpoly ℤ α).natDegree = 6 ∧ IsAlgebraicUnit (α ^ 5 - 1) ∧
      salemTracePoly α = Polynomial.orderFiveCubicTrace a b := by
  obtain ⟨α, ⟨hα, hT⟩, _⟩ := existsUnique_isSalem_orderFiveCubicTrace n ha hb
  have hdeg : (minpoly ℤ α).natDegree = 6 := by
    rw [(hα.spec_of_salemTracePoly_eq hT).2.2.1, Polynomial.natDegree_orderFiveCubicTrace]
  have hquad : a ^ 2 + b ^ 2 + a + b + 3 * a * b = 0 := by
    have hq := orderFivePairSeq_eq_zero_quad n
    rw [← ha, ← hb] at hq
    exact_mod_cast hq
  exact ⟨α, hα, hdeg,
    IsSalem.isAlgebraicUnit_pow_five_sub_one_of_orderFiveCubicTrace hα hT hquad, hT⟩

/-- There exist infinitely many degree-`6` Salem numbers `α` such that `α ^ 5 - 1` is an
algebraic unit. -/
theorem infinite_salem_deg_six_pow_five_sub_one_unit :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 6 ∧
      IsAlgebraicUnit (α ^ 5 - 1)} := by
  classical
  let aInt : ℕ → ℤ := fun n ↦ Classical.choose (exists_int_orderFivePairSeq n)
  let bInt : ℕ → ℤ := fun n ↦
    Classical.choose (Classical.choose_spec (exists_int_orderFivePairSeq n))
  have ha_spec : ∀ n : ℕ, ((aInt n : ℤ) : ℝ) = orderFiveA n := fun n ↦
    (Classical.choose_spec (Classical.choose_spec (exists_int_orderFivePairSeq n))).1.symm
  have hb_spec : ∀ n : ℕ, ((bInt n : ℤ) : ℝ) = orderFiveB n := fun n ↦
    (Classical.choose_spec (Classical.choose_spec (exists_int_orderFivePairSeq n))).2.symm
  let α : ℕ → ℝ := fun n ↦
    Classical.choose (isSalem_deg_six_pow_five_sub_one_unit_of_orderFivePairSeq n
      (ha_spec n) (hb_spec n))
  have hα_spec : ∀ n : ℕ, (α n).IsSalem ∧ (minpoly ℤ (α n)).natDegree = 6 ∧
      IsAlgebraicUnit ((α n) ^ 5 - 1) ∧
      salemTracePoly (α n) = Polynomial.orderFiveCubicTrace (aInt n) (bInt n) := fun n ↦
    Classical.choose_spec (isSalem_deg_six_pow_five_sub_one_unit_of_orderFivePairSeq n
      (ha_spec n) (hb_spec n))
  refine Set.infinite_of_injective_forall_mem (f := α) (fun m n hmn ↦ ?_) fun n ↦ ?_
  · have hT_eq : Polynomial.orderFiveCubicTrace (aInt m) (bInt m) =
        Polynomial.orderFiveCubicTrace (aInt n) (bInt n) := by
      rw [← (hα_spec m).2.2.2, ← (hα_spec n).2.2.2, hmn]
    have hc2 := congrArg (fun p : ℤ[X] ↦ p.coeff 2) hT_eq
    rw [Polynomial.coeff_two_orderFiveCubicTrace, Polynomial.coeff_two_orderFiveCubicTrace] at hc2
    have ha_eq : orderFiveA m = orderFiveA n := by
      rw [← ha_spec m, ← ha_spec n]; exact_mod_cast (by omega : aInt m = aInt n)
    exact strictAnti_orderFiveA.injective ha_eq
  · exact ⟨(hα_spec n).1, (hα_spec n).2.1, (hα_spec n).2.2.1⟩

/-- If `α` is a Salem number of degree `2 * t ≤ 6` such that `α ^ 5 - 1` is an algebraic unit,
then `t = 3`. -/
theorem eq_three_of_le_three_of_isSalem_pow_five_sub_one_unit {t : ℕ} (ht : t ≤ 3) {α : ℝ}
    (hα : α.IsSalem) (hdeg : (minpoly ℤ α).natDegree = 2 * t)
    (hu : IsAlgebraicUnit (α ^ 5 - 1)) : t = 3 := by
  have h4 := hα.four_le_natDegree_minpoly_int
  have ht_ge : 2 ≤ t := by omega
  rcases Nat.eq_or_lt_of_le ht with rfl | hlt
  · rfl
  · obtain rfl : t = 2 := by omega
    exact absurd hu (IsSalem.not_isAlgebraicUnit_pow_five_sub_one_of_deg_four hα hdeg)

/-- If `t ≤ 3` is a natural number for which there exist infinitely many Salem numbers `α` of
degree `2 * t` with `α ^ 5 - 1` an algebraic unit, then `t = 3`. -/
theorem eq_three_of_le_three_of_infinite_salem_pow_five_sub_one_unit {t : ℕ} (ht : t ≤ 3)
    (hinf : Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α ^ 5 - 1)}) : t = 3 := by
  obtain ⟨α, hα, hdeg, hu⟩ := hinf.nonempty
  exact eq_three_of_le_three_of_isSalem_pow_five_sub_one_unit ht hα hdeg hu

/-- For `t ≤ 3`, there exist infinitely many Salem numbers `α` of degree `2 * t` with
`IsAlgebraicUnit (α ^ 5 - 1)` if and only if `t = 3`. -/
theorem infinite_salem_pow_five_sub_one_unit_iff_eq_three {t : ℕ} (ht : t ≤ 3) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α ^ 5 - 1)} ↔ t = 3 :=
  ⟨eq_three_of_le_three_of_infinite_salem_pow_five_sub_one_unit ht, fun h ↦ by
    subst h; exact infinite_salem_deg_six_pow_five_sub_one_unit⟩

end SalemVerificationAndProposition4

end Real

end Papers.arxiv_2309_07723
