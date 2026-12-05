module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Siegele, Martin Pfurner, "An
   Overconstrained Vertical Darboux Mechanism", arXiv:2307.16546 (v1),
   https://arxiv.org/abs/2307.16546v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16546.Factorization.DarbouxDecomp
import Mathlib.Tactic.NoncommRing

/-!
# Repeated Right Revolute Factor `P₄` and Uniqueness

This module formalizes the Plücker-axis invariance, uniqueness, and degenerate sharpness witness
for the repeated right revolute factor `P₄` of `(X^2 + 1) * verticalDarbouxPoly b c` from
Section 3.1 of Johannes Siegele and Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism*
(`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.P4Poly_rotation_fixes_plucker_axis`
* `Papers.arxiv_2307_16546.right_square_factor_verticalDarbouxPoly_eq_P4Poly`
* `Papers.arxiv_2307_16546.exists_right_square_factor_degenerate`
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion PaperLib.Quaternion FacHelpers

/-! ### 2. Repeated right factor `P₄` and uniqueness -/

/-- Every point `x : EuclideanSpace ℝ (Fin 3)` lying on the Plücker axis `[0, 0, 1, -q₁, -q₂, 0]`
(`x 0 = q₂ ∧ x 1 = -q₁`) is fixed by `P4Poly q₁ q₂` for all `t : ℝ`. -/
theorem P4Poly_rotation_fixes_plucker_axis (q₁ q₂ : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 = q₂ ∧ x 1 = -q₁) (t : ℝ) :
    studyActAffine (evalPoly (P4Poly q₁ q₂) t) x = x := by
  have hm : IsMotionPolynomial (Polynomial.X - Polynomial.C (dqMk 0 0 0 1 0 q₁ q₂ 0)) := by
    rw [← P4Poly_def]
    exact isMotionPolynomial_P4Poly q₁ q₂
  rw [P4Poly_def]
  apply linearMotionPoly_rotation_fixes_plucker_axis hm
  · simp
  · simp [hx.2]
  · simp [hx.1]
  · simp

private lemma mul_X_sub_C_right_cancel {A : Type*} [Ring A] {P₁ P₂ : Polynomial A} (a : A)
    (h : P₁ * (Polynomial.X - Polynomial.C a) = P₂ * (Polynomial.X - Polynomial.C a)) :
    P₁ = P₂ := by
  suffices h0 : ∀ D : Polynomial A, D * (Polynomial.X - Polynomial.C a) = 0 → D = 0 by
    exact sub_eq_zero.mp (h0 (P₁ - P₂) (by rw [sub_mul, h, sub_self]))
  intro D hD
  by_contra hne
  have hlc : D.coeff D.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hgt : D.coeff (D.natDegree + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self D.natDegree)
  have hc := congrArg (fun f : Polynomial A ↦ f.coeff (D.natDegree + 1)) hD
  simp only [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
    hgt, zero_mul, sub_zero, Polynomial.coeff_zero] at hc
  exact hlc hc

private noncomputable def evalR (P : Polynomial ℍ[ℝ]) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  P.sum fun n c ↦ c * x ^ n

private lemma evalR_add (P Q : Polynomial ℍ[ℝ]) (x : ℍ[ℝ]) :
    evalR (P + Q) x = evalR P x + evalR Q x :=
  Polynomial.sum_add_index P Q _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private lemma evalR_zero (x : ℍ[ℝ]) : evalR 0 x = 0 := by
  simp [evalR]

private lemma evalR_neg (P : Polynomial ℍ[ℝ]) (x : ℍ[ℝ]) : evalR (-P) x = -evalR P x := by
  apply eq_neg_of_add_eq_zero_right
  rw [← evalR_add, add_neg_cancel, evalR_zero]

private lemma evalR_sub (P Q : Polynomial ℍ[ℝ]) (x : ℍ[ℝ]) :
    evalR (P - Q) x = evalR P x - evalR Q x := by
  rw [sub_eq_add_neg, evalR_add, evalR_neg, sub_eq_add_neg]

private lemma evalR_C_mul_X_pow (n : ℕ) (c x : ℍ[ℝ]) :
    evalR (Polynomial.C c * Polynomial.X ^ n) x = c * x ^ n := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  simp [evalR]

private lemma evalR_X (a : ℍ[ℝ]) : evalR Polynomial.X a = a := by
  simpa using evalR_C_mul_X_pow 1 (1 : ℍ[ℝ]) a

private lemma evalR_C (c a : ℍ[ℝ]) : evalR (Polynomial.C c) a = c := by
  simpa using evalR_C_mul_X_pow 0 c a

private lemma evalR_C_mul_X (c a : ℍ[ℝ]) :
    evalR (Polynomial.C c * Polynomial.X) a = c * a := by
  simpa using evalR_C_mul_X_pow 1 c a

private lemma evalR_mul_X_sq_add_one (P : Polynomial ℍ[ℝ]) (a : ℍ[ℝ]) :
    evalR (P * (Polynomial.X ^ 2 + 1)) a = evalR P a * (a ^ 2 + 1) := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB => rw [add_mul, evalR_add, evalR_add, hA, hB, add_mul]
  | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_add, mul_one, mul_assoc, ← pow_add,
        evalR_add, evalR_C_mul_X_pow, evalR_C_mul_X_pow, pow_add, mul_add, mul_one, mul_assoc]

private lemma X_pow_mul_C_comm {A : Type*} [Ring A] (n : ℕ) (a : A) :
    (Polynomial.X : Polynomial A) ^ n * Polynomial.C a =
      Polynomial.C a * (Polynomial.X : Polynomial A) ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, Polynomial.X_mul_C, ← mul_assoc, ih, mul_assoc]

private lemma evalR_mul_X_sub_C (P : Polynomial ℍ[ℝ]) (a : ℍ[ℝ]) :
    evalR (P * (Polynomial.X - Polynomial.C a)) a = 0 := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB => rw [add_mul, evalR_add, hA, hB, add_zero]
  | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_sub, mul_assoc, ← pow_succ,
        mul_assoc (Polynomial.C c) (Polynomial.X ^ n) (Polynomial.C a), X_pow_mul_C_comm,
        ← mul_assoc (Polynomial.C c) (Polynomial.C a), ← Polynomial.C_mul, evalR_sub,
        evalR_C_mul_X_pow, evalR_C_mul_X_pow, pow_succ, mul_assoc, ← pow_succ, ← pow_succ',
        sub_self]

private lemma evalR_mul_X_add_C (P : Polynomial ℍ[ℝ]) (a : ℍ[ℝ]) :
    evalR (P * (Polynomial.X + Polynomial.C a)) a = 2 • (evalR P a * a) := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB => rw [add_mul, evalR_add, evalR_add, hA, hB, add_mul, smul_add]
  | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_add, mul_assoc, ← pow_succ,
        mul_assoc (Polynomial.C c) (Polynomial.X ^ n) (Polynomial.C a), X_pow_mul_C_comm,
        ← mul_assoc (Polynomial.C c) (Polynomial.C a), ← Polynomial.C_mul, evalR_add,
        evalR_C_mul_X_pow, evalR_C_mul_X_pow, evalR_C_mul_X_pow, pow_succ, mul_assoc,
        ← pow_succ, ← pow_succ', mul_assoc c (a ^ n) a, ← pow_succ, two_smul]

private lemma quat_sq_eq_neg_one_re_eq_zero {a : ℍ[ℝ]} (ha : a ^ 2 = -1) : a.re = 0 := by
  have hre : a.re ^ 2 - a.imI ^ 2 - a.imJ ^ 2 - a.imK ^ 2 = -1 := by
    simpa [sq] using congrArg QuaternionAlgebra.re ha
  have hi : 2 * a.re * a.imI = 0 := by
    have h1 := congrArg QuaternionAlgebra.imI ha
    simp only [sq, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imI_neg,
      QuaternionAlgebra.imI_one, neg_zero] at h1
    linarith
  have hj : 2 * a.re * a.imJ = 0 := by
    have h1 := congrArg QuaternionAlgebra.imJ ha
    simp only [sq, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imJ_neg,
      QuaternionAlgebra.imJ_one, neg_zero] at h1
    linarith
  have hk : 2 * a.re * a.imK = 0 := by
    have h1 := congrArg QuaternionAlgebra.imK ha
    simp only [sq, QuaternionAlgebra.imK_mul, QuaternionAlgebra.imK_neg,
      QuaternionAlgebra.imK_one, neg_zero] at h1
    linarith
  by_contra hne
  have h2ne : 2 * a.re ≠ 0 := mul_ne_zero two_ne_zero hne
  have hi0 : a.imI = 0 := (mul_eq_zero.mp hi).resolve_left h2ne
  have hj0 : a.imJ = 0 := (mul_eq_zero.mp hj).resolve_left h2ne
  have hk0 : a.imK = 0 := (mul_eq_zero.mp hk).resolve_left h2ne
  rw [hi0, hj0, hk0] at hre
  nlinarith [sq_nonneg a.re]

/-- Uniqueness of the repeated right factor `P₄`: for non-degenerate vertical Darboux parameters
`b ≠ 0 ∨ c ≠ 0`, every monic linear motion polynomial `X - C h` whose square divides
`(X^2 + 1) * verticalDarbouxPoly b c` on the right is of the form `P4Poly q₁ q₂`. -/
theorem right_square_factor_verticalDarbouxPoly_eq_P4Poly {b c : ℝ} (hbc : b ≠ 0 ∨ c ≠ 0)
    {h : ℍ[ℝ[ε]]} (hm : IsMotionPolynomial (Polynomial.X - Polynomial.C h))
    (hdiv : ∃ Q : Polynomial ℍ[ℝ[ε]],
      ((Polynomial.X ^ 2 + 1).map (algebraMap ℝ ℍ[ℝ[ε]])) * verticalDarbouxPoly b c =
        Q * (Polynomial.X - Polynomial.C h) ^ 2) :
    ∃ q₁ q₂ : ℝ, Polynomial.X - Polynomial.C h = P4Poly q₁ q₂ := by
  obtain ⟨Q, hQ⟩ := hdiv
  obtain ⟨hd_re, hperp⟩ := (isMotionPolynomial_X_sub_C_iff h).mp hm
  set a := (Quaternion.dualNumberEquiv h).fst
  set d := (Quaternion.dualNumberEquiv h).snd
  set kQ : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  have hp_eq : (Polynomial.X ^ 2 + 1) ^ 2 * (Polynomial.X - Polynomial.C kQ) =
      primalPoly Q * (Polynomial.X - Polynomial.C a) ^ 2 := by
    have hp := congrArg primalPoly hQ
    simpa [primalPoly_mul, primalPoly_map_algebraMap, primalPoly_verticalDarbouxPoly, sq, kQ, a,
      mul_assoc] using hp
  have hX2_central : ∀ P : Polynomial ℍ[ℝ],
      ((Polynomial.X : Polynomial ℍ[ℝ]) ^ 2 + 1) * P = P * (Polynomial.X ^ 2 + 1) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add A B hA hB => rw [mul_add, hA, hB, ← add_mul]
    | monomial n u =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, add_mul, mul_add, one_mul, mul_one,
          ← mul_assoc (Polynomial.X ^ 2) (Polynomial.C u) (Polynomial.X ^ n),
          X_pow_mul_C_comm 2 u, mul_assoc (Polynomial.C u) (Polynomial.X ^ 2) (Polynomial.X ^ n),
          mul_assoc (Polynomial.C u) (Polynomial.X ^ n) (Polynomial.X ^ 2),
          ← pow_add, ← pow_add, add_comm 2 n]
  have heval_p : (a - kQ) * (a ^ 2 + 1) ^ 2 = 0 := by
    have he := congrArg (fun P ↦ evalR P a) hp_eq
    have hlhs : (Polynomial.X ^ 2 + 1) ^ 2 * (Polynomial.X - Polynomial.C kQ) =
        (Polynomial.X - Polynomial.C kQ) * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 + 1) := by
      rw [sq, mul_assoc, hX2_central (Polynomial.X - Polynomial.C kQ), ← mul_assoc,
        hX2_central (Polynomial.X - Polynomial.C kQ)]
    have hrhs : evalR (primalPoly Q * (Polynomial.X - Polynomial.C a) ^ 2) a = 0 := by
      rw [sq, ← mul_assoc]
      exact evalR_mul_X_sub_C _ a
    rw [hlhs, evalR_mul_X_sq_add_one, evalR_mul_X_sq_add_one, evalR_sub, evalR_X, evalR_C,
      mul_assoc, ← sq (a ^ 2 + 1), hrhs] at he
    exact he
  by_cases ha_eq : a = kQ
  · refine ⟨d.imI, d.imJ, ?_⟩
    have hd_k : d.imK = 0 := by
      have hp1 : kQ.imI * d.imI + kQ.imJ * d.imJ + kQ.imK * d.imK = 0 := by
        rw [← ha_eq]; exact hperp
      simpa [kQ] using hp1
    rw [P4Poly_def]
    congr 2
    apply dq_ext
    · rw [fst_dualNumberEquiv_dqMk]; exact ha_eq
    · rw [snd_dualNumberEquiv_dqMk]
      exact QuaternionAlgebra.ext hd_re rfl rfl hd_k
  · exfalso
    have ha_ne0 : a - kQ ≠ 0 := sub_ne_zero.mpr ha_eq
    have ha_sq1 : (a ^ 2 + 1) ^ 2 = 0 := (mul_eq_zero.mp heval_p).resolve_left ha_ne0
    have ha_sq0 : a ^ 2 + 1 = 0 := by
      rw [sq, mul_eq_zero] at ha_sq1
      exact ha_sq1.elim id id
    have ha_sq : a ^ 2 = -1 := eq_neg_of_add_eq_zero_left ha_sq0
    have ha_re : a.re = 0 := quat_sq_eq_neg_one_re_eq_zero ha_sq
    have had_anti : a * d + d * a = 0 := by
      apply QuaternionAlgebra.ext
      · simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_zero,
          ha_re, hd_re]
        linarith [hperp]
      · simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_mul,
          QuaternionAlgebra.imI_zero, ha_re, hd_re]
        ring
      · simp only [QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_mul,
          QuaternionAlgebra.imJ_zero, ha_re, hd_re]
        ring
      · simp only [QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_mul,
          QuaternionAlgebra.imK_zero, ha_re, hd_re]
        ring
    have hX2_fac : (Polynomial.X : Polynomial ℍ[ℝ]) ^ 2 + 1 =
        (Polynomial.X + Polynomial.C a) * (Polynomial.X - Polynomial.C a) := by
      rw [add_mul, mul_sub, mul_sub, ← sq Polynomial.X, Polynomial.X_mul_C, ← Polynomial.C_mul,
        ← sq a, ha_sq, Polynomial.C_neg, Polynomial.C_1]
      abel
    have hpQ : primalPoly Q =
        (Polynomial.X - Polynomial.C kQ) * (Polynomial.X + Polynomial.C a) ^ 2 := by
      have hp2 : ((Polynomial.X - Polynomial.C kQ) * (Polynomial.X + Polynomial.C a) ^ 2) *
          (Polynomial.X - Polynomial.C a) ^ 2 =
          primalPoly Q * (Polynomial.X - Polynomial.C a) ^ 2 := by
        have hmid : (Polynomial.X + Polynomial.C a) ^ 2 * (Polynomial.X - Polynomial.C a) ^ 2 =
            (Polynomial.X ^ 2 + 1) ^ 2 := by
          calc (Polynomial.X + Polynomial.C a) ^ 2 * (Polynomial.X - Polynomial.C a) ^ 2
              = (Polynomial.X + Polynomial.C a) *
                  ((Polynomial.X + Polynomial.C a) * (Polynomial.X - Polynomial.C a)) *
                  (Polynomial.X - Polynomial.C a) := by
                  simp only [sq, mul_assoc]
            _ = (Polynomial.X + Polynomial.C a) * (Polynomial.X ^ 2 + 1) *
                  (Polynomial.X - Polynomial.C a) := by
                  rw [← hX2_fac]
            _ = (Polynomial.X ^ 2 + 1) *
                  ((Polynomial.X + Polynomial.C a) * (Polynomial.X - Polynomial.C a)) := by
                  rw [← hX2_central (Polynomial.X + Polynomial.C a), mul_assoc]
            _ = (Polynomial.X ^ 2 + 1) ^ 2 := by
                  rw [← hX2_fac, ← sq]
        have hcomm_k : (Polynomial.X - Polynomial.C kQ) * (Polynomial.X ^ 2 + 1) ^ 2 =
            (Polynomial.X ^ 2 + 1) ^ 2 * (Polynomial.X - Polynomial.C kQ) := by
          rw [sq, ← mul_assoc, ← hX2_central, mul_assoc, ← hX2_central, ← mul_assoc]
        rw [mul_assoc, hmid, hcomm_k, hp_eq]
      rw [sq (Polynomial.X - Polynomial.C a), ← mul_assoc, ← mul_assoc] at hp2
      exact mul_X_sub_C_right_cancel a (mul_X_sub_C_right_cancel a hp2.symm)
    have had_poly : (Polynomial.X + Polynomial.C a) * Polynomial.C (-2 * d) =
        Polynomial.C (-2 * d) * (Polynomial.X - Polynomial.C a) := by
      have had2 : a * (-2 * d) = -((-2 * d) * a) := by
        have h1 : a * d = -(d * a) := eq_neg_of_add_eq_zero_left had_anti
        calc a * (-2 * d) = -(2 * (a * d)) := by noncomm_ring
          _ = -(2 * -(d * a)) := by rw [h1]
          _ = -((-2 * d) * a) := by noncomm_ring
      rw [add_mul, mul_sub, Polynomial.X_mul_C, ← Polynomial.C_mul, ← Polynomial.C_mul, had2,
        Polynomial.C_neg]
      abel
    have hd_ph2 : dualPoly ((Polynomial.X - Polynomial.C h) ^ 2) =
        Polynomial.C (-2 * d) * Polynomial.X := by
      have hp_h : primalPoly (Polynomial.X - Polynomial.C h) = Polynomial.X - Polynomial.C a := by
        simp [a]
      have hd_h : dualPoly (Polynomial.X - Polynomial.C h) = Polynomial.C (-d) := by
        simp [d]
      rw [sq, dualPoly_mul, hp_h, hd_h, sub_mul, mul_sub, Polynomial.X_mul_C,
        ← Polynomial.C_mul, ← Polynomial.C_mul]
      have h1 : a * (-d) = -(a * d) := mul_neg a d
      have h2 : (-d) * a = -(d * a) := neg_mul d a
      rw [h1, h2, map_neg Polynomial.C (a * d), map_neg Polynomial.C (d * a),
        sub_neg_eq_add, sub_neg_eq_add]
      have hsum : Polynomial.C (-d) * Polynomial.X + Polynomial.C (a * d) +
          (Polynomial.C (-d) * Polynomial.X + Polynomial.C (d * a)) =
          (Polynomial.C (-d) + Polynomial.C (-d)) * Polynomial.X +
            Polynomial.C (a * d + d * a) := by
        rw [add_mul, Polynomial.C_add]
        abel
      have h2d : (-d + -d : ℍ[ℝ]) = -2 * d := by noncomm_ring
      rw [hsum, ← Polynomial.C_add, h2d, had_anti, Polynomial.C_0, add_zero]
    set bK : ℍ[ℝ] := ⟨0, 0, 0, -b⟩
    set cK : ℍ[ℝ] := ⟨0, 0, 0, c⟩
    have hd_eq := congrArg dualPoly hQ
    rw [dualPoly_mul, primalPoly_map_algebraMap, dualPoly_map_algebraMap, zero_mul, add_zero,
      dualPoly_verticalDarbouxPoly, dualPoly_mul, hpQ, hd_ph2] at hd_eq
    have hmap_X2 : ((Polynomial.X ^ 2 + 1 : Polynomial ℝ).map (algebraMap ℝ ℍ[ℝ])) =
        Polynomial.X ^ 2 + 1 := by
      simp [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    rw [hmap_X2] at hd_eq
    have hlhs_d : (Polynomial.X ^ 2 + 1) *
        ((Polynomial.C bK * Polynomial.X + Polynomial.C cK) * (Polynomial.X - Polynomial.C kQ)) =
        ((Polynomial.C bK * Polynomial.X + Polynomial.C cK) * (Polynomial.X - Polynomial.C kQ) *
          (Polynomial.X + Polynomial.C a)) * (Polynomial.X - Polynomial.C a) := by
      rw [hX2_central, hX2_fac]
      simp only [mul_assoc]
    have hrhs_d : (Polynomial.X - Polynomial.C kQ) * (Polynomial.X + Polynomial.C a) ^ 2 *
          (Polynomial.C (-2 * d) * Polynomial.X) +
          dualPoly Q * primalPoly ((Polynomial.X - Polynomial.C h) ^ 2) =
        (((Polynomial.X - Polynomial.C kQ) * Polynomial.C (-2 * d) * Polynomial.X + dualPoly Q) *
          (Polynomial.X - Polynomial.C a)) * (Polynomial.X - Polynomial.C a) := by
      have hp_ph2 : primalPoly ((Polynomial.X - Polynomial.C h) ^ 2) =
          (Polynomial.X - Polynomial.C a) ^ 2 := by
        simp [sq, a]
      have hcomm_Xa : (Polynomial.X - Polynomial.C a) * Polynomial.X =
          Polynomial.X * (Polynomial.X - Polynomial.C a) := by
        rw [sub_mul, mul_sub, Polynomial.X_mul_C]
      have hterm1 : (Polynomial.X + Polynomial.C a) ^ 2 * (Polynomial.C (-2 * d) * Polynomial.X) =
          Polynomial.C (-2 * d) * Polynomial.X * (Polynomial.X - Polynomial.C a) ^ 2 := by
        calc (Polynomial.X + Polynomial.C a) ^ 2 * (Polynomial.C (-2 * d) * Polynomial.X)
            = (Polynomial.X + Polynomial.C a) *
                (((Polynomial.X + Polynomial.C a) * Polynomial.C (-2 * d)) * Polynomial.X) := by
                simp only [sq, mul_assoc]
          _ = Polynomial.C (-2 * d) *
                ((Polynomial.X - Polynomial.C a) *
                  ((Polynomial.X - Polynomial.C a) * Polynomial.X)) := by
                rw [had_poly,
                  mul_assoc (Polynomial.C (-2 * d)) (Polynomial.X - Polynomial.C a) Polynomial.X,
                  ← mul_assoc (Polynomial.X + Polynomial.C a) (Polynomial.C (-2 * d)) _,
                  had_poly,
                  mul_assoc (Polynomial.C (-2 * d)) (Polynomial.X - Polynomial.C a) _]
          _ = Polynomial.C (-2 * d) * Polynomial.X * (Polynomial.X - Polynomial.C a) ^ 2 := by
                rw [hcomm_Xa, ← mul_assoc (Polynomial.X - Polynomial.C a) Polynomial.X _,
                  hcomm_Xa]
                simp only [sq, mul_assoc]
      rw [hp_ph2, mul_assoc (Polynomial.X - Polynomial.C kQ), hterm1]
      simp only [sq, add_mul, mul_assoc]
    change (Polynomial.X ^ 2 + 1) *
        ((Polynomial.C bK * Polynomial.X + Polynomial.C cK) * (Polynomial.X - Polynomial.C kQ)) =
      (Polynomial.X - Polynomial.C kQ) * (Polynomial.X + Polynomial.C a) ^ 2 *
          (Polynomial.C (-2 * d) * Polynomial.X) +
          dualPoly Q * primalPoly ((Polynomial.X - Polynomial.C h) ^ 2) at hd_eq
    rw [hlhs_d, hrhs_d] at hd_eq
    have hd_cancel := mul_X_sub_C_right_cancel a hd_eq
    have heval_d := congrArg (fun P ↦ evalR P a) hd_cancel
    rw [evalR_mul_X_sub_C, evalR_mul_X_add_C] at heval_d
    have hm_expand : (Polynomial.C bK * Polynomial.X + Polynomial.C cK) *
        (Polynomial.X - Polynomial.C kQ) =
        (Polynomial.C bK * Polynomial.X ^ 2 -
          Polynomial.C (bK * kQ) * Polynomial.X) +
          (Polynomial.C cK * Polynomial.X -
            Polynomial.C (cK * kQ)) := by
      rw [add_mul, mul_sub, mul_sub,
        mul_assoc (Polynomial.C bK) Polynomial.X Polynomial.X, ← sq Polynomial.X,
        mul_assoc (Polynomial.C bK) Polynomial.X (Polynomial.C kQ), Polynomial.X_mul_C,
        ← mul_assoc (Polynomial.C bK) (Polynomial.C kQ) Polynomial.X,
        ← map_mul Polynomial.C bK kQ, ← map_mul Polynomial.C cK kQ]
    rw [hm_expand] at heval_d
    simp only [evalR_add, evalR_sub, evalR_C_mul_X_pow, evalR_C_mul_X, evalR_C, ha_sq] at heval_d
    have hfac_eval : (bK * -1 - bK * kQ * a) + (cK * a - cK * kQ) =
        (⟨-b, 0, 0, c⟩ : ℍ[ℝ]) * (a - kQ) := by
      have h0 : (bK * -1 - bK * kQ * a) + (cK * a - cK * kQ) =
          bK * -1 + (cK - bK * kQ) * a - cK * kQ := by noncomm_ring
      have h1 : bK * -1 = ⟨0, 0, 0, b⟩ := by ext <;> simp [bK]
      have h2 : cK - bK * kQ = ⟨-b, 0, 0, c⟩ := by ext <;> simp [bK, cK, kQ]
      have h3 : cK * kQ = ⟨-c, 0, 0, 0⟩ := by ext <;> simp [cK, kQ]
      have h4 : (⟨-b, 0, 0, c⟩ : ℍ[ℝ]) * kQ = ⟨-c, 0, 0, -b⟩ := by ext <;> simp [kQ]
      have h5 : (⟨-c, 0, 0, -b⟩ : ℍ[ℝ]) = ⟨-c, 0, 0, 0⟩ - ⟨0, 0, 0, b⟩ := by ext <;> simp
      rw [h0, h1, h2, h3, mul_sub, h4, h5]
      abel
    rw [hfac_eval] at heval_d
    have hprod0 : (⟨-b, 0, 0, c⟩ : ℍ[ℝ]) * (a - kQ) * a = 0 := by
      rw [two_smul] at heval_d
      apply QuaternionAlgebra.ext
      · have hr := congrArg QuaternionAlgebra.re heval_d
        simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_zero] at hr
        rw [QuaternionAlgebra.re_zero]; linarith
      · have hi := congrArg QuaternionAlgebra.imI heval_d
        simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_zero] at hi
        rw [QuaternionAlgebra.imI_zero]; linarith
      · have hj := congrArg QuaternionAlgebra.imJ heval_d
        simp only [QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_zero] at hj
        rw [QuaternionAlgebra.imJ_zero]; linarith
      · have hk := congrArg QuaternionAlgebra.imK heval_d
        simp only [QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_zero] at hk
        rw [QuaternionAlgebra.imK_zero]; linarith
    have ha_nz : a ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at ha_sq
      exact one_ne_zero (neg_eq_zero.mp ha_sq.symm)
    have hbc_nz : (⟨-b, 0, 0, c⟩ : ℍ[ℝ]) ≠ 0 := by
      intro h0
      rcases hbc with hb | hc
      · exact hb (neg_eq_zero.mp (congrArg QuaternionAlgebra.re h0))
      · exact hc (congrArg QuaternionAlgebra.imK h0)
    exact ha_nz ((mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero hbc_nz ha_ne0))

/-- Sharpness witness for `right_square_factor_verticalDarbouxPoly_eq_P4Poly`: in the degenerate
case `b = 0, c = 0`, `L := X - C i` is a monic linear motion polynomial whose square divides
`(X^2 + 1) * verticalDarbouxPoly 0 0` on the right, yet `L ≠ P4Poly q₁ q₂` for all
`q₁, q₂ : ℝ`. -/
theorem exists_right_square_factor_degenerate :
    ∃ L Q : Polynomial ℍ[ℝ[ε]],
      IsMotionPolynomial L ∧ L.degree = 1 ∧ (∃ h : ℍ[ℝ[ε]], L = Polynomial.X - Polynomial.C h) ∧
      ((Polynomial.X ^ 2 + 1).map (algebraMap ℝ ℍ[ℝ[ε]])) * verticalDarbouxPoly 0 0 =
        Q * L ^ 2 ∧
      ∀ q₁ q₂ : ℝ, L ≠ P4Poly q₁ q₂ := by
  let iDQ : ℍ[ℝ[ε]] := dqMk 0 1 0 0 0 0 0 0
  let kDQ : ℍ[ℝ[ε]] := dqMk 0 0 0 1 0 0 0 0
  refine ⟨Polynomial.X - Polynomial.C iDQ,
    (Polynomial.X - Polynomial.C kDQ) * (Polynomial.X + Polynomial.C iDQ) ^ 2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isMotionPolynomial_X_sub_C_dqMk_zero_iff]
    norm_num
  · exact Polynomial.degree_X_sub_C iDQ
  · exact ⟨iDQ, rfl⟩
  · apply poly_dualQuat_eq_of_evalPoly_eq
    intro t
    simp only [evalPoly_mul, evalPoly_sub, evalPoly_add, evalPoly_X, evalPoly_C,
      evalPoly_map_algebraMap, evalPoly_verticalDarbouxPoly, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, algebraMap_real_eq_dqMk, iDQ,
      kDQ, sq, dqMk_add, dqMk_sub, dqMk_mul, dqMk_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · intro q₁ q₂ hEq
    have he := congrArg (fun P ↦ evalPoly P 0) hEq
    simp only [evalPoly_sub, evalPoly_X, evalPoly_C, evalPoly_P4Poly, algebraMap_real_eq_dqMk,
      iDQ, dqMk_sub, dqMk_eq_iff] at he
    linarith [he.2.1]

end Papers.arxiv_2307_16546
