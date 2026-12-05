module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minchan Kang, "Integral periodic orbits on
   affine spaces", arXiv:2310.07404 (v1), https://arxiv.org/abs/2310.07404v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_07404.JacobianCongruence
public import Papers.arxiv_2310_07404.MatrixLemma

/-!
# 2-Adic Exclusion of Period 8 on the Integral Affine Plane when $g(\tilde{D}) = 2$

Proves that no endomorphism $g : \mathbb{A}^2_{\mathbb{Z}} \to \mathbb{A}^2_{\mathbb{Z}}$ fixing the
origin modulo $2$ with $g(\tilde{D}) = 2$ can have primitive period $8$ at the origin. Combined with
`twoAdic_exponent_le_of_idempotent_odd_pow`, this establishes $\mathrm{ord}_2(d) + e \le N$ for all
$N \ge 2$, removing the $N = 2$ gap caused by the off-diagonal cotangent row in Section 3 of
`arXiv:2310.07404v1`.

## Main declarations

* `Papers.arxiv_2310_07404.twoAdic_plane_period_ne_eight`: if $g : \mathbb{A}^2_{\mathbb{Z}} \to
  \mathbb{A}^2_{\mathbb{Z}}$ fixes $0 \bmod 2$ and satisfies `matrixOrderG _ D̃ = 2`, then the
  primitive period of `zeroSection` under `g` is not $8$.

## Source correspondence

* Section 3 (`A Tighter Upper Bound`,  and ,
  lines 293–333 of `main.tex`, `arXiv:2310.07404v1`).

## Formalization notes

Repairs the $N = 2, g(\tilde{D}) = 2$ boundary case arising from $h \mid 2 g(\tilde{D})$ in
Section 3 (`main.tex`, lines 308–318); see `Papers/arxiv_2310_07404/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AffineSpace
open PaperLib.AlgebraicGeometry.AffineSpace
open scoped Matrix BigOperators

namespace Papers.arxiv_2310_07404

open scoped Papers.arxiv_2310_07404

section ShiftedTaylorAndHessian

private lemma mvPolynomial_eval_add_sub_eval_mem_span {N : ℕ}
    (R : MvPolynomial (Fin N) ℤ) (x h : Fin N → ℤ) :
    R.eval (x + h) - R.eval x ∈ Ideal.span (Set.range h) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa [map_add, add_sub_add_comm] using Ideal.add_mem _ hp hq
  | mul_X p k hp =>
    have heq : (p * MvPolynomial.X k).eval (x + h) - (p * MvPolynomial.X k).eval x =
        (p.eval (x + h) - p.eval x) * (x k + h k) + p.eval x * h k := by
      simp only [map_mul, MvPolynomial.eval_X, Pi.add_apply]; ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))

private lemma mvPolynomial_eval_add_sub_linear_mem_span_sq {N : ℕ}
    (R : MvPolynomial (Fin N) ℤ) (x h : Fin N → ℤ) :
    R.eval (x + h) - (R.eval x + ∑ j : Fin N, (MvPolynomial.pderiv j R).eval x * h j) ∈
      (Ideal.span (Set.range h)) ^ 2 := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hlin : (p + q).eval (x + h) -
        ((p + q).eval x + ∑ j : Fin N, (MvPolynomial.pderiv j (p + q)).eval x * h j) =
        (p.eval (x + h) - (p.eval x + ∑ j : Fin N, (MvPolynomial.pderiv j p).eval x * h j)) +
          (q.eval (x + h) - (q.eval x + ∑ j : Fin N, (MvPolynomial.pderiv j q).eval x * h j)) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [hlin]; exact Ideal.add_mem _ hp hq
  | mul_X p k hp =>
    have hsum : ∑ j : Fin N, (MvPolynomial.pderiv j (p * MvPolynomial.X k)).eval x * h j =
        (∑ j : Fin N, (MvPolynomial.pderiv j p).eval x * h j) * x k + p.eval x * h k := by
      have hterm : ∀ j : Fin N,
          (MvPolynomial.pderiv j (p * MvPolynomial.X k)).eval x * h j =
            (MvPolynomial.pderiv j p).eval x * h j * x k +
              if j = k then p.eval x * h k else 0 := fun j ↦ by
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X,
          MvPolynomial.pderiv_X, Pi.single_apply]
        by_cases hj : j = k
        · subst hj; simp only [↓reduceIte, map_one, mul_one]; ring
        · have hkj : k ≠ j := Ne.symm hj
          simp only [hj, hkj, ↓reduceIte, map_zero, mul_zero, add_zero]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    have hmul : (p * MvPolynomial.X k).eval (x + h) -
        ((p * MvPolynomial.X k).eval x +
          ∑ j : Fin N, (MvPolynomial.pderiv j (p * MvPolynomial.X k)).eval x * h j) =
        (p.eval (x + h) - (p.eval x + ∑ j : Fin N, (MvPolynomial.pderiv j p).eval x * h j)) * x k +
          (p.eval (x + h) - p.eval x) * h k := by
      rw [hsum]; simp only [map_mul, MvPolynomial.eval_X, Pi.add_apply]; ring
    rw [hmul]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) ?_
    rw [sq]
    exact Ideal.mul_mem_mul (mvPolynomial_eval_add_sub_eval_mem_span p x h)
      (Ideal.subset_span ⟨k, rfl⟩)

private lemma dvd_eval_add_sub_linear_of_forall_dvd {N r : ℕ}
    (R : MvPolynomial (Fin N) ℤ) (x h : Fin N → ℤ)
    (hh : ∀ j : Fin N, (2 : ℤ) ^ r ∣ h j) :
    (2 : ℤ) ^ (2 * r) ∣
      R.eval (x + h) - (R.eval x + ∑ j : Fin N, (MvPolynomial.pderiv j R).eval x * h j) := by
  have hle : Ideal.span (Set.range h) ≤ Ideal.span ({(2 : ℤ) ^ r} : Set ℤ) := by
    rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact Ideal.mem_span_singleton.mpr (hh j)
  have hpow : (Ideal.span (Set.range h)) ^ 2 ≤ Ideal.span ({(2 : ℤ) ^ (2 * r)} : Set ℤ) := by
    calc (Ideal.span (Set.range h)) ^ 2
        ≤ (Ideal.span ({(2 : ℤ) ^ r} : Set ℤ)) ^ 2 := Ideal.pow_right_mono hle 2
      _ = Ideal.span ({((2 : ℤ) ^ r) ^ 2} : Set ℤ) := Ideal.span_singleton_pow _ 2
      _ = Ideal.span ({(2 : ℤ) ^ (2 * r)} : Set ℤ) := by rw [← pow_mul, mul_comm r 2]
  exact Ideal.mem_span_singleton.mp (hpow (mvPolynomial_eval_add_sub_linear_mem_span_sq R x h))

private lemma two_dvd_pderiv_self_eval_zero {N : ℕ} (j : Fin N) (R : MvPolynomial (Fin N) ℤ) :
    (2 : ℤ) ∣ (MvPolynomial.pderiv j (MvPolynomial.pderiv j R)).eval 0 := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa [map_add] using dvd_add hp hq
  | mul_X p k _ =>
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
    by_cases hkj : k = j
    · subst hkj
      simp only [Pi.single_eq_same, mul_one, map_add, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, zero_add]
      exact ⟨(MvPolynomial.pderiv k p).eval 0, by ring⟩
    · simp [hkj]

private lemma pderiv_comm_mvPoly {N : ℕ} (i j : Fin N) (R : MvPolynomial (Fin N) ℤ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j R) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      MvPolynomial.pderiv_X, Pi.single_apply, Pi.single_apply]
    by_cases hki : k = i <;> by_cases hkj : k = j
    · subst hki; subst hkj
      simp [MvPolynomial.pderiv_X]
    · subst hki
      simp only [↓reduceIte, hkj, mul_one, mul_zero, add_zero, map_add, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, Pi.single_apply, hp]
    · subst hkj
      simp only [hki, ↓reduceIte, mul_zero, add_zero, mul_one, map_add, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, Pi.single_apply, hp]
    · simp [hki, hkj, MvPolynomial.pderiv_X, hp]

end ShiftedTaylorAndHessian

section ZModFourLift

private def tau24 (x : ZMod 2) : ZMod 4 := if x = 0 then 0 else 2

private def pi42 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private lemma tau24_zero : tau24 0 = 0 := rfl

private lemma tau24_add (x y : ZMod 2) : tau24 (x + y) = tau24 x + tau24 y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma tau24_mul_tau24 (x y : ZMod 2) : tau24 x * tau24 y = 0 := by
  fin_cases x <;> fin_cases y <;> decide

private lemma tau24_injective : Function.Injective tau24 :=
  (by decide : ∀ x y : ZMod 2, tau24 x = tau24 y → x = y)

private lemma mul_tau24 (a : ZMod 4) (x : ZMod 2) : a * tau24 x = tau24 (pi42 a * x) := by
  fin_cases a <;> fin_cases x <;> decide

private lemma tau24_mul (x : ZMod 2) (a : ZMod 4) : tau24 x * a = tau24 (x * pi42 a) := by
  fin_cases x <;> fin_cases a <;> decide

private lemma exists_tau24_of_pi42_eq_zero {a : ZMod 4} (ha : pi42 a = 0) :
    ∃ x : ZMod 2, a = tau24 x :=
  (by decide : ∀ a : ZMod 4, pi42 a = 0 → ∃ x : ZMod 2, a = tau24 x) a ha

private lemma neg_sub_self_eq_tau24 (a : ZMod 4) : -a - a = tau24 (pi42 a) := by
  fin_cases a <;> decide

private lemma two_mul_intCast_zmod4 (m : ℤ) :
    ((2 * m : ℤ) : ZMod 4) = tau24 (m : ZMod 2) := by
  have hm : 2 * (m / 2) + m % 2 = m := Int.mul_ediv_add_emod m 2
  have h2m : (2 * m : ℤ) = 4 * (m / 2) + 2 * (m % 2) := by omega
  have h2z2 : (2 : ZMod 2) = 0 := rfl
  have h4z4 : (4 : ZMod 4) = 0 := rfl
  rcases Int.emod_two_eq_zero_or_one m with hmod0 | hmod1
  · have hm2 : (m : ZMod 2) = 0 := by
      rw [← hm, hmod0, add_zero, Int.cast_mul, Int.cast_ofNat, h2z2, zero_mul]
    rw [hm2, tau24_zero, h2m, hmod0, mul_zero, add_zero, Int.cast_mul, Int.cast_ofNat, h4z4,
      zero_mul]
  · have hm2 : (m : ZMod 2) = 1 := by
      rw [← hm, hmod1, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, h2z2, zero_mul,
        zero_add]
    have h1 : tau24 1 = 2 := rfl
    rw [hm2, h1, h2m, hmod1, mul_one, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_ofNat,
      h4z4, zero_mul, zero_add]

private def liftTwo (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 4) :=
  Matrix.of fun i j ↦ tau24 (M i j)

private lemma liftTwo_zero : liftTwo 0 = 0 := by
  ext i j; simp [liftTwo, tau24_zero]

private lemma liftTwo_add (M N : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    liftTwo (M + N) = liftTwo M + liftTwo N := by
  ext i j; simp [liftTwo, tau24_add]

private lemma mul_liftTwo (A : Matrix (Fin 2) (Fin 2) (ZMod 4))
    (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    A * liftTwo M = liftTwo (pi42.mapMatrix A * M) := by
  ext i j
  simp only [Matrix.mul_apply, liftTwo, Matrix.of_apply, Fin.sum_univ_two, tau24_add, mul_tau24,
    RingHom.mapMatrix_apply, Matrix.map_apply]

private lemma liftTwo_mul (M : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (A : Matrix (Fin 2) (Fin 2) (ZMod 4)) :
    liftTwo M * A = liftTwo (M * pi42.mapMatrix A) := by
  ext i j
  simp only [Matrix.mul_apply, liftTwo, Matrix.of_apply, Fin.sum_univ_two, tau24_add, tau24_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply]

private lemma liftTwo_mul_liftTwo (M N : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    liftTwo M * liftTwo N = 0 := by
  ext i j
  simp only [Matrix.mul_apply, liftTwo, Matrix.of_apply, Fin.sum_univ_two, tau24_mul_tau24,
    add_zero, Matrix.zero_apply]

private lemma exists_liftTwo_of_mapMatrix_eq_zero {A : Matrix (Fin 2) (Fin 2) (ZMod 4)}
    (hA : pi42.mapMatrix A = 0) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod 2), A = liftTwo M := by
  have hentry : ∀ i j : Fin 2, ∃ x : ZMod 2, A i j = tau24 x := fun i j ↦
    exists_tau24_of_pi42_eq_zero (by simpa [RingHom.mapMatrix_apply] using congr_fun₂ hA i j)
  choose M hM using hentry
  exact ⟨Matrix.of M, by ext i j; exact hM i j⟩

private lemma liftTwo_mulVec (C : Matrix (Fin 2) (Fin 2) (ZMod 2)) (z : Fin 2 → ZMod 4)
    (i : Fin 2) :
    (liftTwo C *ᵥ z) i = tau24 ((C *ᵥ fun j ↦ pi42 (z j)) i) := by
  simp only [Matrix.mulVec, dotProduct, liftTwo, Matrix.of_apply, Fin.sum_univ_two, tau24_add,
    tau24_mul]

private lemma matrixOrderG_two_fin2_dichotomy (D : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hid2 : IsIdempotentElem (D ^ 2)) (hnot1 : ¬ IsIdempotentElem (D ^ 1)) :
    D ^ 2 = 0 ∨ (D ^ 2 = 1 ∧ D ≠ 1) := by
  have hdec : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
      M ^ 2 * M ^ 2 = M ^ 2 → M * M ≠ M → (M ^ 2 = 0 ∨ (M ^ 2 = 1 ∧ M ≠ 1)) := by
    decide
  exact hdec D hid2.eq (by simpa [IsIdempotentElem, pow_one] using hnot1)

private def mixedHessianMat (b q : Fin 2 → ZMod 2) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun c j ↦ b c * q (j + 1)

private lemma mixedHessianMat_zero (b : Fin 2 → ZMod 2) : mixedHessianMat b 0 = 0 := by
  ext c j; simp [mixedHessianMat]

private lemma mixedHessianMat_add (b q₁ q₂ : Fin 2 → ZMod 2) :
    mixedHessianMat b (q₁ + q₂) = mixedHessianMat b q₁ + mixedHessianMat b q₂ := by
  ext c j; simp [mixedHessianMat, mul_add]

private def invMatSwap : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private def invMatUpper : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1

private def invMatLower : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1

private lemma involution_fin2_classify :
    ∀ D : Matrix (Fin 2) (Fin 2) (ZMod 2),
      D * D = 1 → D ≠ 1 → D = invMatSwap ∨ D = invMatUpper ∨ D = invMatLower := by
  decide

private lemma involution_commutator_sq_eq_zero (D : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hD2 : D ^ 2 = 1) (hD1 : D ≠ 1) (u b : Fin 2 → ZMod 2) :
    (mixedHessianMat b (u + D *ᵥ u) * D + D * mixedHessianMat b (u + D *ᵥ u)) *
      (mixedHessianMat b (u + D *ᵥ u) * D + D * mixedHessianMat b (u + D *ᵥ u)) = 0 := by
  have hDmul : D * D = 1 := by simpa [sq] using hD2
  rcases involution_fin2_classify D hDmul hD1 with rfl | rfl | rfl
  · exact (by decide : ∀ u' b' : Fin 2 → ZMod 2,
      (mixedHessianMat b' (u' + invMatSwap *ᵥ u') * invMatSwap +
        invMatSwap * mixedHessianMat b' (u' + invMatSwap *ᵥ u')) *
      (mixedHessianMat b' (u' + invMatSwap *ᵥ u') * invMatSwap +
        invMatSwap * mixedHessianMat b' (u' + invMatSwap *ᵥ u')) = 0) u b
  · exact (by decide : ∀ u' b' : Fin 2 → ZMod 2,
      (mixedHessianMat b' (u' + invMatUpper *ᵥ u') * invMatUpper +
        invMatUpper * mixedHessianMat b' (u' + invMatUpper *ᵥ u')) *
      (mixedHessianMat b' (u' + invMatUpper *ᵥ u') * invMatUpper +
        invMatUpper * mixedHessianMat b' (u' + invMatUpper *ᵥ u')) = 0) u b
  · exact (by decide : ∀ u' b' : Fin 2 → ZMod 2,
      (mixedHessianMat b' (u' + invMatLower *ᵥ u') * invMatLower +
        invMatLower * mixedHessianMat b' (u' + invMatLower *ᵥ u')) *
      (mixedHessianMat b' (u' + invMatLower *ᵥ u') * invMatLower +
        invMatLower * mixedHessianMat b' (u' + invMatLower *ᵥ u')) = 0) u b

private lemma four_step_product_involution
    (A : Matrix (Fin 2) (Fin 2) (ZMod 4))
    (D B₀ B₁ B₂ B₃ W : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hAD : pi42.mapMatrix A = D) (hD2 : D ^ 2 = 1)
    (hB31 : B₃ + B₁ = W) (hB20 : B₂ + B₀ = W) :
    (A + liftTwo B₃) * (A + liftTwo B₂) * (A + liftTwo B₁) * (A + liftTwo B₀) =
      1 + liftTwo (W * D + D * W) := by
  have hA2_mod : pi42.mapMatrix (A ^ 2 - 1) = 0 := by
    rw [map_sub, map_pow, map_one, hAD, hD2, sub_self]
  obtain ⟨M, hM⟩ := exists_liftTwo_of_mapMatrix_eq_zero hA2_mod
  have hA2 : A ^ 2 = 1 + liftTwo M := eq_add_of_sub_eq' hM
  have hMM : M + M = 0 := by ext i j; exact CharTwo.add_self_eq_zero (M i j)
  have hA4 : A ^ 4 = 1 := by
    calc A ^ 4 = A ^ 2 * A ^ 2 := by rw [← pow_add]
      _ = (1 + liftTwo M) * (1 + liftTwo M) := by rw [hA2]
      _ = 1 + (liftTwo M + liftTwo M) + liftTwo M * liftTwo M := by noncomm_ring
      _ = 1 := by rw [← liftTwo_add, hMM, liftTwo_zero, liftTwo_mul_liftTwo, add_zero, add_zero]
  have hA2_map : pi42.mapMatrix (A ^ 2) = 1 := by rw [map_pow, hAD, hD2]
  have hpair1 : (A + liftTwo B₃) * (A + liftTwo B₂) = A ^ 2 + liftTwo (B₃ * D + D * B₂) := by
    calc (A + liftTwo B₃) * (A + liftTwo B₂)
        = A ^ 2 + (liftTwo B₃ * A + A * liftTwo B₂) + liftTwo B₃ * liftTwo B₂ := by
          rw [sq]; noncomm_ring
      _ = A ^ 2 + liftTwo (B₃ * D + D * B₂) := by
          rw [liftTwo_mul, mul_liftTwo, hAD, ← liftTwo_add, liftTwo_mul_liftTwo, add_zero]
  have hpair0 : (A + liftTwo B₁) * (A + liftTwo B₀) = A ^ 2 + liftTwo (B₁ * D + D * B₀) := by
    calc (A + liftTwo B₁) * (A + liftTwo B₀)
        = A ^ 2 + (liftTwo B₁ * A + A * liftTwo B₀) + liftTwo B₁ * liftTwo B₀ := by
          rw [sq]; noncomm_ring
      _ = A ^ 2 + liftTwo (B₁ * D + D * B₀) := by
          rw [liftTwo_mul, mul_liftTwo, hAD, ← liftTwo_add, liftTwo_mul_liftTwo, add_zero]
  calc (A + liftTwo B₃) * (A + liftTwo B₂) * (A + liftTwo B₁) * (A + liftTwo B₀)
      = ((A + liftTwo B₃) * (A + liftTwo B₂)) * ((A + liftTwo B₁) * (A + liftTwo B₀)) := by
          rw [mul_assoc]
    _ = (A ^ 2 + liftTwo (B₃ * D + D * B₂)) * (A ^ 2 + liftTwo (B₁ * D + D * B₀)) := by
          rw [hpair1, hpair0]
    _ = A ^ 4 + (liftTwo (B₃ * D + D * B₂) * A ^ 2 + A ^ 2 * liftTwo (B₁ * D + D * B₀)) +
          liftTwo (B₃ * D + D * B₂) * liftTwo (B₁ * D + D * B₀) := by
          have h4eq : A ^ 2 * A ^ 2 = A ^ 4 := by rw [← pow_add]
          noncomm_ring [h4eq]
    _ = 1 + liftTwo ((B₃ * D + D * B₂) + (B₁ * D + D * B₀)) := by
          rw [hA4, liftTwo_mul, mul_liftTwo, hA2_map, mul_one, one_mul, ← liftTwo_add,
            liftTwo_mul_liftTwo, add_zero]
    _ = 1 + liftTwo (W * D + D * W) := by
          congr 2
          calc (B₃ * D + D * B₂) + (B₁ * D + D * B₀)
              = (B₃ + B₁) * D + D * (B₂ + B₀) := by noncomm_ring
            _ = W * D + D * W := by rw [hB31, hB20]

end ZModFourLift

section PlaneExclusion

private lemma zmod2_vec_add_self (v : Fin 2 → ZMod 2) : v + v = 0 := by
  ext c; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero (v c)

private lemma zmod2_vec_eq_of_add_eq_zero {v w : Fin 2 → ZMod 2} (h : v + w = 0) : w = v := by
  calc w = (v + w) + v := by rw [add_comm v w, add_assoc, zmod2_vec_add_self, add_zero]
    _ = v := by rw [h, zero_add]

private lemma nilpotent_affine_orbit_zero
    {D : Matrix (Fin 2) (Fin 2) (ZMod 2)} {qbar : ℕ → (Fin 2 → ZMod 2)}
    (hD2 : D ^ 2 = 0) (hq0 : qbar 0 = 0) (hq8 : qbar 8 = 0)
    (hstep : ∀ i : ℕ, qbar (i + 1) = qbar 1 + D *ᵥ qbar i) :
    ∀ i : ℕ, qbar i = 0 := by
  have hDmul0 : D * D = 0 := by simpa [sq] using hD2
  have hge2 : ∀ k : ℕ, qbar (k + 2) = qbar 1 + D *ᵥ qbar 1 := by
    intro k
    induction k with
    | zero => rw [zero_add, hstep 1]
    | succ k ih =>
      rw [Nat.succ_add, hstep (k + 2), ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, hDmul0,
        Matrix.zero_mulVec, add_zero]
  have hu_du : qbar 1 + D *ᵥ qbar 1 = 0 := by rw [← hge2 6]; exact hq8
  have hdu_eq : D *ᵥ qbar 1 = qbar 1 := zmod2_vec_eq_of_add_eq_zero hu_du
  have hu0 : qbar 1 = 0 := by
    rw [← hdu_eq, ← hdu_eq, Matrix.mulVec_mulVec, hDmul0, Matrix.zero_mulVec]
  intro i
  induction i with
  | zero => exact hq0
  | succ i ihi => rw [hstep i, ihi, hu0, Matrix.mulVec_zero, add_zero]

private lemma poly_plane_period_eight_false
    (F : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (P : ℕ → (Fin 2 → ℤ))
    (hP0 : P 0 = 0)
    (hP_step : ∀ i : ℕ, P (i + 1) = fun c ↦ MvPolynomial.eval (P i) (F c))
    (hP_per8 : ∀ i : ℕ, P (i + 8) = P i)
    (hP4_ne : P 4 ≠ 0)
    (hmod : ∀ c : Fin 2, (2 : ℤ) ∣ (F c).eval 0)
    (hid2 : IsIdempotentElem (((jacobianAtZero F).map (Int.castRingHom (ZMod 2))) ^ 2))
    (hnot1 : ¬ IsIdempotentElem (((jacobianAtZero F).map (Int.castRingHom (ZMod 2))) ^ 1)) :
    False := by
  have hP8 : P 8 = 0 := by simpa [hP0] using hP_per8 0
  have hP_even : ∀ (i : ℕ) (c : Fin 2), (2 : ℤ) ∣ P i c := by
    intro i
    induction i with
    | zero => intro c; simp [hP0]
    | succ i ihi =>
      intro c
      rw [congrFun (hP_step i) c]
      have ht := dvd_eval_add_sub_linear_of_forall_dvd (r := 1) (F c) 0 (P i)
        (fun j ↦ by rw [pow_one]; exact ihi j)
      rw [zero_add, show (2 : ℤ) ^ (2 * 1) = 4 by norm_num] at ht
      have h2_lin : (2 : ℤ) ∣
          (F c).eval 0 + ∑ j : Fin 2, (MvPolynomial.pderiv j (F c)).eval 0 * P i j :=
        dvd_add (hmod c) (Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (ihi j) _)
      have h2_diff : (2 : ℤ) ∣
          (F c).eval (P i) -
            ((F c).eval 0 + ∑ j : Fin 2, (MvPolynomial.pderiv j (F c)).eval 0 * P i j) :=
        (by decide : (2 : ℤ) ∣ 4).trans ht
      simpa [sub_add_cancel] using dvd_add h2_diff h2_lin
  let Q : ℕ → (Fin 2 → ℤ) := fun i c ↦ P i c / 2
  have hPQ : ∀ (i : ℕ) (c : Fin 2), P i c = 2 * Q i c := fun i c ↦ by
    obtain ⟨q, hq⟩ := hP_even i c
    dsimp only [Q]
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
  let qbar : ℕ → (Fin 2 → ZMod 2) := fun i c ↦ (Q i c : ZMod 2)
  let D : Matrix (Fin 2) (Fin 2) (ZMod 2) := (jacobianAtZero F).map (Int.castRingHom (ZMod 2))
  let u : Fin 2 → ZMod 2 := qbar 1
  have hqbar0 : qbar 0 = 0 := by ext c; simp [qbar, Q, hP0]
  have hqbar8 : qbar 8 = 0 := by ext c; simp [qbar, Q, hP8]
  have hqbar_step : ∀ i : ℕ, qbar (i + 1) = u + D *ᵥ qbar i := by
    intro i; ext c
    have htaylor := dvd_eval_add_sub_linear_of_forall_dvd (r := 1) (F c) 0 (P i)
      (fun j ↦ by rw [pow_one]; exact hP_even i j)
    rw [zero_add, show 2 * 1 = 2 from rfl, pow_two] at htaylor
    have hp1 : (F c).eval (P i) = 2 * Q (i + 1) c := by
      rw [← hPQ (i + 1) c, congrFun (hP_step i) c]
    have hp0 : (F c).eval 0 = 2 * Q 1 c := by
      rw [← hPQ 1 c, congrFun (hP_step 0) c, hP0]
    have hlin : (∑ j : Fin 2, (MvPolynomial.pderiv j (F c)).eval 0 * P i j) =
        2 * ∑ j : Fin 2, jacobianAtZero F c j * Q i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hPQ i j, jacobianAtZero_apply]
      ring
    rw [hp1, hp0, hlin] at htaylor
    have h4 : (2 : ℤ) * 2 ∣ 2 * (Q (i + 1) c -
        (Q 1 c + ∑ j : Fin 2, jacobianAtZero F c j * Q i j)) := by
      convert htaylor using 1; ring
    have h2dvd : ((2 : ℕ) : ℤ) ∣ Q (i + 1) c -
        (Q 1 c + ∑ j : Fin 2, jacobianAtZero F c j * Q i j) :=
      (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp h4
    have hzmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2dvd
    push_cast at hzmod
    have heq := sub_eq_zero.mp hzmod
    simpa [qbar, u, D, Matrix.mulVec, dotProduct] using heq
  have hdich := matrixOrderG_two_fin2_dichotomy D hid2 hnot1
  have hqbar_per4 : ∀ i : ℕ, qbar (i + 4) = qbar i := by
    rcases hdich with hD2_0 | ⟨hD2_1, _⟩
    · have hall0 := nilpotent_affine_orbit_zero hD2_0 hqbar0 hqbar8 hqbar_step
      intro i; rw [hall0, hall0]
    · have hDmul1 : D * D = 1 := by simpa [sq] using hD2_1
      have h2step : ∀ i : ℕ, qbar (i + 2) = u + D *ᵥ u + qbar i := fun i ↦ by
        rw [hqbar_step (i + 1), hqbar_step i, Matrix.mulVec_add, Matrix.mulVec_mulVec, hDmul1,
          Matrix.one_mulVec, ← add_assoc]
      intro i
      rw [show i + 4 = (i + 2) + 2 by omega, h2step (i + 2), h2step i, ← add_assoc,
        zmod2_vec_add_self, zero_add]
  let Δ : ℕ → (Fin 2 → ℤ) := fun i ↦ P (i + 4) - P i
  have hΔ0_ne : Δ 0 ≠ 0 := by
    have hΔ0_eq : Δ 0 = P 4 := by dsimp only [Δ]; rw [zero_add, hP0, sub_zero]
    exact hΔ0_eq ▸ hP4_ne
  have hΔ_anti : ∀ i : ℕ, Δ (i + 4) = -Δ i := fun i ↦ by
    ext c; simp only [Δ, Pi.sub_apply, Pi.neg_apply]
    rw [show i + 4 + 4 = i + 8 by omega, hP_per8 i]; ring
  have hΔ_div4 : ∀ (i : ℕ) (c : Fin 2), (2 : ℤ) ^ 2 ∣ Δ i c := by
    intro i c
    have hq_eq : ((Q (i + 4) c - Q i c : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]; exact congrFun (hqbar_per4 i) c
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hq_eq
    refine ⟨m, ?_⟩
    simp only [Δ, Pi.sub_apply, hPQ (i + 4) c, hPQ i c]
    linear_combination 2 * hm
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin 2, Δ 0 c₀ ≠ 0 := Function.ne_iff.mp hΔ0_ne
  have hex_s : ∃ s : ℕ, ¬ ∀ (i : ℕ) (c : Fin 2), (2 : ℤ) ^ (s + 1) ∣ Δ i c := by
    refine ⟨(Δ 0 c₀).natAbs, fun hall ↦ ?_⟩
    have hdvd_nat : 2 ^ ((Δ 0 c₀).natAbs + 1) ∣ (Δ 0 c₀).natAbs :=
      Int.natCast_dvd.mp (hall 0 c₀)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hc₀) hdvd_nat
    have hlt : (Δ 0 c₀).natAbs < 2 ^ ((Δ 0 c₀).natAbs + 1) :=
      lt_trans Nat.lt_two_pow_self
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
    omega
  classical
  let r : ℕ := Nat.find hex_s
  have hr_not : ¬ ∀ (i : ℕ) (c : Fin 2), (2 : ℤ) ^ (r + 1) ∣ Δ i c := Nat.find_spec hex_s
  have hr_dvd : ∀ (i : ℕ) (c : Fin 2), (2 : ℤ) ^ r ∣ Δ i c := by
    cases hr0 : r with
    | zero => intro i c; simp
    | succ r' =>
      have hlt : r' < r := hr0 ▸ Nat.lt_succ_self r'
      have hnot := Nat.find_min hex_s hlt
      push Not at hnot
      exact hnot
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt2
    apply hr_not
    intro i c
    exact (pow_dvd_pow (2 : ℤ) (by omega : r + 1 ≤ 2)).trans (hΔ_div4 i c)
  let Z : ℕ → (Fin 2 → ℤ) := fun i c ↦ Δ i c / (2 : ℤ) ^ r
  have h2r_ne : (2 : ℤ) ^ r ≠ 0 := pow_ne_zero r (by decide)
  have hΔZ : ∀ (i : ℕ) (c : Fin 2), Δ i c = (2 : ℤ) ^ r * Z i c := fun i c ↦ by
    obtain ⟨q, hq⟩ := hr_dvd i c
    dsimp only [Z]
    rw [hq, Int.mul_ediv_cancel_left _ h2r_ne]
  have hZ_anti : ∀ (i : ℕ) (c : Fin 2), Z (i + 4) c = -Z i c := fun i c ↦
    mul_left_cancel₀ h2r_ne <| by
      have h2 : Δ (i + 4) c = -Δ i c := congrFun (hΔ_anti i) c
      calc (2 : ℤ) ^ r * Z (i + 4) c = Δ (i + 4) c := (hΔZ (i + 4) c).symm
        _ = -Δ i c := h2
        _ = -((2 : ℤ) ^ r * Z i c) := by rw [hΔZ i c]
        _ = (2 : ℤ) ^ r * (-Z i c) := by ring
  have hex_i₀ : ∃ (i₀ : ℕ) (c₁ : Fin 2), ¬ ((2 : ℕ) : ℤ) ∣ Z i₀ c₁ := by
    by_contra hall
    push Not at hall
    apply hr_not
    intro i c
    obtain ⟨q, hq⟩ := hall i c
    exact ⟨q, by rw [hΔZ i c, hq, pow_succ]; ring⟩
  obtain ⟨i₀, c₁, hi₀⟩ := hex_i₀
  let zbar : ℕ → (Fin 2 → ZMod 4) := fun i c ↦ (Z i c : ZMod 4)
  let zmod2 : ℕ → (Fin 2 → ZMod 2) := fun i c ↦ (Z i c : ZMod 2)
  have hzmod2_eq : ∀ (i : ℕ) (c : Fin 2), pi42 (zbar i c) = zmod2 i c := fun i c ↦
    map_intCast pi42 (Z i c)
  have hzmod2_ne : zmod2 i₀ ≠ 0 := by
    intro h0
    apply hi₀
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (Z i₀ c₁) 2).mp (congrFun h0 c₁)
  have hzbar_anti : zbar (i₀ + 4) = -zbar i₀ := by
    ext c; simp [zbar, hZ_anti i₀ c]
  let J : ℕ → Matrix (Fin 2) (Fin 2) (ZMod 4) :=
    fun i ↦ Matrix.of fun c j ↦ (((MvPolynomial.pderiv j (F c)).eval (P i) : ℤ) : ZMod 4)
  have hzbar_step : ∀ i : ℕ, zbar (i + 1) = J i *ᵥ zbar i := by
    intro i; ext c
    have hsum_P : P i + Δ i = P (i + 4) := by ext j; simp [Δ]
    have htaylor := dvd_eval_add_sub_linear_of_forall_dvd (F c) (P i) (Δ i) (hr_dvd i)
    rw [hsum_P] at htaylor
    have hr2_dvd : (2 : ℤ) ^ (r + 2) ∣
        Δ (i + 1) c - ∑ j : Fin 2, (MvPolynomial.pderiv j (F c)).eval (P i) * Δ i j := by
      have hpow : (2 : ℤ) ^ (r + 2) ∣ (2 : ℤ) ^ (2 * r) := pow_dvd_pow (2 : ℤ) (by omega)
      have hev : (F c).eval (P (i + 4)) -
          ((F c).eval (P i) + ∑ j : Fin 2, (MvPolynomial.pderiv j (F c)).eval (P i) * Δ i j) =
          Δ (i + 1) c - ∑ j : Fin 2, (MvPolynomial.pderiv j (F c)).eval (P i) * Δ i j := by
        simp only [Δ, Pi.sub_apply, show i + 1 + 4 = (i + 4) + 1 by omega,
          congrFun (hP_step (i + 4)) c, congrFun (hP_step i) c]
        ring
      rw [← hev]
      exact hpow.trans htaylor
    have hfactor : Δ (i + 1) c - ∑ j : Fin 2, (MvPolynomial.pderiv j (F c)).eval (P i) * Δ i j =
        (2 : ℤ) ^ r *
          (Z (i + 1) c - ∑ j : Fin 2, (MvPolynomial.pderiv j (F c)).eval (P i) * Z i j) := by
      rw [hΔZ (i + 1) c, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hΔZ i j]; ring
    rw [hfactor, pow_add, show (2 : ℤ) ^ 2 = 4 by norm_num] at hr2_dvd
    have h4dvd : ((4 : ℕ) : ℤ) ∣
        Z (i + 1) c - ∑ j : Fin 2, (MvPolynomial.pderiv j (F c)).eval (P i) * Z i j :=
      (mul_dvd_mul_iff_left h2r_ne).mp hr2_dvd
    have hz4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4dvd
    push_cast at hz4
    have heq := sub_eq_zero.mp hz4
    simpa [zbar, J, Matrix.mulVec, dotProduct] using heq
  have hprod4 :
      (J (i₀ + 3) * J (i₀ + 2) * J (i₀ + 1) * J i₀) *ᵥ zbar i₀ = -zbar i₀ := by
    calc (J (i₀ + 3) * J (i₀ + 2) * J (i₀ + 1) * J i₀) *ᵥ zbar i₀
        = J (i₀ + 3) *ᵥ (J (i₀ + 2) *ᵥ (J (i₀ + 1) *ᵥ (J i₀ *ᵥ zbar i₀))) := by
            simp only [Matrix.mulVec_mulVec, mul_assoc]
      _ = zbar (i₀ + 4) := by
            rw [← hzbar_step i₀, ← hzbar_step (i₀ + 1), ← hzbar_step (i₀ + 2),
              ← hzbar_step (i₀ + 3)]
      _ = -zbar i₀ := hzbar_anti
  let A : Matrix (Fin 2) (Fin 2) (ZMod 4) := (jacobianAtZero F).map (Int.castRingHom (ZMod 4))
  have hAD : pi42.mapMatrix A = D := by
    ext c j
    simp only [A, D, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, map_intCast]
  let b : Fin 2 → ZMod 2 :=
    fun c ↦ (((MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (F c))).eval 0 : ℤ) : ZMod 2)
  have hJ_eq : ∀ i : ℕ, J i = A + liftTwo (mixedHessianMat b (qbar i)) := by
    intro i; ext c j
    have htaylor := dvd_eval_add_sub_linear_of_forall_dvd (r := 1)
      (MvPolynomial.pderiv j (F c)) 0 (P i) (fun l ↦ by rw [pow_one]; exact hP_even i l)
    rw [zero_add, show (2 : ℤ) ^ (2 * 1) = 4 by norm_num] at htaylor
    have hz4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr htaylor
    push_cast at hz4
    have hev := sub_eq_zero.mp hz4
    change (((MvPolynomial.pderiv j (F c)).eval (P i) : ℤ) : ZMod 4) =
      ((jacobianAtZero F c j : ℤ) : ZMod 4) + tau24 (b c * qbar i (j + 1))
    rw [hev, jacobianAtZero_apply]
    congr 1
    rw [Fin.sum_univ_two]
    have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> [left; right] <;> rfl
    rcases hj01 with rfl | rfl
    · obtain ⟨m₀, hm₀⟩ := two_dvd_pderiv_self_eval_zero (0 : Fin 2) (F c)
      have hterm0 : (((MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (F c))).eval 0 : ℤ) : ZMod 4) *
          (P i 0 : ZMod 4) = 0 := by
        rw [hm₀, hPQ i 0]
        have h40 : (((2 * m₀) * (2 * Q i 0) : ℤ) : ZMod 4) =
            (4 : ZMod 4) * ((m₀ * Q i 0 : ℤ) : ZMod 4) := by push_cast; ring
        have h4 : (4 : ZMod 4) = 0 := rfl
        simpa [Int.cast_mul] using h40.trans (by rw [h4, zero_mul])
      have hcomm10 : (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 (F c))).eval 0 =
          (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (F c))).eval 0 := by
        rw [pderiv_comm_mvPoly]
      rw [hterm0, zero_add, hcomm10, hPQ i 1]
      have h2prod :
          (((MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (F c))).eval 0 : ℤ) : ZMod 4) *
            ((2 * Q i 1 : ℤ) : ZMod 4) =
          ((2 * ((MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (F c))).eval 0 * Q i 1) : ℤ) :
            ZMod 4) := by
        push_cast; ring
      rw [h2prod, two_mul_intCast_zmod4, Int.cast_mul]
      rfl
    · obtain ⟨m₁, hm₁⟩ := two_dvd_pderiv_self_eval_zero (1 : Fin 2) (F c)
      have hterm1 : (((MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (F c))).eval 0 : ℤ) : ZMod 4) *
          (P i 1 : ZMod 4) = 0 := by
        rw [hm₁, hPQ i 1]
        have h40 : (((2 * m₁) * (2 * Q i 1) : ℤ) : ZMod 4) =
            (4 : ZMod 4) * ((m₁ * Q i 1 : ℤ) : ZMod 4) := by push_cast; ring
        have h4 : (4 : ZMod 4) = 0 := rfl
        simpa [Int.cast_mul] using h40.trans (by rw [h4, zero_mul])
      rw [hterm1, add_zero, hPQ i 0]
      have h2prod :
          (((MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (F c))).eval 0 : ℤ) : ZMod 4) *
            ((2 * Q i 0 : ℤ) : ZMod 4) =
          ((2 * ((MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (F c))).eval 0 * Q i 0) : ℤ) :
            ZMod 4) := by
        push_cast; ring
      rw [h2prod, two_mul_intCast_zmod4, Int.cast_mul]
      rfl
  rcases hdich with hD2_0 | ⟨hD2_1, hD_ne1⟩
  · have hq0 := nilpotent_affine_orbit_zero hD2_0 hqbar0 hqbar8 hqbar_step
    have hJA : ∀ i : ℕ, J i = A := fun i ↦ by
      rw [hJ_eq i, hq0 i, mixedHessianMat_zero, liftTwo_zero, add_zero]
    have hA2_mod : pi42.mapMatrix (A ^ 2) = 0 := by rw [map_pow, hAD, hD2_0]
    obtain ⟨M, hM⟩ := exists_liftTwo_of_mapMatrix_eq_zero hA2_mod
    have hA4_0 : A ^ 4 = 0 := by
      calc A ^ 4 = A ^ 2 * A ^ 2 := by rw [← pow_add]
        _ = liftTwo M * liftTwo M := by rw [hM]
        _ = 0 := liftTwo_mul_liftTwo M M
    have hprod_A4 : J (i₀ + 3) * J (i₀ + 2) * J (i₀ + 1) * J i₀ = 0 := by
      rw [hJA, hJA, hJA, hJA]
      have h4eq : A * A * A * A = A ^ 4 := by noncomm_ring
      rw [h4eq, hA4_0]
    rw [hprod_A4, Matrix.zero_mulVec] at hprod4
    have hzbar0 : zbar i₀ = 0 := neg_eq_zero.mp hprod4.symm
    apply hzmod2_ne
    ext c
    rw [← hzmod2_eq i₀ c, congrFun hzbar0 c, Pi.zero_apply, map_zero, Pi.zero_apply]
  · have hDmul1 : D * D = 1 := by simpa [sq] using hD2_1
    have h2step : ∀ i : ℕ, qbar (i + 2) = u + D *ᵥ u + qbar i := fun i ↦ by
      rw [hqbar_step (i + 1), hqbar_step i, Matrix.mulVec_add, Matrix.mulVec_mulVec, hDmul1,
        Matrix.one_mulVec, ← add_assoc]
    have hsum_q : ∀ i : ℕ, qbar (i + 2) + qbar i = u + D *ᵥ u := fun i ↦ by
      rw [h2step i, add_assoc, zmod2_vec_add_self, add_zero]
    let W := mixedHessianMat b (u + D *ᵥ u)
    let C := W * D + D * W
    have hB31 : mixedHessianMat b (qbar (i₀ + 3)) + mixedHessianMat b (qbar (i₀ + 1)) = W := by
      rw [← mixedHessianMat_add, show i₀ + 3 = (i₀ + 1) + 2 by omega, hsum_q (i₀ + 1)]
    have hB20 : mixedHessianMat b (qbar (i₀ + 2)) + mixedHessianMat b (qbar i₀) = W := by
      rw [← mixedHessianMat_add, hsum_q i₀]
    have hprod_eq : J (i₀ + 3) * J (i₀ + 2) * J (i₀ + 1) * J i₀ = 1 + liftTwo C := by
      rw [hJ_eq (i₀ + 3), hJ_eq (i₀ + 2), hJ_eq (i₀ + 1), hJ_eq i₀]
      exact four_step_product_involution A D
        (mixedHessianMat b (qbar i₀))
        (mixedHessianMat b (qbar (i₀ + 1)))
        (mixedHessianMat b (qbar (i₀ + 2)))
        (mixedHessianMat b (qbar (i₀ + 3)))
        W hAD hD2_1 hB31 hB20
    rw [hprod_eq, Matrix.add_mulVec, Matrix.one_mulVec] at hprod4
    have hCz : C *ᵥ zmod2 i₀ = zmod2 i₀ := by
      ext c
      apply tau24_injective
      have hc0 : zbar i₀ c + (liftTwo C *ᵥ zbar i₀) c = -zbar i₀ c := by
        simpa only [Pi.add_apply, Pi.neg_apply] using congrFun hprod4 c
      have hc : (liftTwo C *ᵥ zbar i₀) c = -zbar i₀ c - zbar i₀ c := eq_sub_of_add_eq' hc0
      rw [neg_sub_self_eq_tau24, liftTwo_mulVec, hzmod2_eq] at hc
      have hfun : (fun j ↦ pi42 (zbar i₀ j)) = zmod2 i₀ := funext (hzmod2_eq i₀)
      rwa [hfun] at hc
    have hC2 : C * C = 0 := involution_commutator_sq_eq_zero D hD2_1 hD_ne1 u b
    have hz0 : zmod2 i₀ = 0 := by
      calc zmod2 i₀ = C *ᵥ zmod2 i₀ := hCz.symm
        _ = C *ᵥ (C *ᵥ zmod2 i₀) := congrArg (C *ᵥ ·) hCz.symm
        _ = (C * C) *ᵥ zmod2 i₀ := Matrix.mulVec_mulVec (zmod2 i₀) C C
        _ = 0 := by rw [hC2, Matrix.zero_mulVec]
    exact hzmod2_ne hz0

/-- An integral endomorphism `g` of `𝔸^2_ℤ` fixing the origin modulo `2` whose reduced Jacobian
`D̃` at the origin has `matrixOrderG = 2` cannot have primitive period `8` at the origin. -/
theorem twoAdic_plane_period_ne_eight
    (g : 𝔸(Fin 2; Spec (.of ℤ)) ⟶ 𝔸(Fin 2; Spec (.of ℤ)))
    (hmod : ∀ c : Fin 2, (2 : ℤ) ∣ intPointEquiv 2 (zeroSection (Fin 2) (Spec (.of ℤ)) ≫ g) c)
    (hgord :
      matrixOrderG (by decide : 0 < 2)
        ((intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))) = 2) :
    primitivePeriod (endoPointStep g) (zeroSection (Fin 2) (Spec (.of ℤ))) ≠ 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hper8
  let P₀ : Spec (.of ℤ) ⟶ 𝔸(Fin 2; Spec (.of ℤ)) := zeroSection (Fin 2) (Spec (.of ℤ))
  let P : ℕ → (Fin 2 → ℤ) := fun i ↦ intPointEquiv 2 ((endoPointStep g)^[i] P₀)
  have hP0 : P 0 = 0 := intPointEquiv_zeroSection
  have hP_step : ∀ i : ℕ, P (i + 1) = fun c ↦ MvPolynomial.eval (P i) (intEndoEquiv 2 g c) :=
    fun i ↦ by
      dsimp only [P]
      rw [Function.iterate_succ_apply', endoPointStep_def, intPointEquiv_comp]
  have h8 : (endoPointStep g)^[8] P₀ = P₀ :=
    hper8 ▸ iterate_primitivePeriod (endoPointStep g) P₀
  have hP_per8 : ∀ i : ℕ, P (i + 8) = P i := fun i ↦ by
    dsimp only [P]
    rw [Function.iterate_add_apply, h8]
  have hP4_ne : P 4 ≠ 0 := by
    intro h4
    have hpt4 : (endoPointStep g)^[4] P₀ = P₀ := by
      apply (intPointEquiv 2).injective
      exact h4.trans intPointEquiv_zeroSection.symm
    have hdvd4 : 8 ∣ 4 := hper8 ▸ primitivePeriod_dvd_of_iterate_eq hpt4
    omega
  have hmodF : ∀ c : Fin 2, (2 : ℤ) ∣ (intEndoEquiv 2 g c).eval 0 := fun c ↦ by
    simpa [intPointEquiv_comp, intPointEquiv_zeroSection] using hmod c
  have hid2 : IsIdempotentElem
      (((jacobianAtZero (intEndoEquiv 2 g)).map (Int.castRingHom (ZMod 2))) ^ 2) := by
    have hid := isIdempotentElem_pow_matrixOrderG (by decide : 0 < 2)
      ((intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2)))
    rwa [hgord, intEndoJacobianAtZero_def] at hid
  have hnot1 : ¬ IsIdempotentElem
      (((jacobianAtZero (intEndoEquiv 2 g)).map (Int.castRingHom (ZMod 2))) ^ 1) := by
    intro h1
    rw [← intEndoJacobianAtZero_def] at h1
    have hmin := matrixOrderG_min (by decide : 0 < 2)
      ((intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))) (k := 1) (by decide)
      ((isDiagZeroOne_iff_isIdempotentElem _).mpr h1)
    rw [hgord] at hmin
    omega
  exact poly_plane_period_eight_false (intEndoEquiv 2 g) P hP0 hP_step hP_per8 hP4_ne hmodF hid2
    hnot1

end PlaneExclusion

end Papers.arxiv_2310_07404
