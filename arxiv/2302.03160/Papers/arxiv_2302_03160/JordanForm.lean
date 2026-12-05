module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Mikhail Neklyudov,
   Kaiming Zhao, "Stretching maps for tensors", arXiv:2302.03160,
   https://arxiv.org/abs/2302.03160. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03160.JordanClassification
public import Papers.arxiv_2302_03160.PolyGrid

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Jordan Canonical Form of Two-Factor Tensor Product Maps (Non-Zero Eigenvalues)

This module completes Section 4 of Vyacheslav Futorny, Mikhail Neklyudov, and Kaiming Zhao,
*Stretching maps for tensors* (`arXiv:2302.03160v1`), proving Part (1) of the Jordan canonical form
theorem for `\rho_{p,q}(J_p(a) \otimes J_q(b))` over `ℂ` when `ab \neq 0`:

* `isSimilar_tensorProductMap_jordan_mul_ne_zero`: for `a, b \in \mathbb{C}` with `ab \neq 0`,
  `\rho_{p,q}(J_p(a) \otimes J_q(b)) \sim \bigoplus_{k=1}^{\min(p,q)} J_{p+q-2k+1}(ab)`.

## Proof architecture

1. Under `twoMatVecEquiv`, `(\rho_{p,q}(J_p(a) \otimes J_q(b)) - ab I).mulVecLin` is conjugate to
   `L = b • U + a • V + U * V = (ab) • ((1 + a⁻¹ • U) * (1 + b⁻¹ • V) - 1)`, where `U(X) = S_p X`
   and `V(X) = X S_qᵀ` are commuting nilpotent operators of indices `p` and `q`.
2. Truncated logarithmic power series `\tilde{X} = \log(1 + a⁻¹ U)` and
   `\tilde{Y} = \log(1 + b⁻¹ V)` satisfy `\exp(\tilde{X} + \tilde{Y}) = (1 + a⁻¹ U)(1 + b⁻¹ V)`,
   so `L = (\tilde{X} + \tilde{Y}) * \Psi` with `\Psi` invertible and commuting with
   `\tilde{X} + \tilde{Y}`, giving `\ker(L^m) = \ker((\tilde{X} + \tilde{Y})^m)` for all `m`.
3. In the `\tilde{X}`- and `\tilde{Y}`-shift basis `e_{s,t}`, the Pascal-identity chain
   generators `w_k` (`0 \le k < \min(p,q)`) produce a Jordan basis of length `p + q - 2k - 1`
   for `\tilde{X} + \tilde{Y}`, matching the kernel dimensions of
   `\bigoplus_{k=1}^{\min(p,q)} J_{p+q-2k+1}(ab)`.

## Main declarations

* `Papers.«arxiv-2302.03160».isSimilar_tensorProductMap_jordan_mul_ne_zero`:
  Jordan canonical form of `\rho_{p,q}(J_p(a) \otimes J_q(b))` for `ab \neq 0`.
-/

@[expose] public section

namespace Papers.arxiv_2302_03160

open scoped Matrix TensorProduct

section NonZeroEigenvalues

private def shiftLeftOp (p q : ℕ) : Module.End ℂ (Matrix (Fin p) (Fin q) ℂ) where
  toFun X := (TauCeti.superdiagonalShift p : Matrix (Fin p) (Fin p) ℂ) * X
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

private def shiftRightOp (p q : ℕ) : Module.End ℂ (Matrix (Fin p) (Fin q) ℂ) where
  toFun X := X * (TauCeti.superdiagonalShift q : Matrix (Fin q) (Fin q) ℂ)ᵀ
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

private theorem shiftLeftOp_shiftRightOp_comm (p q : ℕ) :
    Commute (shiftLeftOp p q) (shiftRightOp p q) := by
  ext X i j
  simp [shiftLeftOp, shiftRightOp, Matrix.mul_assoc]

private theorem shiftLeftOp_pow_apply (p q s : ℕ) (X : Matrix (Fin p) (Fin q) ℂ)
    (i : Fin p) (j : Fin q) :
    ((shiftLeftOp p q ^ s) X) i j =
      if h : (i : ℕ) + s < p then X ⟨(i : ℕ) + s, h⟩ j else 0 := by
  induction s generalizing X i with
  | zero => simp [shiftLeftOp]
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hstep : (shiftLeftOp p q ((shiftLeftOp p q ^ s) X)) i j =
        ∑ r : Fin p, (TauCeti.superdiagonalShift p : Matrix (Fin p) (Fin p) ℂ) i r *
          ((shiftLeftOp p q ^ s) X) r j := rfl
    rw [hstep]
    simp_rw [ih, TauCeti.superdiagonalShift_apply, ite_mul, one_mul, zero_mul]
    split_ifs with h1
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by omega⟩]
      · simp only [↓reduceIte]
        split_ifs with h3
        · congr 1; ext; dsimp only; omega
        · omega
      · intro r _ hr
        refine ite_eq_right_iff.mpr fun hr' ↦
          False.elim (hr (Fin.ext (by dsimp only; exact hr')))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hrp := r.2
      split_ifs <;> first | rfl | omega

private theorem shiftRightOp_pow_apply (p q t : ℕ) (X : Matrix (Fin p) (Fin q) ℂ)
    (i : Fin p) (j : Fin q) :
    ((shiftRightOp p q ^ t) X) i j =
      if h : (j : ℕ) + t < q then X i ⟨(j : ℕ) + t, h⟩ else 0 := by
  induction t generalizing X j with
  | zero => simp [shiftRightOp]
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hstep : (shiftRightOp p q ((shiftRightOp p q ^ t) X)) i j =
        ∑ r : Fin q, ((shiftRightOp p q ^ t) X) i r *
          (TauCeti.superdiagonalShift q : Matrix (Fin q) (Fin q) ℂ)ᵀ r j := rfl
    rw [hstep]
    simp_rw [ih, Matrix.transpose_apply, TauCeti.superdiagonalShift_apply,
      mul_ite, mul_one, mul_zero]
    split_ifs with h1
    · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, by omega⟩]
      · simp only [↓reduceIte]
        split_ifs with h3
        · congr 1; ext; dsimp only; omega
        · omega
      · intro r _ hr
        refine ite_eq_right_iff.mpr fun hr' ↦
          False.elim (hr (Fin.ext (by dsimp only; exact hr')))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hrq := r.2
      split_ifs <;> first | rfl | omega

private theorem shiftLeftOp_pow_self (p q : ℕ) : shiftLeftOp p q ^ p = 0 := by
  ext X i j
  rw [shiftLeftOp_pow_apply]
  split_ifs with h
  · omega
  · rfl

private theorem shiftRightOp_pow_self (p q : ℕ) : shiftRightOp p q ^ q = 0 := by
  ext X i j
  rw [shiftRightOp_pow_apply]
  split_ifs with h
  · omega
  · rfl

private noncomputable def logShiftLeft (p q : ℕ) (b : ℂ) :
    Module.End ℂ (Matrix (Fin p) (Fin q) ℂ) :=
  ∑ s ∈ Finset.Ico 1 p, (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ s) • (shiftLeftOp p q ^ s)

private noncomputable def logShiftRight (p q : ℕ) (a : ℂ) :
    Module.End ℂ (Matrix (Fin p) (Fin q) ℂ) :=
  ∑ t ∈ Finset.Ico 1 q, (((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ t) • (shiftRightOp p q ^ t)

private theorem logShiftLeft_logShiftRight_comm (p q : ℕ) (a b : ℂ) :
    Commute (logShiftLeft p q b) (logShiftRight p q a) := by
  refine Commute.sum_left (s := Finset.Ico 1 p)
    (f := fun s ↦ (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ s) • (shiftLeftOp p q ^ s)) _
    fun s _ ↦ ?_
  refine Commute.sum_right (s := Finset.Ico 1 q)
    (f := fun t ↦ (((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ t) • (shiftRightOp p q ^ t)) _
    fun t _ ↦ ?_
  exact ((shiftLeftOp_shiftRightOp_comm p q).pow_pow s t).smul_left _ |>.smul_right _

private theorem logShiftLeft_pow_self (p q : ℕ) (b : ℂ) : logShiftLeft p q b ^ p = 0 := by
  let Q : Module.End ℂ (Matrix (Fin p) (Fin q) ℂ) :=
    ∑ s ∈ Finset.Ico 1 p,
      (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ s) • (shiftLeftOp p q ^ (s - 1))
  have hQ : logShiftLeft p q b = shiftLeftOp p q * Q := by
    dsimp only [logShiftLeft, Q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hs1]
  have hcomm : Commute (shiftLeftOp p q) Q := by
    dsimp only [Q]
    refine Commute.sum_right (s := Finset.Ico 1 p)
      (f := fun s ↦ (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ s) • (shiftLeftOp p q ^ (s - 1))) _
      fun s _ ↦ ?_
    exact (Commute.refl _).pow_right _ |>.smul_right _
  rw [hQ, hcomm.mul_pow, shiftLeftOp_pow_self, zero_mul]

private theorem logShiftRight_pow_self (p q : ℕ) (a : ℂ) : logShiftRight p q a ^ q = 0 := by
  let Q : Module.End ℂ (Matrix (Fin p) (Fin q) ℂ) :=
    ∑ t ∈ Finset.Ico 1 q,
      (((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ t) • (shiftRightOp p q ^ (t - 1))
  have hQ : logShiftRight p q a = shiftRightOp p q * Q := by
    dsimp only [logShiftRight, Q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
    rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel ht1]
  have hcomm : Commute (shiftRightOp p q) Q := by
    dsimp only [Q]
    refine Commute.sum_right (s := Finset.Ico 1 q)
      (f := fun t ↦ (((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ t) • (shiftRightOp p q ^ (t - 1))) _
      fun t _ ↦ ?_
    exact (Commute.refl _).pow_right _ |>.smul_right _
  rw [hQ, hcomm.mul_pow, shiftRightOp_pow_self, zero_mul]

private noncomputable def expNilpotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (N : ℕ) : Module.End ℂ V :=
  ∑ s ∈ Finset.range N, ((Nat.factorial s : ℂ)⁻¹) • (T ^ s)

private theorem expNilpotent_add {V : Type*} [AddCommGroup V] [Module ℂ V]
    {X Y : Module.End ℂ V} (hcomm : Commute X Y) {p q : ℕ}
    (hX : X ^ p = 0) (hY : Y ^ q = 0) :
    expNilpotent (X + Y) (p + q) = expNilpotent X p * expNilpotent Y q := by
  dsimp only [expNilpotent]
  rw [Finset.sum_mul_sum]
  have hanti :
      ∑ k ∈ Finset.range (p + q), ((Nat.factorial k : ℂ)⁻¹) • ((X + Y) ^ k) =
        ∑ k ∈ Finset.range (p + q),
          ∑ ab ∈ Finset.antidiagonal k,
            (((Nat.factorial ab.1 : ℂ)⁻¹) • (X ^ ab.1)) *
              (((Nat.factorial ab.2 : ℂ)⁻¹) • (Y ^ ab.2)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcomm.add_pow', Finset.smul_sum]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
    have hab' := Finset.mem_antidiagonal.mp hab
    rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    have hchoose := Nat.choose_mul_factorial_mul_factorial (show a ≤ k by omega)
    rw [show k - a = b by omega] at hchoose
    have hchooseC : (Nat.choose k a : ℂ) * (Nat.factorial a : ℂ) * (Nat.factorial b : ℂ) =
        (Nat.factorial k : ℂ) := by exact_mod_cast hchoose
    have ha0 : (Nat.factorial a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hb0 : (Nat.factorial b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hk0 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [ha0, hb0, hk0]
    linear_combination hchooseC
  have hsigma :
      (∑ x ∈ (Finset.range (p + q)).sigma Finset.antidiagonal,
        (((Nat.factorial x.2.1 : ℂ)⁻¹) • (X ^ x.2.1)) *
          (((Nat.factorial x.2.2 : ℂ)⁻¹) • (Y ^ x.2.2))) =
      ∑ k ∈ Finset.range (p + q),
        ∑ ab ∈ Finset.antidiagonal k,
          (((Nat.factorial ab.1 : ℂ)⁻¹) • (X ^ ab.1)) *
            (((Nat.factorial ab.2 : ℂ)⁻¹) • (Y ^ ab.2)) :=
    Finset.sum_sigma (Finset.range (p + q)) Finset.antidiagonal
      (fun x ↦ (((Nat.factorial x.2.1 : ℂ)⁻¹) • (X ^ x.2.1)) *
        (((Nat.factorial x.2.2 : ℂ)⁻¹) • (Y ^ x.2.2)))
  rw [hanti, ← hsigma]
  have hbij :
      (∑ ab ∈ Finset.range p ×ˢ Finset.range q,
        (((Nat.factorial ab.1 : ℂ)⁻¹) • (X ^ ab.1)) *
          (((Nat.factorial ab.2 : ℂ)⁻¹) • (Y ^ ab.2))) =
      ∑ x ∈ (Finset.range (p + q)).sigma Finset.antidiagonal,
        (((Nat.factorial x.2.1 : ℂ)⁻¹) • (X ^ x.2.1)) *
          (((Nat.factorial x.2.2 : ℂ)⁻¹) • (Y ^ x.2.2)) := by
    refine Finset.sum_bij_ne_zero
      (fun (ab : ℕ × ℕ) _ _ ↦ (⟨ab.1 + ab.2, ab⟩ : Σ _ : ℕ, ℕ × ℕ)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hab _
      simp only [Finset.mem_product, Finset.mem_range] at hab
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · intro ⟨a₁, b₁⟩ _ _ ⟨a₂, b₂⟩ _ _ h
      injection h with _ h'
    · intro ⟨k, ⟨a, b⟩⟩ hmem hne
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hmem
      have hap : a < p := by
        by_contra hnot
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hnot)
        apply hne
        rw [pow_add, hX, zero_mul, smul_zero, zero_mul]
      have hbq : b < q := by
        by_contra hnot
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hnot)
        apply hne
        rw [pow_add, hY, zero_mul, smul_zero, mul_zero]
      refine ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hap, Finset.mem_range.mpr hbq⟩,
        hne, ?_⟩
      cases hmem.2
      rfl
    · intro _ _ _
      rfl
  rw [← Finset.sum_product']
  exact hbij.symm

private noncomputable def truncLogPoly (p : ℕ) : Polynomial ℂ :=
  ∑ s ∈ Finset.Ico 1 p, Polynomial.monomial s (((-1 : ℂ) ^ (s - 1)) / (s : ℂ))

private noncomputable def truncExpLogPoly (p : ℕ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range p, ((Nat.factorial r : ℂ)⁻¹) • ((truncLogPoly p) ^ r)

private theorem derivative_pow_poly (q : Polynomial ℂ) (n : ℕ) :
    Polynomial.derivative (q ^ n) = (n : ℂ) • (q ^ (n - 1) * Polynomial.derivative q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [pow_succ', Polynomial.derivative_mul, ih]
      simp only [Nat.add_sub_cancel, pow_succ', mul_smul_comm]
      have hcomm :
          Polynomial.derivative q * (q * q ^ n) = q * (q ^ n * Polynomial.derivative q) := by
        ring
      rw [hcomm, mul_assoc q (q ^ n)]
      push_cast
      module

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simp

private theorem truncLogPoly_coeff_zero (p : ℕ) : (truncLogPoly p).coeff 0 = 0 := by
  simp only [truncLogPoly, coeff_finset_sum, Polynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
  rw [Finsupp.single_apply, ite_eq_right_iff]
  intro h
  omega

private theorem truncLogPoly_pow_coeff_lt (p r k : ℕ) (hk : k < r) :
    ((truncLogPoly p) ^ r).coeff k = 0 := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    rw [pow_succ, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    have hab' := Finset.mem_antidiagonal.mp hab
    by_cases hb : b = 0
    · subst hb
      simp [truncLogPoly_coeff_zero]
    · rw [ih a (by omega), zero_mul]

private theorem truncExpLogPoly_coeff (p : ℕ) (hp : 1 ≤ p) :
    (truncExpLogPoly p).coeff 0 = 1 ∧
      (∀ k, 1 ≤ k → k < p → (truncExpLogPoly p).coeff k = if k = 1 then 1 else 0) := by
  have hc0 : (truncExpLogPoly p).coeff 0 = 1 := by
    simp only [truncExpLogPoly, coeff_finset_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr
      change ((Nat.factorial r : ℂ)⁻¹) • ((truncLogPoly p) ^ r).coeff 0 = 0
      rw [smul_eq_mul, truncLogPoly_pow_coeff_lt p r 0 (Nat.pos_of_ne_zero hr), mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hp))
  refine ⟨hc0, ?_⟩
  have hderivL :
      Polynomial.derivative (truncLogPoly p) =
        ∑ s ∈ Finset.Ico 1 p, Polynomial.monomial (s - 1) ((-1 : ℂ) ^ (s - 1)) := by
    simp only [truncLogPoly, map_sum, Polynomial.derivative_monomial]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1
    field_simp [hs0]
  have hL_id :
      ((1 + Polynomial.X) * Polynomial.derivative (truncLogPoly p)) =
        1 - Polynomial.monomial (p - 1) ((-1 : ℂ) ^ (p - 1)) := by
    ext k
    rw [hderivL, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_one, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    have hsum_at : ∀ m : ℕ,
        (∑ s ∈ Finset.Ico 1 p, Polynomial.monomial (s - 1) ((-1 : ℂ) ^ (s - 1))).coeff m =
          if m + 1 < p then (-1 : ℂ) ^ m else 0 := by
      intro m
      simp only [coeff_finset_sum, Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hm : m + 1 < p
      · rw [Finset.sum_eq_single (m + 1)]
        · simp [hm]
        · intro s hs hne
          have hs1 := (Finset.mem_Ico.mp hs).1
          rw [ite_eq_right_iff]
          intro h
          omega
        · intro hmem
          exact False.elim (hmem (Finset.mem_Ico.mpr ⟨by omega, hm⟩))
      · simp only [hm, ↓reduceIte]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have ⟨hs1, hsp⟩ := Finset.mem_Ico.mp hs
        rw [ite_eq_right_iff]
        intro h
        omega
    rcases k with _ | k
    · rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, hsum_at 0]
      simp only [↓reduceIte, zero_add]
      rcases Nat.eq_or_lt_of_le hp with rfl | h1p
      · simp
      · have hp0 : p - 1 ≠ 0 := by omega
        simp [h1p, hp0]
    · rw [Polynomial.coeff_X_mul, hsum_at (k + 1), hsum_at k]
      by_cases hk1 : k + 1 + 1 < p
      · have hk : k + 1 < p := by omega
        have hne : p - 1 ≠ k + 1 := by omega
        simp [hk1, hk, hne, pow_succ]
      · by_cases hkp : k + 1 = p - 1
        · have hnot : ¬ (p - 1 + 1 < p) := by omega
          have hp0 : p - 1 ≠ 0 := by omega
          have h0p : 0 < p := by omega
          have hpow : (-1 : ℂ) ^ (p - 1) = -(-1 : ℂ) ^ k := by
            rw [← hkp, pow_succ]; ring
          simp [hkp, hnot, hp0, h0p, hpow]
        · have hk : ¬ k + 1 < p := by omega
          have hne : p - 1 ≠ k + 1 := Ne.symm hkp
          simp [hk1, hk, hne]
  have hderivP :
      Polynomial.derivative (truncExpLogPoly p) =
        (truncExpLogPoly p -
          ((Nat.factorial (p - 1) : ℂ)⁻¹) • ((truncLogPoly p) ^ (p - 1))) *
          Polynomial.derivative (truncLogPoly p) := by
    simp only [truncExpLogPoly, map_sum, map_smul, derivative_pow_poly]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.succ_sub_one, Nat.cast_zero, zero_smul, smul_zero,
      add_zero, add_sub_cancel_right, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [smul_mul_assoc, smul_smul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)]
  have hrec : ∀ k, k < p - 1 →
      ((k + 1 : ℂ)) * (truncExpLogPoly p).coeff (k + 1) =
        (1 - (k : ℂ)) * (truncExpLogPoly p).coeff k := by
    intro k hk
    have hmul := congrArg (fun q : Polynomial ℂ ↦ q.coeff k)
      (congrArg (fun q : Polynomial ℂ ↦ (1 + Polynomial.X) * q) hderivP)
    have hassoc :
        (1 + Polynomial.X) *
          ((truncExpLogPoly p -
              ((Nat.factorial (p - 1) : ℂ)⁻¹) • ((truncLogPoly p) ^ (p - 1))) *
            Polynomial.derivative (truncLogPoly p)) =
        (truncExpLogPoly p -
            ((Nat.factorial (p - 1) : ℂ)⁻¹) • ((truncLogPoly p) ^ (p - 1))) *
          ((1 + Polynomial.X) * Polynomial.derivative (truncLogPoly p)) := by ring
    rw [hassoc, hL_id] at hmul
    have hlhs :
        ((1 + Polynomial.X) * Polynomial.derivative (truncExpLogPoly p)).coeff k =
          (k + 1 : ℂ) * (truncExpLogPoly p).coeff (k + 1) +
            (k : ℂ) * (truncExpLogPoly p).coeff k := by
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative]
      rcases k with _ | k
      · rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
        simp
      · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        push_cast
        ring
    have hrhs :
        ((truncExpLogPoly p -
            ((Nat.factorial (p - 1) : ℂ)⁻¹) • ((truncLogPoly p) ^ (p - 1))) *
          (1 - Polynomial.monomial (p - 1) ((-1 : ℂ) ^ (p - 1)))).coeff k =
          (truncExpLogPoly p).coeff k := by
      rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_sub]
      change (truncExpLogPoly p).coeff k -
          (((Nat.factorial (p - 1) : ℂ)⁻¹) • ((truncLogPoly p) ^ (p - 1)).coeff k) - _ =
        (truncExpLogPoly p).coeff k
      rw [smul_eq_mul, truncLogPoly_pow_coeff_lt p (p - 1) k hk, mul_zero, sub_zero,
        Polynomial.coeff_mul]
      have hzero :
          (∑ x ∈ Finset.antidiagonal k,
            (truncExpLogPoly p -
              ((Nat.factorial (p - 1) : ℂ)⁻¹) • ((truncLogPoly p) ^ (p - 1))).coeff x.1 *
              (Polynomial.monomial (p - 1) ((-1 : ℂ) ^ (p - 1))).coeff x.2) = 0 := by
        refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
        have hab' := Finset.mem_antidiagonal.mp hab
        have hne : p - 1 ≠ (a, b).2 := by dsimp only at hab'; omega
        have hcoeff : (Polynomial.monomial (p - 1) ((-1 : ℂ) ^ (p - 1))).coeff (a, b).2 = 0 := by
          simp [Polynomial.coeff_monomial, hne.symm]
        rw [hcoeff, mul_zero]
      rw [hzero, sub_zero]
    rw [hlhs, hrhs] at hmul
    linear_combination hmul
  intro k hk1 hkp
  induction k with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · have h0 := hrec 0 (by omega)
      rw [hc0] at h0
      simpa using h0
    · have hn := hrec (n + 1) (by omega)
      have ihn := ih (by omega) (by omega)
      rw [ihn] at hn
      have hzero : (1 - ((n + 1 : ℕ) : ℂ)) * (if n + 1 = 1 then (1 : ℂ) else 0) = 0 := by
        split_ifs with h1
        · have hn0 : n = 0 := by omega
          subst hn0
          simp
        · simp
      rw [hzero] at hn
      have hne : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h0 : ((n + 1 + 1 : ℕ) : ℂ) * (truncExpLogPoly p).coeff (n + 2) = 0 := by
        simpa [Nat.cast_add] using hn
      have hne2 : n + 2 ≠ 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
      exact (mul_eq_zero.mp h0).resolve_left hne

private theorem expNilpotent_logShift_one_add {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : Module.End ℂ V) (p : ℕ) (hU : U ^ p = 0) (c : ℂ) :
    expNilpotent
      (∑ s ∈ Finset.Ico 1 p, (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * c ^ s) • (U ^ s)) p =
      1 + c • U := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [pow_zero] at hU
    have hone : (1 : Module.End ℂ V) = 0 := hU
    simp only [expNilpotent, Finset.range_zero, Finset.sum_empty, hone, zero_add]
    rw [← one_mul U, hone, zero_mul, smul_zero]
  have haevL :
      Polynomial.aeval (c • U) (truncLogPoly p) =
        ∑ s ∈ Finset.Ico 1 p, (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * c ^ s) • (U ^ s) := by
    simp only [truncLogPoly, map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_pow]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_mul_smul_comm, one_mul, mul_comm]
  have haevP :
      Polynomial.aeval (c • U) (truncExpLogPoly p) =
        expNilpotent
          (∑ s ∈ Finset.Ico 1 p, (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * c ^ s) • (U ^ s)) p := by
    simp only [truncExpLogPoly, map_sum, map_smul, map_pow, haevL, expNilpotent]
  rw [← haevP, Polynomial.aeval_eq_sum_range]
  let N := max p ((truncExpLogPoly p).natDegree + 1)
  have hsumN :
      ∑ i ∈ Finset.range ((truncExpLogPoly p).natDegree + 1),
        (truncExpLogPoly p).coeff i • (c • U) ^ i =
      ∑ k ∈ Finset.range p, (truncExpLogPoly p).coeff k • (c • U) ^ k := by
    have h1 :
        ∑ i ∈ Finset.range ((truncExpLogPoly p).natDegree + 1),
          (truncExpLogPoly p).coeff i • (c • U) ^ i =
        ∑ i ∈ Finset.range N, (truncExpLogPoly p).coeff i • (c • U) ^ i := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun k _ hk ↦ ?_
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega), zero_smul]
    have h2 :
        ∑ k ∈ Finset.range p, (truncExpLogPoly p).coeff k • (c • U) ^ k =
        ∑ k ∈ Finset.range N, (truncExpLogPoly p).coeff k • (c • U) ^ k := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun k _ hk ↦ ?_
      have hkp : p ≤ k := by simp at hk; omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkp
      rw [pow_add, smul_pow, hU, smul_zero, zero_mul, smul_zero]
    rw [h1, h2]
  rw [hsumN]
  obtain ⟨hc0, hck⟩ := truncExpLogPoly_coeff p hp
  rcases eq_or_ne p 1 with rfl | hp2
  · rw [pow_one] at hU
    simp [hc0, hU]
  have hp2' : 2 ≤ p := by omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp), hc0, pow_zero, one_smul]
  have h1mem : 1 ∈ (Finset.range p).erase 0 :=
    Finset.mem_erase.mpr ⟨Nat.one_ne_zero, Finset.mem_range.mpr hp2'⟩
  rw [← Finset.add_sum_erase _ _ h1mem, hck 1 le_rfl hp2',
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), pow_one, one_smul]
  have hrest :
      ∑ k ∈ ((Finset.range p).erase 0).erase 1,
        (truncExpLogPoly p).coeff k • (c • U) ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_range] at hk
    rw [hck k (by omega) hk.2.2, ite_eq_right_iff.mpr (fun h ↦ absurd h hk.1), zero_smul]
  rw [hrest, add_zero]

private theorem ker_lrMulOp_sub_mul_pow_eq {p q : ℕ} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (m : ℕ) :
    LinearMap.ker
      ((lrMulOp (Matrix.upperJordanBlock p a) (Matrix.upperJordanBlock q b) -
        (a * b) • (1 : Module.End ℂ (Matrix (Fin p) (Fin q) ℂ))) ^ m) =
      LinearMap.ker ((logShiftLeft p q a + logShiftRight p q b) ^ m) := by
  let U := shiftLeftOp p q
  let V := shiftRightOp p q
  let X := logShiftLeft p q a
  let Y := logShiftRight p q b
  have hL :
      lrMulOp (Matrix.upperJordanBlock p a) (Matrix.upperJordanBlock q b) -
        (a * b) • (1 : Module.End ℂ _) =
      (a * b) • ((1 + a⁻¹ • U) * (1 + b⁻¹ • V) - 1) := by
    refine LinearMap.ext fun M ↦ ?_
    have hlr : lrMulOp (Matrix.upperJordanBlock p a) (Matrix.upperJordanBlock q b) M =
        Matrix.upperJordanBlock p a * M * (Matrix.upperJordanBlock q b)ᵀ := rfl
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hlr]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      LinearMap.add_apply, U, V, shiftLeftOp, shiftRightOp, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.upperJordanBlock_def, Matrix.scalar_apply,
      Matrix.transpose_add, Matrix.diagonal_transpose]
    set Sp : Matrix (Fin p) (Fin p) ℂ := TauCeti.superdiagonalShift p
    set Sq : Matrix (Fin q) (Fin q) ℂ := TauCeti.superdiagonalShift q
    have hdiagR : ∀ Z : Matrix (Fin p) (Fin q) ℂ,
        Z * Matrix.diagonal (fun _ : Fin q ↦ b) = b • Z := by
      intro Z; ext r c; simp [Matrix.mul_diagonal, mul_comm]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hdiagR, hdiagR]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.diagonal_mul, Matrix.mul_assoc]
    have ha' : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    have hb' : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
    calc
      ((b * (a * M i j) + b * (Sp * M) i j) +
          (a * (M * Sqᵀ) i j + (Sp * (M * Sqᵀ)) i j)) - a * b * M i j
        = (a * a⁻¹) * (b * (Sp * M) i j) +
          (b * b⁻¹) * (a * (M * Sqᵀ) i j) +
          (a * a⁻¹) * (b * b⁻¹) * (Sp * (M * Sqᵀ)) i j := by
          rw [ha', hb']; ring
      _ = (a * b) * ((M i j + b⁻¹ * (M * Sqᵀ) i j +
          a⁻¹ * ((Sp * M) i j + b⁻¹ * (Sp * (M * Sqᵀ)) i j)) - M i j) := by ring
  have h1U : expNilpotent X p = 1 + a⁻¹ • U :=
    expNilpotent_logShift_one_add U p (shiftLeftOp_pow_self p q) a⁻¹
  have h1V : expNilpotent Y q = 1 + b⁻¹ • V :=
    expNilpotent_logShift_one_add V q (shiftRightOp_pow_self p q) b⁻¹
  have hexp : (1 + a⁻¹ • U) * (1 + b⁻¹ • V) = expNilpotent (X + Y) (p + q) := by
    rw [← h1U, ← h1V, ← expNilpotent_add (logShiftLeft_logShiftRight_comm p q b a)
      (logShiftLeft_pow_self p q a) (logShiftRight_pow_self p q b)]
  have hXY_nil : (X + Y) ^ (p + q) = 0 := by
    rw [(logShiftLeft_logShiftRight_comm p q b a).add_pow']
    refine Finset.sum_eq_zero fun ⟨s, t⟩ hst ↦ ?_
    have hst' := Finset.mem_antidiagonal.mp hst
    by_cases hsp : p ≤ s
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hsp
      rw [pow_add, logShiftLeft_pow_self, zero_mul, zero_mul, smul_zero]
    · have htq : q ≤ t := by omega
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le htq
      rw [pow_add, logShiftRight_pow_self, zero_mul, mul_zero, smul_zero]
  let Ψ : Module.End ℂ (Matrix (Fin p) (Fin q) ℂ) :=
    (a * b) • ∑ s ∈ Finset.range (p + q - 1),
      ((Nat.factorial (s + 1) : ℂ)⁻¹) • ((X + Y) ^ s)
  have hfactor :
      lrMulOp (Matrix.upperJordanBlock p a) (Matrix.upperJordanBlock q b) -
        (a * b) • (1 : Module.End ℂ _) = (X + Y) * Ψ := by
    rw [hL, hexp]
    rcases Nat.eq_zero_or_pos (p + q) with hpq0 | hpqpos
    · have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      subst hp0; subst hq0
      have hone : (1 : Module.End ℂ (Matrix (Fin 0) (Fin 0) ℂ)) = 0 := by
        ext M i; exact Fin.elim0 i
      simp [expNilpotent, Ψ, hone]
    · dsimp only [expNilpotent, Ψ]
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpqpos.ne'
      rw [hn, Finset.sum_range_succ', Nat.succ_sub_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
        inv_one, one_smul, add_sub_cancel_right, mul_smul_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_smul_comm, ← pow_succ']
  have hcommΨ : Commute (X + Y) Ψ := by
    dsimp only [Ψ]
    refine Commute.smul_right ?_ _
    refine Commute.sum_right (s := Finset.range (p + q - 1))
      (f := fun s ↦ ((Nat.factorial (s + 1) : ℂ)⁻¹) • ((X + Y) ^ s)) _ fun s _ ↦ ?_
    exact (Commute.refl _).pow_right s |>.smul_right _
  have hΨ_sub :
      Ψ - (a * b) • (1 : Module.End ℂ _) =
        (X + Y) * ((a * b) • ∑ s ∈ Finset.Ico 1 (p + q - 1),
          ((Nat.factorial (s + 1) : ℂ)⁻¹) • ((X + Y) ^ (s - 1))) := by
    rcases le_or_gt (p + q - 1) 1 with hle | hgt
    · have h0 : Finset.Ico 1 (p + q - 1) = ∅ := Finset.Ico_eq_empty_of_le hle
      rw [h0, Finset.sum_empty, smul_zero, mul_zero, sub_eq_zero]
      dsimp only [Ψ]
      rcases Nat.eq_zero_or_pos (p + q - 1) with hz | hpos
      · rw [hz, Finset.range_zero, Finset.sum_empty, smul_zero]
        have hone : (1 : Module.End ℂ (Matrix (Fin p) (Fin q) ℂ)) = 0 := by
          ext M i j
          have hpq : p = 0 ∨ q = 0 := by omega
          rcases hpq with rfl | rfl
          · exact Fin.elim0 i
          · exact Fin.elim0 j
        simp [hone]
      · have heq1 : p + q - 1 = 1 := by omega
        rw [heq1, Finset.range_one, Finset.sum_singleton]
        simp
    · dsimp only [Ψ]
      have hsplit :
          ∑ s ∈ Finset.range (p + q - 1), ((Nat.factorial (s + 1) : ℂ)⁻¹) • ((X + Y) ^ s) =
            1 + ∑ s ∈ Finset.Ico 1 (p + q - 1),
              ((Nat.factorial (s + 1) : ℂ)⁻¹) • ((X + Y) ^ s) := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ p + q - 1), Finset.range_one,
          Finset.sum_singleton]
        simp
      rw [hsplit, smul_add, add_sub_cancel_left, mul_smul_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hs1]
  have hΨ_ker : ∀ k : ℕ, LinearMap.ker (Ψ ^ k) = ⊥ := by
    intro k
    have hnilΨ : (Ψ - (a * b) • (1 : Module.End ℂ _)) ^ (p + q) = 0 := by
      rw [hΨ_sub]
      have hc : Commute (X + Y) ((a * b) • ∑ s ∈ Finset.Ico 1 (p + q - 1),
          ((Nat.factorial (s + 1) : ℂ)⁻¹) • ((X + Y) ^ (s - 1))) := by
        refine Commute.smul_right ?_ _
        refine Commute.sum_right (s := Finset.Ico 1 (p + q - 1))
          (f := fun s ↦ ((Nat.factorial (s + 1) : ℂ)⁻¹) • ((X + Y) ^ (s - 1))) _ fun s _ ↦ ?_
        exact (Commute.refl _).pow_right _ |>.smul_right _
      rw [hc.mul_pow, hXY_nil, zero_mul]
    have hker := nilpotent_sub_scalar_pow_ker_eq_bot
      (Ψ - (a * b) • (1 : Module.End ℂ _)) hnilΨ (neg_ne_zero.mpr (mul_ne_zero ha hb)) k
    have hsub : (Ψ - (a * b) • (1 : Module.End ℂ _)) - (-(a * b)) • (1 : Module.End ℂ _) = Ψ := by
      rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
    rwa [hsub] at hker
  rw [hfactor, hcommΨ.mul_pow]
  ext M
  simp only [LinearMap.mem_ker, mul_apply_eq_comp]
  constructor
  · intro hM
    have h0 : ((X + Y) ^ m) M ∈ LinearMap.ker (Ψ ^ m) := by
      rw [LinearMap.mem_ker]
      have hcomm' : Commute ((X + Y) ^ m) (Ψ ^ m) := hcommΨ.pow_pow m m
      rw [← mul_apply_eq_comp, ← hcomm'.eq, mul_apply_eq_comp]
      exact hM
    rw [hΨ_ker m, Submodule.mem_bot] at h0
    exact h0
  · intro hM
    have hcomm' : Commute ((X + Y) ^ m) (Ψ ^ m) := hcommΨ.pow_pow m m
    rw [← mul_apply_eq_comp, hcomm'.eq, mul_apply_eq_comp]
    change ((Ψ ^ m) (((logShiftLeft p q a + logShiftRight p q b) ^ m) M)) = 0
    rw [hM, map_zero]

/-! #### Jordan basis for `\log(1 + b⁻¹ U) + \log(1 + a⁻¹ V)` -/

private noncomputable def logShiftBasisVec {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (a b : ℂ) (s : Fin p) (t : Fin q) : Matrix (Fin p) (Fin q) ℂ :=
  ((logShiftLeft p q b) ^ (p - 1 - (s : ℕ)))
    (((logShiftRight p q a) ^ (q - 1 - (t : ℕ)))
      (Matrix.single ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ 1))

private theorem logShiftLeft_logShiftBasisVec {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (a b : ℂ) (s : Fin p) (t : Fin q) :
    logShiftLeft p q b (logShiftBasisVec hp hq a b s t) =
      if hs : 0 < (s : ℕ) then logShiftBasisVec hp hq a b ⟨(s : ℕ) - 1, by omega⟩ t else 0 := by
  dsimp only [logShiftBasisVec]
  split_ifs with hs
  · have hidx : p - 1 - ((s : ℕ) - 1) = (p - 1 - (s : ℕ)) + 1 := by omega
    rw [hidx, pow_succ', mul_apply_eq_comp]
  · have hs0 : (s : ℕ) = 0 := by omega
    have hidx : (p - 1 - (s : ℕ)) + 1 = p := by omega
    rw [← mul_apply_eq_comp, ← pow_succ', hidx, logShiftLeft_pow_self, LinearMap.zero_apply]

private theorem logShiftRight_logShiftBasisVec {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (a b : ℂ) (s : Fin p) (t : Fin q) :
    logShiftRight p q a (logShiftBasisVec hp hq a b s t) =
      if ht : 0 < (t : ℕ) then logShiftBasisVec hp hq a b s ⟨(t : ℕ) - 1, by omega⟩ else 0 := by
  dsimp only [logShiftBasisVec]
  have hcomm : Commute ((logShiftLeft p q b) ^ (p - 1 - (s : ℕ))) (logShiftRight p q a) :=
    (logShiftLeft_logShiftRight_comm p q a b).pow_left _
  rw [← mul_apply_eq_comp, ← hcomm.eq, mul_apply_eq_comp]
  split_ifs with ht
  · have hidx : q - 1 - ((t : ℕ) - 1) = (q - 1 - (t : ℕ)) + 1 := by omega
    rw [hidx, pow_succ', mul_apply_eq_comp]
  · have ht0 : (t : ℕ) = 0 := by omega
    have hidx : (q - 1 - (t : ℕ)) + 1 = q := by omega
    calc
      ((logShiftLeft p q b ^ (p - 1 - (s : ℕ))) * logShiftRight p q a)
          (((logShiftRight p q a) ^ (q - 1 - (t : ℕ)))
            (Matrix.single ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
              ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ 1))
        = (logShiftLeft p q b ^ (p - 1 - (s : ℕ)))
            (((logShiftRight p q a) ^ (q - 1 - (t : ℕ) + 1))
              (Matrix.single ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
                ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ 1)) := by
          rw [mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      _ = 0 := by
          rw [hidx, logShiftRight_pow_self, LinearMap.zero_apply, map_zero]

private theorem logShiftLeft_pow_exists_expand (p q α : ℕ) (b : ℂ) :
    ∃ c : ℕ → ℂ,
      (logShiftLeft p q b) ^ α =
        (b⁻¹ ^ α) • (shiftLeftOp p q ^ α) +
          ∑ r ∈ Finset.Ico (α + 1) p, c r • (shiftLeftOp p q ^ r) := by
  induction α with
  | zero =>
    refine ⟨fun _ ↦ 0, ?_⟩
    simp
  | succ α ih =>
    obtain ⟨c, hc⟩ := ih
    let d : ℕ → ℂ := fun k ↦
      ∑ s ∈ Finset.Ico 1 p,
        (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ s) *
          (if s + α = k then b⁻¹ ^ α else if α + 1 ≤ k - s ∧ k - s < p ∧ s + (k - s) = k then
            c (k - s) else 0)
    refine ⟨d, ?_⟩
    rw [pow_succ', hc, mul_add]
    dsimp only [logShiftLeft]
    rw [Finset.sum_mul]
    have hsplit1 :
        ∑ s ∈ Finset.Ico 1 p,
            (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ s) • (shiftLeftOp p q ^ s) *
              ((b⁻¹ ^ α) • (shiftLeftOp p q ^ α)) =
          (b⁻¹ ^ (α + 1)) • (shiftLeftOp p q ^ (α + 1)) +
            ∑ s ∈ Finset.Ico 2 p,
              (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ (s + α)) •
                (shiftLeftOp p q ^ (s + α)) := by
      rcases le_or_gt p 1 with hp1 | hp2
      · have h0 : Finset.Ico 1 p = ∅ := Finset.Ico_eq_empty_of_le hp1
        have h0' : Finset.Ico 2 p = ∅ := Finset.Ico_eq_empty_of_le (by omega)
        have hpow : shiftLeftOp p q ^ (α + 1) = 0 := by
          rcases Nat.eq_zero_or_pos p with rfl | hp
          · ext M i; exact Fin.elim0 i
          · have hp' : p = 1 := by omega
            subst hp'
            rw [pow_succ, show shiftLeftOp 1 q = 0 by simpa using shiftLeftOp_pow_self 1 q,
              mul_zero]
        simp [h0, h0', hpow]
      · have h1mem : 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨le_rfl, hp2⟩
        have herase : (Finset.Ico 1 p).erase 1 = Finset.Ico 2 p := by
          ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
        rw [← Finset.add_sum_erase _ _ h1mem, herase]
        congr 1
        · simp only [Nat.sub_self, pow_zero, Nat.cast_one, div_one, pow_one, one_mul,
            smul_mul_smul_comm]
          rw [← pow_succ', ← pow_succ']
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [smul_mul_smul_comm, mul_assoc, ← pow_add, ← pow_add]
    rw [hsplit1, add_assoc]
    congr 1
    have hico2 :
        ∑ s ∈ Finset.Ico 2 p,
          (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ (s + α)) • (shiftLeftOp p q ^ (s + α)) =
        ∑ s ∈ Finset.Ico 1 p,
          if s ∈ Finset.Ico 2 p then
            (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ (s + α)) • (shiftLeftOp p q ^ (s + α))
          else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext s
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [hico2]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    dsimp only [d]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm (s := Finset.Ico (α + 1 + 1) p)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have ⟨hs1, hsp0⟩ := Finset.mem_Ico.mp hs
    have hleft :
        (if s ∈ Finset.Ico 2 p then
          (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ (s + α)) • (shiftLeftOp p q ^ (s + α)) else 0) =
        ∑ k ∈ Finset.Ico (α + 1 + 1) p,
          ((((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ s) *
            (if s + α = k then b⁻¹ ^ α else 0)) • (shiftLeftOp p q ^ k) := by
      by_cases hsp : 2 ≤ s ∧ s + α < p
      · have hs2 : s ∈ Finset.Ico 2 p := Finset.mem_Ico.mpr ⟨hsp.1, hsp0⟩
        simp only [hs2, ↓reduceIte]
        rw [Finset.sum_eq_single (s + α)]
        · simp only [↓reduceIte, mul_assoc, ← pow_add]
        · intro k _ hk
          simp only [hk.symm, ↓reduceIte, mul_zero, zero_smul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_Ico.mpr ⟨by omega, hsp.2⟩))
      · have hlhs0 :
            (if s ∈ Finset.Ico 2 p then
              (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ (s + α)) • (shiftLeftOp p q ^ (s + α))
            else 0) = 0 := by
          by_cases h2 : 2 ≤ s
          · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show p ≤ s + α by omega)
            simp only [he, pow_add, shiftLeftOp_pow_self, zero_mul, smul_zero, ite_self]
          · exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp h).1 h2
        rw [hlhs0]
        refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
        have ⟨hk1, hkp⟩ := Finset.mem_Ico.mp hk
        have hne : s + α ≠ k := by omega
        simp only [hne, ↓reduceIte, mul_zero, zero_smul]
    have hright :
        (∑ r ∈ Finset.Ico (α + 1) p,
          (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ s) • (shiftLeftOp p q ^ s) *
            (c r • (shiftLeftOp p q ^ r))) =
        ∑ k ∈ Finset.Ico (α + 1 + 1) p,
          ((((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ s) *
            (if α + 1 ≤ k - s ∧ k - s < p ∧ s + (k - s) = k then c (k - s) else 0)) •
            (shiftLeftOp p q ^ k) := by
      have hterm :
          ∑ r ∈ Finset.Ico (α + 1) p,
            (((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ s) • (shiftLeftOp p q ^ s) *
              (c r • (shiftLeftOp p q ^ r)) =
          ∑ r ∈ Finset.Ico (α + 1) p,
            if s + r < p then
              ((((-1 : ℂ) ^ (s - 1)) / (s : ℂ) * b⁻¹ ^ s) * c r) •
                (shiftLeftOp p q ^ (s + r))
            else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [smul_mul_smul_comm, ← pow_add]
        split_ifs with hsr
        · rfl
        · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hsr)
          rw [he, pow_add, shiftLeftOp_pow_self, zero_mul, smul_zero]
      rw [hterm]
      refine Finset.sum_bij_ne_zero (fun r hr _ ↦ s + r) ?_ ?_ ?_ ?_
      · intro r hr hne
        have hr' := Finset.mem_Ico.mp hr
        have hsr : s + r < p := by
          by_contra hnot
          simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hne
        exact Finset.mem_Ico.mpr ⟨by omega, hsr⟩
      · intro r₁ _ _ r₂ _ _ heq; omega
      · intro k hk hne
        have hk' := Finset.mem_Ico.mp hk
        have hcond : α + 1 ≤ k - s ∧ k - s < p ∧ s + (k - s) = k := by
          by_contra hnot
          simp only [hnot, ↓reduceIte, mul_zero, zero_smul, ne_eq, not_true_eq_false] at hne
        refine ⟨k - s, Finset.mem_Ico.mpr ⟨hcond.1, hcond.2.1⟩, ?_, hcond.2.2⟩
        simp only [hcond, and_self, ↓reduceIte] at hne
        rw [hcond.2.2, ite_eq_left_iff.mpr (fun h ↦ absurd hk'.2 h)]
        exact hne
      · intro r hr hne
        have hsr : s + r < p := by
          by_contra hnot
          simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hne
        have hr' := Finset.mem_Ico.mp hr
        simp only [hsr, ↓reduceIte, Nat.add_sub_cancel_left]
        simp only [hr'.1, hr'.2, and_true, ↓reduceIte]
    rw [hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul, ← mul_add]
    congr 2
    by_cases heq : s + α = k
    · have hnot : ¬ (α + 1 ≤ k - s ∧ k - s < p ∧ s + (k - s) = k) := by omega
      simp only [heq, ↓reduceIte, hnot, add_zero]
    · simp only [heq, ↓reduceIte, zero_add]

private theorem logShiftRight_pow_exists_expand (p q β : ℕ) (a : ℂ) :
    ∃ c : ℕ → ℂ,
      (logShiftRight p q a) ^ β =
        (a⁻¹ ^ β) • (shiftRightOp p q ^ β) +
          ∑ r ∈ Finset.Ico (β + 1) q, c r • (shiftRightOp p q ^ r) := by
  induction β with
  | zero =>
    refine ⟨fun _ ↦ 0, ?_⟩
    simp
  | succ β ih =>
    obtain ⟨c, hc⟩ := ih
    let d : ℕ → ℂ := fun k ↦
      ∑ t ∈ Finset.Ico 1 q,
        (((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ t) *
          (if t + β = k then a⁻¹ ^ β else if β + 1 ≤ k - t ∧ k - t < q ∧ t + (k - t) = k then
            c (k - t) else 0)
    refine ⟨d, ?_⟩
    rw [pow_succ', hc, mul_add]
    dsimp only [logShiftRight]
    rw [Finset.sum_mul]
    have hsplit1 :
        ∑ t ∈ Finset.Ico 1 q,
            (((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ t) • (shiftRightOp p q ^ t) *
              ((a⁻¹ ^ β) • (shiftRightOp p q ^ β)) =
          (a⁻¹ ^ (β + 1)) • (shiftRightOp p q ^ (β + 1)) +
            ∑ t ∈ Finset.Ico 2 q,
              (((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ (t + β)) •
                (shiftRightOp p q ^ (t + β)) := by
      rcases le_or_gt q 1 with hq1 | hq2
      · have h0 : Finset.Ico 1 q = ∅ := Finset.Ico_eq_empty_of_le hq1
        have h0' : Finset.Ico 2 q = ∅ := Finset.Ico_eq_empty_of_le (by omega)
        have hpow : shiftRightOp p q ^ (β + 1) = 0 := by
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · ext M i j; exact Fin.elim0 j
          · have hq' : q = 1 := by omega
            subst hq'
            rw [pow_succ, show shiftRightOp p 1 = 0 by simpa using shiftRightOp_pow_self p 1,
              mul_zero]
        simp [h0, h0', hpow]
      · have h1mem : 1 ∈ Finset.Ico 1 q := Finset.mem_Ico.mpr ⟨le_rfl, hq2⟩
        have herase : (Finset.Ico 1 q).erase 1 = Finset.Ico 2 q := by
          ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
        rw [← Finset.add_sum_erase _ _ h1mem, herase]
        congr 1
        · simp only [Nat.sub_self, pow_zero, Nat.cast_one, div_one, pow_one, one_mul,
            smul_mul_smul_comm]
          rw [← pow_succ', ← pow_succ']
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [smul_mul_smul_comm, mul_assoc, ← pow_add, ← pow_add]
    rw [hsplit1, add_assoc]
    congr 1
    have hico2 :
        ∑ t ∈ Finset.Ico 2 q,
          (((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ (t + β)) • (shiftRightOp p q ^ (t + β)) =
        ∑ t ∈ Finset.Ico 1 q,
          if t ∈ Finset.Ico 2 q then
            (((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ (t + β)) • (shiftRightOp p q ^ (t + β))
          else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [hico2]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    dsimp only [d]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm (s := Finset.Ico (β + 1 + 1) q)]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ⟨ht1, htq0⟩ := Finset.mem_Ico.mp ht
    have hleft :
        (if t ∈ Finset.Ico 2 q then
          (((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ (t + β)) • (shiftRightOp p q ^ (t + β)) else 0) =
        ∑ k ∈ Finset.Ico (β + 1 + 1) q,
          ((((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ t) *
            (if t + β = k then a⁻¹ ^ β else 0)) • (shiftRightOp p q ^ k) := by
      by_cases htq : 2 ≤ t ∧ t + β < q
      · have ht2 : t ∈ Finset.Ico 2 q := Finset.mem_Ico.mpr ⟨htq.1, htq0⟩
        simp only [ht2, ↓reduceIte]
        rw [Finset.sum_eq_single (t + β)]
        · simp only [↓reduceIte, mul_assoc, ← pow_add]
        · intro k _ hk
          simp only [hk.symm, ↓reduceIte, mul_zero, zero_smul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_Ico.mpr ⟨by omega, htq.2⟩))
      · have hlhs0 :
            (if t ∈ Finset.Ico 2 q then
              (((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ (t + β)) • (shiftRightOp p q ^ (t + β))
            else 0) = 0 := by
          by_cases h2 : 2 ≤ t
          · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show q ≤ t + β by omega)
            simp only [he, pow_add, shiftRightOp_pow_self, zero_mul, smul_zero, ite_self]
          · exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp h).1 h2
        rw [hlhs0]
        refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
        have ⟨hk1, hkq⟩ := Finset.mem_Ico.mp hk
        have hne : t + β ≠ k := by omega
        simp only [hne, ↓reduceIte, mul_zero, zero_smul]
    have hright :
        (∑ r ∈ Finset.Ico (β + 1) q,
          (((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ t) • (shiftRightOp p q ^ t) *
            (c r • (shiftRightOp p q ^ r))) =
        ∑ k ∈ Finset.Ico (β + 1 + 1) q,
          ((((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ t) *
            (if β + 1 ≤ k - t ∧ k - t < q ∧ t + (k - t) = k then c (k - t) else 0)) •
            (shiftRightOp p q ^ k) := by
      have hterm :
          ∑ r ∈ Finset.Ico (β + 1) q,
            (((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ t) • (shiftRightOp p q ^ t) *
              (c r • (shiftRightOp p q ^ r)) =
          ∑ r ∈ Finset.Ico (β + 1) q,
            if t + r < q then
              ((((-1 : ℂ) ^ (t - 1)) / (t : ℂ) * a⁻¹ ^ t) * c r) •
                (shiftRightOp p q ^ (t + r))
            else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [smul_mul_smul_comm, ← pow_add]
        split_ifs with htr
        · rfl
        · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp htr)
          rw [he, pow_add, shiftRightOp_pow_self, zero_mul, smul_zero]
      rw [hterm]
      refine Finset.sum_bij_ne_zero (fun r hr _ ↦ t + r) ?_ ?_ ?_ ?_
      · intro r hr hne
        have hr' := Finset.mem_Ico.mp hr
        have htr : t + r < q := by
          by_contra hnot
          simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hne
        exact Finset.mem_Ico.mpr ⟨by omega, htr⟩
      · intro r₁ _ _ r₂ _ _ heq; omega
      · intro k hk hne
        have hk' := Finset.mem_Ico.mp hk
        have hcond : β + 1 ≤ k - t ∧ k - t < q ∧ t + (k - t) = k := by
          by_contra hnot
          simp only [hnot, ↓reduceIte, mul_zero, zero_smul, ne_eq, not_true_eq_false] at hne
        refine ⟨k - t, Finset.mem_Ico.mpr ⟨hcond.1, hcond.2.1⟩, ?_, hcond.2.2⟩
        simp only [hcond, and_self, ↓reduceIte] at hne
        rw [hcond.2.2, ite_eq_left_iff.mpr (fun h ↦ absurd hk'.2 h)]
        exact hne
      · intro r hr hne
        have htr : t + r < q := by
          by_contra hnot
          simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hne
        have hr' := Finset.mem_Ico.mp hr
        simp only [htr, ↓reduceIte, Nat.add_sub_cancel_left]
        simp only [hr'.1, hr'.2, and_true, ↓reduceIte]
    rw [hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul, ← mul_add]
    congr 2
    by_cases heq : t + β = k
    · have hnot : ¬ (β + 1 ≤ k - t ∧ k - t < q ∧ t + (k - t) = k) := by omega
      simp only [heq, ↓reduceIte, hnot, add_zero]
    · simp only [heq, ↓reduceIte, zero_add]

private theorem logShiftBasisVec_triangular {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (a b : ℂ) (s i : Fin p) (t j : Fin q) :
    (logShiftBasisVec hp hq a b s t i j =
      if s = i ∧ t = j then
        (b⁻¹ ^ (p - 1 - (s : ℕ))) * (a⁻¹ ^ (q - 1 - (t : ℕ)))
      else logShiftBasisVec hp hq a b s t i j) ∧
    ((s : ℕ) < (i : ℕ) ∨ (t : ℕ) < (j : ℕ) → logShiftBasisVec hp hq a b s t i j = 0) := by
  have hshift_entry : ∀ (α β : ℕ),
      ((shiftLeftOp p q ^ α) ((shiftRightOp p q ^ β)
        (Matrix.single ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
          ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ (1 : ℂ)))) i j =
        if (i : ℕ) + α = p - 1 ∧ (j : ℕ) + β = q - 1 then 1 else 0 := by
    intro α β
    rw [shiftLeftOp_pow_apply]
    split_ifs with h1 h2
    · rw [shiftRightOp_pow_apply]
      split_ifs with h3
      · simp only [Matrix.single_apply, h2.1, h2.2, and_self, ↓reduceIte]
      · omega
    · rw [shiftRightOp_pow_apply]
      split_ifs with h3
      · simp only [Matrix.single_apply, Fin.ext_iff]
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      · rfl
    · omega
    · rfl
  obtain ⟨cL, hcL⟩ := logShiftLeft_pow_exists_expand p q (p - 1 - (s : ℕ)) b
  obtain ⟨cR, hcR⟩ := logShiftRight_pow_exists_expand p q (q - 1 - (t : ℕ)) a
  have heval :
      logShiftBasisVec hp hq a b s t i j =
        ((b⁻¹ ^ (p - 1 - (s : ℕ))) * (a⁻¹ ^ (q - 1 - (t : ℕ)))) *
          (if (i : ℕ) + (p - 1 - (s : ℕ)) = p - 1 ∧
              (j : ℕ) + (q - 1 - (t : ℕ)) = q - 1 then 1 else 0) +
        (b⁻¹ ^ (p - 1 - (s : ℕ))) *
          ∑ rR ∈ Finset.Ico (q - 1 - (t : ℕ) + 1) q,
            cR rR * (if (i : ℕ) + (p - 1 - (s : ℕ)) = p - 1 ∧ (j : ℕ) + rR = q - 1 then 1 else 0) +
        (a⁻¹ ^ (q - 1 - (t : ℕ))) *
          ∑ rL ∈ Finset.Ico (p - 1 - (s : ℕ) + 1) p,
            cL rL * (if (i : ℕ) + rL = p - 1 ∧ (j : ℕ) + (q - 1 - (t : ℕ)) = q - 1 then 1 else 0) +
        ∑ rL ∈ Finset.Ico (p - 1 - (s : ℕ) + 1) p,
          ∑ rR ∈ Finset.Ico (q - 1 - (t : ℕ) + 1) q,
            cL rL * cR rR * (if (i : ℕ) + rL = p - 1 ∧ (j : ℕ) + rR = q - 1 then 1 else 0) := by
    dsimp only [logShiftBasisVec]
    rw [hcL, hcR]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, map_add, map_smul,
      map_sum, hshift_entry]
    have hdouble :
        (∑ rR ∈ Finset.Ico (q - 1 - (t : ℕ) + 1) q,
          cR rR * ∑ rL ∈ Finset.Ico (p - 1 - (s : ℕ) + 1) p,
            cL rL * if (i : ℕ) + rL = p - 1 ∧ (j : ℕ) + rR = q - 1 then (1 : ℂ) else 0) =
        ∑ rL ∈ Finset.Ico (p - 1 - (s : ℕ) + 1) p,
          ∑ rR ∈ Finset.Ico (q - 1 - (t : ℕ) + 1) q,
            cL rL * cR rR * if (i : ℕ) + rL = p - 1 ∧ (j : ℕ) + rR = q - 1 then 1 else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rL _ ↦ Finset.sum_congr rfl fun rR _ ↦ by ring
    have hcommR :
        (∑ rR ∈ Finset.Ico (q - 1 - (t : ℕ) + 1) q,
          cR rR * (b⁻¹ ^ (p - 1 - (s : ℕ))) *
            (if (i : ℕ) + (p - 1 - (s : ℕ)) = p - 1 ∧ (j : ℕ) + rR = q - 1 then (1 : ℂ) else 0)) =
        ∑ rR ∈ Finset.Ico (q - 1 - (t : ℕ) + 1) q,
          (b⁻¹ ^ (p - 1 - (s : ℕ))) * cR rR *
            (if (i : ℕ) + (p - 1 - (s : ℕ)) = p - 1 ∧ (j : ℕ) + rR = q - 1 then 1 else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc] at *
    rw [hdouble, hcommR]
    ring
  refine ⟨?_, ?_⟩
  · by_cases hst : s = i ∧ t = j
    · obtain ⟨rfl, rfl⟩ := hst
      simp only [and_self, ↓reduceIte]
      have hcond0 : (s : ℕ) + (p - 1 - (s : ℕ)) = p - 1 ∧
          (t : ℕ) + (q - 1 - (t : ℕ)) = q - 1 := ⟨by omega, by omega⟩
      have hsumR :
          ∑ rR ∈ Finset.Ico (q - 1 - (t : ℕ) + 1) q,
            cR rR * (if (s : ℕ) + (p - 1 - (s : ℕ)) = p - 1 ∧ (t : ℕ) + rR = q - 1 then 1 else 0) =
            0 := by
        refine Finset.sum_eq_zero fun rR hrR ↦ ?_
        have hrR' := (Finset.mem_Ico.mp hrR).1
        simp [show (t : ℕ) + rR ≠ q - 1 by omega]
      have hsumL :
          ∑ rL ∈ Finset.Ico (p - 1 - (s : ℕ) + 1) p,
            cL rL * (if (s : ℕ) + rL = p - 1 ∧ (t : ℕ) + (q - 1 - (t : ℕ)) = q - 1 then 1 else 0) =
            0 := by
        refine Finset.sum_eq_zero fun rL hrL ↦ ?_
        have hrL' := (Finset.mem_Ico.mp hrL).1
        simp [show (s : ℕ) + rL ≠ p - 1 by omega]
      have hsumLR :
          ∑ rL ∈ Finset.Ico (p - 1 - (s : ℕ) + 1) p,
            ∑ rR ∈ Finset.Ico (q - 1 - (t : ℕ) + 1) q,
              cL rL * cR rR * (if (s : ℕ) + rL = p - 1 ∧ (t : ℕ) + rR = q - 1 then 1 else 0) =
            0 := by
        refine Finset.sum_eq_zero fun rL hrL ↦ Finset.sum_eq_zero fun rR _ ↦ ?_
        have hrL' := (Finset.mem_Ico.mp hrL).1
        simp [show (s : ℕ) + rL ≠ p - 1 by omega]
      rw [heval, ite_eq_left_iff.mpr (fun h ↦ absurd hcond0 h), mul_one, hsumR, mul_zero,
        add_zero, hsumL, mul_zero, add_zero, hsumLR, add_zero]
    · simp [hst]
  · intro hlt
    have hcond0 : ¬ ((i : ℕ) + (p - 1 - (s : ℕ)) = p - 1 ∧
        (j : ℕ) + (q - 1 - (t : ℕ)) = q - 1) := by omega
    have hsumR :
        ∑ rR ∈ Finset.Ico (q - 1 - (t : ℕ) + 1) q,
          cR rR * (if (i : ℕ) + (p - 1 - (s : ℕ)) = p - 1 ∧ (j : ℕ) + rR = q - 1 then 1 else 0) =
          0 := by
      refine Finset.sum_eq_zero fun rR hrR ↦ ?_
      have hrR' := (Finset.mem_Ico.mp hrR).1
      simp [show ¬ ((i : ℕ) + (p - 1 - (s : ℕ)) = p - 1 ∧ (j : ℕ) + rR = q - 1) by omega]
    have hsumL :
        ∑ rL ∈ Finset.Ico (p - 1 - (s : ℕ) + 1) p,
          cL rL * (if (i : ℕ) + rL = p - 1 ∧ (j : ℕ) + (q - 1 - (t : ℕ)) = q - 1 then 1 else 0) =
          0 := by
      refine Finset.sum_eq_zero fun rL hrL ↦ ?_
      have hrL' := (Finset.mem_Ico.mp hrL).1
      simp [show ¬ ((i : ℕ) + rL = p - 1 ∧ (j : ℕ) + (q - 1 - (t : ℕ)) = q - 1) by omega]
    have hsumLR :
        ∑ rL ∈ Finset.Ico (p - 1 - (s : ℕ) + 1) p,
          ∑ rR ∈ Finset.Ico (q - 1 - (t : ℕ) + 1) q,
            cL rL * cR rR * (if (i : ℕ) + rL = p - 1 ∧ (j : ℕ) + rR = q - 1 then 1 else 0) =
          0 := by
      refine Finset.sum_eq_zero fun rL hrL ↦ Finset.sum_eq_zero fun rR hrR ↦ ?_
      have hrL' := (Finset.mem_Ico.mp hrL).1
      have hrR' := (Finset.mem_Ico.mp hrR).1
      simp [show ¬ ((i : ℕ) + rL = p - 1 ∧ (j : ℕ) + rR = q - 1) by omega]
    rw [heval, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond0), mul_zero, zero_add, hsumR,
      mul_zero, zero_add, hsumL, mul_zero, zero_add, hsumLR]

private theorem linearIndependent_logShiftBasisVec {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearIndependent ℂ (fun st : Fin p × Fin q ↦ logShiftBasisVec hp hq a b st.1 st.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hnot
  push Not at hnot
  let S : Finset (Fin p × Fin q) := Finset.univ.filter fun st ↦ c st ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨st, hst⟩ := hnot
    exact ⟨st, Finset.mem_filter.mpr ⟨Finset.mem_univ st, hst⟩⟩
  obtain ⟨st₀, hst₀, hmax⟩ := Finset.exists_max_image S (fun st ↦ (st.1 : ℕ) + (st.2 : ℕ)) hS
  have heval := congrFun (congrFun hsum st₀.1) st₀.2
  rw [Matrix.sum_apply, Finset.sum_eq_single st₀] at heval
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at heval
    have hdiag := (logShiftBasisVec_triangular hp hq a b st₀.1 st₀.1 st₀.2 st₀.2).1
    simp only [and_self, ↓reduceIte] at hdiag
    rw [hdiag] at heval
    have hne0 : c st₀ * ((b⁻¹ ^ (p - 1 - (st₀.1 : ℕ))) * (a⁻¹ ^ (q - 1 - (st₀.2 : ℕ)))) ≠ 0 :=
      mul_ne_zero (Finset.mem_filter.mp hst₀).2
        (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) (pow_ne_zero _ (inv_ne_zero ha)))
    exact hne0 heval
  · intro st _ hne
    by_cases hcst : c st = 0
    · simp [hcst]
    · have hstS : st ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ st, hcst⟩
      have hle := hmax st hstS
      have hlt : (st.1 : ℕ) < (st₀.1 : ℕ) ∨ (st.2 : ℕ) < (st₀.2 : ℕ) := by
        by_contra hge
        push Not at hge
        apply hne
        ext
        · omega
        · omega
      rw [Matrix.smul_apply, smul_eq_mul,
        (logShiftBasisVec_triangular hp hq a b st.1 st₀.1 st.2 st₀.2).2 hlt, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ st₀))

private noncomputable def polyGridToMat {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (a b : ℂ) :
    (Fin p × Fin q → ℂ) →ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ where
  toFun f := ∑ st : Fin p × Fin q,
    (f st * (Nat.factorial (st.1 : ℕ) : ℂ) * (Nat.factorial (st.2 : ℕ) : ℂ)) •
      logShiftBasisVec hp hq a b st.1 st.2
  map_add' f g := by
    simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun st _ ↦ ?_
    rw [smul_smul]; ring_nf

private theorem polyGridToMat_bijective {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Bijective (polyGridToMat hp hq a b) := by
  have hinj : Function.Injective (polyGridToMat hp hq a b) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hlin := Fintype.linearIndependent_iff.mp
      (linearIndependent_logShiftBasisVec hp hq ha hb) _ hf
    ext st
    have h0 := hlin st
    have hs0 : (Nat.factorial (st.1 : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have ht0 : (Nat.factorial (st.2 : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right ht0)).resolve_right hs0
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  simp [Module.finrank_matrix, Fintype.card_prod]

private theorem logShiftSum_polyGridToMat {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (a b : ℂ) (f : Fin p × Fin q → ℂ) :
    (logShiftLeft p q b + logShiftRight p q a) (polyGridToMat hp hq a b f) =
      polyGridToMat hp hq a b (polyGridDeriv p q f) := by
  dsimp only [polyGridToMat, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearMap.add_apply, map_sum, map_sum]
  simp_rw [map_smul, logShiftLeft_logShiftBasisVec, logShiftRight_logShiftBasisVec]
  have hL :
      (∑ st : Fin p × Fin q,
        (f st * (Nat.factorial (st.1 : ℕ) : ℂ) * (Nat.factorial (st.2 : ℕ) : ℂ)) •
          if hs : 0 < (st.1 : ℕ) then
            logShiftBasisVec hp hq a b ⟨(st.1 : ℕ) - 1, by omega⟩ st.2
          else 0) =
      ∑ st : Fin p × Fin q,
        ((if h1 : (st.1 : ℕ) + 1 < p then
          (((st.1 : ℕ) + 1 : ℂ)) * f (⟨(st.1 : ℕ) + 1, h1⟩, st.2) else 0) *
          (Nat.factorial (st.1 : ℕ) : ℂ) * (Nat.factorial (st.2 : ℕ) : ℂ)) •
          logShiftBasisVec hp hq a b st.1 st.2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    nth_rw 2 [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only
    have hL1 :
        (∑ x : Fin p,
          (f (x, t) * (Nat.factorial (x : ℕ) : ℂ) * (Nat.factorial (t : ℕ) : ℂ)) •
            if hs : 0 < (x : ℕ) then
              logShiftBasisVec hp hq a b ⟨(x : ℕ) - 1, by omega⟩ t
            else 0) =
        ∑ s ∈ Finset.range p,
          (f (⟨s % p, Nat.mod_lt s hp⟩, t) * (Nat.factorial s : ℂ) * (Nat.factorial (t : ℕ) : ℂ)) •
            if hs : 0 < s then
              logShiftBasisVec hp hq a b ⟨(s - 1) % p, Nat.mod_lt _ hp⟩ t
            else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx1 : (⟨(x : ℕ) % p, Nat.mod_lt (x : ℕ) hp⟩ : Fin p) = x :=
        Fin.ext (Nat.mod_eq_of_lt x.2)
      simp only [hx1]
      split_ifs with hs
      · have hx2 :
            (⟨((x : ℕ) - 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨(x : ℕ) - 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hx2]
      · rfl
    have hL2 :
        (∑ x : Fin p,
          ((if h1 : (x : ℕ) + 1 < p then (((x : ℕ) + 1 : ℂ)) * f (⟨(x : ℕ) + 1, h1⟩, t) else 0) *
            (Nat.factorial (x : ℕ) : ℂ) * (Nat.factorial (t : ℕ) : ℂ)) •
            logShiftBasisVec hp hq a b x t) =
        ∑ s ∈ Finset.range p,
          ((if h1 : s + 1 < p then (((s + 1 : ℂ)) * f (⟨s + 1, h1⟩, t)) else 0) *
            (Nat.factorial s : ℂ) * (Nat.factorial (t : ℕ) : ℂ)) •
            logShiftBasisVec hp hq a b ⟨s % p, Nat.mod_lt s hp⟩ t := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx1 : (⟨(x : ℕ) % p, Nat.mod_lt (x : ℕ) hp⟩ : Fin p) = x :=
        Fin.ext (Nat.mod_eq_of_lt x.2)
      rw [hx1]
    rw [hL1, hL2]
    rcases Nat.eq_zero_or_pos p with hp0 | hppos
    · omega
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hppos.ne'
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceDIte, smul_zero, add_zero, zero_mul, zero_smul]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs' := Finset.mem_range.mp hs
      have hpos : 0 < s + 1 := by omega
      have hlt : s + 1 < n + 1 := by omega
      simp only [hpos, hlt, ↓reduceDIte, Nat.add_sub_cancel, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (by omega : s < n + 1), Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      congr 1; ring
  have hR :
      (∑ st : Fin p × Fin q,
        (f st * (Nat.factorial (st.1 : ℕ) : ℂ) * (Nat.factorial (st.2 : ℕ) : ℂ)) •
          if ht : 0 < (st.2 : ℕ) then
            logShiftBasisVec hp hq a b st.1 ⟨(st.2 : ℕ) - 1, by omega⟩
          else 0) =
      ∑ st : Fin p × Fin q,
        ((if h2 : (st.2 : ℕ) + 1 < q then
          (((st.2 : ℕ) + 1 : ℂ)) * f (st.1, ⟨(st.2 : ℕ) + 1, h2⟩) else 0) *
          (Nat.factorial (st.1 : ℕ) : ℂ) * (Nat.factorial (st.2 : ℕ) : ℂ)) •
          logShiftBasisVec hp hq a b st.1 st.2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only
    have hR1 :
        (∑ y : Fin q,
          (f (s, y) * (Nat.factorial (s : ℕ) : ℂ) * (Nat.factorial (y : ℕ) : ℂ)) •
            if ht : 0 < (y : ℕ) then
              logShiftBasisVec hp hq a b s ⟨(y : ℕ) - 1, by omega⟩
            else 0) =
        ∑ t ∈ Finset.range q,
          (f (s, ⟨t % q, Nat.mod_lt t hq⟩) * (Nat.factorial (s : ℕ) : ℂ) * (Nat.factorial t : ℂ)) •
            if ht : 0 < t then
              logShiftBasisVec hp hq a b s ⟨(t - 1) % q, Nat.mod_lt _ hq⟩
            else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hy1 : (⟨(y : ℕ) % q, Nat.mod_lt (y : ℕ) hq⟩ : Fin q) = y :=
        Fin.ext (Nat.mod_eq_of_lt y.2)
      simp only [hy1]
      split_ifs with ht
      · have hy2 :
            (⟨((y : ℕ) - 1) % q, Nat.mod_lt _ hq⟩ : Fin q) = ⟨(y : ℕ) - 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hy2]
      · rfl
    have hR2 :
        (∑ y : Fin q,
          ((if h2 : (y : ℕ) + 1 < q then (((y : ℕ) + 1 : ℂ)) * f (s, ⟨(y : ℕ) + 1, h2⟩) else 0) *
            (Nat.factorial (s : ℕ) : ℂ) * (Nat.factorial (y : ℕ) : ℂ)) •
            logShiftBasisVec hp hq a b s y) =
        ∑ t ∈ Finset.range q,
          ((if h2 : t + 1 < q then (((t + 1 : ℂ)) * f (s, ⟨t + 1, h2⟩)) else 0) *
            (Nat.factorial (s : ℕ) : ℂ) * (Nat.factorial t : ℂ)) •
            logShiftBasisVec hp hq a b s ⟨t % q, Nat.mod_lt t hq⟩ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hy1 : (⟨(y : ℕ) % q, Nat.mod_lt (y : ℕ) hq⟩ : Fin q) = y :=
        Fin.ext (Nat.mod_eq_of_lt y.2)
      rw [hy1]
    rw [hR1, hR2]
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · omega
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceDIte, smul_zero, add_zero, zero_mul, zero_smul]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' := Finset.mem_range.mp ht
      have hpos : 0 < t + 1 := by omega
      have hlt : t + 1 < n + 1 := by omega
      simp only [hpos, hlt, ↓reduceDIte, Nat.add_sub_cancel, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (by omega : t < n + 1), Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      congr 1; ring
  rw [hL, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun st _ ↦ ?_
  rw [polyGridDeriv_apply, ← add_smul]
  congr 1; ring

private theorem finrank_ker_logShiftSum_pow (p q : ℕ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (m : ℕ) :
    Module.finrank ℂ (LinearMap.ker ((logShiftLeft p q b + logShiftRight p q a) ^ m)) =
      ∑ k : Fin (min p q), min m (p + q - 2 * (k : ℕ) - 1) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [Module.finrank_zero_of_subsingleton]
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [Module.finrank_zero_of_subsingleton]
    · let e := LinearEquiv.ofBijective (polyGridToMat hp hq a b)
        (polyGridToMat_bijective hp hq ha hb)
      have hpow : ∀ f : Fin p × Fin q → ℂ,
          ((logShiftLeft p q b + logShiftRight p q a) ^ m) (e f) =
            e (((polyGridDeriv p q) ^ m) f) := by
        intro f
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', mul_apply_eq_comp, ihm]
          simp only [LinearEquiv.ofBijective_apply, e]
          rw [pow_succ', mul_apply_eq_comp]
          exact logShiftSum_polyGridToMat hp hq a b ((polyGridDeriv p q ^ m) f)
      let eKer : LinearMap.ker ((polyGridDeriv p q) ^ m) ≃ₗ[ℂ]
          LinearMap.ker ((logShiftLeft p q b + logShiftRight p q a) ^ m) :=
        { toFun := fun x ↦ ⟨e x.1, by
            rw [LinearMap.mem_ker, hpow, LinearMap.mem_ker.mp x.2, map_zero]⟩
          invFun := fun y ↦ ⟨e.symm y.1, by
            rw [LinearMap.mem_ker]
            apply e.injective
            rw [← hpow, e.apply_symm_apply, LinearMap.mem_ker.mp y.2, map_zero]⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
          map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.1) }
      rw [← eKer.finrank_eq, finrank_ker_polyGridDeriv_pow]

/-- **Theorem (Part 1)**: For `a, b \in \mathbb{C}` with `a b \neq 0`,
`\rho_{p,q}(J_p(a) \otimes J_q(b))` is similar to
`\bigoplus_{k=1}^{\min(p,q)} J_{p+q-2k+1}(ab)`. -/
theorem isSimilar_tensorProductMap_jordan_mul_ne_zero (p q : ℕ) {a b : ℂ} (hab : a * b ≠ 0) :
    Matrix.IsSimilar
      (tensorProductMap ![p, q]
        (⨂ₜ[ℂ] s : Fin 2,
          twoMat (Matrix.upperJordanBlock p a) (Matrix.upperJordanBlock q b) s))
      (Matrix.jordanNormalMatrix
        (fun k : Fin (min p q) ↦ p + q - 2 * (k : ℕ) - 1)
        (fun _ : Fin (min p q) ↦ a * b)
        (sum_min_jordanSizes p q)) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  refine isSimilar_of_finrank_ker_sub_pow_eq _ _ _ (sum_min_jordanSizes p q)
    (fun k ↦ by have := k.2; omega) fun ν m ↦ ?_
  rw [finrank_ker_sub_pow_eq_finrank_lrMulOp]
  by_cases hν : a * b = ν
  · subst hν
    simp only [Finset.filter_true]
    rw [ker_lrMulOp_sub_mul_pow_eq ha hb m, finrank_ker_logShiftSum_pow p q hb ha m]
  · simp only [hν, Finset.filter_false, Finset.sum_empty]
    let L : Module.End ℂ (Matrix (Fin p) (Fin q) ℂ) :=
      lrMulOp (Matrix.upperJordanBlock p a) (Matrix.upperJordanBlock q b) -
        (a * b) • (1 : Module.End ℂ _)
    have hLnil : L ^ (p + q) = 0 := by
      refine LinearMap.ext fun M ↦ ?_
      rw [LinearMap.zero_apply, ← LinearMap.mem_ker]
      dsimp only [L]
      rw [ker_lrMulOp_sub_mul_pow_eq ha hb (p + q), LinearMap.mem_ker]
      have hnil : (logShiftLeft p q a + logShiftRight p q b) ^ (p + q) = 0 := by
        rw [(logShiftLeft_logShiftRight_comm p q b a).add_pow']
        refine Finset.sum_eq_zero fun ⟨s, t⟩ hst ↦ ?_
        have hst' := Finset.mem_antidiagonal.mp hst
        by_cases hsp : p ≤ s
        · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hsp
          rw [pow_add, logShiftLeft_pow_self, zero_mul, zero_mul, smul_zero]
        · have htq : q ≤ t := by omega
          obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le htq
          rw [pow_add, logShiftRight_pow_self, zero_mul, mul_zero, smul_zero]
      rw [hnil, LinearMap.zero_apply]
    have hsub : lrMulOp (Matrix.upperJordanBlock p a) (Matrix.upperJordanBlock q b) -
        ν • (1 : Module.End ℂ _) = L - (ν - a * b) • (1 : Module.End ℂ _) := by
      dsimp only [L]; rw [sub_smul]; abel
    rw [hsub, nilpotent_sub_scalar_pow_ker_eq_bot L hLnil (sub_ne_zero.mpr (Ne.symm hν)) m,
      finrank_bot]

end NonZeroEigenvalues

end Papers.arxiv_2302_03160
