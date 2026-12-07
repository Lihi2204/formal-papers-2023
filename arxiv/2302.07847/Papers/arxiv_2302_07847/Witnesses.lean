/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila,
"Controlled *-K-operator frame for End_A^*(H)", arXiv:2302.07847,
https://arxiv.org/abs/2302.07847. Original paper copyright (c) 2023 Hatim Labrigui, Mohamed
Rossafi, Abdeslam Touri, and Nadia Assila, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2302_07847.Defs
public import PaperLib.Analysis.HilbertCStarModule.L2
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Papers.arxiv_2302_07847.Transformations
import Papers.arxiv_2302_07847.RangeAndInvertibility
import PaperLib.Analysis.HilbertCStarModule.Surjectivity

/-!
# Noncommutative Infinite-Dimensional Intended-Domain Witnesses (`arXiv:2302.07847`)

This module constructs genuine concrete realizations of the paper's theorems on infinite-dimensional
Hilbert `C*`-modules over a noncommutative `C*`-algebra: over `A = CStarMatrix (Fin 2) (Fin 2) ℂ`
and `H = L2 ℕ A A`, non-scalar positive invertible operators `C, C' ∈ GL⁺(H)` and coordinate
frames jointly satisfy the hypotheses of Theorems 1–4 and Proposition 4 without vacuity.

## Main declarations

* `Papers.arxiv_2302_07847.diagCStarMatrix`, `Papers.arxiv_2302_07847.rightMulL2`,
  `Papers.arxiv_2302_07847.coordProjL2`: canonical noncommutative matrix and $\ell^2$-module
  operators.
* `Papers.arxiv_2302_07847.noncommutative_controlledFrame_joint_witness`,
  `Papers.arxiv_2302_07847.noncommutative_transfer_joint_witness`: joint satisfiability
  witnesses on infinite-dimensional Hilbert modules over a noncommutative `C*`-algebra.

## Source correspondence

* Joint satisfiability of Theorems 1–4 and Proposition 4 —
  `noncommutative_controlledFrame_joint_witness`, `noncommutative_transfer_joint_witness`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace
open Filter Topology

namespace Papers.arxiv_2302_07847

open CStarModule

section NoncommutativeWitnesses

/-- `2 × 2` diagonal matrix over `ℂ` inside `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
@[expose] def diagCStarMatrix (a b : ℂ) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i = j then (if i = 0 then a else b) else 0)

@[simp, grind =]
lemma diagCStarMatrix_apply (a b : ℂ) (i j : Fin 2) :
    diagCStarMatrix a b i j = if i = j then (if i = 0 then a else b) else 0 := rfl

private lemma diagCStarMatrix_mul (a₁ b₁ a₂ b₂ : ℂ) :
    diagCStarMatrix a₁ b₁ * diagCStarMatrix a₂ b₂ = diagCStarMatrix (a₁ * a₂) (b₁ * b₂) := by
  ext i j
  rw [CStarMatrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma diagCStarMatrix_star_real (a b : ℝ) :
    star (diagCStarMatrix a b) = diagCStarMatrix a b := by
  ext i j
  rw [CStarMatrix.star_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma diagCStarMatrix_real_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ diagCStarMatrix a b := by
  let s := diagCStarMatrix (Real.sqrt a) (Real.sqrt b)
  have hsq : star s * s = diagCStarMatrix a b := by
    rw [diagCStarMatrix_star_real, diagCStarMatrix_mul]
    congr 1 <;> exact_mod_cast Real.mul_self_sqrt (by assumption)
  rw [← hsq]
  exact star_mul_self_nonneg s

private lemma diagCStarMatrix_one_one :
    diagCStarMatrix (1 : ℂ) 1 = (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagCStarMatrix_apply, CStarMatrix.one_apply_eq, CStarMatrix.one_apply_ne]

private lemma reflection_mul_self :
    diagCStarMatrix (1 : ℂ) (-1) * diagCStarMatrix 1 (-1) = 1 := by
  rw [diagCStarMatrix_mul]
  norm_num
  exact diagCStarMatrix_one_one

private lemma reflection_star :
    star (diagCStarMatrix (1 : ℂ) (-1)) = diagCStarMatrix 1 (-1) := by
  have h : star (diagCStarMatrix ((1 : ℝ) : ℂ) ((-1 : ℝ) : ℂ)) =
      diagCStarMatrix ((1 : ℝ) : ℂ) ((-1 : ℝ) : ℂ) :=
    diagCStarMatrix_star_real 1 (-1)
  norm_num at h
  exact h

private lemma diagCStarMatrix_half_one_star :
    star (diagCStarMatrix (1 / 2 : ℂ) 1) = diagCStarMatrix (1 / 2 : ℂ) 1 := by
  have h : star (diagCStarMatrix ((1 / 2 : ℝ) : ℂ) ((1 : ℝ) : ℂ)) =
      diagCStarMatrix ((1 / 2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) :=
    diagCStarMatrix_star_real (1 / 2) 1
  norm_num at h
  exact h

private lemma tsum_sub_nonneg_of_term_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {f g : ℕ → A} (hf : Summable f) (hg : Summable g)
    (hfg : ∀ k : ℕ, 0 ≤ f k - g k) : 0 ≤ (∑' k : ℕ, f k) - ∑' k : ℕ, g k := by
  change (∑' k : ℕ, f k) - ∑' k : ℕ, g k ∈ {a : A | 0 ≤ a}
  refine CStarAlgebra.isClosed_nonneg.mem_of_tendsto (hf.hasSum.sub hg.hasSum) ?_
  refine Eventually.of_forall fun s ↦ ?_
  change 0 ≤ ∑ k ∈ s, (f k - g k)
  exact Finset.sum_nonneg fun k _ ↦ hfg k

private lemma summable_of_nonneg_le_smul {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {u v : ℕ → A} (hu : ∀ n : ℕ, 0 ≤ u n) {c : ℝ} (hc : 0 ≤ c)
    (huv : ∀ n : ℕ, u n ≤ c • v n) (hv : Summable v) : Summable u := by
  rw [summable_iff_vanishing_norm] at hv ⊢
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := hv (ε / (c + 1)) (by positivity)
  refine ⟨s₀, fun t ht ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ n ∈ t, u n := Finset.sum_nonneg fun n _ ↦ hu n
  have hsum_le : ∑ n ∈ t, u n ≤ c • ∑ n ∈ t, v n := by
    rw [Finset.smul_sum]
    exact Finset.sum_le_sum fun n _ ↦ huv n
  have hnorm_le : ‖∑ n ∈ t, u n‖ ≤ c * ‖∑ n ∈ t, v n‖ := by
    calc ‖∑ n ∈ t, u n‖ ≤ ‖c • ∑ n ∈ t, v n‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg hsum_le hsum_nn
      _ = c * ‖∑ n ∈ t, v n‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
  calc ‖∑ n ∈ t, u n‖ ≤ c * ‖∑ n ∈ t, v n‖ := hnorm_le
    _ ≤ c * (ε / (c + 1)) := by gcongr; exact (hs₀ t ht).le
    _ = (c / (c + 1)) * ε := by ring
    _ < 1 * ε := by
        gcongr
        rw [div_lt_one (by linarith)]
        linarith
    _ = ε := one_mul ε

/-- Right multiplication by `M : A` on `L2 ℕ A A`, yielding an `A`-adjointable endomorphism
whose adjoint is right multiplication by `star M`. -/
@[expose] noncomputable def rightMulL2 {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (M : A) : AdjointableEnd A (L2 ℕ A A) :=
  let act : A → L2 ℕ A A → L2 ℕ A A := fun N x ↦ ⟨fun i ↦ x i * N, by
    have hbd : ∀ i : ℕ, ⟪x i * N, x i * N⟫_A ≤ ‖N‖ ^ 2 • ⟪x i, x i⟫_A := by
      intro i
      have hN_le : N * star N ≤ ‖N‖ ^ 2 • (1 : A) := by
        have hst := CStarAlgebra.star_mul_le_algebraMap_norm_sq (star N)
        simpa [Algebra.algebraMap_eq_smul_one] using hst
      have hconj := CStarAlgebra.conjugate_le_conjugate (x i) hN_le
      have hlhs : x i * (N * star N) * star (x i) = ⟪x i * N, x i * N⟫_A := by
        rw [WithCStarModule.inner_def, star_mul]
        simp only [mul_assoc]
      have hrhs : x i * (‖N‖ ^ 2 • (1 : A)) * star (x i) = ‖N‖ ^ 2 • ⟪x i, x i⟫_A := by
        rw [WithCStarModule.inner_def, mul_smul_comm, mul_one, smul_mul_assoc]
      rwa [hlhs, hrhs] at hconj
    exact summable_of_nonneg_le_smul (fun _ ↦ inner_self_nonneg) (sq_nonneg _) hbd
      x.summable_inner⟩
  AdjointableMap.ofIsAdjointPair (act M) (act (star M)) fun x y ↦ by
    rw [L2.inner_eq_tsum, L2.inner_eq_tsum]
    refine tsum_congr fun i ↦ ?_
    dsimp [act]
    simp only [WithCStarModule.inner_def, star_mul, mul_assoc]

@[simp, grind =]
lemma rightMulL2_apply {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M : A) (x : L2 ℕ A A) (i : ℕ) : rightMulL2 M x i = x i * M := rfl

@[simp, grind =]
lemma rightMulL2_adjoint_apply {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M : A) (x : L2 ℕ A A) (i : ℕ) : (rightMulL2 M).adjoint x i = x i * star M := rfl

private lemma rightMulL2_mul {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M N : A) : rightMulL2 M * rightMulL2 N = rightMulL2 (N * M) := by
  ext x i
  simp [AdjointableMap.mul_apply, mul_assoc]

private lemma isPosInvertible_rightMulL2_diag {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsPosInvertible
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix a b)) := by
  let S : CStarMatrix (Fin 2) (Fin 2) ℂ := diagCStarMatrix (Real.sqrt a) (Real.sqrt b)
  have hS_star : star S = S := diagCStarMatrix_star_real _ _
  have hS_sq : S * S = diagCStarMatrix a b := by
    rw [diagCStarMatrix_mul]
    congr 1 <;> exact_mod_cast Real.mul_self_sqrt (by positivity)
  refine ⟨?_, ?_⟩
  · rw [AdjointableEnd.nonneg_iff_forall_inner_self_nonneg]
    intro x
    have hmul : rightMulL2 (diagCStarMatrix a b) = star (rightMulL2 S) * rightMulL2 S := by
      ext y i
      simp [AdjointableMap.mul_apply, AdjointableMap.star_apply, hS_star, hS_sq, mul_assoc]
    rw [hmul, AdjointableMap.mul_apply, AdjointableMap.star_apply,
      ← (rightMulL2 S).inner_map_left]
    exact inner_self_nonneg
  · refine ⟨⟨rightMulL2 (diagCStarMatrix a b),
      rightMulL2 (diagCStarMatrix ((a : ℂ)⁻¹) ((b : ℂ)⁻¹)), ?_, ?_⟩, rfl⟩
    · rw [rightMulL2_mul, diagCStarMatrix_mul]
      have ha1 : (a : ℂ)⁻¹ * (a : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ ha.ne'
      have hb1 : (b : ℂ)⁻¹ * (b : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hb.ne'
      rw [ha1, hb1, diagCStarMatrix_one_one]
      ext x i
      simp
    · rw [rightMulL2_mul, diagCStarMatrix_mul]
      have ha1 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := by exact_mod_cast mul_inv_cancel₀ ha.ne'
      have hb1 : (b : ℂ) * (b : ℂ)⁻¹ = 1 := by exact_mod_cast mul_inv_cancel₀ hb.ne'
      rw [ha1, hb1, diagCStarMatrix_one_one]
      ext x i
      simp

/-- Coordinate projection `x ↦ L2.single k (x k)` on `L2 ℕ A A`. -/
@[expose] noncomputable def coordProjL2 {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (k : ℕ) : AdjointableEnd A (L2 ℕ A A) :=
  AdjointableMap.ofIsAdjointPair (fun x ↦ L2.single k (x k)) (fun x ↦ L2.single k (x k))
    fun x y ↦ by rw [L2.inner_single_left, L2.inner_single_right]

@[simp, grind =]
lemma coordProjL2_apply {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (k : ℕ) (x : L2 ℕ A A) : coordProjL2 (A := A) k x = L2.single k (x k) := rfl

@[simp, grind =]
lemma coordProjL2_adjoint_apply {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (k : ℕ) (x : L2 ℕ A A) : (coordProjL2 (A := A) k).adjoint x = L2.single k (x k) := rfl

private lemma coordProjL2_comm_rightMulL2 {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (k : ℕ) (M : A) :
    rightMulL2 M * coordProjL2 k = coordProjL2 k * rightMulL2 M := by
  ext x i
  simp only [AdjointableMap.mul_apply, rightMulL2_apply, coordProjL2_apply]
  by_cases hi : i = k
  · subst hi; simp
  · simp [L2.single_apply_of_ne hi]

private lemma nonscalar_rightMulL2_diag {a b : ℂ} (hab : a ≠ b) :
    ∀ z : ℂ, rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix a b) ≠ z • 1 := by
  intro z hz
  let x : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    L2.single 0 (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)
  have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
    (congrArg (fun f : AdjointableEnd (CStarMatrix (Fin 2) (Fin 2) ℂ) _ ↦ (f x) 0) hz)
  have h11 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 1)
    (congrArg (fun f : AdjointableEnd (CStarMatrix (Fin 2) (Fin 2) ℂ) _ ↦ (f x) 0) hz)
  simp only [x, rightMulL2_apply, L2.single_apply_self, one_mul, diagCStarMatrix_apply,
    AdjointableMap.smul_apply', AdjointableMap.one_apply, L2.smul_complex_apply,
    CStarMatrix.smul_apply, CStarMatrix.one_apply_eq, smul_eq_mul, mul_one, ↓reduceIte,
    Fin.isValue] at h00 h11
  simp only [Fin.one_eq_zero_iff] at h11
  exact hab (h00.trans h11.symm)

private lemma diagCStarMatrix_two_three_star :
    star (diagCStarMatrix (2 : ℂ) 3) = diagCStarMatrix 2 3 := by
  have h : star (diagCStarMatrix ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ)) =
      diagCStarMatrix ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ) :=
    diagCStarMatrix_star_real 2 3
  norm_num at h
  exact h

private lemma controlledFrame_witness_K_adj_le
    (x : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ)) :
    ⟪(rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
        (diagCStarMatrix (1 / 2 : ℂ) 1)).adjoint x,
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
        (diagCStarMatrix (1 / 2 : ℂ) 1)).adjoint x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) ≤
      ⟪x, x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  let K := rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1)
  rw [L2.inner_eq_tsum, L2.inner_eq_tsum, ← sub_nonneg]
  refine tsum_sub_nonneg_of_term_nonneg x.summable_inner (K.adjoint x).summable_inner fun k ↦ ?_
  have hk_eq : ⟪K.adjoint x k, K.adjoint x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) =
      x k * diagCStarMatrix (1 / 4 : ℂ) 1 * star (x k) := by
    simp only [K, rightMulL2_adjoint_apply, WithCStarModule.inner_def, star_mul,
      diagCStarMatrix_half_one_star]
    rw [mul_assoc, ← mul_assoc (diagCStarMatrix _ _), diagCStarMatrix_mul]
    norm_num
    simp only [mul_assoc]
  rw [hk_eq, WithCStarModule.inner_def]
  have hdiff : x k * star (x k) - x k * diagCStarMatrix (1 / 4 : ℂ) 1 * star (x k) =
      x k * diagCStarMatrix (3 / 4 : ℝ) (0 : ℝ) * star (x k) := by
    have hmat : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) - diagCStarMatrix (1 / 4 : ℂ) 1 =
        diagCStarMatrix (3 / 4 : ℝ) (0 : ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagCStarMatrix_apply, CStarMatrix.one_apply_eq, CStarMatrix.one_apply_ne]
      norm_num
    calc x k * star (x k) - x k * diagCStarMatrix (1 / 4 : ℂ) 1 * star (x k)
        = x k * (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) * star (x k) -
            x k * diagCStarMatrix (1 / 4 : ℂ) 1 * star (x k) := by rw [mul_one]
      _ = x k * ((1 : CStarMatrix (Fin 2) (Fin 2) ℂ) -
            diagCStarMatrix (1 / 4 : ℂ) 1) * star (x k) := by rw [mul_sub, sub_mul]
      _ = x k * diagCStarMatrix (3 / 4 : ℝ) (0 : ℝ) * star (x k) := by rw [hmat]
  rw [hdiff]
  exact CStarAlgebra.conjugate_nonneg_of_nonneg' _
    (diagCStarMatrix_real_nonneg (by norm_num) (le_refl 0))

private lemma controlledFrame_witness_frameWith :
    IsControlledStarKOperatorFrameWith
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
      coordProjL2
      ((Real.sqrt 10 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))
      ((Real.sqrt 21 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
  have hC : IsPosInvertible
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3)) :=
    isPosInvertible_rightMulL2_diag (by norm_num) (by norm_num)
  have hC' : IsPosInvertible
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 5 7)) :=
    isPosInvertible_rightMulL2_diag (by norm_num) (by norm_num)
  have hterm_10_21 : ∀ (x : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ))
      (k : ℕ), ⟪coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k
          (rightMulL2 (diagCStarMatrix 2 3) x),
        coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k
          (rightMulL2 (diagCStarMatrix 5 7) x)⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) =
      x k * diagCStarMatrix 10 21 * star (x k) := by
    intro x k
    simp only [coordProjL2_apply, L2.inner_single_left, L2.single_apply_self, rightMulL2_apply,
      WithCStarModule.inner_def, star_mul, diagCStarMatrix_two_three_star, mul_assoc]
    congr 1
    rw [← mul_assoc, diagCStarMatrix_mul]
    norm_num
  have hsum_x : ∀ x : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ),
      Summable fun k : ℕ ↦ ⟪coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k
          (rightMulL2 (diagCStarMatrix 2 3) x),
        coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k
          (rightMulL2 (diagCStarMatrix 5 7) x)⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    intro x
    let w : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      rightMulL2 (diagCStarMatrix (Real.sqrt 10) (Real.sqrt 21)) x
    have hterm : ∀ k : ℕ,
        ⟪coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k
            (rightMulL2 (diagCStarMatrix 2 3) x),
          coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k
            (rightMulL2 (diagCStarMatrix 5 7) x)⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) =
        ⟪w k, w k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
      intro k
      rw [hterm_10_21]
      simp only [w, rightMulL2_apply, WithCStarModule.inner_def, star_mul,
        diagCStarMatrix_star_real, ← mul_assoc]
      rw [mul_assoc (x k) (diagCStarMatrix (Real.sqrt 10) (Real.sqrt 21)), diagCStarMatrix_mul]
      have h10 : (Real.sqrt 10 : ℂ) * (Real.sqrt 10 : ℂ) = 10 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 10)
      have h21 : (Real.sqrt 21 : ℂ) * (Real.sqrt 21 : ℂ) = 21 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 21)
      rw [h10, h21]
    simp_rw [hterm]
    exact w.summable_inner
  have htsum_eq : ∀ x : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ),
      ∑' k : ℕ, ⟪coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k
          (rightMulL2 (diagCStarMatrix 2 3) x),
        coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k
          (rightMulL2 (diagCStarMatrix 5 7) x)⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) =
      ∑' k : ℕ, x k * diagCStarMatrix 10 21 * star (x k) :=
    fun x ↦ tsum_congr (hterm_10_21 x)
  let A_bd : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    (Real.sqrt 10 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)
  let B_bd : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    (Real.sqrt 21 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)
  have hA_ne : A_bd ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
    simp only [A_bd, CStarMatrix.smul_apply, CStarMatrix.one_apply_eq, CStarMatrix.zero_apply,
      smul_eq_mul, mul_one, Complex.ofReal_eq_zero] at h00
    have hpos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hB_ne : B_bd ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
    simp only [B_bd, CStarMatrix.smul_apply, CStarMatrix.one_apply_eq, CStarMatrix.zero_apply,
      smul_eq_mul, mul_one, Complex.ofReal_eq_zero] at h00
    have hpos : 0 < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  let K := rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1)
  refine ⟨⟨hC, hC', hB_ne, hsum_x, fun x ↦ ?_⟩, hA_ne, fun x ↦ ?_⟩
  · rw [htsum_eq, L2.inner_eq_tsum]
    have hconj_bd :
        B_bd * (∑' k : ℕ, ⟪x k, x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ)) * star B_bd =
          ∑' k : ℕ, (21 : ℝ) • ⟪x k, x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
      have hstar : star B_bd = B_bd := by
        ext i j; simp [B_bd, star_smul]
      rw [hstar]
      have hsmul : ∀ z : CStarMatrix (Fin 2) (Fin 2) ℂ, B_bd * z * B_bd = (21 : ℝ) • z := by
        intro z
        have h21 : (Real.sqrt 21 : ℂ) * (Real.sqrt 21 : ℂ) = algebraMap ℝ ℂ 21 := by
          change algebraMap ℝ ℂ (Real.sqrt 21) * algebraMap ℝ ℂ (Real.sqrt 21) =
            algebraMap ℝ ℂ 21
          rw [← map_mul, Real.mul_self_sqrt (by norm_num)]
        simp only [B_bd, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, h21,
          algebraMap_smul]
      rw [hsmul]
      exact (x.summable_inner.tsum_const_smul (21 : ℝ)).symm
    rw [hconj_bd, ← sub_nonneg]
    have hsum_21 : Summable fun k : ℕ ↦ (21 : ℝ) • ⟪x k, x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      x.summable_inner.const_smul (21 : ℝ)
    have hsum_lhs : Summable fun k : ℕ ↦ x k * diagCStarMatrix 10 21 * star (x k) :=
      (hsum_x x).congr (hterm_10_21 x)
    refine tsum_sub_nonneg_of_term_nonneg hsum_21 hsum_lhs fun k ↦ ?_
    have hdiff : (21 : ℝ) • ⟪x k, x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) -
        x k * diagCStarMatrix 10 21 * star (x k) =
        x k * diagCStarMatrix (11 : ℝ) (0 : ℝ) * star (x k) := by
      have hmat : (21 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) - diagCStarMatrix 10 21 =
          diagCStarMatrix (11 : ℝ) (0 : ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [diagCStarMatrix_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply_eq,
            CStarMatrix.one_apply_ne, Complex.real_smul];
          norm_num
      calc (21 : ℝ) • ⟪x k, x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) -
            x k * diagCStarMatrix 10 21 * star (x k)
          = x k * ((21 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) * star (x k) -
              x k * diagCStarMatrix 10 21 * star (x k) := by
            rw [WithCStarModule.inner_def, ← mul_smul_comm]
            conv_lhs =>
              lhs
              rw [← one_mul (star (x k)), ← smul_mul_assoc, ← mul_assoc]
        _ = x k * ((21 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) -
              diagCStarMatrix 10 21) * star (x k) := by
            rw [mul_sub, sub_mul]
        _ = x k * diagCStarMatrix (11 : ℝ) (0 : ℝ) * star (x k) := by rw [hmat]
    rw [hdiff]
    exact CStarAlgebra.conjugate_nonneg_of_nonneg' _
      (diagCStarMatrix_real_nonneg (by norm_num) (le_refl 0))
  · have hconj_A : A_bd * ⟪K.adjoint x, K.adjoint x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) * star A_bd ≤
        A_bd * ⟪x, x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) * star A_bd :=
      CStarAlgebra.conjugate_le_conjugate A_bd (controlledFrame_witness_K_adj_le x)
    refine hconj_A.trans ?_
    rw [htsum_eq, L2.inner_eq_tsum]
    have hconj_bd :
        A_bd * (∑' k : ℕ, ⟪x k, x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ)) * star A_bd =
          ∑' k : ℕ, (10 : ℝ) • ⟪x k, x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
      have hstar : star A_bd = A_bd := by
        ext i j; simp [A_bd, star_smul]
      rw [hstar]
      have hsmul : ∀ z : CStarMatrix (Fin 2) (Fin 2) ℂ, A_bd * z * A_bd = (10 : ℝ) • z := by
        intro z
        have h10 : (Real.sqrt 10 : ℂ) * (Real.sqrt 10 : ℂ) = algebraMap ℝ ℂ 10 := by
          change algebraMap ℝ ℂ (Real.sqrt 10) * algebraMap ℝ ℂ (Real.sqrt 10) =
            algebraMap ℝ ℂ 10
          rw [← map_mul, Real.mul_self_sqrt (by norm_num)]
        simp only [A_bd, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, h10,
          algebraMap_smul]
      rw [hsmul]
      exact (x.summable_inner.tsum_const_smul (10 : ℝ)).symm
    rw [hconj_bd, ← sub_nonneg]
    have hsum_10 : Summable fun k : ℕ ↦ (10 : ℝ) • ⟪x k, x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      x.summable_inner.const_smul (10 : ℝ)
    have hsum_rhs : Summable fun k : ℕ ↦ x k * diagCStarMatrix 10 21 * star (x k) :=
      (hsum_x x).congr (hterm_10_21 x)
    refine tsum_sub_nonneg_of_term_nonneg hsum_rhs hsum_10 fun k ↦ ?_
    have hdiff : x k * diagCStarMatrix 10 21 * star (x k) -
        (10 : ℝ) • ⟪x k, x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) =
        x k * diagCStarMatrix (0 : ℝ) (11 : ℝ) * star (x k) := by
      have hmat : diagCStarMatrix 10 21 - (10 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) =
          diagCStarMatrix (0 : ℝ) (11 : ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [diagCStarMatrix_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply_eq,
            CStarMatrix.one_apply_ne, Complex.real_smul];
          norm_num
      calc x k * diagCStarMatrix 10 21 * star (x k) -
            (10 : ℝ) • ⟪x k, x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ)
          = x k * diagCStarMatrix 10 21 * star (x k) -
              x k * ((10 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) * star (x k) := by
            rw [WithCStarModule.inner_def, ← mul_smul_comm]
            conv_lhs =>
              rhs
              rw [← one_mul (star (x k)), ← smul_mul_assoc, ← mul_assoc]
        _ = x k * (diagCStarMatrix 10 21 -
              (10 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) * star (x k) := by
            rw [mul_sub, sub_mul]
        _ = x k * diagCStarMatrix (0 : ℝ) (11 : ℝ) * star (x k) := by rw [hmat]
    rw [hdiff]
    exact CStarAlgebra.conjugate_nonneg_of_nonneg' _
      (diagCStarMatrix_real_nonneg (le_refl 0) (by norm_num))

private lemma controlledFrame_witness_noncomm :
    ∃ a b : CStarMatrix (Fin 2) (Fin 2) ℂ, a * b ≠ b * a := by
  let e01 : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0)
  let d10 : CStarMatrix (Fin 2) (Fin 2) ℂ := diagCStarMatrix 1 0
  refine ⟨e01, d10, fun h ↦ ?_⟩
  have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
  have hlhs : (e01 * d10) 0 1 = 0 := by
    rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
    simp [e01, d10]
  have hrhs : (d10 * e01) 0 1 = 1 := by
    rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
    simp [e01, d10]
  rw [hlhs, hrhs] at h01
  exact zero_ne_one h01

private lemma controlledFrame_witness_infDim :
    ¬ FiniteDimensional ℂ
      (L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
  intro hfd
  let v : ℕ → L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    fun k ↦ L2.single k (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hcoord := congrArg (fun x :
      L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ) ↦ x i) hg
    have hsum_apply : ∀ (t : Finset ℕ) (j : ℕ),
        (∑ k ∈ t, g k • v k) j = ∑ k ∈ t, g k • (v k j) := by
      intro t j
      induction t using Finset.induction with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, L2.add_apply, ih]
        rfl
    rw [hsum_apply, L2.zero_apply, Finset.sum_eq_single i] at hcoord
    · have hv0 : (v i i) 0 0 = 1 := by simp [v, CStarMatrix.one_apply_eq]
      have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hcoord
      simp only [CStarMatrix.smul_apply, CStarMatrix.zero_apply,
        hv0, smul_eq_mul, mul_one] at h00
      exact h00
    · intro k _ hki
      simp [v, L2.single_apply_of_ne (Ne.symm hki)]
    · intro hnot; exact absurd hi hnot
  let n : ℕ := Module.finrank ℂ
    (L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ)) + 1
  have hli_fin : LinearIndependent ℂ (fun k : Fin n ↦ v k.1) :=
    hli.comp Fin.val Fin.val_injective
  have hcard := hli_fin.fintype_card_le_finrank
  simp [n] at hcard

private lemma controlledFrame_witness_starK :
    IsStarKOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1))
      coordProjL2 := by
  rw [isStarKOperatorFrame_iff]
  let one_op : AdjointableEnd (CStarMatrix (Fin 2) (Fin 2) ℂ)
      (L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ)) := 1
  have h1_pos : IsPosInvertible one_op := isPosInvertible_one
  refine ⟨1, 1, ⟨⟨h1_pos, h1_pos, one_ne_zero, fun x ↦ by
    have hsum_eq :
        (fun k : ℕ ↦ ⟪coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k (one_op x),
          coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k (one_op x)⟫_(CStarMatrix
            (Fin 2) (Fin 2) ℂ)) =
        fun k : ℕ ↦ ⟪x k, x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
      ext k
      simp [one_op]
    rw [hsum_eq]
    exact x.summable_inner, fun x ↦ ?_⟩, one_ne_zero, fun x ↦ ?_⟩⟩
  · simp only [AdjointableMap.one_apply, star_one, one_mul, mul_one,
      coordProjL2_apply, L2.inner_single_left, L2.single_apply_self, ← L2.inner_eq_tsum,
      le_refl]
  · simp only [AdjointableMap.one_apply, star_one, one_mul, mul_one,
      coordProjL2_apply, L2.inner_single_left, L2.single_apply_self, ← L2.inner_eq_tsum]
    exact controlledFrame_witness_K_adj_le x

private lemma controlledFrame_witness_comm_symm
    (d : CStarMatrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) d *
      ((coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k).symm *
        coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k) =
    ((coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k).symm *
        coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k) *
      rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) d := by
  have hT_symm :
      (coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k).symm =
        coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k := by
    refine AdjointableMap.ext fun x ↦ ?_
    simp
  have hcomm :
      rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) d *
        coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k =
      coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k *
        rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) d :=
    coordProjL2_comm_rightMulL2 k d
  refine AdjointableMap.ext fun x ↦ ?_
  rw [hT_symm]
  simp only [AdjointableMap.mul_apply]
  have h1 := congrArg (fun T ↦ T x) hcomm
  have h2 := congrArg
    (fun T ↦ T (coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k x)) hcomm
  simp only [AdjointableMap.mul_apply] at h1 h2
  exact h2.trans (congrArg (coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k) h1)

private lemma unit_inv_comm_of_comm {R : Type*} [Monoid R] (u : Rˣ) {k : R}
    (huk : (u : R) * k = k * (u : R)) :
    (↑u⁻¹ : R) * k = k * (↑u⁻¹ : R) := by
  calc (↑u⁻¹ : R) * k = (↑u⁻¹ : R) * k * ((u : R) * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
    _ = (↑u⁻¹ : R) * (k * (u : R)) * ↑u⁻¹ := by simp only [mul_assoc]
    _ = (↑u⁻¹ : R) * ((u : R) * k) * ↑u⁻¹ := by rw [← huk]
    _ = ((↑u⁻¹ : R) * (u : R)) * k * ↑u⁻¹ := by simp only [mul_assoc]
    _ = k * (↑u⁻¹ : R) := by rw [u.inv_mul, one_mul]

private lemma controlledFrame_witness_part1 :
    (∃ a b : CStarMatrix (Fin 2) (Fin 2) ℂ, a * b ≠ b * a) ∧
    (¬ FiniteDimensional ℂ
      (L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ))) ∧
    (∀ z : ℂ, rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
      (diagCStarMatrix 2 3) ≠ z • 1) ∧
    (∀ z : ℂ, rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
      (diagCStarMatrix 5 7) ≠ z • 1) ∧
    IsPosInvertible (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
      (diagCStarMatrix 2 3)) ∧
    IsPosInvertible (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
      (diagCStarMatrix 5 7)) ∧
    rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3) *
      rightMulL2 (diagCStarMatrix 5 7) =
      rightMulL2 (diagCStarMatrix 5 7) * rightMulL2 (diagCStarMatrix 2 3) ∧
    (∀ k : ℕ, rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3) *
      coordProjL2 k = coordProjL2 k * rightMulL2 (diagCStarMatrix 2 3)) ∧
    (∀ k : ℕ, rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 5 7) *
      coordProjL2 k = coordProjL2 k * rightMulL2 (diagCStarMatrix 5 7)) ∧
    (∀ k : ℕ, rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3) *
      ((coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k).symm * coordProjL2 k) =
      ((coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k).symm * coordProjL2 k) *
        rightMulL2 (diagCStarMatrix 2 3)) ∧
    (∀ k : ℕ, rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 5 7) *
      ((coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k).symm * coordProjL2 k) =
      ((coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k).symm * coordProjL2 k) *
        rightMulL2 (diagCStarMatrix 5 7)) := by
  have hCC' : rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3) *
      rightMulL2 (diagCStarMatrix 5 7) =
      rightMulL2 (diagCStarMatrix 5 7) * rightMulL2 (diagCStarMatrix 2 3) := by
    rw [rightMulL2_mul, rightMulL2_mul, diagCStarMatrix_mul, diagCStarMatrix_mul]
    norm_num
  exact ⟨controlledFrame_witness_noncomm, controlledFrame_witness_infDim,
    nonscalar_rightMulL2_diag (by norm_num), nonscalar_rightMulL2_diag (by norm_num),
    isPosInvertible_rightMulL2_diag (by norm_num) (by norm_num),
    isPosInvertible_rightMulL2_diag (by norm_num) (by norm_num),
    hCC',
    fun k ↦ coordProjL2_comm_rightMulL2 k _,
    fun k ↦ coordProjL2_comm_rightMulL2 k _,
    fun k ↦ controlledFrame_witness_comm_symm _ k,
    fun k ↦ controlledFrame_witness_comm_symm _ k⟩

private lemma controlledFrame_witness_part2 :
    IsControlledStarKOperatorFrameWith
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
      coordProjL2
      ((Real.sqrt 10 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))
      ((Real.sqrt 21 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧
    IsControlledStarOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      coordProjL2 ∧
    IsStarKOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1))
      coordProjL2 ∧
    IsUnit (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2)) ∧
    rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2) *
      rightMulL2 (diagCStarMatrix 2 3) =
      rightMulL2 (diagCStarMatrix 2 3) * rightMulL2 (diagCStarMatrix 3 2) ∧
    rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2) *
      rightMulL2 (diagCStarMatrix 5 7) =
      rightMulL2 (diagCStarMatrix 5 7) * rightMulL2 (diagCStarMatrix 3 2) ∧
    DenseRange (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
      (diagCStarMatrix (1 / 2 : ℂ) 1)) ∧
    IsClosed (Set.range (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
      (diagCStarMatrix 3 2))) ∧
    IsControlledStarKOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      (star (rightMulL2 (diagCStarMatrix 3 2)) * rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
      (fun k ↦ coordProjL2 k * rightMulL2 (diagCStarMatrix 3 2)) ∧
    IsControlledStarKOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
      (fun k ↦ coordProjL2 k * rightMulL2 (diagCStarMatrix 3 2)) ∧
    IsControlledStarKOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
      (fun k ↦ coordProjL2 k * (rightMulL2 (diagCStarMatrix 3 2)).symm) ∧
    Set.range (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1) *
      rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1)) ⊆
      Set.range (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
        (diagCStarMatrix (1 / 2 : ℂ) 1)) ∧
    IsControlledStarKOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1) * rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
      coordProjL2 := by
  have hK_eq :
      diagCStarMatrix ((1 / 2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) = diagCStarMatrix (1 / 2 : ℂ) 1 := by
    norm_num
  have hK_pos : IsPosInvertible
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1)) := by
    rw [← hK_eq]
    exact isPosInvertible_rightMulL2_diag (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
  have hK_unit : IsUnit
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1)) :=
    hK_pos.isUnit
  have hK_surj : Function.Surjective
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1)) :=
    ((AdjointableEnd.isUnit_iff_bijective
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1))).mp
      hK_unit).2
  have hOp_fr : IsControlledStarOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7)) coordProjL2 :=
    controlledStarKOperatorFrame_of_range_subset (fun x _ ↦ hK_surj x)
      ⟨_, _, controlledFrame_witness_frameWith⟩
  have hQ_unit : IsUnit
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2)) :=
    (isPosInvertible_rightMulL2_diag (a := 3) (b := 2) (by norm_num) (by norm_num)).isUnit
  have hQ_surj : Function.Surjective
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2)) :=
    ((AdjointableEnd.isUnit_iff_bijective
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2))).mp hQ_unit).2
  have hQC : rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2) *
      rightMulL2 (diagCStarMatrix 2 3) =
      rightMulL2 (diagCStarMatrix 2 3) * rightMulL2 (diagCStarMatrix 3 2) := by
    rw [rightMulL2_mul, rightMulL2_mul, diagCStarMatrix_mul, diagCStarMatrix_mul]
    norm_num
  have hQC' : rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2) *
      rightMulL2 (diagCStarMatrix 5 7) =
      rightMulL2 (diagCStarMatrix 5 7) * rightMulL2 (diagCStarMatrix 3 2) := by
    rw [rightMulL2_mul, rightMulL2_mul, diagCStarMatrix_mul, diagCStarMatrix_mul]
    norm_num
  have hQinv_K : (↑hQ_unit.unit⁻¹ :
        AdjointableEnd (CStarMatrix (Fin 2) (Fin 2) ℂ)
          (L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ))) *
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1)).symm =
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1)).symm *
        (↑hQ_unit.unit⁻¹ :
          AdjointableEnd (CStarMatrix (Fin 2) (Fin 2) ℂ)
            (L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ))) := by
    have hQK : rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2) *
        rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1) =
        rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1) * rightMulL2 (diagCStarMatrix 3 2) := by
      rw [rightMulL2_mul, rightMulL2_mul, diagCStarMatrix_mul, diagCStarMatrix_mul]
      norm_num
    have hK_sa :
        (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1)).symm =
          rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1) := by
      refine AdjointableMap.ext fun x ↦ L2.ext fun i ↦ ?_
      simp only [AdjointableMap.symm_apply, rightMulL2_adjoint_apply, rightMulL2_apply]
      rw [diagCStarMatrix_half_one_star]
    rw [hK_sa]
    exact unit_inv_comm_of_comm hQ_unit.unit (by simpa only [hQ_unit.unit_spec] using hQK)
  have hQ_closed : IsClosed (Set.range
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2))) := by
    rw [hQ_surj.range_eq]
    exact isClosed_univ
  have hQ_sa :
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2)).symm =
        rightMulL2 (diagCStarMatrix 3 2) := by
    refine AdjointableMap.ext fun x ↦ L2.ext fun i ↦ ?_
    simp only [AdjointableMap.symm_apply, rightMulL2_adjoint_apply, rightMulL2_apply]
    congr 1
    exact diagCStarMatrix_star_real 3 2
  have hTQ1 := controlledStarKOperatorFrame_comp_right
    ⟨_, _, controlledFrame_witness_frameWith⟩ hQC hQC'
  have hTQ2 := controlledStarKOperatorFrame_comp_right_of_isUnit
    ⟨_, _, controlledFrame_witness_frameWith⟩ hQ_unit hQC hQC' hQinv_K
  have hTQ3 : IsControlledStarKOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
      (fun k ↦ coordProjL2 k *
        (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2)).symm) := by
    simpa only [hQ_sa] using hTQ2
  have hrng_KK : Set.range
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1) *
        rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1)) ⊆
      Set.range (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
        (diagCStarMatrix (1 / 2 : ℂ) 1)) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1) x, rfl⟩
  have hProp4 := controlledStarKOperatorFrame_of_range_subset hrng_KK
    ⟨_, _, controlledFrame_witness_frameWith⟩
  exact ⟨controlledFrame_witness_frameWith, hOp_fr, controlledFrame_witness_starK,
    hQ_unit, hQC, hQC', hK_surj.denseRange, hQ_closed, hTQ1, hTQ2, hTQ3, hrng_KK, hProp4⟩

private theorem noncommutative_controlledFrame_joint_witness_core :
    (∃ a b : CStarMatrix (Fin 2) (Fin 2) ℂ, a * b ≠ b * a) ∧
    (¬ FiniteDimensional ℂ
      (L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ))) ∧
    (∀ z : ℂ, rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
      (diagCStarMatrix 2 3) ≠ z • 1) ∧
    (∀ z : ℂ, rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
      (diagCStarMatrix 5 7) ≠ z • 1) ∧
    IsPosInvertible (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
      (diagCStarMatrix 2 3)) ∧
    IsPosInvertible (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
      (diagCStarMatrix 5 7)) ∧
    rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3) *
      rightMulL2 (diagCStarMatrix 5 7) =
      rightMulL2 (diagCStarMatrix 5 7) * rightMulL2 (diagCStarMatrix 2 3) ∧
    (∀ k : ℕ, rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3) *
      coordProjL2 k = coordProjL2 k * rightMulL2 (diagCStarMatrix 2 3)) ∧
    (∀ k : ℕ, rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 5 7) *
      coordProjL2 k = coordProjL2 k * rightMulL2 (diagCStarMatrix 5 7)) ∧
    (∀ k : ℕ, rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3) *
      ((coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k).symm * coordProjL2 k) =
      ((coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k).symm * coordProjL2 k) *
        rightMulL2 (diagCStarMatrix 2 3)) ∧
    (∀ k : ℕ, rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 5 7) *
      ((coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k).symm * coordProjL2 k) =
      ((coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k).symm * coordProjL2 k) *
        rightMulL2 (diagCStarMatrix 5 7)) ∧
    IsControlledStarKOperatorFrameWith
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
      coordProjL2
      ((Real.sqrt 10 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))
      ((Real.sqrt 21 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧
    IsControlledStarOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      coordProjL2 ∧
    IsStarKOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1))
      coordProjL2 ∧
    IsUnit (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2)) ∧
    rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2) *
      rightMulL2 (diagCStarMatrix 2 3) =
      rightMulL2 (diagCStarMatrix 2 3) * rightMulL2 (diagCStarMatrix 3 2) ∧
    rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 3 2) *
      rightMulL2 (diagCStarMatrix 5 7) =
      rightMulL2 (diagCStarMatrix 5 7) * rightMulL2 (diagCStarMatrix 3 2) ∧
    DenseRange (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
      (diagCStarMatrix (1 / 2 : ℂ) 1)) ∧
    IsClosed (Set.range (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
      (diagCStarMatrix 3 2))) ∧
    IsControlledStarKOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      (star (rightMulL2 (diagCStarMatrix 3 2)) * rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
      (fun k ↦ coordProjL2 k * rightMulL2 (diagCStarMatrix 3 2)) ∧
    IsControlledStarKOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
      (fun k ↦ coordProjL2 k * rightMulL2 (diagCStarMatrix 3 2)) ∧
    IsControlledStarKOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
      (fun k ↦ coordProjL2 k * (rightMulL2 (diagCStarMatrix 3 2)).symm) ∧
    Set.range (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix (1 / 2 : ℂ) 1) *
      rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1)) ⊆
      Set.range (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
        (diagCStarMatrix (1 / 2 : ℂ) 1)) ∧
    IsControlledStarKOperatorFrame
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1) * rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
      coordProjL2 := by
  rcases controlledFrame_witness_part1 with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  rcases controlledFrame_witness_part2 with
    ⟨h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩

/-- **Joint intended-domain witness on a noncommutative infinite-dimensional Hilbert
`C*`-module**: over `A = CStarMatrix (Fin 2) (Fin 2) ℂ` and `H = L2 ℕ A A`, non-scalar commuting
positive invertible operators `C, C'`, diagonal `K`, invertible `Q`, and the coordinate
frame `coordProjL2` jointly inhabit Theorems 1–4 and Proposition 4 without vacuity. -/
theorem noncommutative_controlledFrame_joint_witness :
    (
    let A := CStarMatrix (Fin 2) (Fin 2) ℂ
    let H := L2 ℕ A A
    let C : AdjointableEnd A H := rightMulL2 (diagCStarMatrix 2 3)
    let C' : AdjointableEnd A H := rightMulL2 (diagCStarMatrix 5 7)
    let K : AdjointableEnd A H := rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1)
    let Q : AdjointableEnd A H := rightMulL2 (diagCStarMatrix 3 2)
    let T : ℕ → AdjointableEnd A H := coordProjL2
    (∃ a b : A, a * b ≠ b * a) ∧
    (¬ FiniteDimensional ℂ H) ∧
    (∀ z : ℂ, C ≠ z • 1) ∧
    (∀ z : ℂ, C' ≠ z • 1) ∧
    IsPosInvertible C ∧
    IsPosInvertible C' ∧
    C * C' = C' * C ∧
    (∀ k : ℕ, C * T k = T k * C) ∧
    (∀ k : ℕ, C' * T k = T k * C') ∧
    (∀ k : ℕ, C * ((T k).symm * T k) = ((T k).symm * T k) * C) ∧
    (∀ k : ℕ, C' * ((T k).symm * T k) = ((T k).symm * T k) * C') ∧
    IsControlledStarKOperatorFrameWith C C' K T ((Real.sqrt 10 : ℂ) • (1 : A))
      ((Real.sqrt 21 : ℂ) • (1 : A)) ∧
    IsControlledStarOperatorFrame C C' T ∧
    IsStarKOperatorFrame K T ∧
    IsUnit Q ∧
    Q * C = C * Q ∧
    Q * C' = C' * Q ∧
    DenseRange K ∧
    IsClosed (Set.range Q) ∧
    IsControlledStarKOperatorFrame C C' (star Q * K) (fun k ↦ T k * Q) ∧
    IsControlledStarKOperatorFrame C C' K (fun k ↦ T k * Q) ∧
    IsControlledStarKOperatorFrame C C' K (fun k ↦ T k * Q.symm) ∧
    Set.range (K * K) ⊆ Set.range K ∧
    IsControlledStarKOperatorFrame C C' (K * K) T
    ) :=
  noncommutative_controlledFrame_joint_witness_core

private noncomputable def reflectionAutomorphism :
    CStarMatrix (Fin 2) (Fin 2) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ where
  toFun a := diagCStarMatrix 1 (-1) * a * diagCStarMatrix 1 (-1)
  map_zero' := by simp
  map_add' a b := by rw [mul_add, add_mul]
  map_smul' c a := by simp
  map_mul' a b := by
    calc diagCStarMatrix 1 (-1) * (a * b) * diagCStarMatrix 1 (-1)
        = diagCStarMatrix 1 (-1) * a * (diagCStarMatrix 1 (-1) * diagCStarMatrix 1 (-1)) *
            b * diagCStarMatrix 1 (-1) := by
          rw [reflection_mul_self, mul_one]; simp only [mul_assoc]
      _ = (diagCStarMatrix 1 (-1) * a * diagCStarMatrix 1 (-1)) *
            (diagCStarMatrix 1 (-1) * b * diagCStarMatrix 1 (-1)) := by
          simp only [mul_assoc]
  map_star' a := by simp only [star_mul, reflection_star, mul_assoc]

private theorem noncommutative_transfer_joint_witness_core :
    (reflectionAutomorphism ≠ NonUnitalStarAlgHom.id ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧
    (∃ (ι : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ) ≃ₗ[ℂ]
          L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ))
        (θ : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ) →
          L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ))
        (_ : Function.Surjective θ)
        (_ : ∀ x y, ⟪ι (θ x), ι (θ y)⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) =
          reflectionAutomorphism ⟪x, y⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ)),
      reflectionAutomorphism ((Real.sqrt 10 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) ≠ 0 ∧
      reflectionAutomorphism ((Real.sqrt 21 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) ≠ 0 ∧
      (∀ (k : ℕ) (x : _),
        θ (coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k x) =
          coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k (θ x)) ∧
      (∀ (k : ℕ) (x : _), θ ((coordProjL2 k).adjoint x) = (coordProjL2 k).adjoint (θ x)) ∧
      (∀ x, θ (rightMulL2 (diagCStarMatrix 2 3) x) = rightMulL2 (diagCStarMatrix 2 3) (θ x)) ∧
      (∀ x, θ (rightMulL2 (diagCStarMatrix 5 7) x) = rightMulL2 (diagCStarMatrix 5 7) (θ x)) ∧
      (∀ x, θ (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1) x) =
        rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1) (θ x)) ∧
      (∀ x, θ ((rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1)).adjoint x) =
        (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1)).adjoint (θ x)) ∧
      IsControlledStarKOperatorFrameWith
        (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
        (rightMulL2 (diagCStarMatrix 5 7))
        (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
        coordProjL2
        ((Real.sqrt 10 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))
        ((Real.sqrt 21 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))) := by
  let P : CStarMatrix (Fin 2) (Fin 2) ℂ := diagCStarMatrix 1 (-1)
  have hP2 : P * P = 1 := reflection_mul_self
  have hP_star : star P = P := reflection_star
  have hφ_ne : reflectionAutomorphism ≠
      NonUnitalStarAlgHom.id ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    intro h
    let e01 : CStarMatrix (Fin 2) (Fin 2) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0)
    have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1)
      (DFunLike.congr_fun h e01)
    have hlhs : (reflectionAutomorphism e01) 0 1 = -1 := by
      change (P * e01 * P) 0 1 = -1
      rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
      simp only [CStarMatrix.mul_apply, Fin.sum_univ_two, P, e01, diagCStarMatrix_apply]
      norm_num
    have hrhs : ((NonUnitalStarAlgHom.id ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)) e01) 0 1 = 1 := by
      simp [e01]
    rw [hlhs, hrhs] at h01
    norm_num at h01
  have hjoint := noncommutative_controlledFrame_joint_witness_core
  have hfr_with : IsControlledStarKOperatorFrameWith
      (rightMulL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (diagCStarMatrix 2 3))
      (rightMulL2 (diagCStarMatrix 5 7))
      (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1))
      coordProjL2
      ((Real.sqrt 10 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))
      ((Real.sqrt 21 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) :=
    hjoint.2.2.2.2.2.2.2.2.2.2.2.1
  let θ : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ) →
      L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    fun x ↦ ⟨fun k ↦ P * x k * P, by
      have hsum : Summable fun k : ℕ ↦
          reflectionAutomorphism ⟪x k, x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) :=
        ((x.summable_inner).hasSum.map reflectionAutomorphism
          (map_continuous reflectionAutomorphism)).summable
      have heq : (fun k : ℕ ↦ ⟪P * x k * P, P * x k * P⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ)) =
          fun k : ℕ ↦ reflectionAutomorphism ⟪x k, x k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
        funext k
        simp only [WithCStarModule.inner_def, reflectionAutomorphism, NonUnitalStarAlgHom.coe_mk]
        calc (P * x k * P) * star (P * x k * P)
            = P * (x k * ((P * P) * (star (x k) * P))) := by
                simp only [star_mul, hP_star, mul_assoc]
          _ = P * (x k * star (x k)) * P := by rw [hP2, one_mul]; simp only [mul_assoc]
      rw [heq]
      exact hsum⟩
  have hθ_apply : ∀ (x : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ))
      (k : ℕ), θ x k = P * x k * P := fun _ _ ↦ rfl
  have hθ_surj : Function.Surjective θ := fun y ↦ ⟨θ y, by
    refine L2.ext fun k ↦ ?_
    rw [hθ_apply, hθ_apply]
    have heq : P * (P * y k * P) * P = (P * P) * y k * (P * P) := by simp only [mul_assoc]
    rw [heq, hP2, one_mul, mul_one]⟩
  have hθ_ip : ∀ x y : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ),
      ⟪(LinearEquiv.refl ℂ _) (θ x), (LinearEquiv.refl ℂ _) (θ y)⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) =
        reflectionAutomorphism ⟪x, y⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    intro x y
    rw [LinearEquiv.refl_apply, LinearEquiv.refl_apply, L2.inner_eq_tsum, L2.inner_eq_tsum]
    have hterm : ∀ k : ℕ, ⟪θ x k, θ y k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) =
        reflectionAutomorphism ⟪x k, y k⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := fun k ↦ by
      rw [WithCStarModule.inner_def, hθ_apply, hθ_apply]
      change (P * y k * P) * star (P * x k * P) = P * (y k * star (x k)) * P
      calc (P * y k * P) * star (P * x k * P)
          = P * (y k * ((P * P) * (star (x k) * P))) := by
              simp only [star_mul, hP_star, mul_assoc]
        _ = P * (y k * star (x k)) * P := by rw [hP2, one_mul]; simp only [mul_assoc]
    simp_rw [hterm]
    simpa only [Function.comp_apply] using ((L2.summable_inner_cross x y).hasSum.map
      reflectionAutomorphism (map_continuous reflectionAutomorphism)).tsum_eq
  let A_bd : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    (Real.sqrt 10 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)
  let B_bd : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    (Real.sqrt 21 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)
  have hφA : reflectionAutomorphism A_bd ≠ 0 := by
    have h1 : reflectionAutomorphism A_bd = A_bd := by
      change P * A_bd * P = A_bd
      simp only [A_bd, mul_smul_comm, mul_one, smul_mul_assoc, hP2]
    rw [h1]
    exact hfr_with.lower_ne_zero
  have hφB : reflectionAutomorphism B_bd ≠ 0 := by
    have h1 : reflectionAutomorphism B_bd = B_bd := by
      change P * B_bd * P = B_bd
      simp only [B_bd, mul_smul_comm, mul_one, smul_mul_assoc, hP2]
    rw [h1]
    exact hfr_with.upper_ne_zero
  have hθT : ∀ (k : ℕ) (x : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ)),
      θ (coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k x) =
        coordProjL2 (A := CStarMatrix (Fin 2) (Fin 2) ℂ) k (θ x) := fun k x ↦ by
    refine L2.ext fun m ↦ ?_
    rw [hθ_apply, coordProjL2_apply, coordProjL2_apply, hθ_apply]
    by_cases hm : m = k
    · subst hm; rw [L2.single_apply_self, L2.single_apply_self]
    · rw [L2.single_apply_of_ne hm, L2.single_apply_of_ne hm, mul_zero, zero_mul]
  have hθ_diag : ∀ (a b : ℂ)
      (x : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ)),
      θ (rightMulL2 (diagCStarMatrix a b) x) = rightMulL2 (diagCStarMatrix a b) (θ x) := by
    intro a b x
    refine L2.ext fun k ↦ ?_
    rw [hθ_apply, rightMulL2_apply, rightMulL2_apply, hθ_apply]
    have hcomm : P * diagCStarMatrix a b = diagCStarMatrix a b * P := by
      dsimp [P]
      rw [diagCStarMatrix_mul, diagCStarMatrix_mul]
      congr 1 <;> ring
    calc P * (x k * diagCStarMatrix a b) * P
        = P * x k * (diagCStarMatrix a b * P) := by simp only [mul_assoc]
      _ = P * x k * (P * diagCStarMatrix a b) := by rw [hcomm]
      _ = (P * x k * P) * diagCStarMatrix a b := by simp only [mul_assoc]
  have hθ_Kadj : ∀ x : L2 ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ),
      θ ((rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1)).adjoint x) =
        (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1)).adjoint (θ x) := by
    intro x
    have hK_sa : (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1)).adjoint x =
        rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1) x := by
      refine L2.ext fun i ↦ ?_
      rw [rightMulL2_adjoint_apply, rightMulL2_apply, diagCStarMatrix_half_one_star]
    have hK_sa' : (rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1)).adjoint (θ x) =
        rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1) (θ x) := by
      refine L2.ext fun i ↦ ?_
      rw [rightMulL2_adjoint_apply, rightMulL2_apply, diagCStarMatrix_half_one_star]
    rw [hK_sa, hK_sa']
    exact hθ_diag (1 / 2 : ℂ) 1 x
  exact ⟨hφ_ne, LinearEquiv.refl ℂ _, θ, hθ_surj, hθ_ip, hφA, hφB, hθT, hθT,
    hθ_diag 2 3, hθ_diag 5 7, hθ_diag (1 / 2 : ℂ) 1, hθ_Kadj, hfr_with⟩

/-- **Noncommutative frame-transfer witness (Section 2, Theorem 3)**: over
`A = CStarMatrix (Fin 2) (Fin 2) ℂ` and `H = L2 ℕ A A`, conjugation by the diagonal reflection
`P = diagCStarMatrix 1 (-1)` defines a nontrivial `*-automorphism` `φ ≠ .id` and unitary
intertwiner `θ` commuting with `T_k, T_k^*, C, C', K, K^*`, transferring the frame bounds
`φ A_bd ≠ 0, φ B_bd ≠ 0` and frame operator along Theorem 3. -/
theorem noncommutative_transfer_joint_witness :
    (
    let A := CStarMatrix (Fin 2) (Fin 2) ℂ
    let H := L2 ℕ A A
    let P : A := diagCStarMatrix 1 (-1)
    let φ : A →⋆ₙₐ[ℂ] A :=
      { toFun := fun a ↦ P * a * P
        map_zero' := by simp
        map_add' := fun a b ↦ by rw [mul_add, add_mul]
        map_smul' := fun c a ↦ by simp
        map_mul' := fun a b ↦ by
          calc P * (a * b) * P = P * a * (P * P) * b * P := by
                rw [reflection_mul_self, mul_one]; simp only [mul_assoc]
            _ = (P * a * P) * (P * b * P) := by simp only [mul_assoc]
        map_star' := fun a ↦ by
          have hPs : star P = P := reflection_star
          simp only [star_mul, hPs, mul_assoc] }
    let C : AdjointableEnd A H := rightMulL2 (diagCStarMatrix 2 3)
    let C' : AdjointableEnd A H := rightMulL2 (diagCStarMatrix 5 7)
    let K : AdjointableEnd A H := rightMulL2 (diagCStarMatrix (1 / 2 : ℂ) 1)
    let T : ℕ → AdjointableEnd A H := coordProjL2
    let A_bd : A := (Real.sqrt 10 : ℂ) • (1 : A)
    let B_bd : A := (Real.sqrt 21 : ℂ) • (1 : A)
    (φ ≠ NonUnitalStarAlgHom.id ℂ A) ∧
    (∃ (ι : H ≃ₗ[ℂ] H) (θ : H → H) (_ : Function.Surjective θ)
        (_ : ∀ x y : H, ⟪ι (θ x), ι (θ y)⟫_A = φ ⟪x, y⟫_A),
      φ A_bd ≠ 0 ∧ φ B_bd ≠ 0 ∧
      (∀ (k : ℕ) (x : H), θ (T k x) = T k (θ x)) ∧
      (∀ (k : ℕ) (x : H), θ ((T k).adjoint x) = (T k).adjoint (θ x)) ∧
      (∀ x : H, θ (C x) = C (θ x)) ∧
      (∀ x : H, θ (C' x) = C' (θ x)) ∧
      (∀ x : H, θ (K x) = K (θ x)) ∧
      (∀ x : H, θ (K.adjoint x) = K.adjoint (θ x)) ∧
      IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd)
    ) := by
  intro A H P φ C C' K T A_bd B_bd
  obtain ⟨hφ_ne, ι, θ, hθ_surj, hθ_ip, hrest⟩ := noncommutative_transfer_joint_witness_core
  exact ⟨hφ_ne, ι, θ, hθ_surj, hθ_ip, hrest⟩

end NoncommutativeWitnesses

end Papers.arxiv_2302_07847
