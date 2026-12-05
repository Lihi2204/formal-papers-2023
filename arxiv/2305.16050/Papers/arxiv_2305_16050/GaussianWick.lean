module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v1), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16050.Defs
public import Papers.arxiv_2305_16050.Phi4Integral
public import Papers.arxiv_2305_16050.GaussianModel

import PaperLib.Order.Partition.Pairing
import PaperLib.Probability.Moments.Isserlis
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Shifted Gaussian Expectations and Higher Isserlis–Wick Contractions

Shifted Gaussian expectations (`phi4Expect_gaussian_eq_shifted_zero`), recursive 6-point and
8-point centered Gaussian Isserlis–Wick contractions (`phi4Expect_gaussian_zero_mul_six`,
`phi4Expect_gaussian_zero_mul_eight`), degree decomposition of the quartic interaction
(`phi4Quartic_add`), polynomial-growth integrability infrastructure, and exact Gaussian expectation
of `phi4Quartic V₄` for general source fields `z = (V₁, V₂) ∈ posDefNegDomain p`
(`phi4Expect_quartic_gaussian`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16050.phi4Expect_gaussian_eq_shifted_zero`: shift of centered Gaussian
  measure by `μ = (-V₂)⁻¹ V₁`.
* `Papers.arxiv_2305_16050.phi4Expect_gaussian_zero_prod_step`,
  `Papers.arxiv_2305_16050.phi4Expect_gaussian_zero_mul_six`,
  `Papers.arxiv_2305_16050.phi4Expect_gaussian_zero_mul_eight`: recursive Wick contractions.
* `Papers.arxiv_2305_16050.phi4Quartic_add`,
  `Papers.arxiv_2305_16050.phi4Expect_quartic_zero`,
  `Papers.arxiv_2305_16050.phi4Expect_quartic_gaussian`: first-order perturbative free energy
  expectation `⟨Φ₄⟩₀(V₁, V₂)` (matching Fig. 1 row 1 of `Paper.tex`).

## Source correspondence

Supports the first-order terms of Fig. 1 (`fig:DiagramsForW`), Fig. 9 (`fig:w-order-2`), and
Appendix C (`sec:appendix_concreteExample`) of `Paper.tex`
(arXiv:2305.16050v1).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2305_16050

/-! ### 1. Shifted Gaussian Moments and Higher Isserlis–Wick Contractions -/

section ShiftedAndIsserlis

variable {p : ℕ}

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin p) (Fin p) ℝ) (v : FieldSpace p) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp only [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma toEuclideanLin_one_apply (v : FieldSpace p) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  ext i
  simp only [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma toEuclideanLin_inv_cancel {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (v : FieldSpace p) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), toEuclideanLin_one_apply]

private lemma inner_toEuclideanLin_symm {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian)
    (x y : FieldSpace p) :
    ⟪x, A.toEuclideanLin y⟫ = ⟪A.toEuclideanLin x, y⟫ := by
  have hadj : A.toEuclideanLin.adjoint = A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  rw [← LinearMap.adjoint_inner_left, hadj]

private lemma inner_toEuclideanLin_eq_neg_two_phi4Quadratic (V₂ : SymMat p) (x : FieldSpace p) :
    ⟪x, (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin x⟫ = -2 * phi4Quadratic V₂ x := by
  rw [← Matrix.toEuclideanCLM_apply, PiLp.inner_apply, phi4Quadratic_def]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply,
    Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  have hsum : (∑ a : Fin p, ∑ b : Fin p, (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * x b * x a) =
      ∑ a : Fin p, ∑ b : Fin p, (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * x a * x b :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum]; ring

/-- Gaussian expectation with source `z.1` equals centered expectation of the shifted observable
`ξ ↦ P (μ + ξ)` with `μ = (-z.2)⁻¹ V₁`. -/
theorem phi4Expect_gaussian_eq_shifted_zero {z : ParamSpace p} (hz : z ∈ posDefNegDomain p)
    (P : FieldSpace p → ℝ) :
    phi4Expect 0 z P =
      phi4Expect 0 (0, z.2)
        (fun ξ ↦ P (((-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin z.1) + ξ)) := by
  let A : Matrix (Fin p) (Fin p) ℝ := -(z.2 : Matrix (Fin p) (Fin p) ℝ)
  have hA : A.PosDef := (mem_posDefNegDomain_iff z).mp hz
  let μ : FieldSpace p := A⁻¹.toEuclideanLin z.1
  have hAμ : A.toEuclideanLin μ = z.1 := toEuclideanLin_inv_cancel hA z.1
  have hcross (ξ : FieldSpace p) :
      ∑ a : Fin p, ∑ b : Fin p, (z.2 : Matrix (Fin p) (Fin p) ℝ) a b * μ a * ξ b = -⟪z.1, ξ⟫ := by
    have h1 : ⟪A.toEuclideanLin μ, ξ⟫ =
        ∑ a : Fin p, ∑ b : Fin p, A b a * μ a * ξ b := by
      rw [← Matrix.toEuclideanCLM_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hAμ] at h1
    have h2 : ∑ a : Fin p, ∑ b : Fin p, (z.2 : Matrix (Fin p) (Fin p) ℝ) a b * μ a * ξ b =
        -∑ a : Fin p, ∑ b : Fin p, A b a * μ a * ξ b := by
      simp only [A, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [selfAdjoint.coe_apply_comm z.2 a b]
    rw [h2, ← h1]
  have hquad_μ : phi4Quadratic z.2 μ = -(1 / 2 : ℝ) * ⟪z.1, μ⟫ := by
    have h := inner_toEuclideanLin_eq_neg_two_phi4Quadratic z.2 μ
    rw [inner_toEuclideanLin_symm hA.isHermitian, hAμ] at h
    linarith
  have hq0 (ξ : FieldSpace p) :
      phi4Quartic (0 : Fin p → Fin p → Fin p → Fin p → ℝ) ξ = 0 := by
    simp [phi4Quartic_def]
  have hact (ξ : FieldSpace p) :
      phi4Action z.1 z.2 0 (μ + ξ) = (1 / 2 : ℝ) * ⟪z.1, μ⟫ + phi4Action 0 z.2 0 ξ := by
    rw [phi4Action_def, phi4Action_def, hq0, hq0]
    simp only [add_zero, inner_zero_left, zero_add, inner_add_right,
      phi4Quadratic_add_right, hcross, hquad_μ]
    ring
  let C : ℝ := Real.exp ((1 / 2 : ℝ) * ⟪z.1, μ⟫)
  have hnum : (∫ x : FieldSpace p, P x * Real.exp (phi4Action z.1 z.2 0 x)) =
      C * ∫ ξ : FieldSpace p, P (μ + ξ) * Real.exp (phi4Action 0 z.2 0 ξ) := by
    rw [← MeasureTheory.integral_add_left_eq_self
      (fun x : FieldSpace p ↦ P x * Real.exp (phi4Action z.1 z.2 0 x)) μ,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [hact ξ, Real.exp_add]; simp only [C]; ring
  have hden : (∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 0 x)) =
      C * ∫ ξ : FieldSpace p, Real.exp (phi4Action 0 z.2 0 ξ) := by
    rw [← MeasureTheory.integral_add_left_eq_self
      (fun x : FieldSpace p ↦ Real.exp (phi4Action z.1 z.2 0 x)) μ,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [hact ξ, Real.exp_add]
  rw [phi4Expect_def, hnum, hden, mul_div_mul_left _ _ (Real.exp_pos _).ne', phi4Expect_def]

/-- One-step Isserlis–Wick contraction expanding a centered Gaussian product moment by pairing
`u ∈ s` with every partner `v ∈ s.erase u`. -/
theorem phi4Expect_gaussian_zero_prod_step {α : Type*} [DecidableEq α] {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) {s : Finset α} {u : α} (hu : u ∈ s)
    (idx : α → Fin p) :
    phi4Expect (0 : Fin p → Fin p → Fin p → Fin p → ℝ) (0, V₂)
        (fun x ↦ ∏ i ∈ s, x (idx i)) =
      ∑ v ∈ s.erase u,
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ (idx u) (idx v) *
          phi4Expect (0 : Fin p → Fin p → Fin p → Fin p → ℝ) (0, V₂)
            (fun x ↦ ∏ i ∈ (s.erase u).erase v, x (idx i)) := by
  have hsymm : (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp ((mem_posDefNegDomain_iff (0, V₂)).mp hV₂).inv.isHermitian
  let K : α → α → ℝ := fun a b ↦ (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ (idx a) (idx b)
  have hK (a b : α) : K a b = K b a := hsymm.apply (idx b) (idx a)
  rw [phi4Expect_gaussian_zero_prod hV₂ s idx,
    Finpartition.sum_filter_isPairing_eq_sum_erase hu (ProbabilityTheory.pairBlockWeight K)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
  rw [ProbabilityTheory.pairBlockWeight_pair huv (hK u v),
    phi4Expect_gaussian_zero_prod hV₂ ((s.erase u).erase v) idx]

/-- Recursive 6-point centered Gaussian Isserlis–Wick contraction along `0 : Fin 6`. -/
theorem phi4Expect_gaussian_zero_mul_six {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d e f : Fin p) :
    phi4Expect (0 : Fin p → Fin p → Fin p → Fin p → ℝ) (0, V₂)
        (fun x ↦ x a * x b * x c * x d * x e * x f) =
      (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a b *
          phi4Expect 0 (0, V₂) (fun x ↦ x c * x d * x e * x f) +
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a c *
          phi4Expect 0 (0, V₂) (fun x ↦ x b * x d * x e * x f) +
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a d *
          phi4Expect 0 (0, V₂) (fun x ↦ x b * x c * x e * x f) +
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a e *
          phi4Expect 0 (0, V₂) (fun x ↦ x b * x c * x d * x f) +
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a f *
          phi4Expect 0 (0, V₂) (fun x ↦ x b * x c * x d * x e) := by
  let idx : Fin 6 → Fin p := ![a, b, c, d, e, f]
  have hprod : (fun x : FieldSpace p ↦ x a * x b * x c * x d * x e * x f) =
      fun x ↦ ∏ i : Fin 6, x (idx i) := by
    ext x; simp [Fin.prod_univ_six, idx, mul_assoc]
  rw [hprod, phi4Expect_gaussian_zero_prod_step hV₂ (Finset.mem_univ (0 : Fin 6)) idx,
    show (Finset.univ : Finset (Fin 6)).erase 0 = {1, 2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase 1 = {2, 3, 4, 5} by decide,
    show ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase 2 = {1, 3, 4, 5} by decide,
    show ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase 3 = {1, 2, 4, 5} by decide,
    show ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase 4 = {1, 2, 3, 5} by decide,
    show ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase 5 = {1, 2, 3, 4} by decide]
  have hi0 : idx 0 = a := rfl; have hi1 : idx 1 = b := rfl; have hi2 : idx 2 = c := rfl
  have hi3 : idx 3 = d := rfl; have hi4 : idx 4 = e := rfl; have hi5 : idx 5 = f := rfl
  have p4 {u v w z : Fin 6} (h1 : u ∉ ({v, w, z} : Finset (Fin 6)))
      (h2 : v ∉ ({w, z} : Finset (Fin 6))) (h3 : w ∉ ({z} : Finset (Fin 6))) :
      (fun x : FieldSpace p ↦ ∏ i ∈ ({u, v, w, z} : Finset (Fin 6)), x (idx i)) =
        fun x ↦ x (idx u) * x (idx v) * x (idx w) * x (idx z) := by
    ext x; rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
      Finset.prod_singleton]; ring
  rw [p4 (by decide) (by decide) (by decide), p4 (by decide) (by decide) (by decide),
    p4 (by decide) (by decide) (by decide), p4 (by decide) (by decide) (by decide),
    p4 (by decide) (by decide) (by decide), hi0, hi1, hi2, hi3, hi4, hi5]; ring

/-- Recursive 8-point centered Gaussian Isserlis–Wick contraction along `0 : Fin 8`. -/
theorem phi4Expect_gaussian_zero_mul_eight {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d e f g h : Fin p) :
    phi4Expect (0 : Fin p → Fin p → Fin p → Fin p → ℝ) (0, V₂)
        (fun x ↦ x a * x b * x c * x d * x e * x f * x g * x h) =
      (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a b *
          phi4Expect 0 (0, V₂) (fun x ↦ x c * x d * x e * x f * x g * x h) +
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a c *
          phi4Expect 0 (0, V₂) (fun x ↦ x b * x d * x e * x f * x g * x h) +
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a d *
          phi4Expect 0 (0, V₂) (fun x ↦ x b * x c * x e * x f * x g * x h) +
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a e *
          phi4Expect 0 (0, V₂) (fun x ↦ x b * x c * x d * x f * x g * x h) +
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a f *
          phi4Expect 0 (0, V₂) (fun x ↦ x b * x c * x d * x e * x g * x h) +
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a g *
          phi4Expect 0 (0, V₂) (fun x ↦ x b * x c * x d * x e * x f * x h) +
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a h *
          phi4Expect 0 (0, V₂) (fun x ↦ x b * x c * x d * x e * x f * x g) := by
  let idx : Fin 8 → Fin p := ![a, b, c, d, e, f, g, h]
  have hprod : (fun x : FieldSpace p ↦ x a * x b * x c * x d * x e * x f * x g * x h) =
      fun x ↦ ∏ i : Fin 8, x (idx i) := by
    ext x; simp [Fin.prod_univ_eight, idx, mul_assoc]
  rw [hprod, phi4Expect_gaussian_zero_prod_step hV₂ (Finset.mem_univ (0 : Fin 8)) idx,
    show (Finset.univ : Finset (Fin 8)).erase 0 = {1, 2, 3, 4, 5, 6, 7} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)).erase 1 = {2, 3, 4, 5, 6, 7} by decide,
    show ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)).erase 2 = {1, 3, 4, 5, 6, 7} by decide,
    show ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)).erase 3 = {1, 2, 4, 5, 6, 7} by decide,
    show ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)).erase 4 = {1, 2, 3, 5, 6, 7} by decide,
    show ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)).erase 5 = {1, 2, 3, 4, 6, 7} by decide,
    show ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)).erase 6 = {1, 2, 3, 4, 5, 7} by decide,
    show ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)).erase 7 = {1, 2, 3, 4, 5, 6} by decide]
  have hi0 : idx 0 = a := rfl; have hi1 : idx 1 = b := rfl; have hi2 : idx 2 = c := rfl
  have hi3 : idx 3 = d := rfl; have hi4 : idx 4 = e := rfl; have hi5 : idx 5 = f := rfl
  have hi6 : idx 6 = g := rfl; have hi7 : idx 7 = h := rfl
  have p6 {u v w x₁ y z : Fin 8} (h1 : u ∉ ({v, w, x₁, y, z} : Finset (Fin 8)))
      (h2 : v ∉ ({w, x₁, y, z} : Finset (Fin 8))) (h3 : w ∉ ({x₁, y, z} : Finset (Fin 8)))
      (h4 : x₁ ∉ ({y, z} : Finset (Fin 8))) (h5 : y ∉ ({z} : Finset (Fin 8))) :
      (fun x : FieldSpace p ↦ ∏ i ∈ ({u, v, w, x₁, y, z} : Finset (Fin 8)), x (idx i)) =
        fun x ↦ x (idx u) * x (idx v) * x (idx w) * x (idx x₁) * x (idx y) * x (idx z) := by
    ext x; rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
      Finset.prod_insert h4, Finset.prod_insert h5, Finset.prod_singleton]; ring
  rw [p6 (by decide) (by decide) (by decide) (by decide) (by decide),
    p6 (by decide) (by decide) (by decide) (by decide) (by decide),
    p6 (by decide) (by decide) (by decide) (by decide) (by decide),
    p6 (by decide) (by decide) (by decide) (by decide) (by decide),
    p6 (by decide) (by decide) (by decide) (by decide) (by decide),
    p6 (by decide) (by decide) (by decide) (by decide) (by decide),
    p6 (by decide) (by decide) (by decide) (by decide) (by decide),
    hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7]; ring

end ShiftedAndIsserlis

/-! ### 2. Polynomial Growth, Sum Integrability, and Four-Tensor Contractions -/

section PolynomialAndSumHelpers

variable {p : ℕ}

/-- Continuous function of at most polynomial growth on `FieldSpace p`. -/
abbrev HasPolyGrowth {p : ℕ} (P : FieldSpace p → ℝ) : Prop :=
  Continuous P ∧ ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M

theorem integrable_finsetSum_mul_exp {ι : Type*} (s : Finset ι)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (z : ParamSpace p) (f : ι → FieldSpace p → ℝ)
    (hf : ∀ i ∈ s, Integrable (fun x ↦ f i x * Real.exp (phi4Action z.1 z.2 V₄ x)) volume) :
    Integrable (fun x ↦ (∑ i ∈ s, f i x) * Real.exp (phi4Action z.1 z.2 V₄ x)) volume :=
  (integrable_finsetSum s hf).congr (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_mul])

theorem phi4Expect_sum {ι : Type*} (s : Finset ι)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (z : ParamSpace p) (f : ι → FieldSpace p → ℝ)
    (hf : ∀ i ∈ s, Integrable (fun x ↦ f i x * Real.exp (phi4Action z.1 z.2 V₄ x)) volume) :
    phi4Expect V₄ z (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, phi4Expect V₄ z (f i) := by
  simp only [phi4Expect_def, Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum s hf, Finset.sum_div]

theorem phi4Expect_sum2 {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    {V₂ : SymMat p} (f : ι₁ → ι₂ → FieldSpace p → ℝ)
    (hf : ∀ i ∈ s₁, ∀ j ∈ s₂,
      Integrable (fun x ↦ f i j x * Real.exp (phi4Action 0 V₂ 0 x)) volume) :
    phi4Expect 0 (0, V₂) (fun x ↦ ∑ i ∈ s₁, ∑ j ∈ s₂, f i j x) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, phi4Expect 0 (0, V₂) (f i j) := by
  rw [phi4Expect_sum s₁ 0 (0, V₂) _ fun i hi ↦
    integrable_finsetSum_mul_exp s₂ 0 (0, V₂) _ fun j hj ↦ hf i hi j hj]
  exact Finset.sum_congr rfl fun i hi ↦ phi4Expect_sum s₂ 0 (0, V₂) _ fun j hj ↦ hf i hi j hj

theorem integrable_coord_prod_mul_exp_zero {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) {α : Type*} (s : Finset α)
    (idx : α → Fin p) (c : ℝ) :
    Integrable (fun x : FieldSpace p ↦
      (c * ∏ i ∈ s, x (idx i)) * Real.exp (phi4Action 0 V₂ 0 x)) volume := by
  refine integrable_mul_exp_phi4Action isRepulsive4Tensor_zero hV₂
    (continuous_const.mul (continuous_finsetProd s fun i _ ↦ PiLp.continuous_apply 2 _ (idx i)))
    ⟨|c|, s.card, fun x ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left
    ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
      (PiLp.norm_apply_le x (idx i)).trans (le_add_of_nonneg_left zero_le_one)).trans_eq (by simp))
    (abs_nonneg c)

theorem hasPolyGrowth_const (c : ℝ) : HasPolyGrowth (fun _ : FieldSpace p ↦ c) :=
  ⟨continuous_const, |c|, 0, fun _ ↦ by simp [Real.norm_eq_abs]⟩

theorem hasPolyGrowth_coord (i : Fin p) : HasPolyGrowth (fun x : FieldSpace p ↦ x i) :=
  ⟨PiLp.continuous_apply 2 _ i, 1, 1, fun x ↦ by
    rw [Real.norm_eq_abs, one_mul, pow_one]
    exact (PiLp.norm_apply_le x i).trans (by linarith [norm_nonneg x])⟩

theorem hasPolyGrowth_add {f g : FieldSpace p → ℝ}
    (hf : HasPolyGrowth f) (hg : HasPolyGrowth g) :
    HasPolyGrowth (fun x ↦ f x + g x) := by
  rcases hf with ⟨hf_c, C₁, M₁, hf_b⟩
  rcases hg with ⟨hg_c, C₂, M₂, hg_b⟩
  refine ⟨hf_c.add hg_c, |C₁| + |C₂|, max M₁ M₂, fun x ↦ ?_⟩
  have h1x : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have h1 : ‖f x‖ ≤ |C₁| * (1 + ‖x‖) ^ max M₁ M₂ :=
    (hf_b x).trans (mul_le_mul (le_abs_self C₁)
      (pow_le_pow_right₀ h1x (le_max_left M₁ M₂)) (by positivity) (abs_nonneg _))
  have h2 : ‖g x‖ ≤ |C₂| * (1 + ‖x‖) ^ max M₁ M₂ :=
    (hg_b x).trans (mul_le_mul (le_abs_self C₂)
      (pow_le_pow_right₀ h1x (le_max_right M₁ M₂)) (by positivity) (abs_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem hasPolyGrowth_const_mul (c : ℝ) {f : FieldSpace p → ℝ} (hf : HasPolyGrowth f) :
    HasPolyGrowth (fun x ↦ c * f x) := by
  rcases hf with ⟨hf_c, C₁, M₁, hf_b⟩
  refine ⟨continuous_const.mul hf_c, |c| * |C₁|, M₁, fun x ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_mul]
  have hfx : |f x| ≤ |C₁| * (1 + ‖x‖) ^ M₁ := by
    simpa [Real.norm_eq_abs] using
      (hf_b x).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
  exact (mul_le_mul_of_nonneg_left hfx (abs_nonneg c)).trans_eq (by ring)

theorem hasPolyGrowth_mul {f g : FieldSpace p → ℝ}
    (hf : HasPolyGrowth f) (hg : HasPolyGrowth g) :
    HasPolyGrowth (fun x ↦ f x * g x) := by
  rcases hf with ⟨hf_c, C₁, M₁, hf_b⟩
  rcases hg with ⟨hg_c, C₂, M₂, hg_b⟩
  refine ⟨hf_c.mul hg_c, |C₁| * |C₂|, M₁ + M₂, fun x ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |f x| ≤ |C₁| * (1 + ‖x‖) ^ M₁ := by
    simpa [Real.norm_eq_abs] using
      (hf_b x).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
  have h2 : |g x| ≤ |C₂| * (1 + ‖x‖) ^ M₂ := by
    simpa [Real.norm_eq_abs] using
      (hg_b x).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
  exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)

theorem hasPolyGrowth_sum {ι : Type*} (s : Finset ι) (f : ι → FieldSpace p → ℝ)
    (hf : ∀ i ∈ s, HasPolyGrowth (f i)) :
    HasPolyGrowth (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPolyGrowth_const (0 : ℝ)
  | insert a s ha ih =>
    have ha_p := hf a (Finset.mem_insert_self a s)
    have hs_p := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact hasPolyGrowth_add ha_p hs_p

theorem integrable_of_hasPolyGrowth {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) {P : FieldSpace p → ℝ}
    (hP : HasPolyGrowth P) :
    Integrable (fun x : FieldSpace p ↦ P x * Real.exp (phi4Action 0 V₂ 0 x)) volume :=
  integrable_mul_exp_phi4Action isRepulsive4Tensor_zero hV₂ hP.1 hP.2

theorem hasPolyGrowth_phi4Quartic (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    HasPolyGrowth (phi4Quartic V₄) := by
  have heq : phi4Quartic V₄ = fun ξ ↦ (1 / 24 : ℝ) *
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        V₄ a b c d * (ξ a * ξ b * ξ c * ξ d) := by
    ext ξ; rw [phi4Quartic_def]; congr 1
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  rw [heq]
  refine hasPolyGrowth_const_mul (1 / 24 : ℝ) (hasPolyGrowth_sum _ _ fun a _ ↦
    hasPolyGrowth_sum _ _ fun b _ ↦ hasPolyGrowth_sum _ _ fun c _ ↦
      hasPolyGrowth_sum _ _ fun d _ ↦ ?_)
  exact hasPolyGrowth_const_mul (V₄ a b c d)
    (hasPolyGrowth_mul (hasPolyGrowth_mul (hasPolyGrowth_mul
      (hasPolyGrowth_coord a) (hasPolyGrowth_coord b)) (hasPolyGrowth_coord c))
      (hasPolyGrowth_coord d))

theorem integrable_mul2_exp_zero {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (c : ℝ) (a b : Fin p) :
    Integrable (fun x : FieldSpace p ↦ (c * (x a * x b)) * Real.exp (phi4Action 0 V₂ 0 x))
      volume :=
  (integrable_coord_prod_mul_exp_zero hV₂ Finset.univ ![a, b] c).congr
    (Filter.Eventually.of_forall fun x ↦ by simp [Fin.prod_univ_two])

theorem integrable_mul4_exp_zero {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (c : ℝ) (a b c' d : Fin p) :
    Integrable (fun x : FieldSpace p ↦
      (c * (x a * x b * x c' * x d)) * Real.exp (phi4Action 0 V₂ 0 x)) volume :=
  (integrable_coord_prod_mul_exp_zero hV₂ Finset.univ ![a, b, c', d] c).congr
    (Filter.Eventually.of_forall fun x ↦ by simp [Fin.prod_univ_four, mul_assoc])

theorem phi4Expect_gaussian_zero_neg_eq_zero (V₂ : SymMat p) {f : FieldSpace p → ℝ}
    (hf : ∀ x : FieldSpace p, f (-x) = -f x) :
    phi4Expect (0 : Fin p → Fin p → Fin p → Fin p → ℝ) (0, V₂) f = 0 := by
  rw [phi4Expect_def]
  have hmp : MeasurePreserving
      (LinearIsometryEquiv.neg ℝ : FieldSpace p ≃ₗᵢ[ℝ] FieldSpace p).toMeasurableEquiv
      volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have hint := hmp.integral_comp' (fun x : FieldSpace p ↦ f x * Real.exp (phi4Action 0 V₂ 0 x))
  have hneg : (∫ x : FieldSpace p, f (-x) * Real.exp (phi4Action 0 V₂ 0 (-x))) =
      -(∫ x : FieldSpace p, f x * Real.exp (phi4Action 0 V₂ 0 x)) := by
    have heq : (fun x : FieldSpace p ↦ f (-x) * Real.exp (phi4Action 0 V₂ 0 (-x))) =
        fun x ↦ -(f x * Real.exp (phi4Action 0 V₂ 0 x)) := by
      ext x
      have hact := phi4Action_neg_v1_neg (0 : FieldSpace p) V₂ 0 x
      rw [neg_zero] at hact
      rw [hf x, hact]; ring
    rw [heq, MeasureTheory.integral_neg]
  have hzero : ∫ x : FieldSpace p, f x * Real.exp (phi4Action 0 V₂ 0 x) = 0 := by
    have h1 : ∫ x : FieldSpace p, f (-x) * Real.exp (phi4Action 0 V₂ 0 (-x)) =
        ∫ x : FieldSpace p, f x * Real.exp (phi4Action 0 V₂ 0 x) := by simpa using hint
    linarith
  rw [hzero, zero_div]

/-- Four-index contraction `∑ a b c d, V₄ a b c d * f a b c d`. -/
def sum4V (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) : ℝ :=
  ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, V₄ a b c d * f a b c d

theorem sum4V_def (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum4V V₄ f = ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, V₄ a b c d * f a b c d := by
  rfl

theorem sum4V_congr {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    {f g : Fin p → Fin p → Fin p → Fin p → ℝ} (h : ∀ a b c d, f a b c d = g a b c d) :
    sum4V V₄ f = sum4V V₄ g := by
  simp only [sum4V_def]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ congrArg _ (h a b c d)

theorem sum4V_add (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (f g : Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum4V V₄ (fun a b c d ↦ f a b c d + g a b c d) = sum4V V₄ f + sum4V V₄ g := by
  simp only [sum4V_def, mul_add, Finset.sum_add_distrib]

theorem sum4V_swap01 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum4V V₄ (fun a b c d ↦ f b a c d) = sum4V V₄ f := by
  simp only [sum4V_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by rw [hV₄.swap01]

theorem sum4V_swap12 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum4V V₄ (fun a b c d ↦ f a c b d) = sum4V V₄ f := by
  simp only [sum4V_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun d _ ↦ by rw [hV₄.swap12]

theorem sum4V_swap23 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum4V V₄ (fun a b c d ↦ f a b d c) = sum4V V₄ f := by
  simp only [sum4V_def]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by rw [hV₄.swap23]

theorem sum4V_swap02 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum4V V₄ (fun a b c d ↦ f c b a d) = sum4V V₄ f :=
  (sum4V_swap01 hV₄ _).trans ((sum4V_swap12 hV₄ _).trans (sum4V_swap01 hV₄ _))

theorem sum4V_swap13 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum4V V₄ (fun a b c d ↦ f a d c b) = sum4V V₄ f :=
  (sum4V_swap12 hV₄ _).trans ((sum4V_swap23 hV₄ _).trans (sum4V_swap12 hV₄ _))

theorem sum4V_swap_pairs {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum4V V₄ (fun a b c d ↦ f c d a b) = sum4V V₄ f :=
  (sum4V_swap02 hV₄ _).trans (sum4V_swap13 hV₄ _)

theorem integrable_sum4V {V₂ : SymMat p} (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (f : Fin p → Fin p → Fin p → Fin p → FieldSpace p → ℝ)
    (hf : ∀ a b c d, Integrable (fun x ↦
      (V₄ a b c d * f a b c d x) * Real.exp (phi4Action 0 V₂ 0 x)) volume) :
    Integrable (fun x : FieldSpace p ↦
      sum4V V₄ (fun a b c d ↦ f a b c d x) * Real.exp (phi4Action 0 V₂ 0 x)) volume := by
  simp only [sum4V_def]
  exact integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun a _ ↦
    integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun b _ ↦
      integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun c _ ↦
        integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun d _ ↦ hf a b c d

theorem phi4Expect_sum4V {V₂ : SymMat p} (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (f : Fin p → Fin p → Fin p → Fin p → FieldSpace p → ℝ)
    (hf : ∀ a b c d, Integrable (fun x ↦
      (V₄ a b c d * f a b c d x) * Real.exp (phi4Action 0 V₂ 0 x)) volume) :
    phi4Expect 0 (0, V₂) (fun x ↦ sum4V V₄ (fun a b c d ↦ f a b c d x)) =
      sum4V V₄ (fun a b c d ↦ phi4Expect 0 (0, V₂) (f a b c d)) := by
  simp only [sum4V_def]
  rw [phi4Expect_sum2 Finset.univ Finset.univ _ fun a _ b _ ↦
    integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun c _ ↦
      integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun d _ ↦ hf a b c d]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [phi4Expect_sum2 Finset.univ Finset.univ _ fun c _ d _ ↦ hf a b c d]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ phi4Expect_const_mul _ _ _ _

/-- Free bare propagator matrix `G₀ = (-V₂)⁻¹`. -/
def invG (V₂ : SymMat p) : Matrix (Fin p) (Fin p) ℝ :=
  (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹

theorem invG_def (V₂ : SymMat p) :
    invG V₂ = (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ := by rfl

theorem invG_symm {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    (a b : Fin p) : invG V₂ a b = invG V₂ b a :=
  (Matrix.isHermitian_iff_isSymm.mp
    ((mem_posDefNegDomain_iff (0, V₂)).mp hV₂).inv.isHermitian).apply b a

/-- Centered Gaussian 4-point moment `⟨ξ_a ξ_b ξ_c ξ_d⟩₀`. -/
def e4 (V₂ : SymMat p) (a b c d : Fin p) : ℝ :=
  phi4Expect 0 (0, V₂) (fun x ↦ x a * x b * x c * x d)

theorem e4_def (V₂ : SymMat p) (a b c d : Fin p) :
    e4 V₂ a b c d = phi4Expect 0 (0, V₂) (fun x ↦ x a * x b * x c * x d) := by rfl

end PolynomialAndSumHelpers

/-! ### 3. Quartic Degree Decomposition and First-Order Gaussian Expectation -/

section QuarticShiftAndFirstOrder

variable {p : ℕ}

private lemma sum4V_swap01_mul {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (f₀ f₁ f₂ f₃ : Fin p → ℝ) :
    sum4V V₄ (fun a b c d ↦ f₁ a * f₀ b * f₂ c * f₃ d) =
      sum4V V₄ (fun a b c d ↦ f₀ a * f₁ b * f₂ c * f₃ d) := by
  simpa [mul_assoc, mul_left_comm] using sum4V_swap01 hV₄ (fun a b c d ↦ f₀ a * f₁ b * f₂ c * f₃ d)

private lemma sum4V_swap12_mul {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (f₀ f₁ f₂ f₃ : Fin p → ℝ) :
    sum4V V₄ (fun a b c d ↦ f₀ a * f₂ b * f₁ c * f₃ d) =
      sum4V V₄ (fun a b c d ↦ f₀ a * f₁ b * f₂ c * f₃ d) := by
  simpa [mul_assoc, mul_left_comm] using sum4V_swap12 hV₄ (fun a b c d ↦ f₀ a * f₁ b * f₂ c * f₃ d)

private lemma sum4V_swap23_mul {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (f₀ f₁ f₂ f₃ : Fin p → ℝ) :
    sum4V V₄ (fun a b c d ↦ f₀ a * f₁ b * f₃ c * f₂ d) =
      sum4V V₄ (fun a b c d ↦ f₀ a * f₁ b * f₂ c * f₃ d) :=
  (sum4V_congr fun _ _ _ _ ↦ by ring).trans
    (sum4V_swap23 hV₄ (fun a b c d ↦ f₀ a * f₁ b * f₂ c * f₃ d))

private lemma sum4V_swap_pairs_mul {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (f₀ f₁ f₂ f₃ : Fin p → ℝ) :
    sum4V V₄ (fun a b c d ↦ f₂ a * f₃ b * f₀ c * f₁ d) =
      sum4V V₄ (fun a b c d ↦ f₀ a * f₁ b * f₂ c * f₃ d) :=
  (sum4V_congr fun _ _ _ _ ↦ by ring).trans
    (sum4V_swap_pairs hV₄ (fun a b c d ↦ f₀ a * f₁ b * f₂ c * f₃ d))

/-- Linear-in-`ξ` component `(1/6) ∑ V₄ μ³ ξ` of `phi4Quartic V₄ (μ + ξ)`. -/
def quarticDeg1 (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ ξ : FieldSpace p) : ℝ :=
  (1 / 6 : ℝ) * sum4V V₄ (fun a b c d ↦ μ a * μ b * μ c * ξ d)

theorem quarticDeg1_def (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ ξ : FieldSpace p) :
    quarticDeg1 V₄ μ ξ = (1 / 6 : ℝ) * sum4V V₄ (fun a b c d ↦ μ a * μ b * μ c * ξ d) := by rfl

/-- Quadratic-in-`ξ` component `(1/4) ∑ V₄ μ² ξ²` of `phi4Quartic V₄ (μ + ξ)`. -/
def quarticDeg2 (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ ξ : FieldSpace p) : ℝ :=
  (1 / 4 : ℝ) * sum4V V₄ (fun a b c d ↦ μ a * μ b * ξ c * ξ d)

theorem quarticDeg2_def (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ ξ : FieldSpace p) :
    quarticDeg2 V₄ μ ξ = (1 / 4 : ℝ) * sum4V V₄ (fun a b c d ↦ μ a * μ b * ξ c * ξ d) := by rfl

/-- Cubic-in-`ξ` component `(1/6) ∑ V₄ μ ξ³` of `phi4Quartic V₄ (μ + ξ)`. -/
def quarticDeg3 (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ ξ : FieldSpace p) : ℝ :=
  (1 / 6 : ℝ) * sum4V V₄ (fun a b c d ↦ μ a * ξ b * ξ c * ξ d)

theorem quarticDeg3_def (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ ξ : FieldSpace p) :
    quarticDeg3 V₄ μ ξ = (1 / 6 : ℝ) * sum4V V₄ (fun a b c d ↦ μ a * ξ b * ξ c * ξ d) := by rfl

theorem hasPolyGrowth_quarticDeg1 (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ : FieldSpace p) :
    HasPolyGrowth (quarticDeg1 V₄ μ) := by
  refine hasPolyGrowth_const_mul (1 / 6 : ℝ) (hasPolyGrowth_sum _ _ fun a _ ↦
    hasPolyGrowth_sum _ _ fun b _ ↦ hasPolyGrowth_sum _ _ fun c _ ↦
      hasPolyGrowth_sum _ _ fun d _ ↦ ?_)
  simpa [mul_assoc] using hasPolyGrowth_const_mul (V₄ a b c d * μ a * μ b * μ c)
    (hasPolyGrowth_coord d)

theorem hasPolyGrowth_quarticDeg2 (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ : FieldSpace p) :
    HasPolyGrowth (quarticDeg2 V₄ μ) := by
  refine hasPolyGrowth_const_mul (1 / 4 : ℝ) (hasPolyGrowth_sum _ _ fun a _ ↦
    hasPolyGrowth_sum _ _ fun b _ ↦ hasPolyGrowth_sum _ _ fun c _ ↦
      hasPolyGrowth_sum _ _ fun d _ ↦ ?_)
  simpa [mul_assoc] using hasPolyGrowth_const_mul (V₄ a b c d * μ a * μ b)
    (hasPolyGrowth_mul (hasPolyGrowth_coord c) (hasPolyGrowth_coord d))

theorem hasPolyGrowth_quarticDeg3 (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ : FieldSpace p) :
    HasPolyGrowth (quarticDeg3 V₄ μ) := by
  refine hasPolyGrowth_const_mul (1 / 6 : ℝ) (hasPolyGrowth_sum _ _ fun a _ ↦
    hasPolyGrowth_sum _ _ fun b _ ↦ hasPolyGrowth_sum _ _ fun c _ ↦
      hasPolyGrowth_sum _ _ fun d _ ↦ ?_)
  simpa [mul_assoc] using hasPolyGrowth_const_mul (V₄ a b c d * μ a)
    (hasPolyGrowth_mul (hasPolyGrowth_coord b)
      (hasPolyGrowth_mul (hasPolyGrowth_coord c) (hasPolyGrowth_coord d)))

theorem quarticDeg1_neg (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ ξ : FieldSpace p) :
    quarticDeg1 V₄ μ (-ξ) = -quarticDeg1 V₄ μ ξ := by
  simp [quarticDeg1_def, sum4V_def, Finset.mul_sum, Finset.sum_neg_distrib]

theorem quarticDeg2_neg (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ ξ : FieldSpace p) :
    quarticDeg2 V₄ μ (-ξ) = quarticDeg2 V₄ μ ξ := by
  simp [quarticDeg2_def, sum4V_def, PiLp.neg_apply, mul_neg, neg_mul, neg_neg]

theorem quarticDeg3_neg (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ ξ : FieldSpace p) :
    quarticDeg3 V₄ μ (-ξ) = -quarticDeg3 V₄ μ ξ := by
  simp only [quarticDeg3_def, sum4V_def, PiLp.neg_apply, mul_neg, neg_mul, neg_neg,
    Finset.sum_neg_distrib]

/-- Expansion of `phi4Quartic V₄ (μ + ξ)` for symmetric `V₄` into homogeneous degrees in `ξ`. -/
theorem phi4Quartic_add_deg {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (μ ξ : FieldSpace p) :
    phi4Quartic V₄ (μ + ξ) =
      phi4Quartic V₄ μ + quarticDeg1 V₄ μ ξ + quarticDeg2 V₄ μ ξ +
        quarticDeg3 V₄ μ ξ + phi4Quartic V₄ ξ := by
  have h16 : sum4V V₄ (fun a b c d ↦ (μ a + ξ a) * (μ b + ξ b) * (μ c + ξ c) * (μ d + ξ d)) =
      sum4V V₄ (fun a b c d ↦ μ a * μ b * μ c * μ d) +
        4 * sum4V V₄ (fun a b c d ↦ μ a * μ b * μ c * ξ d) +
        6 * sum4V V₄ (fun a b c d ↦ μ a * μ b * ξ c * ξ d) +
        4 * sum4V V₄ (fun a b c d ↦ μ a * ξ b * ξ c * ξ d) +
        sum4V V₄ (fun a b c d ↦ ξ a * ξ b * ξ c * ξ d) := by
    have hexp : sum4V V₄ (fun a b c d ↦ (μ a + ξ a) * (μ b + ξ b) * (μ c + ξ c) * (μ d + ξ d)) =
        sum4V V₄ (fun a b c d ↦
          ((μ a * μ b * μ c * μ d + μ a * μ b * μ c * ξ d) +
            (μ a * μ b * ξ c * μ d + μ a * ξ b * μ c * μ d) +
            (ξ a * μ b * μ c * μ d + μ a * μ b * ξ c * ξ d) +
            (μ a * ξ b * μ c * ξ d + μ a * ξ b * ξ c * μ d)) +
          ((ξ a * μ b * μ c * ξ d + ξ a * μ b * ξ c * μ d) +
            (ξ a * ξ b * μ c * μ d + μ a * ξ b * ξ c * ξ d) +
            (ξ a * μ b * ξ c * ξ d + ξ a * ξ b * μ c * ξ d) +
            (ξ a * ξ b * ξ c * μ d + ξ a * ξ b * ξ c * ξ d))) :=
      sum4V_congr fun _ _ _ _ ↦ by ring
    rw [hexp]; simp only [sum4V_add]
    have t10 := sum4V_swap23_mul hV₄ μ.ofLp μ.ofLp μ.ofLp ξ.ofLp
    have t01 := (sum4V_swap12_mul hV₄ μ.ofLp μ.ofLp ξ.ofLp μ.ofLp).trans t10
    have t001 := (sum4V_swap01_mul hV₄ μ.ofLp ξ.ofLp μ.ofLp μ.ofLp).trans t01
    have t21 := sum4V_swap12_mul hV₄ μ.ofLp μ.ofLp ξ.ofLp ξ.ofLp
    have t22 := (sum4V_swap23_mul hV₄ μ.ofLp ξ.ofLp μ.ofLp ξ.ofLp).trans t21
    have t23 := (sum4V_swap01_mul hV₄ μ.ofLp ξ.ofLp μ.ofLp ξ.ofLp).trans t21
    have t24 := (sum4V_swap23_mul hV₄ ξ.ofLp μ.ofLp μ.ofLp ξ.ofLp).trans t23
    have t25 := sum4V_swap_pairs_mul hV₄ μ.ofLp μ.ofLp ξ.ofLp ξ.ofLp
    have t31 := sum4V_swap01_mul hV₄ μ.ofLp ξ.ofLp ξ.ofLp ξ.ofLp
    have t32 := (sum4V_swap12_mul hV₄ ξ.ofLp μ.ofLp ξ.ofLp ξ.ofLp).trans t31
    have t33 := (sum4V_swap23_mul hV₄ ξ.ofLp ξ.ofLp μ.ofLp ξ.ofLp).trans t32
    rw [t10, t01, t001, t21, t22, t23, t24, t25, t31, t32, t33]; ring
  have hl : phi4Quartic V₄ (μ + ξ) = (1 / 24 : ℝ) *
      sum4V V₄ (fun a b c d ↦ (μ a + ξ a) * (μ b + ξ b) * (μ c + ξ c) * (μ d + ξ d)) := by
    rw [phi4Quartic_def]; simp only [sum4V_def, PiLp.add_apply]; ring_nf
  have hμ : phi4Quartic V₄ μ = (1 / 24 : ℝ) * sum4V V₄ (fun a b c d ↦ μ a * μ b * μ c * μ d) := by
    rw [phi4Quartic_def]; simp only [sum4V_def]; ring_nf
  have hξ : phi4Quartic V₄ ξ = (1 / 24 : ℝ) * sum4V V₄ (fun a b c d ↦ ξ a * ξ b * ξ c * ξ d) := by
    rw [phi4Quartic_def]; simp only [sum4V_def]; ring_nf
  rw [hl, h16, hμ, hξ, quarticDeg1_def, quarticDeg2_def, quarticDeg3_def]; ring

/-- Expanded form of `phi4Quartic V₄ (μ + ξ)` for symmetric `V₄`. -/
theorem phi4Quartic_add {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (μ ξ : FieldSpace p) :
    phi4Quartic V₄ (μ + ξ) =
      phi4Quartic V₄ μ +
        (1 / 6 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * μ a * μ b * μ c * ξ d +
        (1 / 4 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * μ a * μ b * ξ c * ξ d +
        (1 / 6 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * μ a * ξ b * ξ c * ξ d +
        phi4Quartic V₄ ξ := by
  simpa [quarticDeg1_def, quarticDeg2_def, quarticDeg3_def, sum4V_def, mul_assoc] using
    phi4Quartic_add_deg hV₄ μ ξ

theorem phi4Expect_quarticDeg2_zero {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ : FieldSpace p) :
    phi4Expect 0 (0, V₂) (quarticDeg2 V₄ μ) =
      (1 / 4 : ℝ) * sum4V V₄ (fun a b c d ↦ μ a * μ b * invG V₂ c d) := by
  have h1 : quarticDeg2 V₄ μ =
      fun ξ ↦ (1 / 4 : ℝ) * sum4V V₄ (fun a b c d ↦ (μ a * μ b) * (ξ c * ξ d)) := by
    ext ξ; simp [quarticDeg2_def, sum4V_def, mul_assoc]
  rw [h1, phi4Expect_const_mul, phi4Expect_sum4V]
  · congr 1; refine sum4V_congr fun a b c d ↦ ?_
    rw [phi4Expect_const_mul, phi4Expect_gaussian_zero_mul hV₂ c d]; rfl
  · intro a b c d
    exact (integrable_mul2_exp_zero hV₂ (V₄ a b c d * (μ a * μ b)) c d).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

/-- Exact centered (`V₁ = 0`) Gaussian expectation of `phi4Quartic V₄`: double-bubble diagram
`(1/8) ∑ V₄ G₀ G₀` (`Fig. 1` row 1, 4th term). -/
theorem phi4Expect_quartic_zero {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄) :
    phi4Expect 0 (0, V₂) (phi4Quartic V₄) =
      (1 / 8 : ℝ) * sum4V V₄ (fun a b c d ↦ invG V₂ a b * invG V₂ c d) := by
  have h1 : phi4Quartic V₄ =
      fun ξ ↦ (1 / 24 : ℝ) * sum4V V₄ (fun a b c d ↦ ξ a * ξ b * ξ c * ξ d) := by
    ext ξ; rw [phi4Quartic_def]; simp only [sum4V_def]; ring_nf
  rw [h1, phi4Expect_const_mul, phi4Expect_sum4V]
  · have h0 : sum4V V₄ (fun a b c d ↦ e4 V₂ a b c d) =
        sum4V V₄ (fun a b c d ↦
          invG V₂ a b * invG V₂ c d + (invG V₂ a c * invG V₂ b d + invG V₂ a d * invG V₂ b c)) :=
      sum4V_congr fun a b c d ↦ by
        simp only [e4_def, invG_def, phi4Expect_gaussian_zero_mul_four hV₂ a b c d]; ring
    have hsum : sum4V V₄ (fun a b c d ↦ e4 V₂ a b c d) =
        3 * sum4V V₄ (fun a b c d ↦ invG V₂ a b * invG V₂ c d) := by
      rw [h0, sum4V_add, sum4V_add,
        show sum4V V₄ (fun a b c d ↦ invG V₂ a c * invG V₂ b d) =
          sum4V V₄ (fun a b c d ↦ invG V₂ a b * invG V₂ c d) from sum4V_swap12 hV₄ _,
        show sum4V V₄ (fun a b c d ↦ invG V₂ a d * invG V₂ b c) =
          sum4V V₄ (fun a b c d ↦ invG V₂ a b * invG V₂ c d) from
            (sum4V_swap23 hV₄ (fun a b c d ↦ invG V₂ a c * invG V₂ b d)).trans
              (sum4V_swap12 hV₄ _)]
      ring
    change (1 / 24 : ℝ) * sum4V V₄ (fun a b c d ↦ e4 V₂ a b c d) = _
    rw [hsum]; ring
  · intro a b c d
    exact integrable_mul4_exp_zero hV₂ (V₄ a b c d) a b c d

/-- Exact Gaussian expectation of `phi4Quartic V₄` for general source `z = (V₁, V₂)` with
`μ = (-V₂)⁻¹ V₁`. -/
theorem phi4Expect_quartic_gaussian {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    let G₀ := (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹
    let μ := G₀.toEuclideanLin z.1
    phi4Expect 0 z (phi4Quartic V₄) =
      phi4Quartic V₄ μ +
        (1 / 4 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * μ a * μ b * G₀ c d +
        (1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * G₀ a b * G₀ c d := by
  intro G₀ μ
  have hz0 : ((0 : FieldSpace p), z.2) ∈ posDefNegDomain p :=
    (mem_posDefNegDomain_iff (0, z.2)).mpr ((mem_posDefNegDomain_iff z).mp hz)
  rw [phi4Expect_gaussian_eq_shifted_zero hz (phi4Quartic V₄)]
  have hadd : (fun ξ ↦ phi4Quartic V₄ (μ + ξ)) =
      fun ξ ↦ (phi4Quartic V₄ μ + quarticDeg1 V₄ μ ξ) +
        (quarticDeg2 V₄ μ ξ + (quarticDeg3 V₄ μ ξ + phi4Quartic V₄ ξ)) := by
    ext ξ; rw [phi4Quartic_add_deg hV₄ μ ξ]; ring
  have hq0 := hasPolyGrowth_const (p := p) (phi4Quartic V₄ μ)
  have hq1 := hasPolyGrowth_quarticDeg1 V₄ μ
  have hq2 := hasPolyGrowth_quarticDeg2 V₄ μ
  have hq3 := hasPolyGrowth_quarticDeg3 V₄ μ
  have hq4 := hasPolyGrowth_phi4Quartic (p := p) V₄
  rw [hadd, phi4Expect_add 0 (0, z.2) (integrable_of_hasPolyGrowth hz0 (hasPolyGrowth_add hq0 hq1))
      (integrable_of_hasPolyGrowth hz0 (hasPolyGrowth_add hq2 (hasPolyGrowth_add hq3 hq4))),
    phi4Expect_add 0 (0, z.2) (integrable_of_hasPolyGrowth hz0 hq0)
      (integrable_of_hasPolyGrowth hz0 hq1),
    phi4Expect_add 0 (0, z.2) (integrable_of_hasPolyGrowth hz0 hq2)
      (integrable_of_hasPolyGrowth hz0 (hasPolyGrowth_add hq3 hq4)),
    phi4Expect_add 0 (0, z.2) (integrable_of_hasPolyGrowth hz0 hq3)
      (integrable_of_hasPolyGrowth hz0 hq4),
    phi4Expect_const isRepulsive4Tensor_zero hz0]
  have hodd1 : phi4Expect 0 (0, z.2) (quarticDeg1 V₄ μ) = 0 :=
    phi4Expect_gaussian_zero_neg_eq_zero z.2 (quarticDeg1_neg V₄ μ)
  have hodd3 : phi4Expect 0 (0, z.2) (quarticDeg3 V₄ μ) = 0 :=
    phi4Expect_gaussian_zero_neg_eq_zero z.2 (quarticDeg3_neg V₄ μ)
  rw [hodd1, hodd3, phi4Expect_quarticDeg2_zero hz0 V₄ μ, phi4Expect_quartic_zero hz0 hV₄]
  simp only [add_zero, zero_add, sum4V_def, invG_def, G₀, mul_assoc]
  rw [add_assoc]

end QuarticShiftAndFirstOrder

end Papers.arxiv_2305_16050
