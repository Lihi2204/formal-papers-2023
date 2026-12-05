module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Davide Palitta, "A New
   ParaDiag Time-Parallel Time Integration Method", arXiv:2304.12597,
   https://arxiv.org/abs/2304.12597, DOI: https://doi.org/10.1137/23m1568028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12597.FourierDFT
public import Papers.arxiv_2304_12597.ParaDiagSMW
public import Papers.arxiv_2304_12597.InnerSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.RitzProjection

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FOM-like Krylov-Galerkin Solver for the ParaDiag Inner System

Formalization of Section 3 (`\label{GalerkinSection}`) of Gander and Palitta (`arXiv:2304.12597`):
polynomial Krylov subspace (`eq:def_Krylov`), polynomial/shifted Arnoldi relations
(`eq:polArnoldi`, `eq:shiftedArnoldi`), Galerkin reduction (`eq:compute_ym`), residual norm
(`eq:compute_resnorm`), `J_ℓ`-energy norm optimality for SPD `K`, and Algorithm 2 (`alg:galerkin`).

## Source correspondence

`paper_revisionI.tex`, Section 3 (`\label{GalerkinSection}`).
-/

public section

namespace Papers.arxiv_2304_12597

open scoped BigOperators Matrix InnerProductSpace

/-! ### 1. Polynomial Krylov Subspace (`eq:def_Krylov`) -/

/-- Polynomial Krylov subspace `K_m(K, b) = span{b, K b, ..., K^{m-1} b}` (`eq:def_Krylov`). -/
noncomputable def paradiagKrylovSubspace {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Module.End.krylovSubspace K.toEuclideanLin (WithLp.toLp 2 b) m

theorem paradiagKrylovSubspace_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (m : ℕ) : paradiagKrylovSubspace K b m =
      Module.End.krylovSubspace K.toEuclideanLin (WithLp.toLp 2 b) m := by rfl

private lemma toEuclideanLin_pow_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (j : ℕ) : (K.toEuclideanLin ^ j) (WithLp.toLp 2 b) = WithLp.toLp 2 ((K ^ j) *ᵥ b) := by
  have h := Matrix.aeval_toEuclideanLin_eq K (Polynomial.X ^ j : Polynomial ℝ)
  simp only [map_pow, Polynomial.aeval_X] at h
  rw [h, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]

/-- Equivalence of `paradiagKrylovSubspace K b m` with `span{b, K b, ..., K^{m-1} b}`. -/
theorem paradiagKrylovSubspace_eq_span {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (m : ℕ) : paradiagKrylovSubspace K b m =
      Submodule.span ℝ {WithLp.toLp 2 ((K ^ j) *ᵥ b) | j < m} := by
  rw [paradiagKrylovSubspace_def, Module.End.krylovSubspace_def]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq, toEuclideanLin_pow_apply]

/-- Span membership characterization for `paradiagKrylovSubspace K b m`. -/
theorem mem_paradiagKrylovSubspace_iff {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {m : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ paradiagKrylovSubspace K b m ↔
      ∃ c : Fin m → ℝ, v = ∑ j : Fin m, c j • WithLp.toLp 2 ((K ^ (j : ℕ)) *ᵥ b) := by
  rw [paradiagKrylovSubspace_eq_span]
  have hrange : {WithLp.toLp 2 ((K ^ j) *ᵥ b) | j < m} =
      Set.range (fun j : Fin m ↦ WithLp.toLp 2 ((K ^ (j : ℕ)) *ᵥ b)) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨j, hj⟩ ↦ ⟨j, j.isLt, hj⟩⟩
  rw [hrange, Submodule.mem_span_range_iff_exists_fun]; exact exists_congr fun _ ↦ eq_comm

/-! ### 2. Polynomial and Shifted Arnoldi Relations (`eq:polArnoldi`, `eq:shiftedArnoldi`) -/

/-- Real `m`-step polynomial Arnoldi relation (`eq:polArnoldi`). -/
def IsPolArnoldiRel {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t_sub : ℝ)
    (v_next : Fin n → ℝ) : Prop :=
  Vᵀ * V = 1 ∧ Vᵀ *ᵥ v_next = 0 ∧ K * V = V * T + t_sub • Matrix.vecMulVec v_next
    (Pi.single (⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ : Fin m) (1 : ℝ))

theorem isPolArnoldiRel_def {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t_sub : ℝ)
    (v_next : Fin n → ℝ) : IsPolArnoldiRel K V T t_sub v_next ↔ Vᵀ * V = 1 ∧ Vᵀ *ᵥ v_next = 0 ∧
      K * V = V * T + t_sub • Matrix.vecMulVec v_next
        (Pi.single (⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ : Fin m) (1 : ℝ)) := by rfl

@[simp, grind =]
theorem isPolArnoldiRel_iff {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t_sub : ℝ)
    (v_next : Fin n → ℝ) : IsPolArnoldiRel K V T t_sub v_next ↔ Vᵀ * V = 1 ∧ Vᵀ *ᵥ v_next = 0 ∧
      K * V = V * T + t_sub • Matrix.vecMulVec v_next
        (Pi.single (⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ : Fin m) (1 : ℝ)) := by rfl

/-- Bridge from `Matrix.IsArnoldiDecomp` in `PaperLib` to `IsPolArnoldiRel`. -/
theorem isPolArnoldiRel_of_isArnoldiDecomp {n m : ℕ} [NeZero m]
    {K : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ}
    {t_sub : ℝ} {v_next : Fin n → ℝ}
    (h : K.IsArnoldiDecomp V T t_sub (WithLp.toLp 2 v_next)) :
    IsPolArnoldiRel K V T t_sub v_next := by
  rw [Matrix.isArnoldiDecomp_iff] at h; rcases h with ⟨hV, hv_orth, -, -, hKV⟩
  refine (isPolArnoldiRel_iff K V T t_sub v_next).mpr
    ⟨by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV,
      by simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.conjTranspose_eq_transpose_of_trivial, WithLp.ofLp_toLp, WithLp.ofLp_zero] using
        congrArg (WithLp.ofLp (p := 2)) hv_orth, ?_⟩
  rw [hKV]; congr 1; ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Pi.single_apply]
  by_cases hj : (j : ℕ) + 1 = m
  · have hj' : j = ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ := Fin.ext (by dsimp; omega)
    rw [hj]; simp [hj']
  · have hj' : j ≠ ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ := fun hc ↦
      hj (by rw [hc]; dsimp; exact Nat.sub_add_cancel (NeZero.pos m))
    simp [hj, hj']

/-- Galerkin compression `Vᵀ * K * V = T` for any `IsPolArnoldiRel`. -/
theorem IsPolArnoldiRel.transpose_mul_mul {n m : ℕ} [NeZero m] {K : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {t_sub : ℝ} {v_next : Fin n → ℝ}
    (h : IsPolArnoldiRel K V T t_sub v_next) : Vᵀ * K * V = T := by
  rcases (isPolArnoldiRel_def K V T t_sub v_next).mp h with ⟨hV, hv, hKV⟩
  rw [Matrix.mul_assoc, hKV, Matrix.mul_add, ← Matrix.mul_assoc, hV, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_vecMulVec, hv, Matrix.zero_vecMulVec, smul_zero, add_zero]

/-- Column-rank injectivity `Function.Injective V.mulVec` from `IsPolArnoldiRel`. -/
theorem IsPolArnoldiRel.injective_mulVec {n m : ℕ} [NeZero m] {K : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {t_sub : ℝ} {v_next : Fin n → ℝ}
    (h : IsPolArnoldiRel K V T t_sub v_next) : Function.Injective V.mulVec := by
  rcases (isPolArnoldiRel_def K V T t_sub v_next).mp h with ⟨hV, -, -⟩; intro x y hxy
  simpa only [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec] using congrArg (Vᵀ *ᵥ ·) hxy

/-- When `K` is SPD, the compressed Hessenberg matrix `T` in `IsPolArnoldiRel` is also SPD. -/
theorem IsPolArnoldiRel.posDef_hess {n m : ℕ} [NeZero m] {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {t_sub : ℝ}
    {v_next : Fin n → ℝ} (h : IsPolArnoldiRel K V T t_sub v_next) : T.PosDef := by
  rw [← h.transpose_mul_mul]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hK.conjTranspose_mul_mul_same h.injective_mulVec

private lemma map_ofReal_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum]

private lemma map_ofReal_one {m : ℕ} :
    (1 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal = (1 : Matrix (Fin m) (Fin m) ℂ) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_ofReal_transpose {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    (A.map Complex.ofReal)ᵀ = Aᵀ.map Complex.ofReal := by ext i j; rfl

private lemma map_ofReal_mulVec {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (x : Fin b → ℝ) :
    A.map Complex.ofReal *ᵥ (Complex.ofReal ∘ x) = Complex.ofReal ∘ (A *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum]

/-- Shifted Arnoldi relation:
`shiftedBlock K τ ℓ i * V_ℂ = V_ℂ * shiftedBlock T τ ℓ i + (τ * t_sub) • v_next_ℂ e_{m-1}ᵀ`. -/
theorem shifted_arnoldi_rel {n m ℓ : ℕ} [NeZero m] {K : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {t_sub : ℝ} {v_next : Fin n → ℝ}
    (h : IsPolArnoldiRel K V T t_sub v_next) (τ : ℝ) (i : Fin ℓ) :
    shiftedBlock K τ ℓ i * V.map Complex.ofReal = V.map Complex.ofReal * shiftedBlock T τ ℓ i +
      ((τ * t_sub : ℝ) : ℂ) • Matrix.vecMulVec (Complex.ofReal ∘ v_next)
        (Pi.single (⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ : Fin m) (1 : ℂ)) := by
  have hKV_ℂ : K.map Complex.ofReal * V.map Complex.ofReal =
      V.map Complex.ofReal * T.map Complex.ofReal + (t_sub : ℂ) • Matrix.vecMulVec
        (Complex.ofReal ∘ v_next)
        (Pi.single (⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ : Fin m) (1 : ℂ)) := by
    rw [← map_ofReal_mul, ← map_ofReal_mul, (isPolArnoldiRel_def K V T t_sub v_next |>.mp h).2.2]
    ext a j; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Function.comp_apply, Pi.single_apply]; split_ifs <;> simp
  rw [shiftedBlock_def, shiftedBlock_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hKV_ℂ,
    smul_add, smul_smul, Complex.ofReal_mul, add_assoc]

/-- Shifted reduced inverse block `S_i = ((1 - π_i) I_m + τ T_m)⁻¹`. -/
noncomputable def fomSBlock {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (τ : ℝ) (ℓ : ℕ) (i : Fin ℓ) :
    Matrix (Fin m) (Fin m) ℂ := (shiftedBlock T τ ℓ i)⁻¹

theorem fomSBlock_def {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (τ : ℝ) (ℓ : ℕ) (i : Fin ℓ) :
    fomSBlock T τ ℓ i = (shiftedBlock T τ ℓ i)⁻¹ := by rfl

/-- Shifted residual vector `h_i = ((1 - π_i) I_n + τ K)⁻¹ v_{m+1}` (`eq:shiftedArnoldi`). -/
noncomputable def fomHVec {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ)
    (v_next : Fin n → ℝ) (i : Fin ℓ) : Fin n → ℂ :=
  (shiftedBlock K τ ℓ i)⁻¹ *ᵥ (Complex.ofReal ∘ v_next)

theorem fomHVec_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) (v_next : Fin n → ℝ)
    (i : Fin ℓ) : fomHVec K τ ℓ v_next i =
      (shiftedBlock K τ ℓ i)⁻¹ *ᵥ (Complex.ofReal ∘ v_next) := by rfl

@[simp, grind =]
theorem fomHVec_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) (v_next : Fin n → ℝ)
    (i : Fin ℓ) (a : Fin n) : fomHVec K τ ℓ v_next i a =
      ((shiftedBlock K τ ℓ i)⁻¹ *ᵥ (Complex.ofReal ∘ v_next)) a := by rfl

/-- Inverted shifted Arnoldi relation (`eq:shiftedArnoldi`):
`((1 - π_i) I_n + τ K)⁻¹ V = V S_i - (τ * t_sub) h_i e_{m-1}ᵀ S_i`. -/
theorem shifted_arnoldi_inv_rel {n m ℓ : ℕ} [NeZero m] {K : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {t_sub : ℝ} {v_next : Fin n → ℝ}
    (h : IsPolArnoldiRel K V T t_sub v_next) (τ : ℝ) (i : Fin ℓ)
    (hK : IsUnit (shiftedBlock K τ ℓ i)) (hT : IsUnit (shiftedBlock T τ ℓ i)) :
    (shiftedBlock K τ ℓ i)⁻¹ * V.map Complex.ofReal = V.map Complex.ofReal * fomSBlock T τ ℓ i -
      ((τ * t_sub : ℝ) : ℂ) • Matrix.vecMulVec (fomHVec K τ ℓ v_next i) ((fomSBlock T τ ℓ i)ᵀ *ᵥ
        Pi.single (⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ : Fin m) (1 : ℂ)) := by
  have hKdet := (shiftedBlock K τ ℓ i).isUnit_iff_isUnit_det.mp hK
  have hTdet := (shiftedBlock T τ ℓ i).isUnit_iff_isUnit_det.mp hT
  have hmul := congrArg (fun M ↦ (shiftedBlock K τ ℓ i)⁻¹ * M * fomSBlock T τ ℓ i)
    (shifted_arnoldi_rel (ℓ := ℓ) h τ i)
  have hL : (shiftedBlock K τ ℓ i)⁻¹ * (shiftedBlock K τ ℓ i * V.map Complex.ofReal) *
      fomSBlock T τ ℓ i = V.map Complex.ofReal * fomSBlock T τ ℓ i := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hKdet, Matrix.one_mul]
  have hR : (shiftedBlock K τ ℓ i)⁻¹ * (V.map Complex.ofReal * shiftedBlock T τ ℓ i +
        ((τ * t_sub : ℝ) : ℂ) • Matrix.vecMulVec (Complex.ofReal ∘ v_next)
          (Pi.single (⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ : Fin m) (1 : ℂ))) *
      fomSBlock T τ ℓ i = (shiftedBlock K τ ℓ i)⁻¹ * V.map Complex.ofReal +
        ((τ * t_sub : ℝ) : ℂ) • Matrix.vecMulVec (fomHVec K τ ℓ v_next i) ((fomSBlock T τ ℓ i)ᵀ *ᵥ
          Pi.single (⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ : Fin m) (1 : ℂ)) := by
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (shiftedBlock K τ ℓ i)⁻¹,
      Matrix.mul_assoc _ (shiftedBlock T τ ℓ i), show shiftedBlock T τ ℓ i * fomSBlock T τ ℓ i = 1
        from Matrix.mul_nonsing_inv _ hTdet,
      Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.mulVec_transpose, ← fomHVec_def]
  exact eq_sub_of_add_eq (hR.symm.trans (hmul.symm.trans hL))

/-! ### 3. Galerkin Reduction (`eq:compute_ym`) and Residual Norm (`eq:compute_resnorm`) -/

/-- Reduced `m × m` Galerkin matrix `I_m + ∑ γ_i (I_m - (τ * t_sub) Vᵀ h_i e_{m-1}ᵀ) S_i`
(`eq:compute_ym`). -/
noncomputable def fomReducedOp {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t_sub : ℝ)
    (v_next : Fin n → ℝ) (τ : ℝ) (ℓ : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  (1 : Matrix (Fin m) (Fin m) ℂ) + ∑ i : Fin ℓ, paradiagGamma ℓ i •
    ((1 : Matrix (Fin m) (Fin m) ℂ) - ((τ * t_sub : ℝ) : ℂ) • Matrix.vecMulVec
      ((V.map Complex.ofReal)ᵀ *ᵥ fomHVec K τ ℓ v_next i)
      (Pi.single (⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ : Fin m) (1 : ℂ))) *
    fomSBlock T τ ℓ i

theorem fomReducedOp_def {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t_sub : ℝ)
    (v_next : Fin n → ℝ) (τ : ℝ) (ℓ : ℕ) : fomReducedOp K V T t_sub v_next τ ℓ =
      (1 : Matrix (Fin m) (Fin m) ℂ) + ∑ i : Fin ℓ, paradiagGamma ℓ i •
        ((1 : Matrix (Fin m) (Fin m) ℂ) - ((τ * t_sub : ℝ) : ℂ) • Matrix.vecMulVec
          ((V.map Complex.ofReal)ᵀ *ᵥ fomHVec K τ ℓ v_next i)
          (Pi.single (⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ : Fin m) (1 : ℂ))) *
        fomSBlock T τ ℓ i := by rfl

/-- Shifted correction sum `∑ γ_i h_i (e_{m-1}ᵀ S_i y)` (`eq:compute_resnorm`). -/
noncomputable def fomCorrVec {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) (v_next : Fin n → ℝ) (τ : ℝ) (ℓ : ℕ) (y : Fin m → ℂ) :
    Fin n → ℂ := ∑ i : Fin ℓ, (paradiagGamma ℓ i *
  (fomSBlock T τ ℓ i *ᵥ y) ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩) • fomHVec K τ ℓ v_next i

theorem fomCorrVec_def {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) (v_next : Fin n → ℝ) (τ : ℝ) (ℓ : ℕ) (y : Fin m → ℂ) :
    fomCorrVec K T v_next τ ℓ y = ∑ i : Fin ℓ, (paradiagGamma ℓ i *
      (fomSBlock T τ ℓ i *ᵥ y) ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩) •
      fomHVec K τ ℓ v_next i := by rfl

@[simp, grind =]
theorem fomCorrVec_apply {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) (v_next : Fin n → ℝ) (τ : ℝ) (ℓ : ℕ) (y : Fin m → ℂ)
    (a : Fin n) : fomCorrVec K T v_next τ ℓ y a = ∑ i : Fin ℓ, (paradiagGamma ℓ i *
      (fomSBlock T τ ℓ i *ᵥ y) ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩) *
      fomHVec K τ ℓ v_next i a := by simp [fomCorrVec_def, Finset.sum_apply]

private lemma vecMulVec_single_last_mulVec {m : ℕ} [NeZero m] (u z : Fin m → ℂ) :
    Matrix.vecMulVec u (Pi.single ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ (1 : ℂ)) *ᵥ z =
      z ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ • u := by
  ext a; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply, mul_comm]

private lemma vecMulVec_transpose_mulVec_single {n m : ℕ} [NeZero m] (h : Fin n → ℂ)
    (S : Matrix (Fin m) (Fin m) ℂ) (y : Fin m → ℂ) :
    Matrix.vecMulVec h (Sᵀ *ᵥ Pi.single ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ 1) *ᵥ y =
      (S *ᵥ y) ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ • h := by
  ext a; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (h a)]

private lemma fomReducedOp_mulVec_eq {n m ℓ : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t_sub : ℝ)
    (v_next : Fin n → ℝ) (τ : ℝ) (y : Fin m → ℂ) :
    fomReducedOp K V T t_sub v_next τ ℓ *ᵥ y =
      y + ∑ i : Fin ℓ, paradiagGamma ℓ i • (fomSBlock T τ ℓ i *ᵥ y) -
        ((τ * t_sub : ℝ) : ℂ) • ((V.map Complex.ofReal)ᵀ *ᵥ fomCorrVec K T v_next τ ℓ y) := by
  rw [fomReducedOp_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, fomCorrVec_def]
  have hterm (i : Fin ℓ) : (paradiagGamma ℓ i • ((1 : Matrix (Fin m) (Fin m) ℂ) -
      ((τ * t_sub : ℝ) : ℂ) • Matrix.vecMulVec ((V.map Complex.ofReal)ᵀ *ᵥ fomHVec K τ ℓ v_next i)
        (Pi.single ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ (1 : ℂ))) *
      fomSBlock T τ ℓ i) *ᵥ y = paradiagGamma ℓ i • (fomSBlock T τ ℓ i *ᵥ y) -
      ((τ * t_sub : ℝ) : ℂ) • ((V.map Complex.ofReal)ᵀ *ᵥ ((paradiagGamma ℓ i *
        (fomSBlock T τ ℓ i *ᵥ y) ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩) •
        fomHVec K τ ℓ v_next i)) := by
    rw [Matrix.smul_mul, Matrix.smul_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, vecMulVec_single_last_mulVec,
      Matrix.mulVec_smul, smul_sub, smul_smul, smul_smul, smul_smul]; congr 2; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Matrix.mulVec_sum]; abel

/-- Exact identification `fomReducedOp K V T t_sub v_next τ ℓ = V_ℂᵀ * innerOperator K τ ℓ * V_ℂ`.
-/
theorem fomReducedOp_eq_transpose_mul_innerOperator_mul {n m ℓ : ℕ} [NeZero m]
    {K : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ}
    {t_sub : ℝ} {v_next : Fin n → ℝ} (h : IsPolArnoldiRel K V T t_sub v_next) (τ : ℝ)
    (hK : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i))
    (hT : ∀ i : Fin ℓ, IsUnit (shiftedBlock T τ ℓ i)) :
    fomReducedOp K V T t_sub v_next τ ℓ =
      (V.map Complex.ofReal)ᵀ * innerOperator K τ ℓ * V.map Complex.ofReal := by
  have hV : (V.map Complex.ofReal)ᵀ * V.map Complex.ofReal = 1 := by
    rw [map_ofReal_transpose, ← map_ofReal_mul,
      (isPolArnoldiRel_def K V T t_sub v_next |>.mp h).1, map_ofReal_one]
  rw [fomReducedOp_def, innerOperator_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrhs : (V.map Complex.ofReal)ᵀ * (paradiagGamma ℓ i • (shiftedBlock K τ ℓ i)⁻¹) *
      V.map Complex.ofReal = paradiagGamma ℓ i •
      ((V.map Complex.ofReal)ᵀ * ((shiftedBlock K τ ℓ i)⁻¹ * V.map Complex.ofReal)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hrhs, shifted_arnoldi_inv_rel h τ i (hK i) (hT i), Matrix.mul_sub, ← Matrix.mul_assoc, hV,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_vecMulVec, Matrix.smul_mul, Matrix.sub_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose]

/-- Exact residual decomposition (lines 467--470). -/
theorem fom_residual_decomposition {n m ℓ : ℕ} [NeZero m] {K : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {t_sub : ℝ} {v_next : Fin n → ℝ}
    (h : IsPolArnoldiRel K V T t_sub v_next) (τ : ℝ)
    (hK : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i))
    (hT : ∀ i : Fin ℓ, IsUnit (shiftedBlock T τ ℓ i))
    {b : Fin n → ℝ} {β : ℝ} (hb : b = β • (V *ᵥ Pi.single (0 : Fin m) (1 : ℝ)))
    (y : Fin m → ℂ) : innerOperator K τ ℓ *ᵥ (V.map Complex.ofReal *ᵥ y) - Complex.ofReal ∘ b =
      V.map Complex.ofReal *ᵥ
          (fomReducedOp K V T t_sub v_next τ ℓ *ᵥ y - (β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ)) -
        ((τ * t_sub : ℝ) : ℂ) • ((1 - V.map Complex.ofReal * (V.map Complex.ofReal)ᵀ) *ᵥ
          fomCorrVec K T v_next τ ℓ y) := by
  have hb_ℂ : Complex.ofReal ∘ b =
      V.map Complex.ofReal *ᵥ ((β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ)) := by
    rw [hb, show Complex.ofReal ∘ (β • (V *ᵥ Pi.single (0 : Fin m) (1 : ℝ))) =
      (β : ℂ) • (Complex.ofReal ∘ (V *ᵥ Pi.single (0 : Fin m) (1 : ℝ))) from funext fun _ ↦ by simp,
      ← map_ofReal_mulVec, Matrix.mulVec_smul]
    congr 2; ext j; simp only [Function.comp_apply, Pi.single_apply]; split_ifs <;> simp
  have hJ : innerOperator K τ ℓ *ᵥ (V.map Complex.ofReal *ᵥ y) =
      V.map Complex.ofReal *ᵥ (y + ∑ i : Fin ℓ, paradiagGamma ℓ i • (fomSBlock T τ ℓ i *ᵥ y)) -
        ((τ * t_sub : ℝ) : ℂ) • fomCorrVec K T v_next τ ℓ y := by
    rw [Matrix.mulVec_mulVec, innerOperator_def, Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul,
      Matrix.add_mulVec, Matrix.sum_mulVec]
    have hterm (i : Fin ℓ) : (paradiagGamma ℓ i • (shiftedBlock K τ ℓ i)⁻¹ *
        V.map Complex.ofReal) *ᵥ y = V.map Complex.ofReal *ᵥ (paradiagGamma ℓ i •
        (fomSBlock T τ ℓ i *ᵥ y)) - ((τ * t_sub : ℝ) : ℂ) • ((paradiagGamma ℓ i *
        (fomSBlock T τ ℓ i *ᵥ y) ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩) •
        fomHVec K τ ℓ v_next i) := by
      rw [Matrix.smul_mul, Matrix.smul_mulVec, shifted_arnoldi_inv_rel h τ i (hK i) (hT i),
        Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
        vecMulVec_transpose_mulVec_single, smul_sub, Matrix.mulVec_smul, smul_smul, smul_smul,
        smul_smul, mul_comm (paradiagGamma ℓ i) ((τ * t_sub : ℝ) : ℂ), mul_assoc]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Matrix.mulVec_sum, ← Finset.smul_sum,
      ← fomCorrVec_def, ← add_sub_assoc, ← Matrix.mulVec_add]
  have hproj : (1 - V.map Complex.ofReal * (V.map Complex.ofReal)ᵀ) *ᵥ fomCorrVec K T v_next τ ℓ y =
      fomCorrVec K T v_next τ ℓ y -
        V.map Complex.ofReal *ᵥ ((V.map Complex.ofReal)ᵀ *ᵥ fomCorrVec K T v_next τ ℓ y) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  rw [hJ, hb_ℂ, fomReducedOp_mulVec_eq, hproj]; simp only [Matrix.mulVec_sub, Matrix.mulVec_smul,
    smul_sub]; abel

/-- Galerkin orthogonality equivalence (`eq:compute_ym`):
`V_ℂᵀ *ᵥ (J_ℓ (V_ℂ y) - b_ℂ) = 0 ↔ fomReducedOp *ᵥ y = β • e₀`. -/
theorem fom_galerkin_iff {n m ℓ : ℕ} [NeZero m] {K : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {t_sub : ℝ} {v_next : Fin n → ℝ}
    (h : IsPolArnoldiRel K V T t_sub v_next) (τ : ℝ)
    (hK : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i))
    (hT : ∀ i : Fin ℓ, IsUnit (shiftedBlock T τ ℓ i))
    {b : Fin n → ℝ} {β : ℝ} (hb : b = β • (V *ᵥ Pi.single (0 : Fin m) (1 : ℝ)))
    (y : Fin m → ℂ) : (V.map Complex.ofReal)ᵀ *ᵥ
      (innerOperator K τ ℓ *ᵥ (V.map Complex.ofReal *ᵥ y) - Complex.ofReal ∘ b) = 0 ↔
      fomReducedOp K V T t_sub v_next τ ℓ *ᵥ y = (β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ) := by
  have hV : (V.map Complex.ofReal)ᵀ * V.map Complex.ofReal = 1 := by
    rw [map_ofReal_transpose, ← map_ofReal_mul,
      (isPolArnoldiRel_def K V T t_sub v_next |>.mp h).1, map_ofReal_one]
  have hperp : (V.map Complex.ofReal)ᵀ * (1 - V.map Complex.ofReal * (V.map Complex.ofReal)ᵀ) =
      0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV, Matrix.one_mul, sub_self]
  rw [fom_residual_decomposition h τ hK hT hb y, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hV,
    Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hperp, Matrix.zero_mulVec,
    smul_zero, sub_zero, sub_eq_zero]

/-- Exact residual norm identity (`eq:compute_resnorm`): when `fomReducedOp *ᵥ y = β • e₀`,
`‖r_m‖ = |τ * t_sub| * ‖(I - V_m V_mᵀ) ∑ γ_i h_i e_{m-1}ᵀ S_i y‖`. -/
theorem fom_residual_norm_eq_of_galerkin {n m ℓ : ℕ} [NeZero m] {K : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {t_sub : ℝ} {v_next : Fin n → ℝ}
    (h : IsPolArnoldiRel K V T t_sub v_next) (τ : ℝ)
    (hK : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i))
    (hT : ∀ i : Fin ℓ, IsUnit (shiftedBlock T τ ℓ i))
    {b : Fin n → ℝ} {β : ℝ} (hb : b = β • (V *ᵥ Pi.single (0 : Fin m) (1 : ℝ))) {y : Fin m → ℂ}
    (hy : fomReducedOp K V T t_sub v_next τ ℓ *ᵥ y = (β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ)) :
    ‖WithLp.toLp 2 (innerOperator K τ ℓ *ᵥ (V.map Complex.ofReal *ᵥ y) - Complex.ofReal ∘ b)‖ =
      |τ * t_sub| * ‖WithLp.toLp 2 ((1 - V.map Complex.ofReal * (V.map Complex.ofReal)ᵀ) *ᵥ
        fomCorrVec K T v_next τ ℓ y)‖ := by
  rw [fom_residual_decomposition h τ hK hT hb y, hy, sub_self, Matrix.mulVec_zero, zero_sub]
  have hsmul : WithLp.toLp 2 (-(((τ * t_sub : ℝ) : ℂ) •
      ((1 - V.map Complex.ofReal * (V.map Complex.ofReal)ᵀ) *ᵥ fomCorrVec K T v_next τ ℓ y))) =
      (-((τ * t_sub : ℝ) : ℂ)) • WithLp.toLp 2
        ((1 - V.map Complex.ofReal * (V.map Complex.ofReal)ᵀ) *ᵥ fomCorrVec K T v_next τ ℓ y) := by
    ext i; simp [neg_smul]
  rw [hsmul, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]

/-! ### 4. `J_ℓ`-Energy Norm Optimality for SPD `K` -/

private lemma map_ofReal_inv {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) :
    (A.map Complex.ofReal)⁻¹ = A⁻¹.map Complex.ofReal := Matrix.inv_eq_right_inv <| by
  rw [← map_ofReal_mul, Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hA), map_ofReal_one]

/-- When `K.PosDef`, `0 < τ`, and `[NeZero ℓ]`, `fomReducedOp` equals the complexification of the
real SPD matrix `Vᵀ * innerOperatorReal K τ ℓ * V` and is invertible. -/
theorem fomReducedOp_eq_map_ofReal_of_posDef {n m ℓ : ℕ} [NeZero m] [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ)
    {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {t_sub : ℝ} {v_next : Fin n → ℝ}
    (h : IsPolArnoldiRel K V T t_sub v_next) : fomReducedOp K V T t_sub v_next τ ℓ =
        (Vᵀ * innerOperatorReal K τ ℓ * V).map Complex.ofReal ∧
      (Vᵀ * innerOperatorReal K τ ℓ * V).PosDef ∧ IsUnit (fomReducedOp K V T t_sub v_next τ ℓ) := by
  let R := Vᵀ * innerOperatorReal K τ ℓ * V
  have heq : fomReducedOp K V T t_sub v_next τ ℓ = R.map Complex.ofReal := by
    rw [fomReducedOp_eq_transpose_mul_innerOperator_mul h τ
        (isUnit_shiftedBlock_of_posDef hK hτ) (isUnit_shiftedBlock_of_posDef (h.posDef_hess hK) hτ),
      innerOperator_eq_map_ofReal hK hτ, map_ofReal_transpose, ← map_ofReal_mul, ← map_ofReal_mul]
  have hpos : R.PosDef := by simpa only [R, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (innerOperatorReal_posDef (ℓ := ℓ) hK hτ).conjTranspose_mul_mul_same h.injective_mulVec
  have hdet := R.isUnit_iff_isUnit_det.mp hpos.isUnit
  refine ⟨heq, hpos, heq ▸ ⟨⟨R.map Complex.ofReal, R⁻¹.map Complex.ofReal, ?_, ?_⟩, rfl⟩⟩
  · rw [← map_ofReal_mul, Matrix.mul_nonsing_inv _ hdet, map_ofReal_one]
  · rw [← map_ofReal_mul, Matrix.nonsing_inv_mul _ hdet, map_ofReal_one]

/-- Real Galerkin orthogonality equivalence with `Matrix.ritzProjection` for SPD `K`. -/
theorem fom_galerkin_orthog_iff_ritzProjection {n m ℓ : ℕ} [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (V : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (y : Fin m → ℝ) :
    Vᵀ *ᵥ (innerOperatorReal K τ ℓ *ᵥ (V *ᵥ y) - b) = 0 ↔
      V *ᵥ y = Matrix.ritzProjection (innerOperatorReal K τ ℓ) V b := by
  have hJ := innerOperatorReal_posDef (ℓ := ℓ) hK hτ
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_eq_zero,
    ← hJ.mulVec_eq_ritzProjection_iff_normal_eq V b y]

private lemma innerOperatorReal_mulVec_inv {n ℓ : ℕ} [NeZero ℓ] {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) (b : Fin n → ℝ) :
    innerOperatorReal K τ ℓ *ᵥ ((innerOperatorReal K τ ℓ)⁻¹ *ᵥ b) = b := by
  have hdet := (innerOperatorReal K τ ℓ).isUnit_iff_isUnit_det.mp
    (innerOperatorReal_posDef (ℓ := ℓ) hK hτ).isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- `J_ℓ`-energy norm optimality for SPD `K` (Section 3, lines 578--583). -/
theorem fom_galerkin_isLeast_energyNorm {n m ℓ : ℕ} [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (V : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (y : Fin m → ℝ)
    (hy : Vᵀ *ᵥ (innerOperatorReal K τ ℓ *ᵥ (V *ᵥ y) - b) = 0) :
    let J := innerOperatorReal K τ ℓ; let x_sol := J⁻¹ *ᵥ b
    V *ᵥ y = Matrix.ritzProjection J V b ∧ IsLeast {r | ∃ w ∈ LinearMap.range V.mulVecLin,
      r = J.energyNorm (WithLp.toLp 2 (x_sol - w))}
      (J.energyNorm (WithLp.toLp 2 (x_sol - V *ᵥ y))) := by
  dsimp only; have hJ := innerOperatorReal_posDef (ℓ := ℓ) hK hτ
  have hritz := (fom_galerkin_orthog_iff_ritzProjection hK hτ V b y).mp hy
  have hleast := hJ.isLeast_energyNorm_sub_ritzProjection_range V ((innerOperatorReal K τ ℓ)⁻¹ *ᵥ b)
  rw [innerOperatorReal_mulVec_inv hK hτ b, ← hritz] at hleast; exact ⟨hritz, hleast⟩

/-- Equivalence of Galerkin orthogonality and `J_ℓ`-energy norm minimization over `range V`. -/
theorem fom_galerkin_iff_isLeast_energyNorm {n m ℓ : ℕ} [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (V : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (y : Fin m → ℝ) :
    let J := innerOperatorReal K τ ℓ; let x_sol := J⁻¹ *ᵥ b
    Vᵀ *ᵥ (J *ᵥ (V *ᵥ y) - b) = 0 ↔ IsLeast {r | ∃ w ∈ LinearMap.range V.mulVecLin,
      r = J.energyNorm (WithLp.toLp 2 (x_sol - w))}
      (J.energyNorm (WithLp.toLp 2 (x_sol - V *ᵥ y))) := by
  dsimp only; refine ⟨fun hy ↦ (fom_galerkin_isLeast_energyNorm hK hτ V b y hy).2, fun hmin ↦ ?_⟩
  have hJ := innerOperatorReal_posDef (ℓ := ℓ) hK hτ
  have hJx := innerOperatorReal_mulVec_inv (ℓ := ℓ) hK hτ b
  have hleast' :=
    hJ.isLeast_energyNorm_sub_ritzProjection_range V ((innerOperatorReal K τ ℓ)⁻¹ *ᵥ b)
  rw [hJx] at hleast'
  have heq_norm := le_antisymm (hleast'.2 ⟨V *ᵥ y, ⟨y, rfl⟩, rfl⟩) (hmin.2 hleast'.1)
  have hquad : Matrix.energyQuad (innerOperatorReal K τ ℓ) ((innerOperatorReal K τ ℓ)⁻¹ *ᵥ b -
      Matrix.ritzProjection (innerOperatorReal K τ ℓ) V
        (innerOperatorReal K τ ℓ *ᵥ ((innerOperatorReal K τ ℓ)⁻¹ *ᵥ b))) =
      Matrix.energyQuad (innerOperatorReal K τ ℓ) ((innerOperatorReal K τ ℓ)⁻¹ *ᵥ b - V *ᵥ y) := by
    rw [hJx, ← Matrix.energyNorm_sq_eq_energyQuad hJ.posSemidef,
      ← Matrix.energyNorm_sq_eq_energyQuad hJ.posSemidef, heq_norm]
  exact (fom_galerkin_orthog_iff_ritzProjection hK hτ V b y).mpr
    (((hJ.energyQuad_sub_ritzProjection_eq_iff V ((innerOperatorReal K τ ℓ)⁻¹ *ᵥ b) y).mp
      hquad).trans (by rw [hJx]))

private lemma hessenberg_pow_single_zero_eq_zero_of_lt {m : ℕ} [NeZero m]
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsUpperHessenberg) :
    ∀ k : ℕ, ∀ s : Fin m, k < (s : ℕ) → ((T ^ k) *ᵥ Pi.single (0 : Fin m) (1 : ℝ)) s = 0
  | 0, s, hs => by simp [Fin.ext_iff, Nat.ne_of_gt hs]
  | k + 1, s, hs => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hts : (t : ℕ) + 1 < (s : ℕ)
    · rw [Matrix.isUpperHessenberg_fin_iff.mp hT s t hts, zero_mul]
    · rw [hessenberg_pow_single_zero_eq_zero_of_lt hT k t (by omega), mul_zero]

private lemma hessenberg_pow_single_zero_diag_ne_zero {m : ℕ} [NeZero m]
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsUpperHessenberg)
    (hsub : ∀ j : ℕ, ∀ hj : j + 1 < m, T ⟨j + 1, hj⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ ≠ 0) :
    ∀ k : ℕ, ∀ hk : k < m, ((T ^ k) *ᵥ Pi.single (0 : Fin m) (1 : ℝ)) ⟨k, hk⟩ ≠ 0
  | 0, hk => by simp
  | k + 1, hk => by
    have hk_lt : k < m := Nat.lt_of_succ_lt hk
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single ⟨k, hk_lt⟩]
    · exact mul_ne_zero (hsub k hk) (hessenberg_pow_single_zero_diag_ne_zero hT hsub k hk_lt)
    · intro s _ hs; rcases lt_or_gt_of_ne (fun hc ↦ hs (Fin.ext hc)) with hlt | hgt
      · rw [Matrix.isUpperHessenberg_fin_iff.mp hT ⟨k + 1, hk⟩ s (Nat.succ_lt_succ hlt), zero_mul]
      · rw [hessenberg_pow_single_zero_eq_zero_of_lt hT k s hgt, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma span_hessenberg_pow_single_zero_eq_top {m : ℕ} [NeZero m]
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsUpperHessenberg)
    (hsub : ∀ j : ℕ, ∀ hj : j + 1 < m, T ⟨j + 1, hj⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ ≠ 0) :
    Submodule.span ℝ
      (Set.range (fun j : Fin m ↦ (T ^ (j : ℕ)) *ᵥ Pi.single (0 : Fin m) (1 : ℝ))) = ⊤ := by
  let S := Submodule.span ℝ
    (Set.range (fun j : Fin m ↦ (T ^ (j : ℕ)) *ᵥ Pi.single (0 : Fin m) (1 : ℝ)))
  have hsingle : ∀ k : ℕ, ∀ hk : k < m, Pi.single (⟨k, hk⟩ : Fin m) (1 : ℝ) ∈ S := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk; let w : Fin m → ℝ := (T ^ k) *ᵥ Pi.single (0 : Fin m) (1 : ℝ)
      let F := Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) < k)
      have hdiff : w - ∑ s ∈ F, w s • Pi.single s (1 : ℝ) =
          w ⟨k, hk⟩ • Pi.single (⟨k, hk⟩ : Fin m) (1 : ℝ) := by
        ext t; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply]
        by_cases htk : (t : ℕ) < k
        · rw [Finset.sum_eq_single t]
          · simp [show t ≠ ⟨k, hk⟩ from fun hc ↦ by simp [hc] at htk]
          · intro s _ hs; simp [Ne.symm hs]
          · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htk⟩) hm
        · have h0 : ∑ x ∈ F, w x * (if t = x then (1 : ℝ) else 0) = 0 := Finset.sum_eq_zero fun s
            hs ↦ by simp [show t ≠ s from fun hc ↦ htk (hc ▸ (Finset.mem_filter.mp hs).2)]
          rw [h0, sub_zero]; rcases eq_or_lt_of_le (not_lt.mp htk) with hkt | hkt
          · simp [show t = ⟨k, hk⟩ from Fin.ext hkt.symm]
          · have hne : t ≠ ⟨k, hk⟩ := fun hc ↦ by simp [hc] at hkt
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
            exact hessenberg_pow_single_zero_eq_zero_of_lt hT k t hkt
      have hsum_mem : (∑ s ∈ F, w s • Pi.single s (1 : ℝ)) ∈ S :=
        S.sum_mem fun (s : Fin m) hs ↦
          S.smul_mem _ (ih (s : ℕ) (Finset.mem_filter.mp hs).2 s.isLt)
      have hcomb := S.smul_mem (w ⟨k, hk⟩)⁻¹ (S.sub_mem (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
        hsum_mem)
      rwa [hdiff, smul_smul, inv_mul_cancel₀ (hessenberg_pow_single_zero_diag_ne_zero hT hsub k hk),
        one_smul] at hcomb
  rw [eq_top_iff]; intro y _
  rw [show y = ∑ j : Fin m, y j • Pi.single j (1 : ℝ) from
    funext fun i ↦ by simp [Finset.sum_apply, Pi.single_apply]]
  exact S.sum_mem fun j _ ↦ S.smul_mem _ (hsingle j j.isLt)

/-- Under `Matrix.IsArnoldiDecomp` with `b = β • (V *ᵥ e₀)`, `β ≠ 0`, and nonzero subdiagonal
entries of `T`, Galerkin optimality holds directly over `paradiagKrylovSubspace K b m`. -/
theorem fom_galerkin_isLeast_energyNorm_krylovSubspace {n m ℓ : ℕ} [NeZero m] [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ)
    {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {t_sub : ℝ} {v_next : Fin n → ℝ}
    (h : K.IsArnoldiDecomp V T t_sub (WithLp.toLp 2 v_next))
    (hsub : ∀ j : ℕ, ∀ hj : j + 1 < m, T ⟨j + 1, hj⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ ≠ 0)
    {b : Fin n → ℝ} {β : ℝ} (hβ : β ≠ 0) (hb : b = β • (V *ᵥ Pi.single (0 : Fin m) (1 : ℝ)))
    (y : Fin m → ℝ) (hy : Vᵀ *ᵥ (innerOperatorReal K τ ℓ *ᵥ (V *ᵥ y) - b) = 0) :
    let J := innerOperatorReal K τ ℓ; let x_sol := J⁻¹ *ᵥ b
    (∀ w : Fin n → ℝ, w ∈ LinearMap.range V.mulVecLin ↔
        WithLp.toLp 2 w ∈ paradiagKrylovSubspace K b m) ∧
      IsLeast {r | ∃ w ∈ paradiagKrylovSubspace K b m,
          r = J.energyNorm (WithLp.toLp 2 x_sol - w)}
        (J.energyNorm (WithLp.toLp 2 (x_sol - V *ᵥ y))) := by
  dsimp only; have he0 : (0 : Fin m) = ⟨0, NeZero.pos m⟩ := Fin.ext (Nat.zero_mod m)
  have hsum (c : Fin m → ℝ) :
      ∑ j : Fin m, c j • WithLp.toLp 2 ((K ^ (j : ℕ)) *ᵥ b) =
        WithLp.toLp 2 (V *ᵥ ∑ j : Fin m, (c j * β) •
          ((T ^ (j : ℕ)) *ᵥ Pi.single (0 : Fin m) (1 : ℝ))) := by
    apply WithLp.ofLp_injective 2; ext i
    have hof (s : Finset (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin n)) :
        (∑ j ∈ s, f j).ofLp i = ∑ j ∈ s, (f j).ofLp i := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hof, WithLp.ofLp_toLp, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change c j * ((K ^ (j : ℕ)) *ᵥ b) i = (V *ᵥ ((c j * β) • ((T ^ (j : ℕ)) *ᵥ Pi.single 0 1))) i
    rw [hb, Matrix.mulVec_smul, he0, h.pow_mulVec_single_zero j.isLt, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hiff : ∀ w : Fin n → ℝ,
      w ∈ LinearMap.range V.mulVecLin ↔ WithLp.toLp 2 w ∈ paradiagKrylovSubspace K b m := by
    intro w; rw [LinearMap.mem_range, mem_paradiagKrylovSubspace_iff]; constructor
    · rintro ⟨z, rfl⟩
      have hz : β⁻¹ • z ∈ Submodule.span ℝ
          (Set.range (fun j : Fin m ↦ (T ^ (j : ℕ)) *ᵥ Pi.single (0 : Fin m) (1 : ℝ))) := by
        rw [span_hessenberg_pow_single_zero_eq_top (Matrix.isArnoldiDecomp_iff.mp h).2.2.2.1 hsub]
        trivial
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
      have h1 := congrArg (β • ·) hc
      rw [smul_smul, mul_inv_cancel₀ hβ, one_smul, Finset.smul_sum] at h1
      refine ⟨c, ?_⟩; rw [Matrix.mulVecLin_apply,
        show z = ∑ j : Fin m, (c j * β) • ((T ^ (j : ℕ)) *ᵥ Pi.single (0 : Fin m) (1 : ℝ)) by
          simpa only [smul_smul, mul_comm β] using h1.symm]
      exact (hsum c).symm
    · rintro ⟨c, hc⟩
      exact ⟨∑ j : Fin m, (c j * β) • ((T ^ (j : ℕ)) *ᵥ Pi.single (0 : Fin m) (1 : ℝ)),
        congrArg (WithLp.ofLp (p := 2)) ((hsum c).symm.trans hc.symm)⟩
  obtain ⟨_, hleast⟩ := fom_galerkin_isLeast_energyNorm hK hτ V b y hy
  refine ⟨hiff, ⟨⟨WithLp.toLp 2 (V *ᵥ y), (hiff (V *ᵥ y)).mp ⟨y, rfl⟩, rfl⟩, ?_⟩⟩
  rintro _ ⟨w, hw, rfl⟩; exact hleast.2 ⟨WithLp.ofLp w, (hiff (WithLp.ofLp w)).mpr hw, rfl⟩

/-! ### 5. Algorithm 2 (`alg:galerkin`, L491--536) -/

/-- Galerkin approximation `x_m = V_m *ᵥ ((fomReducedOp ...)⁻¹ *ᵥ (β • e₀))` (Algorithm 2). -/
noncomputable def fomGalerkinApprox {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t_sub : ℝ)
    (v_next : Fin n → ℝ) (τ : ℝ) (ℓ : ℕ) (β : ℝ) : Fin n → ℂ := V.map Complex.ofReal *ᵥ
  ((fomReducedOp K V T t_sub v_next τ ℓ)⁻¹ *ᵥ ((β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ)))

theorem fomGalerkinApprox_def {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t_sub : ℝ)
    (v_next : Fin n → ℝ) (τ : ℝ) (ℓ : ℕ) (β : ℝ) :
    fomGalerkinApprox K V T t_sub v_next τ ℓ β = V.map Complex.ofReal *ᵥ
      ((fomReducedOp K V T t_sub v_next τ ℓ)⁻¹ *ᵥ ((β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ))) := by
  rfl

@[simp, grind =]
theorem fomGalerkinApprox_apply {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t_sub : ℝ)
    (v_next : Fin n → ℝ) (τ : ℝ) (ℓ : ℕ) (β : ℝ) (a : Fin n) :
    fomGalerkinApprox K V T t_sub v_next τ ℓ β a = (V.map Complex.ofReal *ᵥ
      ((fomReducedOp K V T t_sub v_next τ ℓ)⁻¹ *ᵥ
        ((β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ)))) a := by rfl

/-- Conditional inner Galerkin solve and residual-norm update of Algorithm 2 (lines 516--529):
recomputes `(x_m, ‖r_m‖)` when `m % q = 0`, and freezes `prev` otherwise. -/
noncomputable def fomGalerkinStep {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t_sub : ℝ)
    (v_next : Fin n → ℝ) (τ : ℝ) (ℓ : ℕ) (β : ℝ) (q : ℕ) (prev : (Fin n → ℂ) × ℝ) :
    (Fin n → ℂ) × ℝ :=
  if m % q = 0 then
    let y := (fomReducedOp K V T t_sub v_next τ ℓ)⁻¹ *ᵥ ((β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ))
    let r := |τ * t_sub| * ‖WithLp.toLp 2
      ((1 - V.map Complex.ofReal * (V.map Complex.ofReal)ᵀ) *ᵥ fomCorrVec K T v_next τ ℓ y)‖
    (V.map Complex.ofReal *ᵥ y, r)
  else prev

theorem fomGalerkinStep_def {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t_sub : ℝ)
    (v_next : Fin n → ℝ) (τ : ℝ) (ℓ : ℕ) (β : ℝ) (q : ℕ) (prev : (Fin n → ℂ) × ℝ) :
    fomGalerkinStep K V T t_sub v_next τ ℓ β q prev = if m % q = 0 then
        let y :=
          (fomReducedOp K V T t_sub v_next τ ℓ)⁻¹ *ᵥ ((β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ))
        let r := |τ * t_sub| * ‖WithLp.toLp 2
          ((1 - V.map Complex.ofReal * (V.map Complex.ofReal)ᵀ) *ᵥ fomCorrVec K T v_next τ ℓ y)‖
        (V.map Complex.ofReal *ᵥ y, r)
      else prev := by rfl

/-- When `m % q ≠ 0`, `fomGalerkinStep` leaves `(x, ‖r‖)` frozen at `prev`. -/
theorem fomGalerkinStep_of_not_dvd {n m : ℕ} [NeZero m] (K : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t_sub : ℝ)
    (v_next : Fin n → ℝ) (τ : ℝ) (ℓ : ℕ) (β : ℝ) {q : ℕ} (hq : m % q ≠ 0)
    (prev : (Fin n → ℂ) × ℝ) : fomGalerkinStep K V T t_sub v_next τ ℓ β q prev = prev :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hq

/-- Equivalence of `fomGalerkinApprox` with `eq:compute_ym` (`fomReducedOp *ᵥ y = β • e₀`) and
`eq:compute_resnorm`. -/
theorem fomGalerkinApprox_spec {n m ℓ : ℕ} [NeZero m] {K : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {t_sub : ℝ} {v_next : Fin n → ℝ}
    (h : IsPolArnoldiRel K V T t_sub v_next) (τ : ℝ)
    (hK : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i))
    (hT : ∀ i : Fin ℓ, IsUnit (shiftedBlock T τ ℓ i))
    (hR : IsUnit (fomReducedOp K V T t_sub v_next τ ℓ))
    {b : Fin n → ℝ} {β : ℝ} (hb : b = β • (V *ᵥ Pi.single (0 : Fin m) (1 : ℝ))) :
    let y := (fomReducedOp K V T t_sub v_next τ ℓ)⁻¹ *ᵥ ((β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ))
    let x := fomGalerkinApprox K V T t_sub v_next τ ℓ β
    fomReducedOp K V T t_sub v_next τ ℓ *ᵥ y = (β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ) ∧
      (V.map Complex.ofReal)ᵀ *ᵥ (innerOperator K τ ℓ *ᵥ x - Complex.ofReal ∘ b) = 0 ∧
      ‖WithLp.toLp 2 (innerOperator K τ ℓ *ᵥ x - Complex.ofReal ∘ b)‖ = |τ * t_sub| * ‖WithLp.toLp 2
        ((1 - V.map Complex.ofReal * (V.map Complex.ofReal)ᵀ) *ᵥ fomCorrVec K T v_next τ ℓ y)‖ := by
  dsimp only; have hdet := (fomReducedOp K V T t_sub v_next τ ℓ).isUnit_iff_isUnit_det.mp hR
  have hy : fomReducedOp K V T t_sub v_next τ ℓ *ᵥ ((fomReducedOp K V T t_sub v_next τ ℓ)⁻¹ *ᵥ
      ((β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ))) = (β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  exact ⟨hy, (fom_galerkin_iff h τ hK hT hb _).mpr hy,
    fom_residual_norm_eq_of_galerkin h τ hK hT hb hy⟩

/-- When `m % q = 0`, `fomGalerkinStep` outputs `fomGalerkinApprox` and `‖J_ℓ x_m - b‖`. -/
theorem fomGalerkinStep_of_dvd {n m ℓ : ℕ} [NeZero m] {K : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {t_sub : ℝ} {v_next : Fin n → ℝ}
    (h : IsPolArnoldiRel K V T t_sub v_next) (τ : ℝ)
    (hK : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i))
    (hT : ∀ i : Fin ℓ, IsUnit (shiftedBlock T τ ℓ i))
    (hR : IsUnit (fomReducedOp K V T t_sub v_next τ ℓ))
    {b : Fin n → ℝ} {β : ℝ} (hb : b = β • (V *ᵥ Pi.single (0 : Fin m) (1 : ℝ)))
    {q : ℕ} (hq : m % q = 0) (prev : (Fin n → ℂ) × ℝ) :
    let step := fomGalerkinStep K V T t_sub v_next τ ℓ β q prev
    step.1 = fomGalerkinApprox K V T t_sub v_next τ ℓ β ∧
      step.2 = ‖WithLp.toLp 2 (innerOperator K τ ℓ *ᵥ step.1 - Complex.ofReal ∘ b)‖ := by
  dsimp only; rw [fomGalerkinStep_def, ite_eq_left_iff.mpr fun hc ↦ absurd hq hc]
  exact ⟨rfl, (fomGalerkinApprox_spec h τ hK hT hR hb).2.2.symm⟩

/-- For SPD `K`, `0 < τ`, and `[NeZero ℓ]`, `fomGalerkinApprox` equals the complexified
`Matrix.ritzProjection (innerOperatorReal K τ ℓ) V b`. -/
theorem fomGalerkinApprox_eq_map_ofReal_ritzProjection {n m ℓ : ℕ} [NeZero m] [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ)
    {V : Matrix (Fin n) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {t_sub : ℝ} {v_next : Fin n → ℝ}
    (h : IsPolArnoldiRel K V T t_sub v_next)
    {b : Fin n → ℝ} {β : ℝ} (hb : b = β • (V *ᵥ Pi.single (0 : Fin m) (1 : ℝ))) :
    fomGalerkinApprox K V T t_sub v_next τ ℓ β =
      Complex.ofReal ∘ Matrix.ritzProjection (innerOperatorReal K τ ℓ) V b := by
  obtain ⟨hmap, hpos, _⟩ := fomReducedOp_eq_map_ofReal_of_posDef (ℓ := ℓ) hK hτ h
  let y_real : Fin m → ℝ :=
    (Vᵀ * innerOperatorReal K τ ℓ * V)⁻¹ *ᵥ (β • Pi.single (0 : Fin m) (1 : ℝ))
  have hy_ℂ : (fomReducedOp K V T t_sub v_next τ ℓ)⁻¹ *ᵥ ((β : ℂ) • Pi.single 0 1) =
      Complex.ofReal ∘ y_real := by
    have hs : ((β : ℂ) • Pi.single (0 : Fin m) (1 : ℂ)) =
        Complex.ofReal ∘ (β • Pi.single (0 : Fin m) (1 : ℝ)) := by
      ext i; simp [Pi.single_apply]; split_ifs <;> simp
    rw [hmap, map_ofReal_inv hpos.isUnit, hs, map_ofReal_mulVec]
  have hy_norm : (Vᵀ * innerOperatorReal K τ ℓ * V) *ᵥ y_real = Vᵀ *ᵥ b := by
    have hV : Vᵀ * V = 1 := (isPolArnoldiRel_def K V T t_sub v_next |>.mp h).1
    have hdet := (Vᵀ * innerOperatorReal K τ ℓ * V).isUnit_iff_isUnit_det.mp hpos.isUnit
    rw [show y_real = (Vᵀ * innerOperatorReal K τ ℓ * V)⁻¹ *ᵥ
        (β • Pi.single (0 : Fin m) (1 : ℝ)) from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, hb, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  rw [fomGalerkinApprox_def, hy_ℂ, map_ofReal_mulVec,
    (innerOperatorReal_posDef (ℓ := ℓ) hK hτ).mulVec_eq_ritzProjection_of_normal_eq V b y_real
      hy_norm]

/-! ### 6. Non-Vacuity Witness and Errata Discrepancy Checks (`n = 2, m = 1, ℓ = 2`) -/

private lemma wit_arnoldi_rel :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 / 5 else 4 / 5
    let T : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 41 / 25
    let v_next : Fin 2 → ℝ := ![-4 / 5, 3 / 5]
    K.PosDef ∧ K.IsArnoldiDecomp V T (12 / 25) (WithLp.toLp 2 v_next) := by
  dsimp only; refine ⟨Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    (Matrix.isArnoldiDecomp_iff).mpr ⟨?_, ?_, Or.inr ?_, ?_, ?_⟩⟩
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero,
      Pi.zero_apply]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp; norm_num
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]; norm_num
  · rw [Matrix.isUpperHessenberg_fin_iff]; intro i j hij; fin_cases i; fin_cases j; omega
  · ext i j; fin_cases j; fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Concrete non-vacuity witness (`n = 2`, `m = 1`, `ℓ = 2`, `τ = 1`) jointly satisfying
`IsPolArnoldiRel`, `fomGalerkinStep`, and Galerkin orthogonality, while confirming the unweighted
Algorithm 2 line 526 sum disagrees with `‖r_m‖`. -/
theorem fom_galerkin_fin_two_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 / 5 else 4 / 5
    let T : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 41 / 25
    let v_next : Fin 2 → ℝ := ![-4 / 5, 3 / 5]
    let b : Fin 2 → ℝ := ![3, 4]
    K.PosDef ∧ IsPolArnoldiRel K V T (12 / 25) v_next ∧
      (∀ i : Fin 2, IsUnit (shiftedBlock K 1 2 i)) ∧
      (∀ i : Fin 2, IsUnit (shiftedBlock T 1 2 i)) ∧
      IsUnit (fomReducedOp K V T (12 / 25) v_next 1 2) ∧
      b = (5 : ℝ) • (V *ᵥ Pi.single (0 : Fin 1) (1 : ℝ)) ∧
      (let x_m := fomGalerkinApprox K V T (12 / 25) v_next 1 2 5
       let r_m := innerOperator K 1 2 *ᵥ x_m - Complex.ofReal ∘ b
       let y_m := (fomReducedOp K V T (12 / 25) v_next 1 2)⁻¹ *ᵥ ((5 : ℂ) • Pi.single 0 1)
       (fomGalerkinStep K V T (12 / 25) v_next 1 2 5 1 (0, 0)).1 = x_m ∧
       (fomGalerkinStep K V T (12 / 25) v_next 1 2 5 2 (0, 42)).2 = 42 ∧
       (V.map Complex.ofReal)ᵀ *ᵥ r_m = 0 ∧
       ‖WithLp.toLp 2 r_m‖ ≠ ‖WithLp.toLp 2 ((1 - V.map Complex.ofReal * (V.map Complex.ofReal)ᵀ) *ᵥ
         ∑ i : Fin 2, ((fomSBlock T 1 2 i *ᵥ y_m) 0) • fomHVec K 1 2 v_next i)‖ * |12 / 25|) := by
  dsimp only; set K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  set V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 / 5 else 4 / 5
  set T : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 41 / 25
  set v_next : Fin 2 → ℝ := ![-4 / 5, 3 / 5]
  obtain ⟨hK, hArn⟩ := wit_arnoldi_rel; have hRel := isPolArnoldiRel_of_isArnoldiDecomp hArn
  have hb : (![3, 4] : Fin 2 → ℝ) = (5 : ℝ) • (V *ᵥ Pi.single (0 : Fin 1) (1 : ℝ)) := by
    ext i; fin_cases i <;> simp [V] <;> norm_num
  have hKu := isUnit_shiftedBlock_of_posDef hK (ℓ := 2) one_pos
  have hTu := isUnit_shiftedBlock_of_posDef (hRel.posDef_hess hK) (ℓ := 2) one_pos
  have hRu := (fomReducedOp_eq_map_ofReal_of_posDef (ℓ := 2) hK one_pos hRel).2.2
  have hstep1 := fomGalerkinStep_of_dvd hRel 1 hKu hTu hRu hb (q := 1) (Nat.mod_one 1) (0, 0)
  have hstep2 := fomGalerkinStep_of_not_dvd K V T (12 / 25) v_next 1 2 5 (q := 2) (by norm_num)
    (0, 42)
  have hspec := fomGalerkinApprox_spec hRel 1 hKu hTu hRu hb
  refine ⟨hK, hRel, hKu, hTu, hRu, hb, hstep1.1, by simp [hstep2], hspec.2.1, ?_⟩
  rw [hspec.2.2]
  have hpi0 : paradiagEig 2 0 = 1 := paradiagEig_zero 2
  have hpi1 : paradiagEig 2 1 = -1 := by
    rw [paradiagEig_def, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat,
      show -2 * (Real.pi : ℂ) * Complex.I / 2 = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hBK0 : (shiftedBlock K 1 2 0)⁻¹ = Matrix.diagonal ![1, (2 : ℂ)⁻¹] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [K, hpi0])
  have hBK1 : (shiftedBlock K 1 2 1)⁻¹ = Matrix.diagonal ![(3 : ℂ)⁻¹, (4 : ℂ)⁻¹] :=
    Matrix.inv_eq_right_inv
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [K, hpi1] <;> norm_num)
  have hBT0 : fomSBlock T 1 2 0 = Matrix.diagonal ![25 / 41] := by
    rw [fomSBlock_def]
    exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [T, hpi0])
  have hBT1 : fomSBlock T 1 2 1 = Matrix.diagonal ![25 / 91] := by
    rw [fomSBlock_def]; exact Matrix.inv_eq_right_inv
      (by ext i j; fin_cases i; fin_cases j; simp [T, hpi1]; norm_num)
  have hJ2 : innerOperator K 1 2 = Matrix.diagonal ![4 / 3, 9 / 8] := by
    rw [innerOperator_def, Fin.sum_univ_two, paradiagGamma_def, paradiagGamma_def, hpi0, hpi1,
      hBK0, hBK1]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hy_val : (fomReducedOp K V T (12 / 25) v_next 1 2)⁻¹ *ᵥ ((5 : ℂ) • Pi.single 0 1) =
      fun _ ↦ 25 / 6 := by
    have hR_eq : fomReducedOp K V T (12 / 25) v_next 1 2 = Matrix.diagonal ![6 / 5] := by
      rw [fomReducedOp_eq_transpose_mul_innerOperator_mul hRel 1 hKu hTu, hJ2]
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hR_inv : (fomReducedOp K V T (12 / 25) v_next 1 2)⁻¹ = Matrix.diagonal ![5 / 6] :=
      Matrix.inv_eq_right_inv (by rw [hR_eq]; ext i j; fin_cases i; fin_cases j; simp)
    rw [hR_inv]; ext i; fin_cases i; simp [Matrix.mulVec_diagonal]; norm_num
  let P := 1 - V.map Complex.ofReal * (V.map Complex.ofReal)ᵀ
  have hP0 : P *ᵥ fomHVec K 1 2 v_next 0 = (41 / 50 : ℂ) • (Complex.ofReal ∘ v_next) := by
    rw [fomHVec_def, hBK0]; ext i; fin_cases i <;>
      simp [P, V, v_next, Matrix.mul_apply, Matrix.mulVec, dotProduct] <;> norm_num
  have hP1 : P *ᵥ fomHVec K 1 2 v_next 1 = (91 / 300 : ℂ) • (Complex.ofReal ∘ v_next) := by
    rw [fomHVec_def, hBK1]; ext i; fin_cases i <;>
      simp [P, V, v_next, Matrix.mul_apply, Matrix.mulVec, dotProduct] <;> norm_num
  have hvn : ‖WithLp.toLp 2 (Complex.ofReal ∘ v_next)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [v_next, Fin.sum_univ_two]; norm_num
  have hnorm (c : ℝ) (hc : 0 ≤ c) :
      ‖WithLp.toLp 2 ((c : ℂ) • (Complex.ofReal ∘ v_next))‖ = c := by
    rw [show WithLp.toLp 2 ((c : ℂ) • (Complex.ofReal ∘ v_next)) =
      (c : ℂ) • WithLp.toLp 2 (Complex.ofReal ∘ v_next) from rfl, norm_smul, hvn, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hc]
  let y_m := (fomReducedOp K V T (12 / 25) v_next 1 2)⁻¹ *ᵥ ((5 : ℂ) • Pi.single 0 1)
  have hL : ‖WithLp.toLp 2 (P *ᵥ fomCorrVec K T v_next 1 2 y_m)‖ = 125 / 144 := by
    rw [fomCorrVec_def, Fin.sum_univ_two, Matrix.mulVec_add]; simp_rw [Matrix.mulVec_smul]
    rw [hP0, hP1, show (⟨1 - 1, Nat.sub_lt (NeZero.pos 1) one_pos⟩ : Fin 1) = 0 from rfl]
    simp only [y_m, hy_val, hBT0, hBT1, smul_smul, ← add_smul,
      show paradiagGamma 2 0 = 1 / 2 by simp [paradiagGamma_def, hpi0],
      show paradiagGamma 2 1 = -1 / 2 by simp [paradiagGamma_def, hpi1]; ring]
    rw [show (1 / 2 * (Matrix.diagonal ![25 / 41] *ᵥ fun _ ↦ (25 / 6 : ℂ)) 0 * (41 / 50) +
        -1 / 2 * (Matrix.diagonal ![25 / 91] *ᵥ fun _ ↦ (25 / 6 : ℂ)) 0 * (91 / 300) : ℂ) =
        ((125 / 144 : ℝ) : ℂ) by simp [Matrix.mulVec_diagonal]; norm_num]
    exact hnorm (125 / 144) (by norm_num)
  have hR : ‖WithLp.toLp 2 (P *ᵥ ∑ i : Fin 2, ((fomSBlock T 1 2 i *ᵥ y_m) 0) •
      fomHVec K 1 2 v_next i)‖ = 175 / 72 := by
    rw [Fin.sum_univ_two, Matrix.mulVec_add]; simp_rw [Matrix.mulVec_smul]
    rw [hP0, hP1]; simp only [y_m, hy_val, hBT0, hBT1, smul_smul, ← add_smul]
    rw [show ((Matrix.diagonal ![25 / 41] *ᵥ fun _ ↦ (25 / 6 : ℂ)) 0 * (41 / 50) +
        (Matrix.diagonal ![25 / 91] *ᵥ fun _ ↦ (25 / 6 : ℂ)) 0 * (91 / 300) : ℂ) =
        ((175 / 72 : ℝ) : ℂ) by simp [Matrix.mulVec_diagonal]; norm_num]
    exact hnorm (175 / 72) (by norm_num)
  exact show |1 * (12 / 25)| * ‖WithLp.toLp 2 (P *ᵥ fomCorrVec K T v_next 1 2 y_m)‖ ≠
      ‖WithLp.toLp 2 (P *ᵥ ∑ i : Fin 2, ((fomSBlock T 1 2 i *ᵥ y_m) 0) •
        fomHVec K 1 2 v_next i)‖ * |12 / 25| by rw [hL, hR]; norm_num

/-- Counterexample witnessing the omitted `\tau` factor on `t_{m+1,m}` in `paper_revisionI.tex`
lines 450 and `\label{eq:shiftedArnoldi}` for `τ = 1 / 2`. -/
theorem fom_tau_erratum_counterexample :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 / 5 else 4 / 5
    let T : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 41 / 25
    let v_next : Fin 2 → ℝ := ![-4 / 5, 3 / 5]
    IsPolArnoldiRel K V T (12 / 25) v_next ∧
      shiftedBlock K (1 / 2) 2 0 * V.map Complex.ofReal ≠
        V.map Complex.ofReal * shiftedBlock T (1 / 2) 2 0 +
          ((12 / 25 : ℝ) : ℂ) • Matrix.vecMulVec (Complex.ofReal ∘ v_next)
            (Pi.single (0 : Fin 1) (1 : ℂ)) := by
  dsimp only; refine ⟨isPolArnoldiRel_of_isArnoldiDecomp wit_arnoldi_rel.2, fun hbad ↦ ?_⟩
  have h00 := congrFun (congrFun hbad 0) 0
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, paradiagEig_zero 2] at h00; norm_num at h00

end Papers.arxiv_2304_12597
