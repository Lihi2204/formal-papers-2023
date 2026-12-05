module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Mocherla, Lingling Lao, Dan E.
   Browne, "Extending Matchgate Simulation Methods to Universal Quantum Circuits",
   arXiv:2302.02654v1, https://arxiv.org/abs/2302.02654v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix Exponential Surjectivity onto $SO(m)$

This auxiliary module proves entrywise differentiation of $t \mapsto \exp(t A)$ and the surjectivity
of the matrix exponential $\exp : \mathfrak{so}(m) \to SO(m)$ used in Theorem 1 (`Theorem: Josza
Proof`) and Definition 2 of *Extending Matchgate Simulation Methods to Universal Quantum Circuits*
(`arXiv:2302.02654`).

## Main results

* `hasDerivAt_matrix_exp_smul`: entrywise derivative of $u \mapsto \exp(u A)$ is $\exp(t A) A$.
* `matrix_mul_exp_smul_comm`: $A \exp(t A) = \exp(t A) A$.
* `exists_skewSymm_exp_eq_of_mem_specialOrthogonalGroup`: every $R \in SO(m)$ equals $\exp(A)$
  for a real skew-symmetric matrix $A^T = -A$.
-/

public section

namespace Papers.arxiv_2302_02654

open scoped Matrix

/-- Entrywise derivative of $u \mapsto \exp(u A)$ at $t \in \mathbb{R}$ (right-multiplication
form): $\frac{d}{du}\big|_{u=t} \exp(u A)_{i,j} = (\exp(t A) A)_{i,j}$. -/
theorem hasDerivAt_matrix_exp_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] (A : Matrix ι ι 𝕜) (t : ℝ) (i j : ι) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
  have hshift :
      (fun u : ℝ ↦ NormedSpace.exp (u • A) i j) =
        fun u : ℝ ↦ ∑ k : ι, NormedSpace.exp (t • A) i k *
          NormedSpace.exp ((u - t) • A) k j := by
    ext u
    have hcomm : Commute (t • A) ((u - t) • A) :=
      ((Commute.refl A).smul_left t).smul_right (u - t)
    have hadd : t • A + (u - t) • A = u • A := by
      rw [← add_smul, add_sub_cancel]
    have hexp : NormedSpace.exp (u • A) =
        NormedSpace.exp (t • A) * NormedSpace.exp ((u - t) • A) := by
      rw [← hadd]
      exact Matrix.exp_add_of_commute _ _ hcomm
    rw [hexp, Matrix.mul_apply]
  rw [hshift]
  have hterm : ∀ k : ι,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (t • A) i k *
          NormedSpace.exp ((u - t) • A) k j)
        (NormedSpace.exp (t • A) i k * A k j) t := by
    intro k
    have h0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) k j) (A k j) 0 :=
      Matrix.hasDerivAt_exp_smul_apply A k j
    have hsub : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := (hasDerivAt_id t).sub_const t
    have hcomp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u - t) • A) k j) (A k j) t := by
      have h0' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) k j) (A k j) (t - t) := by
        simpa [sub_self] using h0
      have hc : HasDerivAt ((fun s : ℝ ↦ NormedSpace.exp (s • A) k j) ∘ (fun u : ℝ ↦ u - t))
          ((1 : ℝ) • A k j) t := HasDerivAt.scomp t h0' hsub
      simpa [Function.comp_def] using hc
    exact hcomp.const_mul (NormedSpace.exp (t • A) i k)
  simpa [Matrix.mul_apply] using HasDerivAt.fun_sum fun k _ ↦ hterm k

private theorem hasDerivAt_matrix_exp_smul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] (A : Matrix ι ι 𝕜) (t : ℝ) (i j : ι) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t := by
  have hshift :
      (fun u : ℝ ↦ NormedSpace.exp (u • A) i j) =
        fun u : ℝ ↦ ∑ k : ι, NormedSpace.exp ((u - t) • A) i k *
          NormedSpace.exp (t • A) k j := by
    ext u
    have hcomm : Commute ((u - t) • A) (t • A) :=
      ((Commute.refl A).smul_left (u - t)).smul_right t
    have hadd : (u - t) • A + t • A = u • A := by
      rw [← add_smul, sub_add_cancel]
    have hexp : NormedSpace.exp (u • A) =
        NormedSpace.exp ((u - t) • A) * NormedSpace.exp (t • A) := by
      rw [← hadd]
      exact Matrix.exp_add_of_commute _ _ hcomm
    rw [hexp, Matrix.mul_apply]
  rw [hshift]
  have hterm : ∀ k : ι,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u - t) • A) i k *
          NormedSpace.exp (t • A) k j)
        (A i k * NormedSpace.exp (t • A) k j) t := by
    intro k
    have h0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i k) (A i k) 0 :=
      Matrix.hasDerivAt_exp_smul_apply A i k
    have hsub : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := (hasDerivAt_id t).sub_const t
    have hcomp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u - t) • A) i k) (A i k) t := by
      have h0' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i k) (A i k) (t - t) := by
        simpa [sub_self] using h0
      have hc : HasDerivAt ((fun s : ℝ ↦ NormedSpace.exp (s • A) i k) ∘ (fun u : ℝ ↦ u - t))
          ((1 : ℝ) • A i k) t := HasDerivAt.scomp t h0' hsub
      simpa [Function.comp_def] using hc
    exact hcomp.mul_const (NormedSpace.exp (t • A) k j)
  simpa [Matrix.mul_apply] using HasDerivAt.fun_sum fun k _ ↦ hterm k

/-- A square matrix commutes with $\exp(t A)$ for all $t \in \mathbb{R}$. -/
theorem matrix_mul_exp_smul_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] (A : Matrix ι ι 𝕜) (t : ℝ) :
    A * NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * A := by
  ext i j
  exact (hasDerivAt_matrix_exp_smul_left A t i j).unique (hasDerivAt_matrix_exp_smul A t i j)

private theorem exp_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    NormedSpace.exp (A.reindex e e) = (NormedSpace.exp A).reindex e e := by
  ext i j
  conv_rhs => rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Matrix.exp_apply_eq_of_forall_pow_apply_eq (A.reindex e e) A i j (e.symm i) (e.symm j) ?_
  intro k
  have hpow : (A.reindex e e) ^ k = (A ^ k).reindex e e := by
    induction k with
    | zero =>
      ext x y
      simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext x y
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact e.symm.sum_comp (fun z ↦ (A ^ k) (e.symm x) z * A z (e.symm y))
  rw [hpow, Matrix.reindex_apply, Matrix.submatrix_apply]

private noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => Real.cos θ
    | ⟨0, _⟩, ⟨1, _⟩ => -Real.sin θ
    | ⟨1, _⟩, ⟨0, _⟩ => Real.sin θ
    | ⟨1, _⟩, ⟨1, _⟩ => Real.cos θ

private def skew2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => -θ
    | ⟨1, _⟩, ⟨0, _⟩ => θ
    | ⟨1, _⟩, ⟨1, _⟩ => 0

private theorem skew2_transpose (θ : ℝ) : (skew2 θ)ᵀ = -skew2 θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew2]

private theorem skew2_eq_smul (θ : ℝ) : skew2 θ = θ • skew2 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew2]

private theorem rot2_zero : rot2 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2]

private theorem rot2_pi : rot2 Real.pi = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2]

private theorem hasDerivAt_rot2_apply (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u ↦ rot2 u i j) ((skew2 1 * rot2 t) i j) t := by
  fin_cases i <;> fin_cases j
  · simpa [rot2, skew2, Matrix.mul_apply, Fin.sum_univ_two] using Real.hasDerivAt_cos t
  · simpa [rot2, skew2, Matrix.mul_apply, Fin.sum_univ_two] using (Real.hasDerivAt_sin t).fun_neg
  · simpa [rot2, skew2, Matrix.mul_apply, Fin.sum_univ_two] using Real.hasDerivAt_sin t
  · simpa [rot2, skew2, Matrix.mul_apply, Fin.sum_univ_two] using Real.hasDerivAt_cos t

private theorem exp_skew2 (θ : ℝ) : NormedSpace.exp (skew2 θ) = rot2 θ := by
  have hdiff : ∀ t : ℝ, ∀ i j : Fin 2,
      HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • (-skew2 1)) * rot2 u) i j) 0 t := by
    intro t i j
    have hmul : (fun u : ℝ ↦ (NormedSpace.exp (u • (-skew2 1)) * rot2 u) i j) =
        fun u : ℝ ↦ ∑ k : Fin 2, NormedSpace.exp (u • (-skew2 1)) i k * rot2 u k j := by
      ext u; rfl
    rw [hmul]
    have hsum : HasDerivAt
        (fun u : ℝ ↦ ∑ k : Fin 2, NormedSpace.exp (u • (-skew2 1)) i k * rot2 u k j)
        (∑ k : Fin 2,
          ((NormedSpace.exp (t • (-skew2 1)) * (-skew2 1)) i k * rot2 t k j +
            NormedSpace.exp (t • (-skew2 1)) i k * (skew2 1 * rot2 t) k j)) t := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      exact (hasDerivAt_matrix_exp_smul (-skew2 1) t i k).mul (hasDerivAt_rot2_apply t k j)
    have hzero :
        (∑ k : Fin 2,
          ((NormedSpace.exp (t • (-skew2 1)) * (-skew2 1)) i k * rot2 t k j +
            NormedSpace.exp (t • (-skew2 1)) i k * (skew2 1 * rot2 t) k j)) = 0 := by
      rw [Finset.sum_add_distrib]
      change (NormedSpace.exp (t • (-skew2 1)) * (-skew2 1) * rot2 t) i j +
        (NormedSpace.exp (t • (-skew2 1)) * (skew2 1 * rot2 t)) i j = 0
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.neg_apply, neg_add_cancel]
    exact hzero ▸ hsum
  have hconst : ∀ i j : Fin 2,
      (NormedSpace.exp (θ • (-skew2 1)) * rot2 θ) i j =
        (NormedSpace.exp ((0 : ℝ) • (-skew2 1)) * rot2 0) i j := by
    intro i j
    exact is_const_of_deriv_eq_zero
      (fun t ↦ (hdiff t i j).differentiableAt)
      (fun t ↦ (hdiff t i j).deriv) θ 0
  have heq : NormedSpace.exp (θ • (-skew2 1)) * rot2 θ = 1 := by
    ext i j
    rw [hconst i j, zero_smul, NormedSpace.exp_zero, rot2_zero, Matrix.one_mul]
  have hcomm : Commute (θ • skew2 1) (θ • (-skew2 1)) := by
    rw [smul_neg]
    exact Commute.neg_right (Commute.refl _)
  calc
    NormedSpace.exp (skew2 θ) = NormedSpace.exp (θ • skew2 1) * 1 := by
      rw [skew2_eq_smul, Matrix.mul_one]
    _ = NormedSpace.exp (θ • skew2 1) * (NormedSpace.exp (θ • (-skew2 1)) * rot2 θ) := by
      rw [heq]
    _ = (NormedSpace.exp (θ • skew2 1) * NormedSpace.exp (θ • (-skew2 1))) * rot2 θ := by
      rw [Matrix.mul_assoc]
    _ = NormedSpace.exp (θ • skew2 1 + θ • (-skew2 1)) * rot2 θ := by
      rw [← Matrix.exp_add_of_commute _ _ hcomm]
    _ = rot2 θ := by
      rw [smul_neg, add_neg_cancel, NormedSpace.exp_zero, Matrix.one_mul]

private theorem exists_angle_rot2 {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc_abs : |c| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg s]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, Real.cos_arccos (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2, ?_⟩
    rw [Real.sin_arccos]
    have hs2 : 1 - c ^ 2 = s ^ 2 := by linarith
    rw [hs2, Real.sqrt_sq hs]
  · refine ⟨-Real.arccos c, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2]
    · rw [Real.sin_neg, Real.sin_arccos]
      have hs2 : 1 - c ^ 2 = s ^ 2 := by linarith
      rw [hs2, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hs), neg_neg]

private theorem orthogonal_mul_conj_exp {m : ℕ}
    {Q A : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    NormedSpace.exp (Q * A * Qᵀ) = Q * NormedSpace.exp A * Qᵀ := by
  have hQinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff _ _).mp hQ)
  have hQunit : IsUnit Q := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : Q.det * Q.det = 1 := by
      have h := congr_arg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).mp hQ)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact h
    exact isUnit_iff_exists_inv.mpr ⟨Q.det, hdet⟩
  simpa [hQinv] using Matrix.exp_conj Q A hQunit

private theorem exists_neg_one_eigenvector_of_det_neg_one {m : ℕ}
    {R : Matrix (Fin m) (Fin m) ℝ}
    (hRo : R ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hdet : R.det = -1) :
    ∃ v : EuclideanSpace ℝ (Fin m), ‖v‖ = 1 ∧ R.toEuclideanLin v = -v := by
  have hmul : R * (1 + Rᵀ) = R + 1 := by
    rw [Matrix.mul_add, Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff _ _).mp hRo]
  have hdet0 : (R + 1).det = 0 := by
    have h1 : (R + 1).det = R.det * (1 + Rᵀ).det := by
      rw [← hmul, Matrix.det_mul]
    have h2 : (1 + Rᵀ).det = (R + 1).det := by
      rw [← Matrix.det_transpose, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.transpose_transpose, add_comm]
    rw [hdet, h2] at h1
    linarith
  obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
  have hu_ne : u ≠ 0 := by
    intro h
    apply hx_ne
    ext i
    have := congr_arg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) h
    simpa [u] using this
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  refine ⟨‖u‖⁻¹ • u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne'], ?_⟩
  rw [map_smul, ← smul_neg]
  congr 1
  ext i
  have hxi : ((R + 1) *ᵥ x) i = 0 := congr_fun hx0 i
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply] at hxi
  change (R *ᵥ x) i = -x i
  linarith

private theorem split_orthogonal_block_one {m : ℕ} (hm : 1 ≤ m)
    {R : Matrix (Fin m) (Fin m) ℝ} (hRo : R ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hRu : R.toEuclideanLin u = ε • u) :
    ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (R' : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)
      (e : Fin 1 ⊕ Fin (m - 1) ≃ Fin m),
      Q ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      R' ∈ Matrix.orthogonalGroup (Fin (m - 1)) ℝ ∧
      R'.det = ε * R.det ∧
      Qᵀ * R * Q = (Matrix.fromBlocks (Matrix.of fun _ _ ↦ ε) 0 0 R').reindex e e := by
  classical
  set k : ℕ := m - 1
  have hk : 1 + k = m := by omega
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin 1 ⊕ Fin k) := by
    simp [hk]
  let vExt : Fin 1 ⊕ Fin k → EuclideanSpace ℝ (Fin m) := Sum.elim (fun _ ↦ u) (fun _ ↦ 0)
  let sExt : Set (Fin 1 ⊕ Fin k) := Set.range Sum.inl
  have hsOrtho : Orthonormal ℝ (sExt.domRestrict vExt) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    fin_cases i; fin_cases j
    simp [vExt, hu]
  obtain ⟨b, hb⟩ := hsOrtho.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b (Sum.inl 0) = u := hb (Sum.inl 0) ⟨0, rfl⟩
  let e : Fin 1 ⊕ Fin k ≃ Fin m := finSumFinEquiv.trans (finCongr hk)
  let b' : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) := b.reindex e
  let Q : Matrix (Fin m) (Fin m) ℝ :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.toMatrix b'.toBasis
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toMatrix_orthonormalBasis_mem_orthogonal b'
  have hQ_entry : ∀ (r : Fin m) (x : Fin 1 ⊕ Fin k), Q r (e x) = b x r := by
    intro r x
    simp [Q, Module.Basis.toMatrix_apply, b']
  let M : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) ℝ := (Qᵀ * R * Q).submatrix e e
  have hM_inner : ∀ x y : Fin 1 ⊕ Fin k, M x y = inner ℝ (b x) (R.toEuclideanLin (b y)) := by
    intro x y
    have hL : (Qᵀ * R * Q) (e x) (e y) =
        ∑ s : Fin m, ∑ r : Fin m, b x r * (R r s * b y s) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.transpose_apply, hQ_entry, hQ_entry]
      ring
    have hR : inner ℝ (b x) (R.toEuclideanLin (b y)) =
        ∑ s : Fin m, ∑ r : Fin m, b x r * (R r s * b y s) := by
      rw [PiLp.inner_apply]
      have hterm : ∀ r : Fin m,
          inner ℝ (b x r) ((R.toEuclideanLin (b y)) r) =
            ∑ s : Fin m, b x r * (R r s * b y s) := by
        intro r
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
        change (b x).ofLp r * ((R *ᵥ (b y).ofLp) r) =
          ∑ s : Fin m, (b x).ofLp r * (R r s * (b y).ofLp s)
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      simp_rw [hterm]
      exact Finset.sum_comm
    exact hL.trans hR.symm
  have hRTu : Rᵀ.toEuclideanLin u = ε • u := by
    have hmul := congr_arg (fun z ↦ Rᵀ.toEuclideanLin z) hRu
    have h1 : Rᵀ.toEuclideanLin (R.toEuclideanLin u) = u := by
      ext i
      change (Rᵀ *ᵥ (R *ᵥ u.ofLp)) i = u.ofLp i
      rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp hRo, Matrix.one_mulVec]
    rw [h1, map_smul] at hmul
    rcases hε with rfl | rfl
    · simpa using hmul.symm
    · simp only [neg_smul, one_smul] at hmul ⊢
      calc
        Rᵀ.toEuclideanLin u = -(-Rᵀ.toEuclideanLin u) := (neg_neg _).symm
        _ = -u := by rw [← hmul]
  have horth_b := orthonormal_iff_ite.mp b.orthonormal
  have hM_11 : M.toBlocks₁₁ = Matrix.of fun _ _ ↦ ε := by
    ext i j
    fin_cases i; fin_cases j
    change M (Sum.inl 0) (Sum.inl 0) = ε
    rw [hM_inner, hb0, hRu, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  have hM_21 : M.toBlocks₂₁ = 0 := by
    ext i j
    fin_cases j
    change M (Sum.inr i) (Sum.inl 0) = 0
    rw [hM_inner, hb0, hRu, inner_smul_right, ← hb0, horth_b]
    simp
  have hM_12 : M.toBlocks₁₂ = 0 := by
    ext i j
    fin_cases i
    change M (Sum.inl 0) (Sum.inr j) = 0
    rw [hM_inner]
    have hadj : inner ℝ (b (Sum.inl 0)) (R.toEuclideanLin (b (Sum.inr j))) =
        inner ℝ (Rᵀ.toEuclideanLin (b (Sum.inl 0))) (b (Sum.inr j)) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      calc
        ∑ r : Fin m, (R *ᵥ (b (Sum.inr j)).ofLp) r * (b (Sum.inl 0)).ofLp r
          = ∑ r : Fin m, ∑ s : Fin m, R r s * (b (Sum.inr j)).ofLp s * (b (Sum.inl 0)).ofLp r := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        _ = ∑ s : Fin m, ∑ r : Fin m,
              (b (Sum.inr j)).ofLp s * (Rᵀ s r * (b (Sum.inl 0)).ofLp r) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Matrix.transpose_apply]; ring
        _ = ∑ s : Fin m, (b (Sum.inr j)).ofLp s * (Rᵀ *ᵥ (b (Sum.inl 0)).ofLp) s := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [hadj, hb0, hRTu, inner_smul_left, ← hb0, horth_b]
    simp
  let R' : Matrix (Fin k) (Fin k) ℝ := M.toBlocks₂₂
  have hM_eq : M = Matrix.fromBlocks (Matrix.of fun _ _ ↦ ε) 0 0 R' := by
    rw [← Matrix.fromBlocks_toBlocks M, hM_11, hM_12, hM_21]
  have hQRQ : Qᵀ * R * Q = (Matrix.fromBlocks (Matrix.of fun _ _ ↦ ε) 0 0 R').reindex e e := by
    rw [← hM_eq]
    ext i j
    simp [M, Matrix.reindex_apply]
  have hQRQ_orth : Qᵀ * R * Q ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
    exact mul_mem (mul_mem hQt hRo) hQ
  have hM_orth : M * Mᵀ = 1 := by
    have h1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQRQ_orth
    ext x y
    have hxy := congr_fun (congr_fun h1 (e x)) (e y)
    rw [Matrix.mul_apply, Matrix.one_apply, ← e.sum_comp] at hxy
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [M, Matrix.submatrix_apply, Matrix.transpose_apply, e.injective.eq_iff] using hxy
  have hR'_orth : R' ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have h1 := congr_fun (congr_fun hM_orth (Sum.inr i)) (Sum.inr j)
    rw [hM_eq] at h1
    simpa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.one_apply] using h1
  have hdet_eq : R'.det = ε * R.det := by
    have hQdet : Q.det * Q.det = 1 := by
      have h := congr_arg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).mp hQ)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact h
    have h1 : (Qᵀ * R * Q).det = R.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      calc
        Q.det * R.det * Q.det = (Q.det * Q.det) * R.det := by ring
        _ = R.det := by rw [hQdet, one_mul]
    rw [hQRQ, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁] at h1
    have h11 : (Matrix.of fun (_ _ : Fin 1) ↦ ε).det = ε := by simp
    rw [h11] at h1
    rcases hε with rfl | rfl <;> linarith
  exact ⟨Q, R', e, hQ, hR'_orth, hdet_eq, hQRQ⟩

private theorem split_orthogonal_block_two {m : ℕ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hRo : R ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {u₁ u₂ : EuclideanSpace ℝ (Fin m)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (h12 : inner ℝ u₁ u₂ = 0) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hRu₁ : R.toEuclideanLin u₁ = c • u₁ + s • u₂)
    (hRu₂ : R.toEuclideanLin u₂ = (-s) • u₁ + c • u₂) :
    ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (R' : Matrix (Fin (m - 2)) (Fin (m - 2)) ℝ)
      (e : Fin 2 ⊕ Fin (m - 2) ≃ Fin m) (θ : ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      R' ∈ Matrix.orthogonalGroup (Fin (m - 2)) ℝ ∧
      R'.det = R.det ∧
      Qᵀ * R * Q = (Matrix.fromBlocks (rot2 θ) 0 0 R').reindex e e := by
  classical
  have hortho2 : Orthonormal ℝ ![u₁, u₂] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [hu₁]
    · simp [h12]
    · simp [real_inner_comm, h12]
    · simp [hu₂]
  have hm2 : 2 ≤ m := by
    simpa using hortho2.linearIndependent.fintype_card_le_finrank
  set k : ℕ := m - 2
  have hk : 2 + k = m := by omega
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin 2 ⊕ Fin k) := by
    simp [hk]
  let vExt : Fin 2 ⊕ Fin k → EuclideanSpace ℝ (Fin m) := Sum.elim ![u₁, u₂] (fun _ ↦ 0)
  let sExt : Set (Fin 2 ⊕ Fin k) := Set.range Sum.inl
  have hsOrtho : Orthonormal ℝ (sExt.domRestrict vExt) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    simp only [Set.domRestrict_apply, vExt, Sum.elim_inl]
    convert (orthonormal_iff_ite.mp hortho2) i j
    simp only [Subtype.ext_iff, Sum.inl.injEq]
  obtain ⟨b, hb⟩ := hsOrtho.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b (Sum.inl 0) = u₁ := hb (Sum.inl 0) ⟨0, rfl⟩
  have hb1 : b (Sum.inl 1) = u₂ := hb (Sum.inl 1) ⟨1, rfl⟩
  let e : Fin 2 ⊕ Fin k ≃ Fin m := finSumFinEquiv.trans (finCongr hk)
  let b' : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) := b.reindex e
  let Q : Matrix (Fin m) (Fin m) ℝ :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.toMatrix b'.toBasis
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toMatrix_orthonormalBasis_mem_orthogonal b'
  have hQ_entry : ∀ (r : Fin m) (x : Fin 2 ⊕ Fin k), Q r (e x) = b x r := by
    intro r x
    simp [Q, Module.Basis.toMatrix_apply, b']
  let M : Matrix (Fin 2 ⊕ Fin k) (Fin 2 ⊕ Fin k) ℝ := (Qᵀ * R * Q).submatrix e e
  have hM_inner : ∀ x y : Fin 2 ⊕ Fin k, M x y = inner ℝ (b x) (R.toEuclideanLin (b y)) := by
    intro x y
    have hL : (Qᵀ * R * Q) (e x) (e y) =
        ∑ s : Fin m, ∑ r : Fin m, b x r * (R r s * b y s) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.transpose_apply, hQ_entry, hQ_entry]
      ring
    have hR : inner ℝ (b x) (R.toEuclideanLin (b y)) =
        ∑ s : Fin m, ∑ r : Fin m, b x r * (R r s * b y s) := by
      rw [PiLp.inner_apply]
      have hterm : ∀ r : Fin m,
          inner ℝ (b x r) ((R.toEuclideanLin (b y)) r) =
            ∑ s : Fin m, b x r * (R r s * b y s) := by
        intro r
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
        change (b x).ofLp r * ((R *ᵥ (b y).ofLp) r) =
          ∑ s : Fin m, (b x).ofLp r * (R r s * (b y).ofLp s)
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      simp_rw [hterm]
      exact Finset.sum_comm
    exact hL.trans hR.symm
  have hRT_R : ∀ z : EuclideanSpace ℝ (Fin m), Rᵀ.toEuclideanLin (R.toEuclideanLin z) = z := by
    intro z
    ext i
    change (Rᵀ *ᵥ (R *ᵥ z.ofLp)) i = z.ofLp i
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp hRo, Matrix.one_mulVec]
  have hRTu₁ : Rᵀ.toEuclideanLin u₁ = c • u₁ + (-s) • u₂ := by
    have h1 : R.toEuclideanLin (c • u₁ + (-s) • u₂) = u₁ := by
      rw [map_add, map_smul, map_smul, hRu₁, hRu₂, smul_add, smul_add, smul_smul, smul_smul,
        smul_smul, smul_smul]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination hcs * u₁.ofLp i
    have h2 := hRT_R (c • u₁ + (-s) • u₂)
    rw [h1] at h2
    exact h2
  have hRTu₂ : Rᵀ.toEuclideanLin u₂ = s • u₁ + c • u₂ := by
    have h1 : R.toEuclideanLin (s • u₁ + c • u₂) = u₂ := by
      rw [map_add, map_smul, map_smul, hRu₁, hRu₂, smul_add, smul_add, smul_smul, smul_smul,
        smul_smul, smul_smul]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination hcs * u₂.ofLp i
    have h2 := hRT_R (s • u₁ + c • u₂)
    rw [h1] at h2
    exact h2
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_rot2 hcs
  have horth_b := orthonormal_iff_ite.mp b.orthonormal
  have hM_11 : M.toBlocks₁₁ = rot2 θ := by
    ext i j
    change M (Sum.inl i) (Sum.inl j) = rot2 θ i j
    rw [hM_inner]
    fin_cases i <;> fin_cases j <;>
      simp [rot2, hb0, hb1, hRu₁, hRu₂, inner_add_right, inner_smul_right,
        hu₁, hu₂, h12, real_inner_comm, hcos, hsin]
  have hM_21 : M.toBlocks₂₁ = 0 := by
    ext i j
    change M (Sum.inr i) (Sum.inl j) = 0
    rw [hM_inner]
    fin_cases j
    · change inner ℝ (b (Sum.inr i)) (R.toEuclideanLin (b (Sum.inl 0))) = 0
      rw [hb0, hRu₁, inner_add_right, inner_smul_right, inner_smul_right, ← hb0, ← hb1,
        horth_b, horth_b]
      simp
    · change inner ℝ (b (Sum.inr i)) (R.toEuclideanLin (b (Sum.inl 1))) = 0
      rw [hb1, hRu₂, inner_add_right, inner_smul_right, inner_smul_right, ← hb0, ← hb1,
        horth_b, horth_b]
      simp
  have hadj : ∀ x y : Fin 2 ⊕ Fin k,
      inner ℝ (b x) (R.toEuclideanLin (b y)) = inner ℝ (Rᵀ.toEuclideanLin (b x)) (b y) := by
    intro x y
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    calc
      ∑ r : Fin m, (R *ᵥ (b y).ofLp) r * (b x).ofLp r
        = ∑ r : Fin m, ∑ t : Fin m, R r t * (b y).ofLp t * (b x).ofLp r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      _ = ∑ t : Fin m, ∑ r : Fin m, (b y).ofLp t * (Rᵀ t r * (b x).ofLp r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.transpose_apply]; ring
      _ = ∑ t : Fin m, (b y).ofLp t * (Rᵀ *ᵥ (b x).ofLp) t := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hM_12 : M.toBlocks₁₂ = 0 := by
    ext i j
    change M (Sum.inl i) (Sum.inr j) = 0
    rw [hM_inner, hadj]
    fin_cases i
    · change inner ℝ (Rᵀ.toEuclideanLin (b (Sum.inl 0))) (b (Sum.inr j)) = 0
      rw [hb0, hRTu₁, inner_add_left, inner_smul_left, inner_smul_left, ← hb0, ← hb1,
        horth_b, horth_b]
      simp
    · change inner ℝ (Rᵀ.toEuclideanLin (b (Sum.inl 1))) (b (Sum.inr j)) = 0
      rw [hb1, hRTu₂, inner_add_left, inner_smul_left, inner_smul_left, ← hb0, ← hb1,
        horth_b, horth_b]
      simp
  let R' : Matrix (Fin k) (Fin k) ℝ := M.toBlocks₂₂
  have hM_eq : M = Matrix.fromBlocks (rot2 θ) 0 0 R' := by
    rw [← Matrix.fromBlocks_toBlocks M, hM_11, hM_12, hM_21]
  have hQRQ : Qᵀ * R * Q = (Matrix.fromBlocks (rot2 θ) 0 0 R').reindex e e := by
    rw [← hM_eq]
    ext i j
    simp [M, Matrix.reindex_apply]
  have hQRQ_orth : Qᵀ * R * Q ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
    exact mul_mem (mul_mem hQt hRo) hQ
  have hM_orth : M * Mᵀ = 1 := by
    have h1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQRQ_orth
    ext x y
    have hxy := congr_fun (congr_fun h1 (e x)) (e y)
    rw [Matrix.mul_apply, Matrix.one_apply, ← e.sum_comp] at hxy
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [M, Matrix.submatrix_apply, Matrix.transpose_apply, e.injective.eq_iff] using hxy
  have hR'_orth : R' ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have h1 := congr_fun (congr_fun hM_orth (Sum.inr i)) (Sum.inr j)
    rw [hM_eq] at h1
    simpa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.one_apply] using h1
  have hdet_eq : R'.det = R.det := by
    have hQdet : Q.det * Q.det = 1 := by
      have h := congr_arg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).mp hQ)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact h
    have h1 : (Qᵀ * R * Q).det = R.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      calc
        Q.det * R.det * Q.det = (Q.det * Q.det) * R.det := by ring
        _ = R.det := by rw [hQdet, one_mul]
    rw [hQRQ, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁] at h1
    have hrot_det : (rot2 θ).det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [rot2, Matrix.of_apply]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hrot_det, one_mul] at h1
    exact h1
  exact ⟨Q, R', e, θ, hQ, hR'_orth, hdet_eq, hQRQ⟩

/-- **Surjectivity of the matrix exponential onto $SO(m)$**: every special orthogonal matrix
$R \in SO(m)$ equals $\exp(A)$ for some real skew-symmetric matrix $A^T = -A$. -/
theorem exists_skewSymm_exp_eq_of_mem_specialOrthogonalGroup {m : ℕ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ, Aᵀ = -A ∧ NormedSpace.exp A = R := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hRo : R ∈ Matrix.orthogonalGroup (Fin m) ℝ := hR.1
    have hdet : R.det = 1 := hR.2
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨0, by simp, ?_⟩
      ext i j
      exact Fin.elim0 i
    · have hm1 : 1 ≤ m := by omega
      have hS_herm : (R + Rᵀ).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
          Matrix.transpose_transpose, add_comm]
      let i0 : Fin m := ⟨0, hm1⟩
      let u₁ : EuclideanSpace ℝ (Fin m) := hS_herm.eigenvectorBasis i0
      let μ : ℝ := hS_herm.eigenvalues i0
      have hu₁_norm : ‖u₁‖ = 1 := hS_herm.eigenvectorBasis.orthonormal.1 i0
      have hu₁_eig : (R + Rᵀ).toEuclideanLin u₁ = μ • u₁ := by
        ext i
        have h := congr_fun (hS_herm.mulVec_eigenvectorBasis i0) i
        simpa [Matrix.add_mulVec, u₁, μ, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h
      have hR_norm : ∀ z : EuclideanSpace ℝ (Fin m), ‖R.toEuclideanLin z‖ = ‖z‖ := by
        intro z
        have hsq : ‖R.toEuclideanLin z‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            PiLp.inner_apply, PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial]
          change (R *ᵥ z.ofLp) ⬝ᵥ (R *ᵥ z.ofLp) = z.ofLp ⬝ᵥ z.ofLp
          calc
            (R *ᵥ z.ofLp) ⬝ᵥ (R *ᵥ z.ofLp)
              = (z.ofLp ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ z.ofLp) := by
                conv_lhs => arg 1; rw [← Matrix.vecMul_transpose]
            _ = z.ofLp ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ z.ofLp)) := by
                rw [← Matrix.dotProduct_mulVec]
            _ = z.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ z.ofLp) := by rw [Matrix.mulVec_mulVec]
            _ = z.ofLp ⬝ᵥ z.ofLp := by
                rw [(Matrix.mem_orthogonalGroup_iff' _ _).mp hRo, Matrix.one_mulVec]
        nlinarith [norm_nonneg (R.toEuclideanLin z), norm_nonneg z]
      by_cases hpos : R.toEuclideanLin u₁ = u₁
      · obtain ⟨Q, R', e, hQ, hR'_orth, hR'_det, hQRQ⟩ :=
          split_orthogonal_block_one hm1 hRo hu₁_norm (Or.inl rfl) (by simpa using hpos)
        have hR'_so : R' ∈ Matrix.specialOrthogonalGroup (Fin (m - 1)) ℝ :=
          Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hR'_orth, by rw [hR'_det, one_mul, hdet]⟩
        obtain ⟨A', hA'_skew, hA'_exp⟩ := ih (m - 1) (by omega) hR'_so
        let B : Matrix (Fin m) (Fin m) ℝ :=
          (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 A').reindex e e
        have hB_skew : Bᵀ = -B := by
          ext i j
          obtain ⟨x, rfl⟩ := e.surjective i
          obtain ⟨y, rfl⟩ := e.surjective j
          simp only [B, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply, Matrix.neg_apply]
          rcases x with x | x <;> rcases y with y | y
          · simp
          · simp
          · simp
          · simpa using congr_fun (congr_fun hA'_skew x) y
        have hB_exp : NormedSpace.exp B = Qᵀ * R * Q := by
          rw [hQRQ, exp_reindex, Matrix.exp_fromBlocks_diagonal, NormedSpace.exp_zero, hA'_exp]
          congr 2
          ext i j; fin_cases i; fin_cases j; simp
        refine ⟨Q * B * Qᵀ, ?_, ?_⟩
        · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB_skew,
            Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        · rw [orthogonal_mul_conj_exp hQ, hB_exp]
          have hQQ := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
          calc
            Q * (Qᵀ * R * Q) * Qᵀ = (Q * Qᵀ) * R * (Q * Qᵀ) := by simp [Matrix.mul_assoc]
            _ = R := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
      · by_cases hneg : R.toEuclideanLin u₁ = -u₁
        · obtain ⟨Q₁, R₁, e₁, hQ₁, hR₁_orth, hR₁_det, hQRQ₁⟩ :=
            split_orthogonal_block_one hm1 hRo hu₁_norm (Or.inr rfl) (by simpa using hneg)
          have hR₁_det_neg : R₁.det = -1 := by rw [hR₁_det, hdet, mul_one]
          obtain ⟨u₂, hu₂_norm, hR₁u₂⟩ :=
            exists_neg_one_eigenvector_of_det_neg_one hR₁_orth hR₁_det_neg
          have hm2 : 1 ≤ m - 1 := by
            by_contra hlt
            have h0 : m - 1 = 0 := by omega
            have hdet1 : R₁.det = 1 := by
              have : IsEmpty (Fin (m - 1)) := by rw [h0]; infer_instance
              exact Matrix.det_isEmpty
            linarith
          obtain ⟨Q₂, R₂, e₂, hQ₂, hR₂_orth, hR₂_det, hQRQ₂⟩ :=
            split_orthogonal_block_one hm2 hR₁_orth hu₂_norm (Or.inr rfl) (by simpa using hR₁u₂)
          have hR₂_so : R₂ ∈ Matrix.specialOrthogonalGroup (Fin (m - 1 - 1)) ℝ :=
            Matrix.mem_specialOrthogonalGroup_iff.mpr
              ⟨hR₂_orth, by rw [hR₂_det, hR₁_det_neg]; norm_num⟩
          obtain ⟨A₂, hA₂_skew, hA₂_exp⟩ := ih (m - 1 - 1) (by omega) hR₂_so
          let e12 : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
            { toFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
              invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
              left_inv := fun i ↦ by fin_cases i <;> rfl
              right_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl }
          let eTot : Fin 2 ⊕ Fin (m - 1 - 1) ≃ Fin m :=
            (Equiv.sumCongr e12 (Equiv.refl _)).trans
              ((Equiv.sumAssoc (Fin 1) (Fin 1) (Fin (m - 1 - 1))).trans
                ((Equiv.sumCongr (Equiv.refl (Fin 1)) e₂).trans e₁))
          let Qbig : Matrix (Fin m) (Fin m) ℝ :=
            Q₁ * (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q₂).reindex e₁ e₁
          have hQbig_orth : Qbig ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
            refine mul_mem hQ₁ ?_
            rw [Matrix.mem_orthogonalGroup_iff]
            ext i j
            obtain ⟨x, rfl⟩ := e₁.surjective i
            obtain ⟨y, rfl⟩ := e₁.surjective j
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
              Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply]
            rw [← e₁.sum_comp]
            simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply]
            rcases x with x | x <;> rcases y with y | y
            · fin_cases x; fin_cases y; simp
            · simp
            · simp
            · have h := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff _ _).mp hQ₂) x) y
              simpa [Matrix.mul_apply, Matrix.one_apply] using h
          let B : Matrix (Fin m) (Fin m) ℝ :=
            (Matrix.fromBlocks (skew2 Real.pi) 0 0 A₂).reindex eTot eTot
          have hB_skew : Bᵀ = -B := by
            ext i j
            obtain ⟨x, rfl⟩ := eTot.surjective i
            obtain ⟨y, rfl⟩ := eTot.surjective j
            simp only [B, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
              Equiv.symm_apply_apply, Matrix.neg_apply]
            rcases x with x | x <;> rcases y with y | y
            · simpa using congr_fun (congr_fun (skew2_transpose Real.pi) x) y
            · simp
            · simp
            · simpa using congr_fun (congr_fun hA₂_skew x) y
          have hQbigRQ : Qbigᵀ * R * Qbig =
              (Matrix.fromBlocks (rot2 Real.pi) 0 0 R₂).reindex eTot eTot := by
            have hmid :
                ((Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q₂).reindex e₁ e₁)ᵀ *
                  ((Matrix.fromBlocks (Matrix.of fun _ _ ↦ (-1 : ℝ)) 0 0 R₁).reindex e₁ e₁) *
                  ((Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q₂).reindex e₁ e₁) =
                (Matrix.fromBlocks (Matrix.of fun _ _ ↦ (-1 : ℝ)) 0 0 (Q₂ᵀ * R₁ * Q₂)).reindex
                  e₁ e₁ := by
              ext i j
              obtain ⟨x, rfl⟩ := e₁.surjective i
              obtain ⟨y, rfl⟩ := e₁.surjective j
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
                Matrix.submatrix_apply, Equiv.symm_apply_apply]
              rw [← e₁.sum_comp]
              simp_rw [← e₁.sum_comp]
              simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply]
              rcases x with x | x <;> rcases y with y | y
              · fin_cases x; fin_cases y; simp
              · simp
              · simp
              · simp [Matrix.mul_apply, Finset.sum_mul]
            calc
              Qbigᵀ * R * Qbig
                = ((Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q₂).reindex e₁ e₁)ᵀ *
                    (Q₁ᵀ * R * Q₁) *
                    ((Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q₂).reindex e₁ e₁) := by
                  simp [Qbig, Matrix.transpose_mul, Matrix.mul_assoc]
              _ = (Matrix.fromBlocks (Matrix.of fun _ _ ↦ (-1 : ℝ)) 0 0 (Q₂ᵀ * R₁ * Q₂)).reindex
                    e₁ e₁ := by
                  rw [hQRQ₁, hmid]
              _ = (Matrix.fromBlocks (rot2 Real.pi) 0 0 R₂).reindex eTot eTot := by
                  rw [hQRQ₂, rot2_pi]
                  ext i j
                  obtain ⟨x, rfl⟩ := eTot.surjective i
                  obtain ⟨y, rfl⟩ := eTot.surjective j
                  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
                  rcases x with x | x <;> rcases y with y | y
                  · fin_cases x <;> fin_cases y <;> simp [eTot, e12]
                  · fin_cases x <;> simp [eTot, e12]
                  · fin_cases y <;> simp [eTot, e12]
                  · simp [eTot]
          have hB_exp : NormedSpace.exp B = Qbigᵀ * R * Qbig := by
            rw [hQbigRQ, exp_reindex, Matrix.exp_fromBlocks_diagonal, exp_skew2, hA₂_exp]
          refine ⟨Qbig * B * Qbigᵀ, ?_, ?_⟩
          · rw [Matrix.transpose_mul (Qbig * B) Qbigᵀ, Matrix.transpose_mul Qbig B,
              Matrix.transpose_transpose, hB_skew, Matrix.neg_mul, Matrix.mul_neg]
            simp only [Qbig, Matrix.mul_assoc]
          · rw [orthogonal_mul_conj_exp hQbig_orth, hB_exp]
            have hQQ := (Matrix.mem_orthogonalGroup_iff _ _).mp hQbig_orth
            calc
              Qbig * (Qbigᵀ * R * Qbig) * Qbigᵀ = (Qbig * Qbigᵀ) * R * (Qbig * Qbigᵀ) := by
                simp [Matrix.mul_assoc]
              _ = R := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
        · let c : ℝ := inner ℝ u₁ (R.toEuclideanLin u₁)
          let w : EuclideanSpace ℝ (Fin m) := R.toEuclideanLin u₁ - c • u₁
          have hwu₁ : inner ℝ u₁ w = 0 := by
            simp [w, c, inner_sub_right, inner_smul_right, hu₁_norm]
          have hw_sq : ‖w‖ ^ 2 + c ^ 2 = 1 := by
            have h1 : ‖R.toEuclideanLin u₁‖ ^ 2 = ‖w + c • u₁‖ ^ 2 := by
              simp [w]
            have h2 : ‖w + c • u₁‖ ^ 2 = ‖w‖ ^ 2 + ‖c • u₁‖ ^ 2 := by
              rw [norm_add_sq_real, inner_smul_right, real_inner_comm, hwu₁]
              ring
            rw [hR_norm u₁, hu₁_norm, one_pow, h2, norm_smul, hu₁_norm, mul_one, Real.norm_eq_abs,
              sq_abs] at h1
            linarith
          have hw_ne : w ≠ 0 := by
            intro hw0
            have hc_sq : c ^ 2 = 1 := by
              rw [hw0, norm_zero, zero_pow (by norm_num), zero_add] at hw_sq
              exact hw_sq
            have hRu₁ : R.toEuclideanLin u₁ = c • u₁ := sub_eq_zero.mp hw0
            rcases sq_eq_one_iff.mp hc_sq with hc1 | hcm1
            · exact hpos (by simpa [hc1] using hRu₁)
            · exact hneg (by simpa [hcm1] using hRu₁)
          let s : ℝ := ‖w‖
          have hs_pos : 0 < s := norm_pos_iff.mpr hw_ne
          let u₂ : EuclideanSpace ℝ (Fin m) := s⁻¹ • w
          have hu₂_norm : ‖u₂‖ = 1 := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
          have h12 : inner ℝ u₁ u₂ = 0 := by
            rw [inner_smul_right, hwu₁, mul_zero]
          have hRu₁ : R.toEuclideanLin u₁ = c • u₁ + s • u₂ := by
            simp only [u₂, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, w]
            abel
          have hRRu₁ : R.toEuclideanLin (R.toEuclideanLin u₁) = μ • R.toEuclideanLin u₁ - u₁ := by
            have h1 : R.toEuclideanLin ((R + Rᵀ).toEuclideanLin u₁) = μ • R.toEuclideanLin u₁ := by
              rw [hu₁_eig, map_smul]
            have h2 : R.toEuclideanLin ((R + Rᵀ).toEuclideanLin u₁) =
                R.toEuclideanLin (R.toEuclideanLin u₁) + u₁ := by
              ext i
              change (R *ᵥ ((R + Rᵀ) *ᵥ u₁.ofLp)) i = (R *ᵥ (R *ᵥ u₁.ofLp)) i + u₁.ofLp i
              rw [Matrix.add_mulVec, Matrix.mulVec_add, Pi.add_apply]
              congr 1
              rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).mp hRo,
                Matrix.one_mulVec]
            rw [h2] at h1
            exact eq_sub_of_add_eq h1
          have hμ_eq : μ = 2 * c := by
            have h1 : inner ℝ u₁ ((R + Rᵀ).toEuclideanLin u₁) = μ := by
              rw [hu₁_eig, inner_smul_right, real_inner_self_eq_norm_sq, hu₁_norm]
              ring
            have h2 : inner ℝ u₁ ((R + Rᵀ).toEuclideanLin u₁) =
                inner ℝ u₁ (R.toEuclideanLin u₁) + inner ℝ u₁ (Rᵀ.toEuclideanLin u₁) := by
              have hadd : (R + Rᵀ).toEuclideanLin u₁ =
                  R.toEuclideanLin u₁ + Rᵀ.toEuclideanLin u₁ := by
                ext i
                change ((R + Rᵀ) *ᵥ u₁.ofLp) i = (R *ᵥ u₁.ofLp) i + (Rᵀ *ᵥ u₁.ofLp) i
                rw [Matrix.add_mulVec, Pi.add_apply]
              rw [hadd, inner_add_right]
            have h3 : inner ℝ u₁ (Rᵀ.toEuclideanLin u₁) = inner ℝ u₁ (R.toEuclideanLin u₁) := by
              simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
              calc
                ∑ r : Fin m, (Rᵀ *ᵥ u₁.ofLp) r * u₁.ofLp r
                  = ∑ r : Fin m, ∑ t : Fin m, R t r * u₁.ofLp t * u₁.ofLp r := by
                    refine Finset.sum_congr rfl fun r _ ↦ ?_
                    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun t _ ↦ ?_
                    rw [Matrix.transpose_apply]
                _ = ∑ t : Fin m, ∑ r : Fin m, R t r * u₁.ofLp r * u₁.ofLp t := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
                _ = ∑ t : Fin m, (R *ᵥ u₁.ofLp) t * u₁.ofLp t := by
                    refine Finset.sum_congr rfl fun t _ ↦ ?_
                    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
            linarith
          have hRu₂ : R.toEuclideanLin u₂ = (-s) • u₁ + c • u₂ := by
            have hs_eq : s • R.toEuclideanLin u₂ = R.toEuclideanLin (R.toEuclideanLin u₁) -
                c • R.toEuclideanLin u₁ := by
              have h1 := congr_arg R.toEuclideanLin hRu₁
              rw [map_add, map_smul, map_smul] at h1
              exact eq_sub_of_add_eq' h1.symm
            rw [hRRu₁, hμ_eq, hRu₁] at hs_eq
            have hcalc : s • R.toEuclideanLin u₂ = s • ((-s) • u₁ + c • u₂) := by
              ext i
              have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) hs_eq
              simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul] at hi ⊢
              linear_combination hi + hw_sq * u₁.ofLp i
            exact smul_right_injective _ hs_pos.ne' hcalc
          have hcs : c ^ 2 + s ^ 2 = 1 := by linarith
          obtain ⟨Q, R', e, θ, hQ, hR'_orth, hR'_det, hQRQ⟩ :=
            split_orthogonal_block_two hRo hu₁_norm hu₂_norm h12 hcs hRu₁ hRu₂
          have hR'_so : R' ∈ Matrix.specialOrthogonalGroup (Fin (m - 2)) ℝ :=
            Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hR'_orth, by rw [hR'_det, hdet]⟩
          obtain ⟨A', hA'_skew, hA'_exp⟩ := ih (m - 2) (by omega) hR'_so
          let B : Matrix (Fin m) (Fin m) ℝ := (Matrix.fromBlocks (skew2 θ) 0 0 A').reindex e e
          have hB_skew : Bᵀ = -B := by
            ext i j
            obtain ⟨x, rfl⟩ := e.surjective i
            obtain ⟨y, rfl⟩ := e.surjective j
            simp only [B, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
              Equiv.symm_apply_apply, Matrix.neg_apply]
            rcases x with x | x <;> rcases y with y | y
            · simpa using congr_fun (congr_fun (skew2_transpose θ) x) y
            · simp
            · simp
            · simpa using congr_fun (congr_fun hA'_skew x) y
          have hB_exp : NormedSpace.exp B = Qᵀ * R * Q := by
            rw [hQRQ, exp_reindex, Matrix.exp_fromBlocks_diagonal, exp_skew2, hA'_exp]
          refine ⟨Q * B * Qᵀ, ?_, ?_⟩
          · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB_skew,
              Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
          · rw [orthogonal_mul_conj_exp hQ, hB_exp]
            have hQQ := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
            calc
              Q * (Qᵀ * R * Q) * Qᵀ = (Q * Qᵀ) * R * (Q * Qᵀ) := by simp [Matrix.mul_assoc]
              _ = R := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]

end Papers.arxiv_2302_02654
