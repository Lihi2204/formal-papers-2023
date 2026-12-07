module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengjing Wang, Peipei Tang, Wenling He,
   Meixia Lin, "Learning the Hub Graphical Lasso Model with the Structured Sparsity via an
   Efficient Algorithm", arXiv:2308.08852, https://arxiv.org/abs/2308.08852, DOI:
   https://doi.org/10.1007/s10915-025-02922-0. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2308_08852.SpectralProx
public import Papers.arxiv_2308_08852.ProximalAndJacobians

/-!
# Newton Linear System, Diagonal Preconditioner, Symmetry Errata, and KKT Residuals

This module formalizes the standard orthonormal basis of real symmetric matrices, the explicit
generalized-Jacobian selections for the semismooth Newton linear system, exact diagonal matrix
representations of the spectral congruence and proximal Jacobian operators, explicit counterexamples
and sharp repairs for the off-diagonal symmetry discrepancy in the diagonal approximation and
preconditioner matrix, the symmetric positive-definite diagonal preconditioner, and the stopping-
criterion Karush–Kuhn–Tucker residuals together with their exact zero-residual equivalence to KKT
optimality. All declarations and proofs rely solely on standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_08852

open Optimization Set TauCeti
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius NNReal

private abbrev SqMat (p : ℕ) : Type := Matrix (Fin p) (Fin p) ℝ
private abbrev Euc (p : ℕ) : Type := EuclideanSpace ℝ (Fin p)

section
variable {p : ℕ}

private lemma frobenius_norm_sq_real (A : SqMat p) :
    ‖A‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin p, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_matrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma inner_orth_conj (P A B : SqMat p) :
    ⟪P * A * Pᵀ, B⟫_ℝ = ⟪A, Pᵀ * B * P⟫_ℝ := by
  have htr (X Y : SqMat p) : ⟪X, Y⟫_ℝ = (Xᵀ * Y).trace := by
    rw [inner_matrix_apply, Matrix.trace, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply]
  rw [htr, htr]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm P (Aᵀ * (Pᵀ * B))]; simp [Matrix.mul_assoc]

private lemma inner_symPart_right (A : SqMat p) (H : SymMatrix p) :
    ⟪symPart A, H⟫_ℝ = ⟪A, (H : SqMat p)⟫_ℝ := by
  rw [← coe_inner_symMatrix, coe_symPart, real_inner_smul_left, inner_add_left, inner_matrix_apply,
    inner_matrix_apply]
  have hswap : (∑ i : Fin p, ∑ j : Fin p, Aᵀ i j * (H : SqMat p) i j) =
      ∑ i : Fin p, ∑ j : Fin p, A i j * (H : SqMat p) i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.transpose_apply, selfAdjoint.coe_apply_comm H j i]
  rw [hswap]; ring

private lemma mem_projLinfBallJacobian_iff {d : Type*} [Fintype d] {L : ℝ}
    {x : EuclideanSpace ℝ d} {T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d} :
    T ∈ projLinfBallJacobian L x ↔ ∃ q : d → ℝ,
      (∀ i, q i ∈ if L < |x i| then ({0} : Set ℝ) else if |x i| = L then Icc 0 1 else {1}) ∧
        diagCLM q = T := Iff.rfl

private lemma projClosedBallJacobian_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : ℝ) (x : H) :
    projClosedBallJacobian L x = if ‖x‖ < L then {ContinuousLinearMap.id ℝ H}
      else if ‖x‖ = L then {ContinuousLinearMap.id ℝ H - (t / L ^ 2) • rankOneCLM x x |
        t ∈ Icc (0 : ℝ) 1}
      else {(L / ‖x‖) • (ContinuousLinearMap.id ℝ H - (1 / ‖x‖ ^ 2) • rankOneCLM x x)} := rfl

/-! ### Standard Orthonormal Basis of Symmetric Matrices -/

/-- Normalization factor `α_{ij}` equal to `1 / 2` on the diagonal and `1 / √2` off the diagonal. -/
def symBasisAlpha (i j : Fin p) : ℝ := if i = j then 1 / 2 else 1 / Real.sqrt 2

theorem symBasisAlpha_def (i j : Fin p) :
    symBasisAlpha i j = if i = j then 1 / 2 else 1 / Real.sqrt 2 := by rfl

@[simp, grind =] theorem symBasisAlpha_self (i : Fin p) : symBasisAlpha i i = 1 / 2 := by
  simp [symBasisAlpha_def]

theorem symBasisAlpha_of_ne {i j : Fin p} (hij : i ≠ j) :
    symBasisAlpha i j = 1 / Real.sqrt 2 := by simp [symBasisAlpha_def, hij]

theorem symBasisAlpha_symm (i j : Fin p) : symBasisAlpha i j = symBasisAlpha j i := by
  by_cases hij : i = j <;> simp [symBasisAlpha_def, hij, eq_comm]

/-- Standard orthonormal basis element `E_{ij} = α_{ij} (e_i e_jᵀ + e_j e_iᵀ)` in `SymMatrix p`. -/
def symBasis (i j : Fin p) : SymMatrix p :=
  symOfIsSymm (X := symBasisAlpha i j •
    (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ))) (by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_single,
      Matrix.transpose_single, add_comm])

theorem symBasis_def (i j : Fin p) :
    symBasis i j = symOfIsSymm (X := symBasisAlpha i j •
      (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ))) (by
      rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_single,
        Matrix.transpose_single, add_comm]) := by rfl

@[simp, grind =] theorem coe_symBasis (i j : Fin p) :
    ((symBasis i j : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      symBasisAlpha i j • (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ)) := by
  rw [symBasis_def, coe_symOfIsSymm]

theorem coe_symBasis_apply (i j a b : Fin p) :
    ((symBasis i j : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) a b =
      symBasisAlpha i j *
        ((if i = a ∧ j = b then (1 : ℝ) else 0) + (if j = a ∧ i = b then 1 else 0)) := by
  simp [coe_symBasis, Matrix.single_apply]

theorem symBasis_symm (i j : Fin p) : symBasis i j = symBasis j i := by
  ext a b; rw [coe_symBasis_apply, coe_symBasis_apply, symBasisAlpha_symm i j, add_comm]

theorem inner_symBasis_matrix (i j : Fin p) (A : Matrix (Fin p) (Fin p) ℝ) :
    ⟪(symBasis i j : Matrix (Fin p) (Fin p) ℝ), A⟫_ℝ =
      symBasisAlpha i j * (A i j + A j i) := by
  rw [inner_matrix_apply]
  have hterm (a b : Fin p) :
      ((symBasis i j : SqMat p) a b) * A a b =
        symBasisAlpha i j * (if i = a ∧ j = b then A a b else 0) +
        symBasisAlpha i j * (if j = a ∧ i = b then A a b else 0) := by
    rw [coe_symBasis_apply]; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsingle (u v : Fin p) :
      (∑ a : Fin p, ∑ b : Fin p, if u = a ∧ v = b then A a b else 0) = A u v := by
    rw [Finset.sum_eq_single u (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm])
      (fun h ↦ absurd (Finset.mem_univ u) h),
      Finset.sum_eq_single v (fun b _ hb ↦ by simp [hb.symm])
        (fun h ↦ absurd (Finset.mem_univ v) h)]; simp
  rw [hsingle i j, hsingle j i]; ring

theorem inner_symBasis_right (i j : Fin p) (H : SymMatrix p) :
    ⟪symBasis i j, H⟫_ℝ =
      (if i = j then 1 else Real.sqrt 2) * (H : Matrix (Fin p) (Fin p) ℝ) i j := by
  rw [← coe_inner_symMatrix, inner_symBasis_matrix, selfAdjoint.coe_apply_comm H j i]
  by_cases hij : i = j
  · simp [hij]; ring
  · rw [symBasisAlpha_of_ne hij, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; rw [hsq]; ring

theorem inner_symBasis_eq (i j k l : Fin p) :
    ⟪symBasis i j, symBasis k l⟫_ℝ =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 1 else 0 := by
  rw [inner_symBasis_right, coe_symBasis_apply]
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = i ∧ l = i
    · rcases hkl with ⟨rfl, rfl⟩; simp; norm_num
    · have hnot : ¬ ((i = k ∧ i = l) ∨ (i = l ∧ i = k)) := by tauto
      have h1 : ¬ (k = i ∧ l = i) := hkl
      have h2 : ¬ (l = i ∧ k = i) := fun h ↦ hkl ⟨h.2, h.1⟩
      simp [hnot, h1, h2]
  · by_cases hkl : k = l
    · subst hkl
      have h1 : ¬ (k = i ∧ k = j) := fun h ↦ hij (h.1.symm.trans h.2)
      have h2 : ¬ (i = k ∧ j = k) := fun h ↦ hij (h.1.trans h.2.symm)
      simp [h1, h2]
    · rw [symBasisAlpha_of_ne hkl, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      by_cases h1 : k = i ∧ l = j
      · rcases h1 with ⟨rfl, rfl⟩
        have h2 : ¬ (l = k ∧ k = l) := fun h ↦ hij h.2
        simp [h2, hne]
      · by_cases h2 : l = i ∧ k = j
        · rcases h2 with ⟨rfl, rfl⟩
          have h1' : ¬ (k = l ∧ l = k) := fun h ↦ hij h.2
          simp [h1', hne]
        · have hnot : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) := fun h ↦
            h.elim (fun hh ↦ h1 ⟨hh.1.symm, hh.2.symm⟩) (fun hh ↦ h2 ⟨hh.1.symm, hh.2.symm⟩)
          simp [h1, h2, hnot]

@[grind =] theorem inner_symBasis_self (i j : Fin p) :
    ⟪symBasis i j, symBasis i j⟫_ℝ = 1 := by
  rw [inner_symBasis_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨rfl, rfl⟩) h]

@[simp, grind =] theorem norm_symBasis (i j : Fin p) : ‖symBasis i j‖ = 1 := by
  have hsq : ‖symBasis i j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_symBasis_self]
  nlinarith [norm_nonneg (symBasis i j)]

theorem inner_symBasis_hadamard_symBasis (A : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    ⟪(symBasis i j : Matrix (Fin p) (Fin p) ℝ),
      A ⊙ (symBasis i j : Matrix (Fin p) (Fin p) ℝ)⟫_ℝ = (A i j + A j i) / 2 := by
  rw [inner_symBasis_matrix]
  simp only [Matrix.hadamard_apply, coe_symBasis_apply]
  by_cases hij : i = j
  · subst hij; simp; ring
  · rw [symBasisAlpha_of_ne hij]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hji : j ≠ i := Ne.symm hij
    simp only [and_self, ↓reduceIte, hij, hji, add_zero, zero_add]
    field_simp [hne]; rw [hsq]; ring

theorem symMatrix_eq_sum_symBasis (H : SymMatrix p) :
    H = ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ i ≤ j),
      ⟪symBasis i j, H⟫_ℝ • symBasis i j := by
  ext a b
  rw [Submodule.coe_sum, Matrix.sum_apply]
  have hsum_inner (i : Fin p) :
      ((∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ i ≤ j),
          ⟪symBasis i j, H⟫_ℝ • symBasis i j : SymMatrix p) : SqMat p) a b =
        ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ i ≤ j),
          ⟪symBasis i j, H⟫_ℝ * ((symBasis i j : SqMat p) a b) := by
    rw [Submodule.coe_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Submodule.coe_smul_of_tower, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hsum_inner]
  have hle_case (u v : Fin p) (huv : u ≤ v) :
      (∑ i : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ i ≤ j),
          ⟪symBasis i j, H⟫_ℝ * ((symBasis i j : SqMat p) u v)) =
        (H : SqMat p) u v := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · rw [inner_symBasis_right, coe_symBasis_apply]
        by_cases h : u = v
        · subst h; simp; ring
        · rw [symBasisAlpha_of_ne h, ite_eq_right_iff.mpr fun hh ↦ absurd hh h]
          have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hvu : v ≠ u := Ne.symm h
          simp only [and_self, ↓reduceIte, hvu, false_and, add_zero]
          field_simp [hne]
      · intro j hj hjv
        have h1 : ¬ (u = u ∧ j = v) := fun h ↦ hjv h.2
        have h2 : ¬ (j = u ∧ u = v) := fun h ↦ hjv (h.1.trans h.2)
        rw [coe_symBasis_apply, ite_eq_right_iff.mpr fun hh ↦ absurd hh h1,
          ite_eq_right_iff.mpr fun hh ↦ absurd hh h2]
        ring
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩) h
    · intro i _ hiu
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hij : i ≤ j := (Finset.mem_filter.mp hj).2
      have h1 : ¬ (i = u ∧ j = v) := fun h ↦ hiu h.1
      have h2 : ¬ (j = u ∧ i = v) := fun h ↦ hiu (le_antisymm (h.2 ▸ huv) (h.1 ▸ hij)).symm
      rw [coe_symBasis_apply, ite_eq_right_iff.mpr fun hh ↦ absurd hh h1,
        ite_eq_right_iff.mpr fun hh ↦ absurd hh h2]
      ring
    · intro h; exact absurd (Finset.mem_univ u) h
  rcases le_total a b with hab | hba
  · exact (hle_case a b hab).symm
  · have hswap : (∑ i : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ i ≤ j),
        ⟪symBasis i j, H⟫_ℝ * ((symBasis i j : SqMat p) a b)) =
      ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ i ≤ j),
        ⟪symBasis i j, H⟫_ℝ * ((symBasis i j : SqMat p) b a) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [selfAdjoint.coe_apply_comm (symBasis i j) a b]
    rw [hswap, hle_case b a hba, selfAdjoint.coe_apply_comm H b a]

/-! ### Explicit Generalized-Jacobian Selections and Spectral Congruence Operator -/

/-- Binary mask matrix `U` for the explicit generalized Jacobian selection of `proxGlPenalty`. -/
def newtonMaskQ (τ : ℝ) (X : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if τ < |X i j| ∨ i = j then 0 else 1

theorem newtonMaskQ_def (τ : ℝ) (X : Matrix (Fin p) (Fin p) ℝ) :
    newtonMaskQ τ X = Matrix.of fun i j ↦ if τ < |X i j| ∨ i = j then 0 else 1 := by rfl

@[simp, grind =] theorem newtonMaskQ_apply (τ : ℝ) (X : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    newtonMaskQ τ X i j = if τ < |X i j| ∨ i = j then 0 else 1 := by rfl

theorem isSymm_newtonMaskQ (τ : ℝ) {X : Matrix (Fin p) (Fin p) ℝ} (hX : X.IsSymm) :
    (newtonMaskQ τ X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, newtonMaskQ_apply, hX.apply i j, eq_comm]

theorem newtonMaskQ_le_one (τ : ℝ) (X : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    newtonMaskQ τ X i j ≤ 1 := by
  rw [newtonMaskQ_apply]; split_ifs <;> norm_num

/-- Explicit generalized-Jacobian selection `W^Q(H) = H - U ⊙ H` on `Matrix (Fin p) (Fin p) ℝ`. -/
def newtonWQ (τ : ℝ) (X : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ H - newtonMaskQ τ X ⊙ H
      map_add' := fun A B ↦ by
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply]; ring
      map_smul' := fun c A ↦ by
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.hadamard_apply,
          RingHom.id_apply, smul_eq_mul]; ring }

theorem newtonWQ_def (τ : ℝ) (X H : Matrix (Fin p) (Fin p) ℝ) :
    newtonWQ τ X H = H - newtonMaskQ τ X ⊙ H := by rfl

@[simp, grind =] theorem newtonWQ_apply (τ : ℝ) (X H : Matrix (Fin p) (Fin p) ℝ) :
    newtonWQ τ X H = H - newtonMaskQ τ X ⊙ H := by rfl

private lemma isSymm_newtonWQ_coe (τ : ℝ) (Y H : SymMatrix p) :
    (newtonWQ τ (Y : SqMat p) (H : SqMat p)).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  simp only [newtonWQ_apply, Matrix.sub_apply, Matrix.hadamard_apply,
    (isSymm_newtonMaskQ τ (isSymm_coe_symMatrix Y)).apply i j, selfAdjoint.coe_apply_comm H j i]

/-- Symmetric restriction `H ↦ H - U ⊙ H` of `newtonWQ` on `SymMatrix p` for symmetric `Y`. -/
def symNewtonWQ (τ : ℝ) (Y : SymMatrix p) : SymMatrix p →L[ℝ] SymMatrix p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ symOfIsSymm (isSymm_newtonWQ_coe τ Y H)
      map_add' := fun H₁ H₂ ↦ by
        ext i j; simp only [coe_symOfIsSymm, Submodule.coe_add, newtonWQ_apply, Matrix.sub_apply,
          Matrix.add_apply, Matrix.hadamard_apply]; ring
      map_smul' := fun c H ↦ by
        ext i j; simp only [coe_symOfIsSymm, Submodule.coe_smul_of_tower, RingHom.id_apply,
          newtonWQ_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.hadamard_apply,
          smul_eq_mul]; ring }

theorem symNewtonWQ_def (τ : ℝ) (Y H : SymMatrix p) :
    ((symNewtonWQ τ Y H : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      newtonWQ τ (Y : Matrix (Fin p) (Fin p) ℝ) (H : Matrix (Fin p) (Fin p) ℝ) := by
  change ((symOfIsSymm (isSymm_newtonWQ_coe τ Y H) : SymMatrix p) : SqMat p) = _
  rw [coe_symOfIsSymm]

@[simp, grind =] theorem coe_symNewtonWQ (τ : ℝ) (Y H : SymMatrix p) :
    ((symNewtonWQ τ Y H : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      (H : Matrix (Fin p) (Fin p) ℝ) -
        newtonMaskQ τ (Y : Matrix (Fin p) (Fin p) ℝ) ⊙ (H : Matrix (Fin p) (Fin p) ℝ) := by
  rw [symNewtonWQ_def, newtonWQ_apply]

theorem newtonWQ_mem_surrogateJacProxQ (τ : ℝ) (X : Matrix (Fin p) (Fin p) ℝ) :
    newtonWQ τ X ∈ surrogateJacProxQ τ X := by
  rw [mem_surrogateJacProxQ_iff]
  let q (j i : Fin p) : ℝ := if τ < |offDiagColCLM j X i| then 0 else 1
  let S := piLpBlockDiagCLM fun j : Fin p ↦ diagCLM (q j)
  refine ⟨S, mem_blockDiagSet_iff.mpr ⟨fun j ↦ diagCLM (q j), fun j ↦
    mem_projLinfBallJacobian_iff.mpr ⟨q j, fun i ↦ ?_, rfl⟩, rfl⟩, ?_⟩
  · rw [offDiagStackCLM_apply]; dsimp [q]
    split_ifs <;> simp
  · ext H i j
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      newtonWQ_apply, Matrix.sub_apply, Matrix.hadamard_apply, offDiagStackAdjCLM_apply, S,
      piLpBlockDiagCLM_apply, diagCLM_apply, offDiagStackCLM_apply, offDiagColCLM_apply,
      newtonMaskQ_apply, q]
    by_cases hij : i = j <;> simp [hij]

theorem newtonWQ_mem_symSurrogateJacProxQ (τ : ℝ) (Y : SymMatrix p) :
    symNewtonWQ τ Y ∈ symSurrogateJacProxQ τ Y := by
  rw [mem_symSurrogateJacProxQ_iff]
  refine ⟨newtonWQ τ (Y : SqMat p), newtonWQ_mem_surrogateJacProxQ τ (Y : SqMat p), fun H ↦ ?_⟩
  ext i j
  rw [symNewtonWQ_def, coe_symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, (isSymm_newtonWQ_coe τ Y H).apply i j]
  ring

/-- Binary column-weighted mask matrix `Σ^ψ` for the `ℓ₁` factor of `W^R`. -/
def newtonMaskPsi (w₁ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if w₁ j < |V i j| ∨ i = j then 0 else 1

theorem newtonMaskPsi_def (w₁ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) :
    newtonMaskPsi w₁ V = Matrix.of fun i j ↦ if w₁ j < |V i j| ∨ i = j then 0 else 1 := by rfl

@[simp, grind =] theorem newtonMaskPsi_apply (w₁ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) : newtonMaskPsi w₁ V i j = if w₁ j < |V i j| ∨ i = j then 0 else 1 := by rfl

theorem newtonMaskPsi_le_one (w₁ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    newtonMaskPsi w₁ V i j ≤ 1 := by
  rw [newtonMaskPsi_apply]; split_ifs <;> norm_num

/-- Column block `Σ^φ_j` of the explicit `ℓ₂`-ball projection Jacobian at `z_j = P_j(proxPsi V)`
(returning `0` when `w₂ j ≤ 0`, matching the exact Clarke Jacobian of `Π_{B_2^0} ≡ 0`). -/
def newtonBlockPhiCol (w₁ w₂ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  let z := offDiagColCLM j (proxPsi w₁ V)
  if w₂ j ≤ 0 then 0
  else if w₂ j < ‖z‖ then
    (w₂ j / ‖z‖) •
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) - (1 / ‖z‖ ^ 2) • rankOneCLM z z)
  else ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))

theorem newtonBlockPhiCol_def (w₁ w₂ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    newtonBlockPhiCol w₁ w₂ V j =
      let z := offDiagColCLM j (proxPsi w₁ V)
      if w₂ j ≤ 0 then 0
      else if w₂ j < ‖z‖ then
        (w₂ j / ‖z‖) •
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) - (1 / ‖z‖ ^ 2) • rankOneCLM z z)
      else ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by rfl

/-- Block-diagonal operator `Σ^φ = Diag(Σ^φ_1, …, Σ^φ_p)` on `OffDiagBlockSpace p`. -/
def newtonBlockPhi (w₁ w₂ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) :
    OffDiagBlockSpace p →L[ℝ] OffDiagBlockSpace p :=
  piLpBlockDiagCLM (newtonBlockPhiCol w₁ w₂ V)

theorem newtonBlockPhi_def (w₁ w₂ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) :
    newtonBlockPhi w₁ w₂ V = piLpBlockDiagCLM (newtonBlockPhiCol w₁ w₂ V) := by rfl

@[simp, grind =] theorem newtonBlockPhi_apply (w₁ w₂ : Fin p → ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (u : OffDiagBlockSpace p) (j : Fin p) :
    newtonBlockPhi w₁ w₂ V u j = newtonBlockPhiCol w₁ w₂ V j (u j) := by
  rw [newtonBlockPhi_def, piLpBlockDiagCLM_apply]

/-- Explicit generalized-Jacobian selection
`W^R(H) = (H - Σ^ψ ⊙ H) - P* Σ^φ P (H - Σ^ψ ⊙ H)` of `proxHubGroup`. -/
def newtonWR (w₁ w₂ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ H - newtonMaskPsi w₁ V ⊙ H -
        offDiagStackAdjCLM p (newtonBlockPhi w₁ w₂ V
          (offDiagStackCLM p (H - newtonMaskPsi w₁ V ⊙ H)))
      map_add' := fun A B ↦ by
        have hlin : (A + B) - newtonMaskPsi w₁ V ⊙ (A + B) =
            (A - newtonMaskPsi w₁ V ⊙ A) + (B - newtonMaskPsi w₁ V ⊙ B) := by
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply]; ring
        rw [hlin, map_add, map_add, map_add]; abel
      map_smul' := fun c A ↦ by
        have hlin : (c • A) - newtonMaskPsi w₁ V ⊙ (c • A) =
            c • (A - newtonMaskPsi w₁ V ⊙ A) := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul]; ring
        rw [hlin, map_smul, map_smul, map_smul, RingHom.id_apply, ← smul_sub] }

theorem newtonWR_def (w₁ w₂ : Fin p → ℝ) (V H : Matrix (Fin p) (Fin p) ℝ) :
    newtonWR w₁ w₂ V H = H - newtonMaskPsi w₁ V ⊙ H -
      offDiagStackAdjCLM p (newtonBlockPhi w₁ w₂ V
        (offDiagStackCLM p (H - newtonMaskPsi w₁ V ⊙ H))) := by rfl

@[simp, grind =] theorem newtonWR_apply (w₁ w₂ : Fin p → ℝ) (V H : Matrix (Fin p) (Fin p) ℝ) :
    newtonWR w₁ w₂ V H = H - newtonMaskPsi w₁ V ⊙ H -
      offDiagStackAdjCLM p (newtonBlockPhi w₁ w₂ V
        (offDiagStackCLM p (H - newtonMaskPsi w₁ V ⊙ H))) := by rfl

theorem newtonWR_mem_surrogateJacProxR (w₁ w₂ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) :
    newtonWR w₁ w₂ V ∈ surrogateJacProxR w₁ w₂ V := by
  rw [mem_surrogateJacProxR_iff]
  let q (j i : Fin p) : ℝ := if w₁ j < |offDiagColCLM j V i| then 0 else 1
  let Ξ := piLpBlockDiagCLM fun j : Fin p ↦ diagCLM (q j)
  refine ⟨newtonBlockPhi w₁ w₂ V, mem_blockDiagSet_iff.mpr ⟨newtonBlockPhiCol w₁ w₂ V, fun j ↦ ?_,
      rfl⟩, Ξ, mem_blockDiagSet_iff.mpr ⟨fun j ↦ diagCLM (q j), fun j ↦
      mem_projLinfBallJacobian_iff.mpr ⟨q j, fun i ↦ ?_, rfl⟩, rfl⟩, ?_⟩
  · rw [offDiagStackCLM_apply, newtonBlockPhiCol_def]
    dsimp only
    by_cases hwj : w₂ j ≤ 0
    · simp [hwj]
    · rw [ite_eq_right hwj, ite_eq_right hwj, projClosedBallJacobian_eq]
      set z := offDiagColCLM j (proxPsi w₁ V)
      rcases lt_trichotomy ‖z‖ (w₂ j) with hlt | heq | hgt
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hlt),
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        exact mem_singleton _
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge heq.le),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge heq.ge),
          ite_eq_left_iff.mpr fun h ↦ absurd heq h]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hgt),
          ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hgt)]
        exact mem_singleton _
  · rw [offDiagStackCLM_apply]; dsimp [q]; split_ifs <;> simp
  · ext H i j
    have hinner : (ContinuousLinearMap.id ℝ (SqMat p) -
        (offDiagStackAdjCLM p).comp (Ξ.comp (offDiagStackCLM p))) H =
        H - newtonMaskPsi w₁ V ⊙ H := by
      ext a b
      simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        Matrix.sub_apply, Matrix.hadamard_apply, offDiagStackAdjCLM_apply, Ξ,
        piLpBlockDiagCLM_apply, diagCLM_apply, offDiagStackCLM_apply, offDiagColCLM_apply,
        newtonMaskPsi_apply, q]
      by_cases hab : a = b <;> simp [hab]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, hinner,
      newtonWR_apply]

private lemma isSymm_spectralCongruence_coe (P M : SqMat p) (hM : M.IsSymm) (H : SymMatrix p) :
    (P * (M ⊙ (Pᵀ * (H : SqMat p) * P)) * Pᵀ).IsSymm := by
  have hPHP : (Pᵀ * (H : SqMat p) * P).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      selfAdjoint.transpose_coe, Matrix.mul_assoc]
  have hhad : (M ⊙ (Pᵀ * (H : SqMat p) * P)).IsSymm := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.hadamard_apply, Matrix.hadamard_apply, hM.apply i j,
      hPHP.apply i j]
  calc (P * (M ⊙ (Pᵀ * (H : SqMat p) * P)) * Pᵀ)ᵀ
      = P * ((M ⊙ (Pᵀ * (H : SqMat p) * P))ᵀ * Pᵀ) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = P * (M ⊙ (Pᵀ * (H : SqMat p) * P)) * Pᵀ := by rw [hhad.eq, ← Matrix.mul_assoc]

/-- Spectral congruence linear operator `T^φ(H) = P (M ⊙ (Pᵀ H P)) Pᵀ` on `SymMatrix p`. -/
def spectralCongruenceOp (P M : Matrix (Fin p) (Fin p) ℝ) (hM : M.IsSymm) :
    SymMatrix p →L[ℝ] SymMatrix p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ symOfIsSymm (isSymm_spectralCongruence_coe P M hM H)
      map_add' := fun H₁ H₂ ↦ by
        ext i j; simp only [coe_symOfIsSymm, Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
        have hhad : M ⊙ (Pᵀ * (H₁ : SqMat p) * P + Pᵀ * (H₂ : SqMat p) * P) =
            M ⊙ (Pᵀ * (H₁ : SqMat p) * P) + M ⊙ (Pᵀ * (H₂ : SqMat p) * P) := by
          ext a b; simp [Matrix.hadamard_apply, mul_add]
        rw [hhad, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c H ↦ by
        ext i j; simp only [coe_symOfIsSymm, Submodule.coe_smul_of_tower, RingHom.id_apply,
          Matrix.mul_smul, Matrix.smul_mul]
        have hhad : M ⊙ (c • (Pᵀ * (H : SqMat p) * P)) = c • (M ⊙ (Pᵀ * (H : SqMat p) * P)) := by
          ext a b; simp [Matrix.hadamard_apply]; ring
        rw [hhad, Matrix.mul_smul, Matrix.smul_mul] }

theorem spectralCongruenceOp_def (P M : Matrix (Fin p) (Fin p) ℝ) (hM : M.IsSymm)
    (H : SymMatrix p) :
    ((spectralCongruenceOp P M hM H : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      P * (M ⊙ (Pᵀ * (H : Matrix (Fin p) (Fin p) ℝ) * P)) * Pᵀ := by
  change ((symOfIsSymm (isSymm_spectralCongruence_coe P M hM H) : SymMatrix p) : SqMat p) = _
  rw [coe_symOfIsSymm]

@[simp, grind =] theorem coe_spectralCongruenceOp (P M : Matrix (Fin p) (Fin p) ℝ) (hM : M.IsSymm)
    (H : SymMatrix p) :
    ((spectralCongruenceOp P M hM H : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      P * (M ⊙ (Pᵀ * (H : Matrix (Fin p) (Fin p) ℝ) * P)) * Pᵀ :=
  spectralCongruenceOp_def P M hM H

theorem isSymm_phiDivDiffMatrix (γ : ℝ) (d : Fin p → ℝ) : (phiDivDiffMatrix γ d).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, phiDivDiffMatrix_apply, phiDivDiffMatrix_apply,
    add_comm (phiPlusScalar γ (d j)), add_comm (Real.sqrt (d j ^ 2 + 4 * γ))]

theorem phiDivDiffMatrix_pos {γ : ℝ} (hγ : 0 < γ) (d : Fin p → ℝ) (k l : Fin p) :
    0 < phiDivDiffMatrix γ d k l := by
  rw [phiDivDiffMatrix_apply]
  exact div_pos (add_pos (phiPlusScalar_pos hγ (d k)) (phiPlusScalar_pos hγ (d l)))
    (add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))

theorem phiPlusDerivCLM_eq_spectralCongruenceOp {γ : ℝ} (hγ : 0 < γ) {X : SymMatrix p}
    {P : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ} (hP : P * Pᵀ = 1)
    (hX : (X : Matrix (Fin p) (Fin p) ℝ) = P * Matrix.diagonal d * Pᵀ) :
    phiPlusDerivCLM γ X =
      spectralCongruenceOp P (phiDivDiffMatrix γ d) (isSymm_phiDivDiffMatrix γ d) := by
  ext H i j
  rw [coe_phiPlusDerivCLM_of_orth_eigendecomp hγ hP hX H, coe_spectralCongruenceOp]

/-! ### Diagonal Matrix Representations and Symmetry Errata -/

/-- Row-wise Hadamard product `v^{(ij)} = P_i ∘ P_j` of rows `i` and `j` of `P`. -/
def rowHadamardVec (P : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun k ↦ P i k * P j k

theorem rowHadamardVec_def (P : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    rowHadamardVec P i j = WithLp.toLp 2 fun k ↦ P i k * P j k := by rfl

@[simp, grind =] theorem rowHadamardVec_apply (P : Matrix (Fin p) (Fin p) ℝ) (i j k : Fin p) :
    rowHadamardVec P i j k = P i k * P j k := by rfl

theorem diag_spectralCongruenceOp_eq (P M : Matrix (Fin p) (Fin p) ℝ) (hM : M.IsSymm)
    (i j : Fin p) :
    ⟪symBasis i j, spectralCongruenceOp P M hM (symBasis i j)⟫_ℝ =
      if i = j then ((P ⊙ P) * M * (P ⊙ P)ᵀ) i j
      else ((P ⊙ P) * M * (P ⊙ P)ᵀ) i j +
        ⟪rowHadamardVec P i j, Matrix.toEuclideanLin M (rowHadamardVec P i j)⟫_ℝ := by
  have hconj (k l : Fin p) :
      (Pᵀ * (symBasis i j : SqMat p) * P) k l =
        symBasisAlpha i j * (P i k * P j l + P j k * P i l) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, coe_symBasis_apply]
    have h1 : (∑ x : Fin p, (∑ y : Fin p, P y k * (symBasisAlpha i j *
        ((if i = y ∧ j = x then (1 : ℝ) else 0) + (if j = y ∧ i = x then 1 else 0)))) * P x l) =
      ∑ x : Fin p, ∑ y : Fin p, (symBasisAlpha i j * (if i = y ∧ j = x then P y k * P x l else 0) +
        symBasisAlpha i j * (if j = y ∧ i = x then P y k * P x l else 0)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    rw [h1]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsingle (u v : Fin p) :
        (∑ x : Fin p, ∑ y : Fin p, if u = y ∧ v = x then P y k * P x l else 0) = P u k * P v l := by
      rw [Finset.sum_eq_single v (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx.symm])
        (fun h ↦ absurd (Finset.mem_univ v) h),
        Finset.sum_eq_single u (fun y _ hy ↦ by simp [hy.symm])
          (fun h ↦ absurd (Finset.mem_univ u) h)]; simp
    rw [hsingle i j, hsingle j i]; ring
  have hlhs : ⟪symBasis i j, spectralCongruenceOp P M hM (symBasis i j)⟫_ℝ =
      ∑ k : Fin p, ∑ l : Fin p,
        M k l * (symBasisAlpha i j * (P i k * P j l + P j k * P i l)) ^ 2 := by
    rw [← coe_inner_symMatrix, coe_spectralCongruenceOp, real_inner_comm, inner_orth_conj,
      inner_matrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.hadamard_apply, hconj k l]; ring
  have hpp (a b : Fin p) : ((P ⊙ P) * M * (P ⊙ P)ᵀ) a b =
      ∑ k : Fin p, ∑ l : Fin p, M k l * (P a k ^ 2 * P b l ^ 2) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.hadamard_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hlhs]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hpp i i]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [symBasisAlpha_self]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, hpp i j, PiLp.inner_apply]
    have hvec : (∑ k : Fin p,
        ⟪rowHadamardVec P i j k, (Matrix.toEuclideanLin M (rowHadamardVec P i j)) k⟫_ℝ) =
        ∑ k : Fin p, ∑ l : Fin p, M k l * (P i k * P j k * (P i l * P j l)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
      change (∑ l : Fin p, M k l * rowHadamardVec P i j l) * rowHadamardVec P i j k = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [rowHadamardVec_apply]; ring
    have hsym_sum :
        (∑ k : Fin p, ∑ l : Fin p, M k l * (P j k ^ 2 * P i l ^ 2)) =
          ∑ k : Fin p, ∑ l : Fin p, M k l * (P i k ^ 2 * P j l ^ 2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [hM.apply l k]; ring
    have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hexpand (k l : Fin p) :
        M k l * (symBasisAlpha i j * (P i k * P j l + P j k * P i l)) ^ 2 =
          (1 / 2) * (M k l * (P i k ^ 2 * P j l ^ 2)) +
          (1 / 2) * (M k l * (P j k ^ 2 * P i l ^ 2)) +
          M k l * (P i k * P j k * (P i l * P j l)) := by
      rw [symBasisAlpha_of_ne hij, mul_pow, hsq]; ring
    rw [hvec]
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsym_sum]; ring

theorem diag_newtonWQ_eq (τ : ℝ) {X : Matrix (Fin p) (Fin p) ℝ} (hX : X.IsSymm) (i j : Fin p) :
    ⟪(symBasis i j : Matrix (Fin p) (Fin p) ℝ),
      newtonWQ τ X (symBasis i j : Matrix (Fin p) (Fin p) ℝ)⟫_ℝ = 1 - newtonMaskQ τ X i j := by
  rw [newtonWQ_apply, inner_sub_right, coe_inner_symMatrix, inner_symBasis_self,
    inner_symBasis_hadamard_symBasis, (isSymm_newtonMaskQ τ hX).apply j i]
  ring

theorem diag_symNewtonWQ_eq (τ : ℝ) (Y : SymMatrix p) (i j : Fin p) :
    ⟪symBasis i j, symNewtonWQ τ Y (symBasis i j)⟫_ℝ =
      1 - newtonMaskQ τ (Y : Matrix (Fin p) (Fin p) ℝ) i j := by
  rw [← coe_inner_symMatrix, symNewtonWQ_def]
  exact diag_newtonWQ_eq τ (isSymm_coe_symMatrix Y) i j

theorem diag_newtonWR_eq (w₁ w₂ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    ⟪(symBasis i j : Matrix (Fin p) (Fin p) ℝ),
      newtonWR w₁ w₂ V (symBasis i j : Matrix (Fin p) (Fin p) ℝ)⟫_ℝ =
      1 - (newtonMaskPsi w₁ V i j + newtonMaskPsi w₁ V j i) / 2 -
        ⟪(symBasis i j : Matrix (Fin p) (Fin p) ℝ),
          offDiagStackAdjCLM p (newtonBlockPhi w₁ w₂ V (offDiagStackCLM p
            ((symBasis i j : Matrix (Fin p) (Fin p) ℝ) -
              newtonMaskPsi w₁ V ⊙ (symBasis i j : Matrix (Fin p) (Fin p) ℝ))))⟫_ℝ := by
  rw [newtonWR_apply, inner_sub_right, inner_sub_right, coe_inner_symMatrix, inner_symBasis_self,
    inner_symBasis_hadamard_symBasis]

theorem diag_newtonWR_eq_paper_of_isSymm (w₁ w₂ : Fin p → ℝ) {V : Matrix (Fin p) (Fin p) ℝ}
    (hMask : (newtonMaskPsi w₁ V).IsSymm) (i j : Fin p) :
    ⟪(symBasis i j : Matrix (Fin p) (Fin p) ℝ),
      newtonWR w₁ w₂ V (symBasis i j : Matrix (Fin p) (Fin p) ℝ)⟫_ℝ =
      1 - newtonMaskPsi w₁ V i j -
        ⟪(symBasis i j : Matrix (Fin p) (Fin p) ℝ),
          offDiagStackAdjCLM p (newtonBlockPhi w₁ w₂ V (offDiagStackCLM p
            ((symBasis i j : Matrix (Fin p) (Fin p) ℝ) -
              newtonMaskPsi w₁ V ⊙ (symBasis i j : Matrix (Fin p) (Fin p) ℝ))))⟫_ℝ := by
  rw [diag_newtonWR_eq, hMask.apply j i]; ring

/-- Unrepaired preconditioner matrix formula from the source paper, which can be asymmetric when
`Mpsi` is asymmetric. -/
def paperPrecondDiagMatrix (P M U Mpsi : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ((P ⊙ P) * M * (P ⊙ P)ᵀ) i j + (1 - U i j) + 4 * (1 - Mpsi i j)

theorem paperPrecondDiagMatrix_def (P M U Mpsi : Matrix (Fin p) (Fin p) ℝ) :
    paperPrecondDiagMatrix P M U Mpsi =
      Matrix.of fun i j ↦ ((P ⊙ P) * M * (P ⊙ P)ᵀ) i j + (1 - U i j) + 4 * (1 - Mpsi i j) := by
  rfl

@[simp, grind =] theorem paperPrecondDiagMatrix_apply (P M U Mpsi : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) :
    paperPrecondDiagMatrix P M U Mpsi i j =
      ((P ⊙ P) * M * (P ⊙ P)ᵀ) i j + (1 - U i j) + 4 * (1 - Mpsi i j) := by rfl

theorem exists_diag_WR_ne_paper_formula :
    ∃ (D : Finset (Fin 2)) (lam₂ lam₃ lam₄ lam₅ : ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
      0 < lam₂ ∧ 0 < lam₃ ∧ 0 < lam₄ ∧ 0 < lam₅ ∧ lam₄ ≤ lam₂ ∧ lam₅ ≤ lam₃ ∧ V.IsSymm ∧
      let w₁ := hubWeight1 D lam₂ lam₄
      let w₂ := hubWeight2 D lam₃ lam₅
      ⟪(symBasis i j : Matrix (Fin 2) (Fin 2) ℝ),
        newtonWR w₁ w₂ V (symBasis i j : Matrix (Fin 2) (Fin 2) ℝ)⟫_ℝ ≠
        1 - newtonMaskPsi w₁ V i j -
          ⟪(symBasis i j : Matrix (Fin 2) (Fin 2) ℝ),
            offDiagStackAdjCLM 2 (newtonBlockPhi w₁ w₂ V (offDiagStackCLM 2
              ((symBasis i j : Matrix (Fin 2) (Fin 2) ℝ) -
                newtonMaskPsi w₁ V ⊙ (symBasis i j : Matrix (Fin 2) (Fin 2) ℝ))))⟫_ℝ := by
  let V : SqMat 2 := Matrix.of fun i j ↦ if i = j then 0 else 2
  have hV : V.IsSymm := by ext i j; simp [V, eq_comm]
  refine ⟨{0}, 3, 1, 1, 1, V, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hV, ?_⟩
  dsimp only
  rw [diag_newtonWR_eq]
  have h01 : newtonMaskPsi (hubWeight1 ({0} : Finset (Fin 2)) 3 1) V 0 1 = 1 := by
    simp [newtonMaskPsi_apply, hubWeight1_apply, V]; norm_num
  have h10 : newtonMaskPsi (hubWeight1 ({0} : Finset (Fin 2)) 3 1) V 1 0 = 0 := by
    simp [newtonMaskPsi_apply, hubWeight1_apply, V]
  rw [h01, h10]
  intro heq
  linarith

theorem exists_nonsym_paper_precondMatrix :
    ∃ (D : Finset (Fin 2)) (σ lam₁ lam₂ lam₄ : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (d : Fin 2 → ℝ) (Y : SymMatrix 2) (V : Matrix (Fin 2) (Fin 2) ℝ),
      0 < σ ∧ 0 < lam₁ ∧ 0 < lam₂ ∧ 0 < lam₄ ∧ lam₄ ≤ lam₂ ∧ P * Pᵀ = 1 ∧ V.IsSymm ∧
      ¬ (paperPrecondDiagMatrix P (phiDivDiffMatrix σ d)
          (newtonMaskQ (σ * lam₁) (Y : Matrix (Fin 2) (Fin 2) ℝ))
          (newtonMaskPsi (σ • hubWeight1 D lam₂ lam₄) V)).IsSymm := by
  let V : SqMat 2 := Matrix.of fun i j ↦ if i = j then 0 else 2
  have hV : V.IsSymm := by ext i j; simp [V, eq_comm]
  refine ⟨{0}, 1, 1, 3, 1, 1, 0, 0, V, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by simp, hV, fun hsym ↦ ?_⟩
  have h01_eq := congrFun (congrFun hsym 0) 1
  simp only [Matrix.transpose_apply, paperPrecondDiagMatrix_apply] at h01_eq
  have hM : ((1 ⊙ (1 : SqMat 2)) * phiDivDiffMatrix 1 (0 : Fin 2 → ℝ) *
      (1 ⊙ (1 : SqMat 2))ᵀ) 1 0 =
      ((1 ⊙ (1 : SqMat 2)) * phiDivDiffMatrix 1 (0 : Fin 2 → ℝ) *
        (1 ⊙ (1 : SqMat 2))ᵀ) 0 1 := by
    have hs : ((1 ⊙ (1 : SqMat 2)) * phiDivDiffMatrix 1 (0 : Fin 2 → ℝ) *
        (1 ⊙ (1 : SqMat 2))ᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (isSymm_phiDivDiffMatrix 1 0).eq, Matrix.mul_assoc]
    exact hs.apply 0 1
  have hU : newtonMaskQ (1 * 1) ((0 : SymMatrix 2) : SqMat 2) 1 0 =
      newtonMaskQ (1 * 1) ((0 : SymMatrix 2) : SqMat 2) 0 1 :=
    (isSymm_newtonMaskQ (1 * 1) (isSymm_coe_symMatrix (0 : SymMatrix 2))).apply 0 1
  have hψ01 : newtonMaskPsi ((1 : ℝ) • hubWeight1 ({0} : Finset (Fin 2)) 3 1) V 0 1 = 1 := by
    simp [newtonMaskPsi_apply, hubWeight1_apply, V]; norm_num
  have hψ10 : newtonMaskPsi ((1 : ℝ) • hubWeight1 ({0} : Finset (Fin 2)) 3 1) V 1 0 = 0 := by
    simp [newtonMaskPsi_apply, hubWeight1_apply, V]
  rw [hM, hU, hψ01, hψ10] at h01_eq
  norm_num at h01_eq

/-! ### Repaired Symmetric Positive-Definite Diagonal Preconditioner -/

/-- Repaired symmetric preconditioner matrix `D ∈ 𝕊^p` using `(Mpsi_{ij} + Mpsi_{ji}) / 2`. -/
def precondDiagMatrix (P M U Mpsi : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    ((P ⊙ P) * M * (P ⊙ P)ᵀ) i j + (1 - U i j) + 4 * (1 - (Mpsi i j + Mpsi j i) / 2)

theorem precondDiagMatrix_def (P M U Mpsi : Matrix (Fin p) (Fin p) ℝ) :
    precondDiagMatrix P M U Mpsi = Matrix.of fun i j ↦
      ((P ⊙ P) * M * (P ⊙ P)ᵀ) i j + (1 - U i j) + 4 * (1 - (Mpsi i j + Mpsi j i) / 2) := by rfl

@[simp, grind =] theorem precondDiagMatrix_apply (P M U Mpsi : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) :
    precondDiagMatrix P M U Mpsi i j =
      ((P ⊙ P) * M * (P ⊙ P)ᵀ) i j + (1 - U i j) + 4 * (1 - (Mpsi i j + Mpsi j i) / 2) := by rfl

theorem isSymm_precondDiagMatrix (P : Matrix (Fin p) (Fin p) ℝ)
    {M U : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) (hU : U.IsSymm)
    (Mpsi : Matrix (Fin p) (Fin p) ℝ) : (precondDiagMatrix P M U Mpsi).IsSymm := by
  have hPMP : ((P ⊙ P) * M * (P ⊙ P)ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hM.eq, Matrix.mul_assoc]
  ext i j
  rw [Matrix.transpose_apply, precondDiagMatrix_apply, precondDiagMatrix_apply,
    hPMP.apply i j, hU.apply i j, add_comm (Mpsi j i)]

theorem precondDiagMatrix_eq_paper_of_isSymm (P M U : Matrix (Fin p) (Fin p) ℝ)
    {Mpsi : Matrix (Fin p) (Fin p) ℝ} (hMpsi : Mpsi.IsSymm) :
    precondDiagMatrix P M U Mpsi = paperPrecondDiagMatrix P M U Mpsi := by
  ext i j
  rw [precondDiagMatrix_apply, paperPrecondDiagMatrix_apply, hMpsi.apply i j]; ring

theorem precondDiagMatrix_pos {P M U Mpsi : Matrix (Fin p) (Fin p) ℝ}
    (hP : P * Pᵀ = 1) (hMpos : ∀ k l : Fin p, 0 < M k l)
    (hU : ∀ i j : Fin p, U i j ≤ 1) (hMpsi : ∀ i j : Fin p, Mpsi i j ≤ 1)
    (i j : Fin p) : 0 < precondDiagMatrix P M U Mpsi i j := by
  have hrow_sum (a : Fin p) : ∑ k : Fin p, P a k ^ 2 = 1 := by
    have h := congrFun (congrFun hP a) a
    simpa [Matrix.mul_apply, sq] using h
  have hex_pos (a : Fin p) : ∃ k : Fin p, 0 < P a k ^ 2 := by
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hrow_sum a]; exact one_ne_zero : ∑ k : Fin p, P a k ^ 2 ≠ 0)
    exact ⟨k, lt_of_le_of_ne (sq_nonneg _) (Ne.symm hk)⟩
  obtain ⟨k₀, hk₀⟩ := hex_pos i
  obtain ⟨l₀, hl₀⟩ := hex_pos j
  have hPMP_eq : ((P ⊙ P) * M * (P ⊙ P)ᵀ) i j =
      ∑ k : Fin p, ∑ l : Fin p, P i k ^ 2 * M k l * P j l ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.hadamard_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hterm_nonneg (k l : Fin p) : 0 ≤ P i k ^ 2 * M k l * P j l ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hMpos k l).le) (sq_nonneg _)
  have hPMP_pos : 0 < ((P ⊙ P) * M * (P ⊙ P)ᵀ) i j := by
    rw [hPMP_eq]
    have h1 : 0 < P i k₀ ^ 2 * M k₀ l₀ * P j l₀ ^ 2 :=
      mul_pos (mul_pos hk₀ (hMpos k₀ l₀)) hl₀
    have h2 : P i k₀ ^ 2 * M k₀ l₀ * P j l₀ ^ 2 ≤
        ∑ l : Fin p, P i k₀ ^ 2 * M k₀ l * P j l ^ 2 :=
      Finset.single_le_sum (fun l _ ↦ hterm_nonneg k₀ l) (Finset.mem_univ l₀)
    have h3 : (∑ l : Fin p, P i k₀ ^ 2 * M k₀ l * P j l ^ 2) ≤
        ∑ k : Fin p, ∑ l : Fin p, P i k ^ 2 * M k l * P j l ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hterm_nonneg k l)
        (Finset.mem_univ k₀)
    linarith
  rw [precondDiagMatrix_apply]
  linarith [hU i j, hMpsi i j, hMpsi j i]

private lemma isSymm_hadamard_coe (D : SqMat p) (hD : D.IsSymm) (H : SymMatrix p) :
    (D ⊙ (H : SqMat p)).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.hadamard_apply, Matrix.hadamard_apply, hD.apply i j,
    selfAdjoint.coe_apply_comm H j i]

/-- Diagonal Hadamard preconditioner operator `V_D[H] = D ⊙ H` on `SymMatrix p`. -/
def precondOp (D : Matrix (Fin p) (Fin p) ℝ) (hD : D.IsSymm) : SymMatrix p →L[ℝ] SymMatrix p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ symOfIsSymm (isSymm_hadamard_coe D hD H)
      map_add' := fun H₁ H₂ ↦ by
        ext i j; simp only [coe_symOfIsSymm, Submodule.coe_add, Matrix.add_apply,
          Matrix.hadamard_apply]; ring
      map_smul' := fun c H ↦ by
        ext i j; simp only [coe_symOfIsSymm, Submodule.coe_smul_of_tower, RingHom.id_apply,
          Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul]; ring }

theorem precondOp_def (D : Matrix (Fin p) (Fin p) ℝ) (hD : D.IsSymm) (H : SymMatrix p) :
    ((precondOp D hD H : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      D ⊙ (H : Matrix (Fin p) (Fin p) ℝ) := by
  change ((symOfIsSymm (isSymm_hadamard_coe D hD H) : SymMatrix p) : SqMat p) = _
  rw [coe_symOfIsSymm]

@[simp, grind =] theorem coe_precondOp (D : Matrix (Fin p) (Fin p) ℝ) (hD : D.IsSymm)
    (H : SymMatrix p) :
    ((precondOp D hD H : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      D ⊙ (H : Matrix (Fin p) (Fin p) ℝ) :=
  precondOp_def D hD H

theorem precondOp_symBasis (D : Matrix (Fin p) (Fin p) ℝ) (hD : D.IsSymm) (i j : Fin p) :
    precondOp D hD (symBasis i j) = D i j • symBasis i j := by
  ext a b
  rw [coe_precondOp, Submodule.coe_smul_of_tower, Matrix.hadamard_apply, Matrix.smul_apply,
    smul_eq_mul, coe_symBasis_apply]
  by_cases h1 : i = a ∧ j = b
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · by_cases h2 : j = a ∧ i = b
    · rcases h2 with ⟨rfl, rfl⟩; simp [hD.apply j i]
    · simp [h1, h2]

theorem precondOp_symm_posDef {D : Matrix (Fin p) (Fin p) ℝ} (hD : D.IsSymm)
    (hDpos : ∀ i j : Fin p, 0 < D i j) :
    (∀ H₁ H₂ : SymMatrix p, ⟪precondOp D hD H₁, H₂⟫_ℝ = ⟪H₁, precondOp D hD H₂⟫_ℝ) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ H : SymMatrix p, c * ‖H‖ ^ 2 ≤ ⟪precondOp D hD H, H⟫_ℝ := by
  refine ⟨fun H₁ H₂ ↦ ?_, ?_⟩
  · rw [← coe_inner_symMatrix, ← coe_inner_symMatrix, coe_precondOp, coe_precondOp,
      inner_matrix_apply, inner_matrix_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.hadamard_apply]; ring
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · refine ⟨1, zero_lt_one, fun H ↦ ?_⟩
      have hH : H = 0 := by ext i; exact Fin.elim0 i
      simp [hH]
    · have hne : (Finset.univ : Finset (Fin p × Fin p)).Nonempty :=
        ⟨(⟨0, hp⟩, ⟨0, hp⟩), Finset.mem_univ _⟩
      let c : ℝ := Finset.univ.inf' hne fun ij : Fin p × Fin p ↦ D ij.1 ij.2
      have hc_pos : 0 < c := (Finset.lt_inf'_iff hne).mpr fun ij _ ↦ hDpos ij.1 ij.2
      refine ⟨c, hc_pos, fun H ↦ ?_⟩
      rw [← coe_inner_symMatrix, coe_precondOp, inner_matrix_apply, ← norm_coe_symMatrix,
        frobenius_norm_sq_real, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Matrix.hadamard_apply, mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right
        (Finset.inf'_le (fun ij : Fin p × Fin p ↦ D ij.1 ij.2) (Finset.mem_univ (i, j)))
        (sq_nonneg _)

/-- Exact symmetric Newton linear operator
`H ↦ (ϕ^+_σ)'(-σ(S+Y)+ΘBar)[H] + W^Q(H) + 4 symPart(W^R(H))`
for the dual augmented Lagrangian subproblem. -/
def newtonLinearOp (σ : ℝ) (S ΘBar ZBar : SymMatrix p) (VBar : Matrix (Fin p) (Fin p) ℝ)
    (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) (Y : SymMatrix p) :
    SymMatrix p →L[ℝ] SymMatrix p :=
  let symPartCLM : SqMat p →L[ℝ] SymMatrix p := (1 / 2 : ℝ) • symSumCLM p
  let symInclCLM : SymMatrix p →L[ℝ] SqMat p := (selfAdjoint.submodule ℝ (SqMat p)).subtypeL
  let WR := newtonWR (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
    (symSumAdjCLM p (σ • Y) + VBar)
  phiPlusDerivCLM σ (-(σ • (S + Y)) + ΘBar) +
    symNewtonWQ (σ * lam₁) (σ • Y + ZBar) +
    (4 : ℝ) • (symPartCLM.comp (WR.comp symInclCLM))

theorem newtonLinearOp_apply (σ : ℝ) (S ΘBar ZBar : SymMatrix p) (VBar : Matrix (Fin p) (Fin p) ℝ)
    (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) (Y H : SymMatrix p) :
    newtonLinearOp σ S ΘBar ZBar VBar D lam₁ lam₂ lam₃ lam₄ lam₅ Y H =
      phiPlusDerivCLM σ (-(σ • (S + Y)) + ΘBar) H +
        symNewtonWQ (σ * lam₁) (σ • Y + ZBar) H +
        (4 : ℝ) • symPart (newtonWR (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
          (symSumAdjCLM p (σ • Y) + VBar) (H : Matrix (Fin p) (Fin p) ℝ)) := by
  have hsp (A : SqMat p) : ((1 / 2 : ℝ) • symSumCLM p) A = symPart A := by
    ext i j; simp [coe_symPart]
  simp only [newtonLinearOp, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, hsp]

theorem newtonLinearOp_symm_posDef {σ : ℝ} (hσ : 0 < σ) (S ΘBar ZBar : SymMatrix p)
    (VBar : Matrix (Fin p) (Fin p) ℝ) (D : Finset (Fin p)) {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (Y : SymMatrix p) :
    let V := newtonLinearOp σ S ΘBar ZBar VBar D lam₁ lam₂ lam₃ lam₄ lam₅ Y
    (∀ H₁ H₂ : SymMatrix p, ⟪V H₁, H₂⟫_ℝ = ⟪H₁, V H₂⟫_ℝ) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ H : SymMatrix p, c * ‖H‖ ^ 2 ≤ ⟪V H, H⟫_ℝ := by
  intro V
  have hw₁ : ∀ j : Fin p, 0 ≤ (σ • hubWeight1 D lam₂ lam₄) j := fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hubWeight1_apply]
    split_ifs <;> positivity
  have hw₂ : ∀ j : Fin p, 0 ≤ (σ • hubWeight2 D lam₃ lam₅) j := fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hubWeight2_apply]
    split_ifs <;> positivity
  have hQ := symSurrogateJacProxQ_symm_psd (mul_nonneg hσ.le h₁)
    (newtonWQ_mem_symSurrogateJacProxQ (σ * lam₁) (σ • Y + ZBar))
  set WR := newtonWR (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
    (symSumAdjCLM p (σ • Y) + VBar)
  have hR := surrogateJacProxR_symm_psd hw₁ hw₂
    (newtonWR_mem_surrogateJacProxR (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
      (symSumAdjCLM p (σ • Y) + VBar))
  refine ⟨fun H₁ H₂ ↦ ?_, ?_⟩
  · have hRsym : ⟪symPart (WR (H₁ : SqMat p)), H₂⟫_ℝ = ⟪H₁, symPart (WR (H₂ : SqMat p))⟫_ℝ := by
      calc ⟪symPart (WR (H₁ : SqMat p)), H₂⟫_ℝ
          = ⟪WR (H₁ : SqMat p), (H₂ : SqMat p)⟫_ℝ := inner_symPart_right _ _
        _ = ⟪(H₁ : SqMat p), WR (H₂ : SqMat p)⟫_ℝ := (hR (H₁ : SqMat p) (H₂ : SqMat p) 0).1
        _ = ⟪WR (H₂ : SqMat p), (H₁ : SqMat p)⟫_ℝ := real_inner_comm _ _
        _ = ⟪symPart (WR (H₂ : SqMat p)), H₁⟫_ℝ := (inner_symPart_right _ _).symm
        _ = ⟪H₁, symPart (WR (H₂ : SqMat p))⟫_ℝ := real_inner_comm _ _
    simp only [V, newtonLinearOp_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_phiPlusDerivCLM_symm hσ, (hQ H₁ H₂ 0).1]
    rw [hRsym]
  · set X := -(σ • (S + Y)) + ΘBar
    have hφ := fun H ↦ inner_phiPlusDerivCLM_ge_of_norm_le hσ (norm_nonneg X) (le_refl ‖X‖) H
    refine ⟨phiPlusScalar σ (-‖X‖) / Real.sqrt (‖X‖ ^ 2 + 4 * σ), (hφ 0).1, fun H ↦ ?_⟩
    simp only [V, newtonLinearOp_apply, inner_add_left, real_inner_smul_left, inner_symPart_right]
    linarith [(hφ H).2, (hQ 0 0 H).2.1, (hR 0 0 (H : SqMat p)).2.1]

/-! ### Stopping-Criterion KKT Residuals -/

/-- Relative primal infeasibility residual `R_P = ‖Θ - Z - V - Vᵀ‖ / (1 + ‖Θ‖)`. -/
def primalInfeasResidual (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ‖Θ - Z - symSumCLM p V‖ / (1 + ‖Θ‖)

/-- Relative dual infeasibility residual `R_D = ‖S - Ω + Y‖ / (1 + ‖S‖)`. -/
def dualInfeasResidual (S Y Ω : SymMatrix p) : ℝ :=
  ‖S - Ω + Y‖ / (1 + ‖S‖)

/-- Relative complementarity residual `R_C` combining `ΘΩ = I` and the proximal fixed-point
conditions for `Q` and `R`. -/
def compResidual (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (Y Ω : SymMatrix p) : ℝ :=
  max (‖(Θ : Matrix (Fin p) (Fin p) ℝ) * (Ω : Matrix (Fin p) (Fin p) ℝ) - 1‖ / (1 + ‖Θ‖ + ‖Ω‖))
    (max (‖Z - proxGlPenalty lam₁ (Y + Z)‖ / (1 + ‖Z‖))
      (‖V - proxHubGroup (hubWeight1 D lam₂ lam₄) (hubWeight2 D lam₃ lam₅)
        (V + symSumAdjCLM p Y)‖ / (1 + ‖V‖)))

/-- Combined stopping-criterion KKT residual `max {R_P, R_D, R_C}`. -/
def kktResidual (S : SymMatrix p) (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (Y Ω : SymMatrix p) : ℝ :=
  max (primalInfeasResidual Θ Z V)
    (max (dualInfeasResidual S Y Ω) (compResidual D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω))

theorem primalInfeasResidual_def (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) :
    primalInfeasResidual Θ Z V = ‖Θ - Z - symSumCLM p V‖ / (1 + ‖Θ‖) := by rfl

theorem dualInfeasResidual_def (S Y Ω : SymMatrix p) :
    dualInfeasResidual S Y Ω = ‖S - Ω + Y‖ / (1 + ‖S‖) := by rfl

theorem compResidual_def (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (Y Ω : SymMatrix p) :
    compResidual D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω =
      max (‖(Θ : Matrix (Fin p) (Fin p) ℝ) * (Ω : Matrix (Fin p) (Fin p) ℝ) - 1‖ /
          (1 + ‖Θ‖ + ‖Ω‖))
        (max (‖Z - proxGlPenalty lam₁ (Y + Z)‖ / (1 + ‖Z‖))
          (‖V - proxHubGroup (hubWeight1 D lam₂ lam₄) (hubWeight2 D lam₃ lam₅)
            (V + symSumAdjCLM p Y)‖ / (1 + ‖V‖))) := by rfl

theorem kktResidual_def (S : SymMatrix p) (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (Y Ω : SymMatrix p) :
    kktResidual S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω =
      max (primalInfeasResidual Θ Z V)
        (max (dualInfeasResidual S Y Ω)
          (compResidual D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω)) := by rfl

theorem primalInfeasResidual_nonneg (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ primalInfeasResidual Θ Z V := by
  rw [primalInfeasResidual_def]; positivity

theorem dualInfeasResidual_nonneg (S Y Ω : SymMatrix p) :
    0 ≤ dualInfeasResidual S Y Ω := by
  rw [dualInfeasResidual_def]; positivity

theorem compResidual_nonneg (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (Y Ω : SymMatrix p) :
    0 ≤ compResidual D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω := by
  rw [compResidual_def]
  exact le_max_of_le_left (by positivity)

theorem kktResidual_nonneg (S : SymMatrix p) (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (Y Ω : SymMatrix p) :
    0 ≤ kktResidual S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω := by
  rw [kktResidual_def]
  exact le_max_of_le_left (primalInfeasResidual_nonneg Θ Z V)

private lemma max_eq_zero_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ ⟨le_antisymm (h ▸ le_max_left a b) ha, le_antisymm (h ▸ le_max_right a b) hb⟩,
    fun ⟨ha0, hb0⟩ ↦ by simp [ha0, hb0]⟩

private lemma norm_div_eq_zero_iff {E : Type*} [NormedAddCommGroup E] (x : E) {d : ℝ}
    (hd : 0 < d) : ‖x‖ / d = 0 ↔ x = 0 := by
  rw [div_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hd.ne', Or.inl⟩

theorem kktResidual_eq_zero_iff_isDhglKKT (S : SymMatrix p) (D : Finset (Fin p))
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) {Θ Z : SymMatrix p} {V : Matrix (Fin p) (Fin p) ℝ}
    {Y Ω : SymMatrix p} (hΘ : (Θ : Matrix (Fin p) (Fin p) ℝ).PosSemidef)
    (hΩ : (Ω : Matrix (Fin p) (Fin p) ℝ).PosSemidef) :
    kktResidual S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω = 0 ↔
      IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω := by
  have hP_iff : Θ - Z - symSumCLM p V = 0 ↔ Z + symSumCLM p V = Θ := by
    constructor <;> intro h
    · calc Z + symSumCLM p V = Θ - (Θ - Z - symSumCLM p V) := by abel
        _ = Θ := by rw [h, sub_zero]
    · rw [← h]; abel
  have hQ_iff : Z = proxGlPenalty lam₁ (Y + Z) ↔
      Y ∈ subdifferential (innerₗ (SymMatrix p)) (fun Z' ↦ (glPenalty lam₁ Z' : EReal)) Z := by
    rw [← proximalMap_glPenalty h₁ (Y + Z),
      eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_glPenalty lam₁)
        (convex_epigraph_glPenalty h₁) (lowerSemicontinuous_glPenalty lam₁) zero_lt_one,
      mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_glPenalty lam₁)
        (convex_epigraph_glPenalty h₁) zero_lt_one]
    simp
  have hR_iff : V = proxHubGroup (hubWeight1 D lam₂ lam₄) (hubWeight2 D lam₃ lam₅)
      (V + symSumAdjCLM p Y) ↔
      symSumAdjCLM p Y ∈ subdifferential (innerₗ (Matrix (Fin p) (Fin p) ℝ))
        (fun V' ↦ (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V' : EReal)) V := by
    rw [← proximalMap_hubGroupPenalty D h₂ h₃ h₄ h₅ (V + symSumAdjCLM p Y),
      eq_proximalMap_iff_mem_moreauYosidaResolvent
        (isProper_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅)
        (convex_epigraph_hubGroupPenalty h₂ h₃ h₄ h₅)
        (lowerSemicontinuous_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅) zero_lt_one,
      mem_moreauYosidaResolvent_iff_mem_subdifferential
        (isProper_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅)
        (convex_epigraph_hubGroupPenalty h₂ h₃ h₄ h₅) zero_lt_one]
    simp
  rw [kktResidual_def,
    max_eq_zero_iff_of_nonneg (primalInfeasResidual_nonneg Θ Z V)
      (le_max_of_le_left (dualInfeasResidual_nonneg S Y Ω)),
    max_eq_zero_iff_of_nonneg (dualInfeasResidual_nonneg S Y Ω)
      (compResidual_nonneg D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω),
    primalInfeasResidual_def, dualInfeasResidual_def, compResidual_def,
    max_eq_zero_iff_of_nonneg (by positivity) (le_max_of_le_left (by positivity)),
    max_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    norm_div_eq_zero_iff _ (by positivity), norm_div_eq_zero_iff _ (by positivity),
    norm_div_eq_zero_iff _ (by positivity), norm_div_eq_zero_iff _ (by positivity),
    norm_div_eq_zero_iff _ (by positivity), hP_iff, sub_eq_zero, sub_eq_zero, sub_eq_zero,
    hQ_iff, hR_iff, isDhglKKT_iff]
  tauto

end

end Papers.arxiv_2308_08852
