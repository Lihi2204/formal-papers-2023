module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Shanpu Shen, Matteo Nerini,
   Marco Di Renzo, Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Mutual Coupling: Modeling and Optimization", arXiv:2310.02708 (v1),
   https://arxiv.org/abs/2310.02708v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02708.Defs
public import PaperLib.Optimization.Control.MixedH2HInf.SymmVectorization
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Analysis.Normed.NeumannExpansion
import Mathlib.Analysis.Complex.Norm

/-!
# Mutual-Coupling-Aware BD-RIS SISO Optimization (Section III.A–III.B)

Formalizes Sections III.A and III.B of `arXiv:2310.02708v1` under standard Lean axioms:

1. **SISO channel bridge (`eq:p0`)**: equivalence between the `N = K = 1` specialization of
   `unilateralImpedanceChannel` and the SISO scalar objective `‖iterCoeffA ...‖ ^ 2`.
2. **Constraint preservation (`Property 1`, `eq:update_Z`)**: invariance of
   `IsGroupBDRISImpedance` under `bdRisUpdate`, initialization from purely imaginary diagonal
   matrices (Step S1), symmetry of `optOmegaMatrix`, constant-modulus property of `optOmegaVec`
   blocks, and invariance along `bdRisIterSeq`.
3. **Operator-norm Neumann series and quantitative `O(δ^2)` bound**: invertibility of
   `1 + A⁻¹ * Ω` (`isUnit_one_add_inv_mul_of_norm_lt_one`) and `A + Ω`
   (`isUnit_add_of_opNorm_mul_lt_one`) under `‖Ω‖ * ‖A⁻¹‖ < 1`, convergent Neumann series
   (`hasSum_neumann_inv_add`), first- and second-order remainder estimates in the `L^∞` matrix
   operator norm, and explicit `O(δ^2)` objective error (`siso_exact_sq_sub_surrogate_sq_abs_le`)
   between `eq:p1` and `eq:p2`.
4. **Kronecker vectorization and binary duplication matrix (`eq:p`)**: block vectorization via
   `Matrix.vec_mul_mul`, row uniqueness of `duplicationMatrix`, `symTriEquiv` identifying
   `TauCeti.upperTriangle Mbar` with `Fin (Mbar * (Mbar + 1) / 2)`, agreement of
   `reconstructSymmBlock` with `Matrix.symmMat` and `Matrix.duplicationLinearMap`, and
   equivalence of `eq:p2` and `eq:p3`.
5. **Triangle-inequality optimality (`eq:omega`)**: phase-aligned closed-form solution
   `optOmegaVec` achieves equality in the complex triangle inequality and maximizes both `eq:p3`
   and `eq:p2` over all symmetric constant-modulus blocks.

## Source correspondence

- `FINAL_VERSION.tex` (`arXiv:2310.02708v1`, lines 238–363): Section III (`eq:p0`), Section III.A
  (`Property 1`, `Property 2`, `eq:omega_blkdiag`, `eq:omega_cons`, `eq:p1`, `eq:update_Z`), and
  Section III.B (Neumann expansion, `eq:p2`, `eq:p`, `eq:p3`, `eq:omega`).

## Formalization Notes

None in Section III.A–III.B; see `README.md#formalization-notes` for Section III.C.3.
-/

public section

namespace Papers.arxiv_2310_02708

open Matrix

/-! ### 1. SISO Channel Bridge (`eq:p0`) -/

section SISOBridge

/-- Specialization of `unilateralImpedanceChannel` to a SISO system (`N = K = 1`) equals
`(2 * Z₀)⁻¹ * iterCoeffA z_RT z_RI Z_II Z_I z_IT`. -/
theorem unilateralImpedanceChannel_siso_apply {M : ℕ} (Z₀ z_RT : ℂ) (z_RI : Fin M → ℂ)
    (Z_II Z_I : Matrix (Fin M) (Fin M) ℂ) (z_IT : Fin M → ℂ) :
    unilateralImpedanceChannel Z₀ (Matrix.of fun _ _ ↦ z_RT)
        (Matrix.replicateRow (Fin 1) z_RI) Z_II (Matrix.replicateCol (Fin 1) z_IT) Z_I 0 0 =
      (2 * Z₀)⁻¹ * iterCoeffA z_RT z_RI Z_II Z_I z_IT := by
  rw [unilateralImpedanceChannel_def, iterCoeffA_def, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.of_apply, smul_eq_mul]
  congr 2
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply, dotProduct,
    mulVec]

/-- When `2 * Z₀ ≠ 0`, multiplying the `(0, 0)` entry of the SISO `unilateralImpedanceChannel` by
`2 * Z₀` recovers `iterCoeffA z_RT z_RI Z_II Z_I z_IT`. -/
theorem two_mul_mul_unilateralImpedanceChannel_siso {M : ℕ} {Z₀ : ℂ} (hZ₀ : 2 * Z₀ ≠ 0)
    (z_RT : ℂ) (z_RI : Fin M → ℂ) (Z_II Z_I : Matrix (Fin M) (Fin M) ℂ) (z_IT : Fin M → ℂ) :
    (2 * Z₀) * unilateralImpedanceChannel Z₀ (Matrix.of fun _ _ ↦ z_RT)
        (Matrix.replicateRow (Fin 1) z_RI) Z_II (Matrix.replicateCol (Fin 1) z_IT) Z_I 0 0 =
      iterCoeffA z_RT z_RI Z_II Z_I z_IT := by
  rw [unilateralImpedanceChannel_siso_apply, ← mul_assoc, mul_inv_cancel₀ hZ₀, one_mul]

/-- The SISO channel gain `‖H‖ ^ 2` equals `‖2 * Z₀‖⁻¹ ^ 2 * ‖iterCoeffA ...‖ ^ 2`, justifying
the objective in `eq:p0`. -/
theorem norm_sq_unilateralImpedanceChannel_siso {M : ℕ} (Z₀ z_RT : ℂ) (z_RI : Fin M → ℂ)
    (Z_II Z_I : Matrix (Fin M) (Fin M) ℂ) (z_IT : Fin M → ℂ) :
    ‖unilateralImpedanceChannel Z₀ (Matrix.of fun _ _ ↦ z_RT)
        (Matrix.replicateRow (Fin 1) z_RI) Z_II (Matrix.replicateCol (Fin 1) z_IT) Z_I 0 0‖ ^ 2 =
      ‖2 * Z₀‖⁻¹ ^ 2 * ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT‖ ^ 2 := by
  rw [unilateralImpedanceChannel_siso_apply, norm_mul, norm_inv, mul_pow]

end SISOBridge

/-! ### 2. Constraint Preservation (`Property 1`, `eq:update_Z`) -/

section ConstraintPreservation

/-- Sums of symmetric purely imaginary matrices are symmetric and purely imaginary. -/
theorem IsSymmPureImag.add {n : Type*} {A B : Matrix n n ℂ}
    (hA : IsSymmPureImag A) (hB : IsSymmPureImag B) : IsSymmPureImag (A + B) := by
  rw [isSymmPureImag_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_add, hA.transpose_eq, hB.transpose_eq]
  · ext i j
    have hAi : (A i j).re = 0 := congrFun₂ hA.re_eq_zero i j
    have hBi : (B i j).re = 0 := congrFun₂ hB.re_eq_zero i j
    simp [hAi, hBi]

/-- If `Ω` is symmetric (`Ωᵀ = Ω`), then `j * Im{Ω}` is symmetric and purely imaginary. -/
theorem isSymmPureImag_I_smul_map_im {n : Type*} {Ω : Matrix n n ℂ} (hΩ : Ωᵀ = Ω) :
    IsSymmPureImag (Complex.I • Ω.map (fun z ↦ (z.im : ℂ))) := by
  rw [isSymmPureImag_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    have hij : Ω j i = Ω i j := congrFun₂ hΩ i j
    simp [hij]
  · ext i j
    simp

/-- The impedance update `bdRisUpdate Z_I Ω = Z_I + j Im{Ω}` (`eq:update_Z`) preserves
`IsGroupBDRISImpedance` whenever `Z_I` is a group BD-RIS impedance and `Ω` satisfies
`IsGroupSymmetricBlock` (`Property 1`). -/
theorem isGroupBDRISImpedance_bdRisUpdate {G Mbar : ℕ}
    {Z_I Ω : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hZ : IsGroupBDRISImpedance Z_I) (hΩ : IsGroupSymmetricBlock Ω) :
    IsGroupBDRISImpedance (bdRisUpdate Z_I Ω) := by
  rcases isGroupBDRISImpedance_iff.mp hZ with ⟨zBlocks, rfl, hz⟩
  rcases isGroupSymmetricBlock_iff.mp hΩ with ⟨ωBlocks, rfl, hω⟩
  refine isGroupBDRISImpedance_iff.mpr
    ⟨fun g ↦ zBlocks g + Complex.I • (ωBlocks g).map (fun z ↦ (z.im : ℂ)), ?_,
      fun g ↦ (hz g).add (isSymmPureImag_I_smul_map_im (hω g))⟩
  have hmap :
      (bdRisImpedance ωBlocks).map (fun z ↦ (z.im : ℂ)) =
        bdRisImpedance (fun g ↦ (ωBlocks g).map (fun z ↦ (z.im : ℂ))) := by
    rw [bdRisImpedance_map (fun z : ℂ ↦ (z.im : ℂ)) (by simp) ωBlocks, bdRisImpedance_def]
  rw [bdRisUpdate_def, hmap, ← bdRisImpedance_smul, ← bdRisImpedance_add]
  rfl

/-- Every purely imaginary diagonal matrix satisfies `IsGroupBDRISImpedance` for any group
partition `G × Mbar` (covering single-connected initialization in Step S1). -/
theorem isGroupBDRISImpedance_diagonal (G Mbar : ℕ) (d : Fin (G * Mbar) → ℝ) :
    IsGroupBDRISImpedance (Matrix.diagonal fun m ↦ Complex.I * (d m : ℂ)) := by
  let blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ :=
    fun g ↦ Matrix.diagonal fun i ↦ Complex.I * (d (groupEquiv G Mbar (i, g)) : ℂ)
  refine isGroupBDRISImpedance_iff.mpr ⟨blocks, ?_, fun g ↦ ?_⟩
  · ext r c
    simp only [Matrix.diagonal_apply, bdRisImpedance_apply, blocks]
    by_cases hrc : r = c
    · subst hrc
      simp only [↓reduceIte, Prod.mk.eta, Equiv.apply_symm_apply]
    · have hne : (groupEquiv G Mbar).symm r ≠ (groupEquiv G Mbar).symm c :=
        fun h ↦ hrc ((groupEquiv G Mbar).symm.injective h)
      split_ifs with hg hi
      · exfalso
        exact hne (Prod.ext hi hg)
      · rfl
      · rfl
  · rw [isSymmPureImag_iff]
    refine ⟨Matrix.diagonal_transpose _, ?_⟩
    ext i j
    simp only [Matrix.map_apply, Matrix.diagonal_apply, Matrix.zero_apply, blocks]
    split_ifs <;> simp

/-- Every matrix reconstructed by `reconstructSymmBlock` is transpose-symmetric. -/
theorem reconstructSymmBlock_transpose (Mbar : ℕ) (ω : Fin (Mbar * (Mbar + 1) / 2) → ℂ) :
    (reconstructSymmBlock Mbar ω)ᵀ = reconstructSymmBlock Mbar ω := by
  ext m n
  rw [Matrix.transpose_apply, reconstructSymmBlock_apply, reconstructSymmBlock_apply]
  congr 1
  exact Fin.ext (symTriIndex_symm n.val m.val)

/-- Every entry of `optOmegaVec δ a eP` has modulus `δ` whenever `0 ≤ δ`. -/
theorem optOmegaVec_norm {K : Type*} {δ : ℝ} (hδ : 0 ≤ δ) (a : ℂ) (eP : K → ℂ) (i : K) :
    ‖optOmegaVec δ a eP i‖ = δ := by
  rw [optOmegaVec_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ, Complex.norm_exp]
  simp

/-- The incremental matrix `optOmegaMatrix` produced in Step 1 satisfies `IsGroupSymmetricBlock`.
-/
theorem isGroupSymmetricBlock_optOmegaMatrix (G Mbar : ℕ) (z_RT : ℂ)
    (z_RI : Fin (G * Mbar) → ℂ) (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) :
    IsGroupSymmetricBlock (optOmegaMatrix G Mbar z_RT z_RI Z_II Z_I z_IT δ) := by
  rw [optOmegaMatrix_def]
  exact isGroupSymmetricBlock_iff.mpr
    ⟨_, rfl, fun g ↦ reconstructSymmBlock_transpose Mbar _⟩

/-- Whenever `0 ≤ δ`, the optimal blocks `reconstructSymmBlock Mbar (optOmegaVec ...)` satisfy
the constant-modulus constraint `IsConstModulusBlocks δ`. -/
theorem isConstModulusBlocks_optOmega (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ) (z_IT : Fin (G * Mbar) → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    IsConstModulusBlocks δ fun g ↦ reconstructSymmBlock Mbar
      (optOmegaVec δ (iterCoeffA z_RT z_RI Z_II Z_I z_IT) (iterEP z_RI Z_II Z_I z_IT g)) := by
  rw [isConstModulusBlocks_iff]
  intro g m n
  rw [reconstructSymmBlock_apply]
  exact optOmegaVec_norm hδ _ _ _

/-- Every iterate `bdRisIterSeq ... l` satisfies `IsGroupBDRISImpedance` whenever the initial
impedance `Z_I0` does. -/
theorem isGroupBDRISImpedance_bdRisIterSeq {G Mbar : ℕ} (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    {Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hZ₀ : IsGroupBDRISImpedance Z_I0) (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) (l : ℕ) :
    IsGroupBDRISImpedance (bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l) := by
  induction l with
  | zero =>
    rw [bdRisIterSeq_zero]
    exact hZ₀
  | succ l ih =>
    rw [bdRisIterSeq_succ]
    exact isGroupBDRISImpedance_bdRisUpdate ih
      (isGroupSymmetricBlock_optOmegaMatrix G Mbar z_RT z_RI Z_II _ z_IT δ)

end ConstraintPreservation

/-! ### 3. `L^∞` Operator Norm & Neumann Series Inversion Error -/

section LinftyNormAndNeumann

open scoped Matrix.Norms.Operator

/-- Reindexing a matrix by equivalences on rows and columns preserves the `L^∞` operator norm. -/
theorem linfty_opNorm_reindex {m n m' n' α : Type*} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] [SeminormedAddCommGroup α] (A : Matrix m n α) (e₁ : m ≃ m') (e₂ : n ≃ n') :
    ‖A.reindex e₁ e₂‖ = ‖A‖ := by
  suffices h : ‖A.reindex e₁ e₂‖₊ = ‖A‖₊ from congrArg ((↑) : NNReal → ℝ) h
  rw [Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def]
  refine le_antisymm (Finset.sup_le fun i' _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
  · calc
      ∑ j' : n', ‖A.reindex e₁ e₂ i' j'‖₊
        = ∑ j' : n', ‖A (e₁.symm i') (e₂.symm j')‖₊ := rfl
      _ = ∑ j : n, ‖A (e₁.symm i') j‖₊ :=
          Equiv.sum_comp e₂.symm (fun j ↦ ‖A (e₁.symm i') j‖₊)
      _ ≤ Finset.univ.sup fun r : m ↦ ∑ j : n, ‖A r j‖₊ :=
          Finset.le_sup (f := fun r : m ↦ ∑ j : n, ‖A r j‖₊) (Finset.mem_univ (e₁.symm i'))
  · calc
      ∑ j : n, ‖A i j‖₊
        = ∑ j' : n', ‖A (e₁.symm (e₁ i)) (e₂.symm j')‖₊ := by
          rw [Equiv.symm_apply_apply]
          exact (Equiv.sum_comp e₂.symm (fun j ↦ ‖A i j‖₊)).symm
      _ ≤ Finset.univ.sup fun r' : m' ↦ ∑ j' : n', ‖A.reindex e₁ e₂ r' j'‖₊ :=
          Finset.le_sup (f := fun r' : m' ↦ ∑ j' : n', ‖A.reindex e₁ e₂ r' j'‖₊)
            (Finset.mem_univ (e₁ i))

/-- The `L^∞` operator norm of `bdRisImpedance blocks` equals the supremum norm `‖blocks‖`. -/
theorem linfty_opNorm_bdRisImpedance_eq {G Mbar : ℕ}
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    ‖bdRisImpedance blocks‖ = ‖blocks‖ := by
  rw [bdRisImpedance_def, linfty_opNorm_reindex, Matrix.linfty_opNorm_blockDiagonal]

/-- The `L^∞` operator norm of `bdRisImpedance blocks` is at most `⨆ g, ‖blocks g‖`. -/
theorem linfty_opNorm_bdRisImpedance_le {G Mbar : ℕ}
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    ‖bdRisImpedance blocks‖ ≤ ⨆ g : Fin G, ‖blocks g‖ := by
  rw [linfty_opNorm_bdRisImpedance_eq]
  rcases Nat.eq_zero_or_pos G with rfl | hG
  · have h0 : blocks = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, Real.iSup_of_isEmpty]
  · refine (pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun g ↦ norm_nonneg _)).mpr fun g ↦ ?_
    exact le_ciSup (Finite.bddAbove_range (fun g ↦ ‖blocks g‖)) g

/-- Under `IsConstModulusBlocks δ blocks` and `0 ≤ δ`, the `L^∞` operator norm of
`bdRisImpedance blocks` is bounded by `Mbar * δ`. -/
theorem linfty_opNorm_bdRisImpedance_le_of_isConstModulus {G Mbar : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ} (hmod : IsConstModulusBlocks δ blocks) :
    ‖bdRisImpedance blocks‖ ≤ (Mbar : ℝ) * δ := by
  rw [linfty_opNorm_bdRisImpedance_eq]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg Mbar) hδ)).mpr fun g ↦ ?_
  rw [← coe_nnNorm, Matrix.linfty_opNNNorm_def]
  let δ' : NNReal := ⟨δ, hδ⟩
  have hrow : ∀ i : Fin Mbar, (∑ j : Fin Mbar, ‖blocks g i j‖₊) ≤ Mbar • δ' := by
    intro i
    refine le_of_eq ?_
    have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin Mbar)), ‖blocks g i j‖₊ = δ' := fun j _ ↦
      Subtype.ext (isConstModulusBlocks_iff δ |>.mp hmod g i j)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hsup : (Finset.univ : Finset (Fin Mbar)).sup
      (fun i : Fin Mbar ↦ ∑ j : Fin Mbar, ‖blocks g i j‖₊) ≤ Mbar • δ' :=
    Finset.sup_le fun i _ ↦ hrow i
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq
    (by rw [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]; rfl)

private lemma norm_inv_mul_lt_one {M : ℕ} {A Ω : Matrix (Fin M) (Fin M) ℂ}
    (hsmall : ‖Ω‖ * ‖A⁻¹‖ < 1) : ‖A⁻¹ * Ω‖ < 1 :=
  (Matrix.linfty_opNorm_mul A⁻¹ Ω).trans_lt (by rwa [mul_comm] at hsmall)

private lemma norm_mul_inv_lt_one {M : ℕ} {A Ω : Matrix (Fin M) (Fin M) ℂ}
    (hsmall : ‖Ω‖ * ‖A⁻¹‖ < 1) : ‖Ω * A⁻¹‖ < 1 :=
  (Matrix.linfty_opNorm_mul Ω A⁻¹).trans_lt hsmall

/-- When `‖Ω‖ * ‖A⁻¹‖ < 1`, the matrix `1 + A⁻¹ * Ω` is a unit. -/
theorem isUnit_one_add_inv_mul_of_norm_lt_one {M : ℕ} (A Ω : Matrix (Fin M) (Fin M) ℂ)
    (hsmall : ‖Ω‖ * ‖A⁻¹‖ < 1) : IsUnit (1 + A⁻¹ * Ω) :=
  NormedRing.isUnit_one_add_of_norm_lt_one (norm_inv_mul_lt_one hsmall)

/-- When `IsUnit A` and `‖Ω‖ * ‖A⁻¹‖ < 1`, the perturbed matrix `A + Ω` is a unit. -/
theorem isUnit_add_of_opNorm_mul_lt_one {M : ℕ} {A Ω : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit A) (hsmall : ‖Ω‖ * ‖A⁻¹‖ < 1) : IsUnit (A + Ω) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hfac : A + Ω = A * (1 + A⁻¹ * Ω) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet,
      Matrix.one_mul]
  rw [hfac]
  exact hA.mul (isUnit_one_add_inv_mul_of_norm_lt_one A Ω hsmall)

/-- Left factorization `(A + Ω)⁻¹ = (1 + A⁻¹ * Ω)⁻¹ * A⁻¹` under `IsUnit A` and
`‖Ω‖ * ‖A⁻¹‖ < 1`. -/
theorem inv_add_eq_inv_one_add_mul_inv {M : ℕ} {A Ω : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit A) (hsmall : ‖Ω‖ * ‖A⁻¹‖ < 1) :
    (A + Ω)⁻¹ = (1 + A⁻¹ * Ω)⁻¹ * A⁻¹ := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdet1 : IsUnit (1 + A⁻¹ * Ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_inv_mul_of_norm_lt_one A Ω hsmall)
  refine Matrix.inv_eq_left_inv ?_
  calc
    (1 + A⁻¹ * Ω)⁻¹ * A⁻¹ * (A + Ω)
      = (1 + A⁻¹ * Ω)⁻¹ * (A⁻¹ * A + A⁻¹ * Ω) := by
        rw [Matrix.mul_assoc, Matrix.mul_add]
    _ = (1 + A⁻¹ * Ω)⁻¹ * (1 + A⁻¹ * Ω) := by
        rw [Matrix.nonsing_inv_mul A hdetA]
    _ = 1 := Matrix.nonsing_inv_mul _ hdet1

/-- Right factorization `(A + Ω)⁻¹ = A⁻¹ * (1 + Ω * A⁻¹)⁻¹` under `IsUnit A` and
`‖Ω‖ * ‖A⁻¹‖ < 1`. -/
theorem inv_add_eq_inv_mul_inv_one_add {M : ℕ} {A Ω : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit A) (hsmall : ‖Ω‖ * ‖A⁻¹‖ < 1) :
    (A + Ω)⁻¹ = A⁻¹ * (1 + Ω * A⁻¹)⁻¹ := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have h1 : IsUnit (1 + Ω * A⁻¹) :=
    NormedRing.isUnit_one_add_of_norm_lt_one (norm_mul_inv_lt_one hsmall)
  have hdet1 : IsUnit (1 + Ω * A⁻¹).det := (Matrix.isUnit_iff_isUnit_det _).mp h1
  refine Matrix.inv_eq_right_inv ?_
  calc
    (A + Ω) * (A⁻¹ * (1 + Ω * A⁻¹)⁻¹)
      = ((A * A⁻¹) + Ω * A⁻¹) * (1 + Ω * A⁻¹)⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.add_mul]
    _ = (1 + Ω * A⁻¹) * (1 + Ω * A⁻¹)⁻¹ := by
        rw [Matrix.mul_nonsing_inv A hdetA]
    _ = 1 := Matrix.mul_nonsing_inv _ hdet1

/-- First-order resolvent identity `(A + Ω)⁻¹ = A⁻¹ - (A + Ω)⁻¹ * Ω * A⁻¹`. -/
theorem inv_add_eq_inv_sub_inv_add_mul {M : ℕ} {A Ω : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit A) (hsmall : ‖Ω‖ * ‖A⁻¹‖ < 1) :
    (A + Ω)⁻¹ = A⁻¹ - (A + Ω)⁻¹ * Ω * A⁻¹ := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetAO : IsUnit (A + Ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_add_of_opNorm_mul_lt_one hA hsmall)
  have hmul : (A + Ω)⁻¹ * (A + Ω) * A⁻¹ = A⁻¹ := by
    rw [Matrix.nonsing_inv_mul _ hdetAO, Matrix.one_mul]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdetA,
    Matrix.mul_one] at hmul
  exact eq_sub_of_add_eq hmul

/-- Exact second-order remainder identity:
`(A + Ω)⁻¹ - (A⁻¹ - A⁻¹ * Ω * A⁻¹) = (A + Ω)⁻¹ * Ω * A⁻¹ * Ω * A⁻¹`. -/
theorem inv_add_sub_firstOrder_eq {M : ℕ} {A Ω : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit A) (hsmall : ‖Ω‖ * ‖A⁻¹‖ < 1) :
    (A + Ω)⁻¹ - (A⁻¹ - A⁻¹ * Ω * A⁻¹) = (A + Ω)⁻¹ * Ω * A⁻¹ * Ω * A⁻¹ := by
  have h1 : (A + Ω)⁻¹ = A⁻¹ - (A + Ω)⁻¹ * Ω * A⁻¹ := inv_add_eq_inv_sub_inv_add_mul hA hsmall
  have h2 : A⁻¹ - (A + Ω)⁻¹ = (A + Ω)⁻¹ * Ω * A⁻¹ := by
    conv_lhs => rw [h1]
    rw [sub_sub_cancel]
  calc
    (A + Ω)⁻¹ - (A⁻¹ - A⁻¹ * Ω * A⁻¹)
      = (A⁻¹ - (A + Ω)⁻¹ * Ω * A⁻¹) - (A⁻¹ - A⁻¹ * Ω * A⁻¹) := by
        conv_lhs => rw [h1]
    _ = A⁻¹ * Ω * A⁻¹ - (A + Ω)⁻¹ * Ω * A⁻¹ := by abel
    _ = (A⁻¹ - (A + Ω)⁻¹) * Ω * A⁻¹ := by rw [← Matrix.sub_mul, ← Matrix.sub_mul]
    _ = (A + Ω)⁻¹ * Ω * A⁻¹ * Ω * A⁻¹ := by rw [h2]

/-- Quantitative norm bound `‖(A + Ω)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖Ω‖ * ‖A⁻¹‖)`. -/
theorem linfty_opNorm_inv_add_le {M : ℕ} {A Ω : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit A) (hsmall : ‖Ω‖ * ‖A⁻¹‖ < 1) :
    ‖(A + Ω)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖Ω‖ * ‖A⁻¹‖) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hzero : (A + Ω)⁻¹ = 0 := Subsingleton.elim _ _
    have hzeroA : A⁻¹ = 0 := Subsingleton.elim _ _
    simp [hzero, hzeroA]
  · have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    rw [inv_add_eq_inv_one_add_mul_inv hA hsmall, Matrix.nonsing_inv_eq_ringInverse]
    have hlt : ‖A⁻¹ * Ω‖ < 1 := norm_inv_mul_lt_one hsmall
    have hinv : ‖Ring.inverse (1 + A⁻¹ * Ω)‖ ≤ (1 - ‖Ω‖ * ‖A⁻¹‖)⁻¹ := by
      refine (NormedRing.norm_inverse_one_add_le hlt).trans ?_
      have hpos : 0 < 1 - ‖Ω‖ * ‖A⁻¹‖ := sub_pos.mpr hsmall
      have hmul : ‖A⁻¹ * Ω‖ ≤ ‖Ω‖ * ‖A⁻¹‖ :=
        (Matrix.linfty_opNorm_mul A⁻¹ Ω).trans (by rw [mul_comm])
      gcongr
    calc
      ‖Ring.inverse (1 + A⁻¹ * Ω) * A⁻¹‖
        ≤ ‖Ring.inverse (1 + A⁻¹ * Ω)‖ * ‖A⁻¹‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ (1 - ‖Ω‖ * ‖A⁻¹‖)⁻¹ * ‖A⁻¹‖ := by gcongr
      _ = ‖A⁻¹‖ / (1 - ‖Ω‖ * ‖A⁻¹‖) := by rw [div_eq_mul_inv, mul_comm]

/-- Convergent Neumann series `(A + Ω)⁻¹ = ∑' k, (-(A⁻¹ * Ω)) ^ k * A⁻¹`. -/
theorem hasSum_neumann_inv_add {M : ℕ} {A Ω : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit A) (hsmall : ‖Ω‖ * ‖A⁻¹‖ < 1) :
    HasSum (fun k : ℕ ↦ (-(A⁻¹ * Ω)) ^ k * A⁻¹) (A + Ω)⁻¹ := by
  have hx : ‖-(A⁻¹ * Ω)‖ < 1 := by
    rw [norm_neg]
    exact norm_inv_mul_lt_one hsmall
  have hsum : HasSum (fun k : ℕ ↦ (-(A⁻¹ * Ω)) ^ k) (Ring.inverse (1 - -(A⁻¹ * Ω))) :=
    hasSum_geom_series_inverse _ hx
  rw [sub_neg_eq_add, ← Matrix.nonsing_inv_eq_ringInverse] at hsum
  have hmul := hsum.mul_right A⁻¹
  simpa only [← inv_add_eq_inv_one_add_mul_inv hA hsmall] using hmul

/-- First-order Neumann truncation bound:
`‖(A + Ω)⁻¹ - A⁻¹‖ ≤ ‖Ω‖ * ‖A⁻¹‖ ^ 2 / (1 - ‖Ω‖ * ‖A⁻¹‖)`. -/
theorem linfty_opNorm_inv_add_sub_inv_le {M : ℕ} {A Ω : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit A) (hsmall : ‖Ω‖ * ‖A⁻¹‖ < 1) :
    ‖(A + Ω)⁻¹ - A⁻¹‖ ≤ ‖Ω‖ * ‖A⁻¹‖ ^ 2 / (1 - ‖Ω‖ * ‖A⁻¹‖) := by
  have hdiff : (A + Ω)⁻¹ - A⁻¹ = -((A + Ω)⁻¹ * Ω * A⁻¹) := by
    conv_lhs => rw [inv_add_eq_inv_sub_inv_add_mul hA hsmall]
    rw [sub_sub_cancel_left]
  rw [hdiff, norm_neg]
  calc
    ‖(A + Ω)⁻¹ * Ω * A⁻¹‖
      ≤ ‖(A + Ω)⁻¹ * Ω‖ * ‖A⁻¹‖ := Matrix.linfty_opNorm_mul _ _
    _ ≤ (‖(A + Ω)⁻¹‖ * ‖Ω‖) * ‖A⁻¹‖ := by
        gcongr
        exact Matrix.linfty_opNorm_mul _ _
    _ ≤ (‖A⁻¹‖ / (1 - ‖Ω‖ * ‖A⁻¹‖) * ‖Ω‖) * ‖A⁻¹‖ := by
        gcongr
        exact linfty_opNorm_inv_add_le hA hsmall
    _ = ‖Ω‖ * ‖A⁻¹‖ ^ 2 / (1 - ‖Ω‖ * ‖A⁻¹‖) := by ring

/-- Second-order Neumann truncation bound:
`‖(A + Ω)⁻¹ - (A⁻¹ - A⁻¹ * Ω * A⁻¹)‖ ≤ ‖Ω‖ ^ 2 * ‖A⁻¹‖ ^ 3 / (1 - ‖Ω‖ * ‖A⁻¹‖)`. -/
theorem linfty_opNorm_inv_add_sub_firstOrder_le {M : ℕ} {A Ω : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit A) (hsmall : ‖Ω‖ * ‖A⁻¹‖ < 1) :
    ‖(A + Ω)⁻¹ - (A⁻¹ - A⁻¹ * Ω * A⁻¹)‖ ≤ ‖Ω‖ ^ 2 * ‖A⁻¹‖ ^ 3 / (1 - ‖Ω‖ * ‖A⁻¹‖) := by
  rw [inv_add_sub_firstOrder_eq hA hsmall]
  calc
    ‖(A + Ω)⁻¹ * Ω * A⁻¹ * Ω * A⁻¹‖
      ≤ ‖(A + Ω)⁻¹ * Ω * A⁻¹ * Ω‖ * ‖A⁻¹‖ := Matrix.linfty_opNorm_mul _ _
    _ ≤ (‖(A + Ω)⁻¹ * Ω * A⁻¹‖ * ‖Ω‖) * ‖A⁻¹‖ := by
        gcongr
        exact Matrix.linfty_opNorm_mul _ _
    _ ≤ ((‖(A + Ω)⁻¹ * Ω‖ * ‖A⁻¹‖) * ‖Ω‖) * ‖A⁻¹‖ := by
        gcongr
        exact Matrix.linfty_opNorm_mul _ _
    _ ≤ (((‖(A + Ω)⁻¹‖ * ‖Ω‖) * ‖A⁻¹‖) * ‖Ω‖) * ‖A⁻¹‖ := by
        gcongr
        exact Matrix.linfty_opNorm_mul _ _
    _ ≤ (((‖A⁻¹‖ / (1 - ‖Ω‖ * ‖A⁻¹‖) * ‖Ω‖) * ‖A⁻¹‖) * ‖Ω‖) * ‖A⁻¹‖ := by
        gcongr
        exact linfty_opNorm_inv_add_le hA hsmall
    _ = ‖Ω‖ ^ 2 * ‖A⁻¹‖ ^ 3 / (1 - ‖Ω‖ * ‖A⁻¹‖) := by ring

private lemma norm_dotProduct_le_sum_norm_mul_norm {M : ℕ} (w x : Fin M → ℂ) :
    ‖w ⬝ᵥ x‖ ≤ (∑ i : Fin M, ‖w i‖) * ‖x‖ := by
  rw [dotProduct]
  calc
    ‖∑ i : Fin M, w i * x i‖
      ≤ ∑ i : Fin M, ‖w i * x i‖ := norm_sum_le _ _
    _ = ∑ i : Fin M, ‖w i‖ * ‖x i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ norm_mul (w i) (x i)
    _ ≤ ∑ i : Fin M, ‖w i‖ * ‖x‖ := by
        gcongr with i
        exact norm_le_pi_norm x i
    _ = (∑ i : Fin M, ‖w i‖) * ‖x‖ := (Finset.sum_mul Finset.univ (fun i ↦ ‖w i‖) ‖x‖).symm

/-- Exact algebraic difference between the perturbed SISO channel term (`eq:p1`) and the
first-order Neumann surrogate (`eq:p2`). -/
theorem siso_exact_sub_surrogate_eq {M : ℕ} (z_RT : ℂ) (z_RI : Fin M → ℂ)
    (Z_II Z_I Ω : Matrix (Fin M) (Fin M) ℂ) (z_IT : Fin M → ℂ) :
    (z_RT - z_RI ⬝ᵥ ((Z_II + Z_I + Ω)⁻¹ *ᵥ z_IT)) -
        (iterCoeffA z_RT z_RI Z_II Z_I z_IT +
          iterVecB z_RI Z_II Z_I ⬝ᵥ (Ω *ᵥ iterVecC Z_II Z_I z_IT)) =
      -(z_RI ⬝ᵥ (((Z_II + Z_I + Ω)⁻¹ -
          ((Z_II + Z_I)⁻¹ - (Z_II + Z_I)⁻¹ * Ω * (Z_II + Z_I)⁻¹)) *ᵥ z_IT)) := by
  rw [iterCoeffA_def, iterVecB_def, iterVecC_def, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
    dotProduct_sub, dotProduct_sub]
  ring

/-- Quantitative `O(δ^2)` bound on the complex difference between the exact (`eq:p1`) and
surrogate (`eq:p2`) SISO channel coefficients for `Ω = bdRisImpedance blocks`. -/
theorem siso_exact_sub_surrogate_norm_le {G Mbar : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    {Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hA : IsUnit (Z_II + Z_I)) (z_IT : Fin (G * Mbar) → ℂ)
    {blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ} (hmod : IsConstModulusBlocks δ blocks)
    (hsmall : (Mbar : ℝ) * δ * ‖(Z_II + Z_I)⁻¹‖ < 1) :
    ‖(z_RT - z_RI ⬝ᵥ ((Z_II + Z_I + bdRisImpedance blocks)⁻¹ *ᵥ z_IT)) -
        (iterCoeffA z_RT z_RI Z_II Z_I z_IT +
          iterVecB z_RI Z_II Z_I ⬝ᵥ (bdRisImpedance blocks *ᵥ iterVecC Z_II Z_I z_IT))‖ ≤
      (∑ i, ‖z_RI i‖) * (((Mbar : ℝ) * δ) ^ 2 * ‖(Z_II + Z_I)⁻¹‖ ^ 3 /
        (1 - (Mbar : ℝ) * δ * ‖(Z_II + Z_I)⁻¹‖)) * ‖z_IT‖ := by
  set Ω := bdRisImpedance blocks
  have hΩ : ‖Ω‖ ≤ (Mbar : ℝ) * δ := linfty_opNorm_bdRisImpedance_le_of_isConstModulus hδ hmod
  have hΩsmall : ‖Ω‖ * ‖(Z_II + Z_I)⁻¹‖ < 1 :=
    (mul_le_mul_of_nonneg_right hΩ (norm_nonneg _)).trans_lt hsmall
  have hpos : 0 < 1 - (Mbar : ℝ) * δ * ‖(Z_II + Z_I)⁻¹‖ := sub_pos.mpr hsmall
  have hrem : ‖(Z_II + Z_I + Ω)⁻¹ - ((Z_II + Z_I)⁻¹ - (Z_II + Z_I)⁻¹ * Ω * (Z_II + Z_I)⁻¹)‖ ≤
      ((Mbar : ℝ) * δ) ^ 2 * ‖(Z_II + Z_I)⁻¹‖ ^ 3 /
        (1 - (Mbar : ℝ) * δ * ‖(Z_II + Z_I)⁻¹‖) := by
    refine (linfty_opNorm_inv_add_sub_firstOrder_le hA hΩsmall).trans ?_
    gcongr
  rw [siso_exact_sub_surrogate_eq, norm_neg]
  calc
    ‖z_RI ⬝ᵥ (((Z_II + Z_I + Ω)⁻¹ -
        ((Z_II + Z_I)⁻¹ - (Z_II + Z_I)⁻¹ * Ω * (Z_II + Z_I)⁻¹)) *ᵥ z_IT)‖
      ≤ (∑ i, ‖z_RI i‖) *
          ‖((Z_II + Z_I + Ω)⁻¹ -
            ((Z_II + Z_I)⁻¹ - (Z_II + Z_I)⁻¹ * Ω * (Z_II + Z_I)⁻¹)) *ᵥ z_IT‖ :=
        norm_dotProduct_le_sum_norm_mul_norm _ _
    _ ≤ (∑ i, ‖z_RI i‖) *
          (‖(Z_II + Z_I + Ω)⁻¹ - ((Z_II + Z_I)⁻¹ - (Z_II + Z_I)⁻¹ * Ω * (Z_II + Z_I)⁻¹)‖ *
            ‖z_IT‖) := by
        gcongr
        exact Matrix.linfty_opNorm_mulVec _ _
    _ ≤ (∑ i, ‖z_RI i‖) *
          ((((Mbar : ℝ) * δ) ^ 2 * ‖(Z_II + Z_I)⁻¹‖ ^ 3 /
            (1 - (Mbar : ℝ) * δ * ‖(Z_II + Z_I)⁻¹‖)) * ‖z_IT‖) := by
        gcongr
    _ = _ := by ring

/-- Explicit quantitative `O(δ^2)` bound between the squared exact channel gain (`eq:p1`) and
the squared surrogate objective (`eq:p2`) for `Ω = bdRisImpedance blocks`. -/
theorem siso_exact_sq_sub_surrogate_sq_abs_le {G Mbar : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    {Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hA : IsUnit (Z_II + Z_I)) (z_IT : Fin (G * Mbar) → ℂ)
    {blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ} (hmod : IsConstModulusBlocks δ blocks)
    (hsmall : (Mbar : ℝ) * δ * ‖(Z_II + Z_I)⁻¹‖ < 1) :
    |‖z_RT - z_RI ⬝ᵥ ((Z_II + Z_I + bdRisImpedance blocks)⁻¹ *ᵥ z_IT)‖ ^ 2 -
        ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT +
          iterVecB z_RI Z_II Z_I ⬝ᵥ (bdRisImpedance blocks *ᵥ iterVecC Z_II Z_I z_IT)‖ ^ 2| ≤
      ((∑ i, ‖z_RI i‖) * (((Mbar : ℝ) * δ) ^ 2 * ‖(Z_II + Z_I)⁻¹‖ ^ 3 /
        (1 - (Mbar : ℝ) * δ * ‖(Z_II + Z_I)⁻¹‖)) * ‖z_IT‖) *
      (2 * (‖z_RT‖ + (∑ i, ‖z_RI i‖) *
        (‖(Z_II + Z_I)⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖(Z_II + Z_I)⁻¹‖)) * ‖z_IT‖)) := by
  set Ω := bdRisImpedance blocks
  set A := Z_II + Z_I
  set u := z_RT - z_RI ⬝ᵥ ((A + Ω)⁻¹ *ᵥ z_IT)
  set v := iterCoeffA z_RT z_RI Z_II Z_I z_IT +
    iterVecB z_RI Z_II Z_I ⬝ᵥ (Ω *ᵥ iterVecC Z_II Z_I z_IT)
  have hΩ : ‖Ω‖ ≤ (Mbar : ℝ) * δ := linfty_opNorm_bdRisImpedance_le_of_isConstModulus hδ hmod
  have hΩsmall : ‖Ω‖ * ‖A⁻¹‖ < 1 :=
    (mul_le_mul_of_nonneg_right hΩ (norm_nonneg _)).trans_lt hsmall
  have hpos : 0 < 1 - (Mbar : ℝ) * δ * ‖A⁻¹‖ := sub_pos.mpr hsmall
  have hMnorm : ∀ M : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ,
      ‖M‖ ≤ ‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖) →
      ‖z_RT - z_RI ⬝ᵥ (M *ᵥ z_IT)‖ ≤
        ‖z_RT‖ + (∑ i, ‖z_RI i‖) * (‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖ := by
    intro M hM
    calc
      ‖z_RT - z_RI ⬝ᵥ (M *ᵥ z_IT)‖
        ≤ ‖z_RT‖ + ‖z_RI ⬝ᵥ (M *ᵥ z_IT)‖ := norm_sub_le _ _
      _ ≤ ‖z_RT‖ + (∑ i, ‖z_RI i‖) * ‖M *ᵥ z_IT‖ := by
          gcongr
          exact norm_dotProduct_le_sum_norm_mul_norm _ _
      _ ≤ ‖z_RT‖ + (∑ i, ‖z_RI i‖) * (‖M‖ * ‖z_IT‖) := by
          gcongr
          exact Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ‖z_RT‖ + (∑ i, ‖z_RI i‖) * ((‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖) := by
          gcongr
      _ = _ := by ring
  have hu : ‖u‖ ≤
      ‖z_RT‖ + (∑ i, ‖z_RI i‖) * (‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖ := by
    refine hMnorm (A + Ω)⁻¹ ((linfty_opNorm_inv_add_le hA hΩsmall).trans ?_)
    gcongr
  have hv_eq : v = z_RT - z_RI ⬝ᵥ ((A⁻¹ - A⁻¹ * Ω * A⁻¹) *ᵥ z_IT) := by
    dsimp only [v, A]
    rw [iterCoeffA_def, iterVecB_def, iterVecC_def, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hv_mat : ‖A⁻¹ - A⁻¹ * Ω * A⁻¹‖ ≤ ‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖) := by
    have ht0 : 0 ≤ (Mbar : ℝ) * δ * ‖A⁻¹‖ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg Mbar) hδ) (norm_nonneg _)
    have h1t : 1 + (Mbar : ℝ) * δ * ‖A⁻¹‖ ≤ (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)⁻¹ := by
      rw [← one_div (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖), le_div_iff₀ hpos]
      nlinarith [sq_nonneg ((Mbar : ℝ) * δ * ‖A⁻¹‖)]
    calc
      ‖A⁻¹ - A⁻¹ * Ω * A⁻¹‖
        ≤ ‖A⁻¹‖ + ‖A⁻¹ * Ω * A⁻¹‖ := norm_sub_le _ _
      _ ≤ ‖A⁻¹‖ + ‖A⁻¹ * Ω‖ * ‖A⁻¹‖ := by
          gcongr
          exact Matrix.linfty_opNorm_mul _ _
      _ ≤ ‖A⁻¹‖ + (‖A⁻¹‖ * ‖Ω‖) * ‖A⁻¹‖ := by
          gcongr
          exact Matrix.linfty_opNorm_mul _ _
      _ ≤ ‖A⁻¹‖ + (‖A⁻¹‖ * ((Mbar : ℝ) * δ)) * ‖A⁻¹‖ := by gcongr
      _ = ‖A⁻¹‖ * (1 + (Mbar : ℝ) * δ * ‖A⁻¹‖) := by ring
      _ ≤ ‖A⁻¹‖ * (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)⁻¹ := by gcongr
      _ = ‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖) := div_eq_mul_inv _ _ |>.symm
  have hv : ‖v‖ ≤
      ‖z_RT‖ + (∑ i, ‖z_RI i‖) * (‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖ := by
    rw [hv_eq]
    exact hMnorm _ hv_mat
  have hdiff : ‖u - v‖ ≤ (∑ i, ‖z_RI i‖) * (((Mbar : ℝ) * δ) ^ 2 * ‖A⁻¹‖ ^ 3 /
      (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖ :=
    siso_exact_sub_surrogate_norm_le hδ z_RT z_RI hA z_IT hmod hsmall
  have hsq : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
    exact (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v)
      (add_nonneg (norm_nonneg u) (norm_nonneg v))).trans_eq (mul_comm _ _)
  refine hsq.trans ?_
  calc
    ‖u - v‖ * (‖u‖ + ‖v‖)
      ≤ ((∑ i, ‖z_RI i‖) * (((Mbar : ℝ) * δ) ^ 2 * ‖A⁻¹‖ ^ 3 /
          (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖) *
        ((‖z_RT‖ + (∑ i, ‖z_RI i‖) * (‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖) +
          (‖z_RT‖ + (∑ i, ‖z_RI i‖) * (‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖)) := by
        gcongr
    _ = _ := by ring

end LinftyNormAndNeumann

/-! ### 4. Kronecker Vectorization and Binary Duplication Matrix (`eq:p`) -/

section DuplicationVectorization

open scoped Kronecker

/-- Bridge via `Matrix.vec_mul_mul`: for any block `B : Matrix (Fin Mbar) (Fin Mbar) ℂ`,
`groupSlice b g ⬝ᵥ (B *ᵥ groupSlice c g) = iterVecE b c g ⬝ᵥ B.vec`. -/
theorem dotProduct_block_mulVec_eq_vec {G Mbar : ℕ} (b c : Fin (G * Mbar) → ℂ) (g : Fin G)
    (B : Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    groupSlice b g ⬝ᵥ (B *ᵥ groupSlice c g) = iterVecE b c g ⬝ᵥ B.vec := by
  let X : Matrix (Fin 1) (Fin Mbar) ℂ := Matrix.replicateRow (Fin 1) (groupSlice b g)
  let Z : Matrix (Fin Mbar) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) (groupSlice c g)
  have hvec := PaperLib.Matrix.vec_mul_mul X B Z
  have h00 : (X * B * Z).vec (0, 0) = ((Zᵀ ⊗ₖ X) *ᵥ B.vec) (0, 0) := congrFun hvec (0, 0)
  simp only [X, Z, Matrix.vec, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.replicateRow_apply, Matrix.replicateCol_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type] at h00
  simp only [dotProduct, Matrix.mulVec, Matrix.vec, iterVecE_apply, Fintype.sum_prod_type]
  rw [← h00]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Entrywise expansion of `b ⬝ᵥ (bdRisImpedance blocks *ᵥ c)`. -/
theorem dotProduct_bdRisImpedance_mulVec_entries {G Mbar : ℕ} (b c : Fin (G * Mbar) → ℂ)
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    b ⬝ᵥ (bdRisImpedance blocks *ᵥ c) =
      ∑ g : Fin G, ∑ j : Fin Mbar, ∑ i : Fin Mbar,
        groupSlice c g j * groupSlice b g i * blocks g i j := by
  calc
    b ⬝ᵥ (bdRisImpedance blocks *ᵥ c)
      = ∑ r : Fin (G * Mbar), b r * ∑ s : Fin (G * Mbar), bdRisImpedance blocks r s * c s := rfl
    _ = ∑ ig : Fin Mbar × Fin G, b (groupEquiv G Mbar ig) *
          ∑ jh : Fin Mbar × Fin G,
            bdRisImpedance blocks (groupEquiv G Mbar ig) (groupEquiv G Mbar jh) *
              c (groupEquiv G Mbar jh) := by
        rw [← Equiv.sum_comp (groupEquiv G Mbar)]
        refine Finset.sum_congr rfl fun ig _ ↦ ?_
        rw [← Equiv.sum_comp (groupEquiv G Mbar)]
    _ = ∑ g : Fin G, ∑ i : Fin Mbar, groupSlice b g i *
          ∑ h : Fin G, ∑ j : Fin Mbar,
            (if g = h then blocks g i j else 0) * groupSlice c h j := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [groupSlice_apply, bdRisImpedance_apply_groupEquiv, Fintype.sum_prod_type_right]
    _ = ∑ g : Fin G, ∑ i : Fin Mbar, groupSlice b g i *
          ∑ j : Fin Mbar, blocks g i j * groupSlice c g j := by
        refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [Finset.sum_eq_single g]
        · simp
        · intro h _ hne
          simp [hne.symm]
        · intro hmem
          exact (hmem (Finset.mem_univ g)).elim
    _ = ∑ g : Fin G, ∑ j : Fin Mbar, ∑ i : Fin Mbar,
          groupSlice c g j * groupSlice b g i * blocks g i j := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- Kronecker vectorization of `b ⬝ᵥ (bdRisImpedance blocks *ᵥ c)` using `iterVecEFlat` and
`Matrix.vec`. -/
theorem dotProduct_bdRisImpedance_mulVec {G Mbar : ℕ} (b c : Fin (G * Mbar) → ℂ)
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    b ⬝ᵥ (bdRisImpedance blocks *ᵥ c) =
      ∑ g : Fin G, iterVecEFlat b c g ⬝ᵥ ((Matrix.vec (blocks g)) ∘ finProdFinEquiv.symm) := by
  rw [dotProduct_bdRisImpedance_mulVec_entries]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [iterVecEFlat_apply, Function.comp_apply, Equiv.symm_apply_apply, Matrix.vec]

/-- Kronecker vectorization of `b ⬝ᵥ (bdRisImpedance blocks *ᵥ c)` directly via `iterVecE` and
`Matrix.vec_mul_mul`. -/
theorem dotProduct_bdRisImpedance_mulVec_eq_iterVecE {G Mbar : ℕ} (b c : Fin (G * Mbar) → ℂ)
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    b ⬝ᵥ (bdRisImpedance blocks *ᵥ c) = ∑ g : Fin G, iterVecE b c g ⬝ᵥ (blocks g).vec := by
  rw [dotProduct_bdRisImpedance_mulVec]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [dotProduct, dotProduct, ← Equiv.sum_comp finProdFinEquiv]
  simp only [iterVecEFlat_def, Function.comp_apply, Equiv.symm_apply_apply]

private lemma symTriIndex_strictMono_col {a₁ a₂ b₁ b₂ : ℕ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (heq : b₁ * (b₁ + 1) / 2 + a₁ = b₂ * (b₂ + 1) / 2 + a₂) : b₁ = b₂ := by
  have hlt_absurd : ∀ {x y p q : ℕ}, p ≤ x → q ≤ y → x < y →
      x * (x + 1) / 2 + p < y * (y + 1) / 2 + q := by
    intro x y p q hpx hqy hxy
    have hevenx : 2 ∣ x * (x + 1) := by
      rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    have heveny : 2 ∣ y * (y + 1) := by
      rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    have hmul : (x * (x + 1) / 2 + p + 1) * 2 ≤ (x + 1) * (x + 2) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.div_mul_cancel hevenx]
      nlinarith
    have hstep : (x + 1) * (x + 2) ≤ y * (y + 1) :=
      Nat.mul_le_mul hxy (Nat.succ_le_succ hxy)
    have hle2 : (x * (x + 1) / 2 + p + 1) * 2 ≤ y * (y + 1) := hmul.trans hstep
    have hle : x * (x + 1) / 2 + p + 1 ≤ y * (y + 1) / 2 :=
      (Nat.le_div_iff_mul_le zero_lt_two).mpr hle2
    omega
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exact absurd heq (hlt_absurd h1 h2 hlt).ne
  · rfl
  · exact absurd heq.symm (hlt_absurd h2 h1 hgt).ne

private lemma symTriIndex_upper_inj (Mbar : ℕ) :
    Function.Injective fun ij : TauCeti.upperTriangle Mbar ↦
      (⟨symTriIndex ij.1.1.val ij.1.2.val,
        symTriIndex_le ij.1.1.val ij.1.2.val ij.1.1.isLt ij.1.2.isLt⟩ :
        Fin (Mbar * (Mbar + 1) / 2)) := by
  rintro ⟨⟨i₁, j₁⟩, hij₁⟩ ⟨⟨i₂, j₂⟩, hij₂⟩ h
  have hval : symTriIndex i₁.val j₁.val = symTriIndex i₂.val j₂.val := congrArg Fin.val h
  have h1 : symTriIndex i₁.val j₁.val = j₁.val * (j₁.val + 1) / 2 + i₁.val := by
    rw [symTriIndex_def]
    split_ifs with hji
    · obtain rfl : i₁ = j₁ := le_antisymm hij₁ hji
      rfl
    · rfl
  have h2 : symTriIndex i₂.val j₂.val = j₂.val * (j₂.val + 1) / 2 + i₂.val := by
    rw [symTriIndex_def]
    split_ifs with hji
    · obtain rfl : i₂ = j₂ := le_antisymm hij₂ hji
      rfl
    · rfl
  rw [h1, h2] at hval
  have hj : j₁.val = j₂.val := symTriIndex_strictMono_col hij₁ hij₂ hval
  have hi : i₁.val = i₂.val := by
    rw [hj] at hval
    omega
  exact Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj))

/-- Canonical bijection identifying `TauCeti.upperTriangle Mbar` with the compressed symmetric
parameter index `Fin (Mbar * (Mbar + 1) / 2)`. -/
noncomputable def symTriEquiv (Mbar : ℕ) :
    TauCeti.upperTriangle Mbar ≃ Fin (Mbar * (Mbar + 1) / 2) :=
  Equiv.ofBijective
    (fun ij ↦ ⟨symTriIndex ij.1.1.val ij.1.2.val,
      symTriIndex_le ij.1.1.val ij.1.2.val ij.1.1.isLt ij.1.2.isLt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨symTriIndex_upper_inj Mbar, by rw [TauCeti.card_upperTriangle, Fintype.card_fin]⟩)

@[simp]
theorem symTriEquiv_apply (Mbar : ℕ) (ij : TauCeti.upperTriangle Mbar) :
    symTriEquiv Mbar ij =
      ⟨symTriIndex ij.1.1.val ij.1.2.val,
        symTriIndex_le ij.1.1.val ij.1.2.val ij.1.1.isLt ij.1.2.isLt⟩ := by
  rfl

/-- Each row of the binary duplication matrix `duplicationMatrix Mbar` (`eq:p`) has a unique entry
equal to `1`, and all other entries in that row equal `0`. -/
theorem duplicationMatrix_row_unique (Mbar : ℕ) (r : Fin (Mbar * Mbar)) :
    ∃! k : Fin (Mbar * (Mbar + 1) / 2),
      duplicationMatrix Mbar r k = 1 ∧
        ∀ k' : Fin (Mbar * (Mbar + 1) / 2), k' ≠ k → duplicationMatrix Mbar r k' = 0 := by
  let p := finProdFinEquiv.symm r
  let k₀ : Fin (Mbar * (Mbar + 1) / 2) :=
    ⟨symTriIndex p.1.val p.2.val, symTriIndex_le p.1.val p.2.val p.1.isLt p.2.isLt⟩
  refine ⟨k₀, ⟨?_, ?_⟩, ?_⟩
  · simp only [duplicationMatrix_apply, k₀, p, ↓reduceIte]
  · intro k' hk'
    have hne : k'.val ≠ symTriIndex p.1.val p.2.val := fun hv ↦ hk' (Fin.ext hv)
    simp only [duplicationMatrix_apply, p, hne, ↓reduceIte]
  · rintro k ⟨hk, -⟩
    by_contra hne
    have hval : k.val ≠ symTriIndex p.1.val p.2.val := fun hv ↦ hne (Fin.ext hv)
    simp only [duplicationMatrix_apply, p, hval, ↓reduceIte] at hk
    exact one_ne_zero hk.symm

/-- `reconstructSymmBlock Mbar ω` coincides with `Matrix.symmMat (ω ∘ symTriEquiv Mbar)`. -/
theorem reconstructSymmBlock_eq_symmMat (Mbar : ℕ) (ω : Fin (Mbar * (Mbar + 1) / 2) → ℂ) :
    reconstructSymmBlock Mbar ω = PaperLib.Matrix.symmMat (ω ∘ symTriEquiv Mbar) := by
  ext i j
  rw [reconstructSymmBlock_apply, PaperLib.Matrix.symmMat_apply]
  split_ifs with h
  · simp [symTriEquiv_apply]
  · simp only [Function.comp_apply, symTriEquiv_apply]
    congr 1
    exact Fin.ext (symTriIndex_symm i.val j.val)

/-- Vectorization of `reconstructSymmBlock Mbar ω` equals `Matrix.duplicationLinearMap ℂ Mbar`
applied to `ω ∘ symTriEquiv Mbar`. -/
theorem vec_reconstructSymmBlock_eq_duplicationLinearMap (Mbar : ℕ)
    (ω : Fin (Mbar * (Mbar + 1) / 2) → ℂ) :
    (reconstructSymmBlock Mbar ω).vec =
      PaperLib.Matrix.duplicationLinearMap ℂ Mbar (ω ∘ symTriEquiv Mbar) := by
  rw [reconstructSymmBlock_eq_symmMat, PaperLib.Matrix.duplicationLinearMap_apply]

/-- Constant-modulus equivalence: the symmetric reconstructed blocks have constant modulus `δ`
if and only if every compressed vector entry `ω g k` has modulus `δ`. -/
theorem isConstModulusBlocks_reconstruct_iff {G Mbar : ℕ} (δ : ℝ)
    (ω : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℂ) :
    IsConstModulusBlocks δ (fun g ↦ reconstructSymmBlock Mbar (ω g)) ↔
      ∀ (g : Fin G) (k : Fin (Mbar * (Mbar + 1) / 2)), ‖ω g k‖ = δ := by
  rw [isConstModulusBlocks_iff]
  constructor
  · intro h g k
    let ij := (symTriEquiv Mbar).symm k
    have htri : symTriEquiv Mbar ij = k := Equiv.apply_symm_apply (symTriEquiv Mbar) k
    have hidx : (⟨symTriIndex ij.1.1.val ij.1.2.val,
        symTriIndex_le ij.1.1.val ij.1.2.val ij.1.1.isLt ij.1.2.isLt⟩ :
        Fin (Mbar * (Mbar + 1) / 2)) = k := by
      simpa only [symTriEquiv_apply] using htri
    simpa only [reconstructSymmBlock_apply, hidx] using h g ij.1.1 ij.1.2
  · intro h g m n
    rw [reconstructSymmBlock_apply]
    exact h g _

private lemma vec_reconstructSymmBlock_comp_finProdFinEquiv (Mbar : ℕ)
    (ω : Fin (Mbar * (Mbar + 1) / 2) → ℂ) :
    (Matrix.vec (reconstructSymmBlock Mbar ω)) ∘ finProdFinEquiv.symm =
      duplicationMatrix Mbar *ᵥ ω := by
  funext r
  simp only [Function.comp_apply, Matrix.vec]
  have h1 : (reconstructSymmBlock Mbar ω) (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1 =
      (duplicationMatrix Mbar *ᵥ ω) (finProdFinEquiv ((finProdFinEquiv.symm r).1,
        (finProdFinEquiv.symm r).2)) := by
    rw [reconstructSymmBlock_def, unvecFin_apply]
  simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using h1

/-- Surrogate objective equivalence (`eq:p2` = `eq:p3`): for reconstructed symmetric blocks
`reconstructSymmBlock Mbar (ω g)`, `a + b ⬝ᵥ (bdRisImpedance blocks *ᵥ c)` equals
`a + ∑ g, iterEP z_RI Z_II Z_I z_IT g ⬝ᵥ ω g`. -/
theorem surrogate_eq_iterEP {G Mbar : ℕ} (a : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ) (z_IT : Fin (G * Mbar) → ℂ)
    (ω : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℂ) :
    a + iterVecB z_RI Z_II Z_I ⬝ᵥ
        (bdRisImpedance (fun g ↦ reconstructSymmBlock Mbar (ω g)) *ᵥ iterVecC Z_II Z_I z_IT) =
      a + ∑ g : Fin G, iterEP z_RI Z_II Z_I z_IT g ⬝ᵥ ω g := by
  rw [dotProduct_bdRisImpedance_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [vec_reconstructSymmBlock_comp_finProdFinEquiv, Matrix.dotProduct_mulVec, iterEP_def]

end DuplicationVectorization

/-! ### 5. Triangle-Inequality Optimality & Closed-Form Solution (`eq:omega`) -/

section Optimality

/-- Complex triangle-inequality upper bound on `‖a + ∑ g, eP g ⬝ᵥ ω g‖` under `‖ω g i‖ = δ`. -/
theorem surrogate_norm_le {G : ℕ} {K : Type*} [Fintype K] {δ : ℝ} (a : ℂ)
    (eP ω : Fin G → K → ℂ) (hω : ∀ g i, ‖ω g i‖ = δ) :
    ‖a + ∑ g : Fin G, eP g ⬝ᵥ ω g‖ ≤ ‖a‖ + δ * ∑ g : Fin G, ∑ i : K, ‖eP g i‖ := by
  calc
    ‖a + ∑ g : Fin G, eP g ⬝ᵥ ω g‖
      ≤ ‖a‖ + ‖∑ g : Fin G, eP g ⬝ᵥ ω g‖ := norm_add_le _ _
    _ ≤ ‖a‖ + ∑ g : Fin G, ‖eP g ⬝ᵥ ω g‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ ‖a‖ + ∑ g : Fin G, ∑ i : K, ‖eP g i * ω g i‖ := by
        gcongr with g
        exact norm_sum_le _ _
    _ = ‖a‖ + ∑ g : Fin G, ∑ i : K, δ * ‖eP g i‖ := by
        congr 1
        refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, hω g i, mul_comm]
    _ = ‖a‖ + δ * ∑ g : Fin G, ∑ i : K, ‖eP g i‖ := by
        simp_rw [← Finset.mul_sum]

/-- Collinearity identity for `optOmegaVec`: for all `a, e i : ℂ`,
`e i * optOmegaVec δ a e i = δ * ‖e i‖ * exp(I * arg a)`. -/
theorem mul_optOmegaVec {K : Type*} (δ : ℝ) (a : ℂ) (e : K → ℂ) (i : K) :
    e i * optOmegaVec δ a e i =
      (δ : ℂ) * (‖e i‖ : ℂ) * Complex.exp (Complex.I * ↑(Complex.arg a)) := by
  rw [optOmegaVec_apply]
  by_cases hei : e i = 0
  · simp [hei]
  · conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I (e i)]
    calc
      (‖e i‖ : ℂ) * Complex.exp (↑(Complex.arg (e i)) * Complex.I) *
          ((δ : ℂ) * Complex.exp (Complex.I * ↑(Complex.arg a - Complex.arg (e i))))
        = (δ : ℂ) * (‖e i‖ : ℂ) *
            (Complex.exp (↑(Complex.arg (e i)) * Complex.I) *
              Complex.exp (Complex.I * ↑(Complex.arg a - Complex.arg (e i)))) := by ring
      _ = (δ : ℂ) * (‖e i‖ : ℂ) *
            Complex.exp (↑(Complex.arg (e i)) * Complex.I +
              Complex.I * ↑(Complex.arg a - Complex.arg (e i))) := by
          rw [← Complex.exp_add]
      _ = (δ : ℂ) * (‖e i‖ : ℂ) * Complex.exp (Complex.I * ↑(Complex.arg a)) := by
          congr 2
          push_cast
          ring

/-- Equality in the complex triangle inequality is attained by `optOmegaVec` whenever `0 ≤ δ`. -/
theorem surrogate_norm_optOmegaVec_eq {G : ℕ} {K : Type*} [Fintype K] {δ : ℝ} (hδ : 0 ≤ δ)
    (a : ℂ) (eP : Fin G → K → ℂ) :
    ‖a + ∑ g : Fin G, eP g ⬝ᵥ optOmegaVec δ a (eP g)‖ =
      ‖a‖ + δ * ∑ g : Fin G, ∑ i : K, ‖eP g i‖ := by
  have ha : a = (‖a‖ : ℂ) * Complex.exp (Complex.I * ↑(Complex.arg a)) := by
    have h := Complex.norm_mul_exp_arg_mul_I a
    rw [mul_comm ↑(Complex.arg a) Complex.I] at h
    exact h.symm
  have hsum :
      a + ∑ g : Fin G, eP g ⬝ᵥ optOmegaVec δ a (eP g) =
        ((‖a‖ + δ * ∑ g : Fin G, ∑ i : K, ‖eP g i‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ↑(Complex.arg a)) := by
    have hdot : ∀ g : Fin G,
        eP g ⬝ᵥ optOmegaVec δ a (eP g) =
          ((δ * ∑ i : K, ‖eP g i‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(Complex.arg a)) := by
      intro g
      rw [dotProduct]
      simp_rw [mul_optOmegaVec, ← Finset.sum_mul]
      push_cast
      simp_rw [← Finset.mul_sum]
    simp_rw [hdot, ← Finset.sum_mul]
    conv_lhs => arg 1; rw [ha]
    rw [← add_mul]
    push_cast
    simp_rw [← Finset.mul_sum]
  rw [hsum, norm_mul, Complex.norm_real, Complex.norm_exp]
  have hnonneg : 0 ≤ ‖a‖ + δ * ∑ g : Fin G, ∑ i : K, ‖eP g i‖ :=
    add_nonneg (norm_nonneg a)
      (mul_nonneg hδ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  rw [Real.norm_of_nonneg hnonneg]
  simp

/-- Optimality for `eq:p3`: over all constant-modulus vectors `ω` (`‖ω g i‖ = δ`), `optOmegaVec`
maximizes `‖a + ∑ g, eP g ⬝ᵥ ω g‖ ^ 2`. -/
theorem optOmegaVec_maximizes_eq_p3 {G : ℕ} {K : Type*} [Fintype K] {δ : ℝ} (hδ : 0 ≤ δ)
    (a : ℂ) (eP ω : Fin G → K → ℂ) (hω : ∀ g i, ‖ω g i‖ = δ) :
    ‖a + ∑ g : Fin G, eP g ⬝ᵥ ω g‖ ^ 2 ≤
      ‖a + ∑ g : Fin G, eP g ⬝ᵥ optOmegaVec δ a (eP g)‖ ^ 2 := by
  have hle : ‖a + ∑ g : Fin G, eP g ⬝ᵥ ω g‖ ≤
      ‖a + ∑ g : Fin G, eP g ⬝ᵥ optOmegaVec δ a (eP g)‖ := by
    rw [surrogate_norm_optOmegaVec_eq hδ]
    exact surrogate_norm_le a eP ω hω
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Specialization of `optOmegaVec_maximizes_eq_p3` to `iterCoeffA` and `iterEP` (`eq:p3`). -/
theorem optOmegaVec_maximizes_iterEP_eq_p3 {G Mbar : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (z_RT : ℂ)
    (z_RI : Fin (G * Mbar) → ℂ) (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (ω : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℂ)
    (hω : ∀ g k, ‖ω g k‖ = δ) :
    ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT + ∑ g : Fin G, iterEP z_RI Z_II Z_I z_IT g ⬝ᵥ ω g‖ ^ 2 ≤
      ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT +
        ∑ g : Fin G, iterEP z_RI Z_II Z_I z_IT g ⬝ᵥ
          optOmegaVec δ (iterCoeffA z_RT z_RI Z_II Z_I z_IT)
            (iterEP z_RI Z_II Z_I z_IT g)‖ ^ 2 :=
  optOmegaVec_maximizes_eq_p3 hδ _ _ ω hω

private lemma reconstructSymmBlock_extract_eq {Mbar : ℕ} (B : Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (hB : Bᵀ = B) :
    reconstructSymmBlock Mbar
      (fun k ↦ B ((symTriEquiv Mbar).symm k).1.1 ((symTriEquiv Mbar).symm k).1.2) = B := by
  ext m n
  rw [reconstructSymmBlock_apply]
  rcases le_total m n with hmn | hnm
  · let ij : TauCeti.upperTriangle Mbar := ⟨(m, n), hmn⟩
    have hidx : (⟨symTriIndex m.val n.val, symTriIndex_le m.val n.val m.isLt n.isLt⟩ :
        Fin (Mbar * (Mbar + 1) / 2)) = symTriEquiv Mbar ij := rfl
    rw [hidx, Equiv.symm_apply_apply]
  · let ji : TauCeti.upperTriangle Mbar := ⟨(n, m), hnm⟩
    have hidx : (⟨symTriIndex m.val n.val, symTriIndex_le m.val n.val m.isLt n.isLt⟩ :
        Fin (Mbar * (Mbar + 1) / 2)) = symTriEquiv Mbar ji :=
      Fin.ext (symTriIndex_symm m.val n.val)
    rw [hidx, Equiv.symm_apply_apply]
    exact congrFun₂ hB m n

/-- Optimality for `eq:p2`: over all block families `blocks` satisfying symmetry
`(blocks g)ᵀ = blocks g` and constant modulus `IsConstModulusBlocks δ blocks` (`0 ≤ δ`),
`optOmegaMatrix` maximizes `‖a + b ⬝ᵥ (bdRisImpedance blocks *ᵥ c)‖ ^ 2`. -/
theorem optOmegaMatrix_maximizes_eq_p2 {G Mbar : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (z_RT : ℂ)
    (z_RI : Fin (G * Mbar) → ℂ) (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) {blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ}
    (hsym : ∀ g, (blocks g)ᵀ = blocks g) (hmod : IsConstModulusBlocks δ blocks) :
    ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT +
        iterVecB z_RI Z_II Z_I ⬝ᵥ (bdRisImpedance blocks *ᵥ iterVecC Z_II Z_I z_IT)‖ ^ 2 ≤
      ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT +
        iterVecB z_RI Z_II Z_I ⬝ᵥ
          (optOmegaMatrix G Mbar z_RT z_RI Z_II Z_I z_IT δ *ᵥ iterVecC Z_II Z_I z_IT)‖ ^ 2 := by
  let ω : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℂ :=
    fun g k ↦ blocks g ((symTriEquiv Mbar).symm k).1.1 ((symTriEquiv Mbar).symm k).1.2
  have hblocks : blocks = fun g ↦ reconstructSymmBlock Mbar (ω g) := by
    funext g
    exact (reconstructSymmBlock_extract_eq (blocks g) (hsym g)).symm
  have hω : ∀ g k, ‖ω g k‖ = δ := fun g k ↦ isConstModulusBlocks_iff δ |>.mp hmod g _ _
  rw [hblocks, surrogate_eq_iterEP, optOmegaMatrix_def, surrogate_eq_iterEP]
  exact optOmegaVec_maximizes_iterEP_eq_p3 hδ z_RT z_RI Z_II Z_I z_IT ω hω

end Optimality

end Papers.arxiv_2310_02708
