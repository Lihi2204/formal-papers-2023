/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MMatrixSchur
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2312_05470.RateConstantMatrix
public import Papers.arxiv_2312_05470.WeightedNorms
public import Papers.arxiv_2312_05470.WeightedSpace
public import Papers.arxiv_2312_05470.WeightedSpectrum
public import TauCeti.Analysis.Convex.StdSimplex

/-!
# Contraction Matrices of Types A and B, Spectral Bounds, and Woodbury Complement

Formalizes the RCMC contraction matrices `V` of Types A and B (`main.tex` §3.1–§3.3 and §4.3):
`RCMCType`, `rcmcOmega`, `rcmcM`, `rcmcVTT`, `rcmcFromVTT`, `rcmcMatrix` (`def:V`, `def:VTT`,
`def:M`, `def:omega`); `(V1)`–`(V4)` characterizations (`prop:V-v1-v3`, `prop:V-v0-v2`) and
simplex preservation (`prop:Vp-in-Delta`); Loewner/spectral bounds (`lem:order-M-V_TT`,
`lem:order-M-V_TT-rephrase`, `prop:v-positive-semi-definite`) and Type B `π`-orthogonal projection;
and Type B Woodbury complement `I_n - V_B = Ψ^* N⁻¹ Ψ` (`eq:In-V`) with a `Fin 3` witness.
Note: `main.tex:573, 908` write `-K_{SS}⁻¹ K_{TS}` / `N⁻¹ K_{SS}⁻¹ K_{TS}` for the `(S, T)` block
`-K_{SS}⁻¹ K_{ST}` / `N⁻¹ K_{SS}⁻¹ K_{ST}`.
-/

public section
noncomputable section
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2312_05470

/-- Submatrix `K_{IJ}` of `K : Matrix ι ι R` indexed by `I, J : Finset ι`. -/
abbrev subblock {ι R : Type*} (K : Matrix ι ι R) (I J : Finset ι) : Matrix I J R :=
  K.submatrix (Subtype.val : I → ι) (Subtype.val : J → ι)
/-- Scoped notation `K⟦I, J⟧` for the submatrix `subblock K I J`. -/
scoped notation:max K "⟦" I ", " J "⟧" => subblock K I J
private lemma submatrix_id_mul {ι α β γ : Type*} [Fintype α] (P : Matrix ι α ℝ) (M : Matrix α β ℝ)
    (f : γ → ι) : (P * M).submatrix f id = P.submatrix f id * M := rfl
/-- Selector for the two RCMC contraction matrix variants (`main.tex:368-381`). -/
inductive RCMCType | typeA | typeB deriving DecidableEq, Repr
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mul_eq_submatrix_add {α β : Type*} (S : Finset ι) (P : Matrix α ι ℝ)
    (Q : Matrix ι β ℝ) : P * Q = P.submatrix id (Subtype.val : S → ι) *
      Q.submatrix (Subtype.val : S → ι) id + P.submatrix id (Subtype.val : (Sᶜ : Finset ι) → ι) *
      Q.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) id := by
  ext r c; simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.submatrix_apply, id_eq]
  rw [← Equiv.sum_comp (Matrix.finsetComplEquiv S), Fintype.sum_sum_type]; rfl
private lemma mulVec_eq_submatrix_add {α : Type*} (S : Finset ι) (P : Matrix α ι ℝ) (p : ι → ℝ) :
    P *ᵥ p = P.submatrix id (Subtype.val : S → ι) *ᵥ (p ·.1) +
      P.submatrix id (Subtype.val : (Sᶜ : Finset ι) → ι) *ᵥ (p ·.1) := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.submatrix_apply, id_eq]
  rw [← Equiv.sum_comp (Matrix.finsetComplEquiv S), Fintype.sum_sum_type]; rfl
private lemma vecMul_eq_submatrix_add {β : Type*} (S : Finset ι) (v : ι → ℝ) (Q : Matrix ι β ℝ) :
    v ᵥ* Q = (v ·.1) ᵥ* Q.submatrix (Subtype.val : S → ι) id +
      (v ·.1) ᵥ* Q.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) id := by
  ext j; simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Matrix.submatrix_apply, id_eq]
  rw [← Equiv.sum_comp (Matrix.finsetComplEquiv S), Fintype.sum_sum_type]; rfl
private lemma submatrix_mul_finsetComplEquiv {α : Type*} [Fintype α] (S : Finset ι)
    (P : Matrix ι α ℝ) (Q : Matrix α ι ℝ) :
    (P * Q).submatrix (Matrix.finsetComplEquiv S) (Matrix.finsetComplEquiv S) = Matrix.fromBlocks
      (P.submatrix (Subtype.val : S → ι) id * Q.submatrix id (Subtype.val : S → ι))
      (P.submatrix (Subtype.val : S → ι) id * Q.submatrix id (Subtype.val : (Sᶜ : Finset ι) → ι))
      (P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) id * Q.submatrix id (Subtype.val : S → ι))
      (P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) id *
        Q.submatrix id (Subtype.val : (Sᶜ : Finset ι) → ι)) := by ext (r | r) (c | c) <;> rfl
private lemma piAdjoint_inv_mul_subblock {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) :
    piAdjoint (π ∘ Subtype.val) (π ∘ Subtype.val) (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) =
      K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹ := by
  have hπS : ∀ i : S, (π ∘ Subtype.val) i ≠ 0 := fun i ↦ hπ i.1
  dsimp only [subblock]; rw [piAdjoint_mul (π ∘ Subtype.val) hπS (π ∘ Subtype.val),
    piAdjoint_submatrix_eq_of_isPiSelfAdjoint hπ hsa Subtype.val Subtype.val,
    piAdjoint_inv hπS hπS, (isPiSelfAdjoint_iff_piAdjoint hπS _).mp (hsa.submatrix Subtype.val)]
private lemma subblocks_isEntrywiseNonneg {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) :
    K⟦S, Sᶜ⟧.IsEntrywiseNonneg ∧ K⟦Sᶜ, S⟧.IsEntrywiseNonneg ∧ (-K⟦S, S⟧⁻¹).IsEntrywiseNonneg :=
  ⟨Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ hK.isMetzler.offDiag fun h ↦
      Finset.mem_compl.mp j.2 (h ▸ i.2),
    Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ hK.isMetzler.offDiag fun h ↦
      Finset.mem_compl.mp i.2 (h ▸ j.2),
    Matrix.isEntrywiseNonneg_iff.mpr fun r c ↦ neg_nonneg.mpr
      (hK.submatrix_inv_nonpos_of_isUnit Subtype.val_injective hS r c)⟩

/-! ### 1. Core Block Matrices (`§3.1`, `def:V`, `def:VTT`, `def:M`, `def:omega`) -/
/-- Auxiliary contraction operator `Ω = [-K_{TS} K_{SS}⁻¹ | I_T] ∈ ℝ^{T × ι}` (`def:omega`). -/
def rcmcOmega (K : Matrix ι ι ℝ) (S : Finset ι) : Matrix (Sᶜ : Finset ι) ι ℝ := Matrix.of fun i j ↦
  if hj : j ∈ S then -(K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) i ⟨j, hj⟩ else if i.1 = j then 1 else 0
theorem rcmcOmega_def (K : Matrix ι ι ℝ) (S : Finset ι) : rcmcOmega K S = Matrix.of fun i j ↦
    if hj : j ∈ S then -(K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) i ⟨j, hj⟩ else if i.1 = j then 1 else 0 := by rfl
@[simp, grind =] theorem rcmcOmega_apply (K : Matrix ι ι ℝ) (S : Finset ι) (i : (Sᶜ : Finset ι))
    (j : ι) : rcmcOmega K S i j =
      if hj : j ∈ S then -(K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) i ⟨j, hj⟩ else if i.1 = j then 1 else 0 := by rfl
@[simp, grind =] theorem rcmcOmega_submatrix_inl (K : Matrix ι ι ℝ) (S : Finset ι) :
    (rcmcOmega K S).submatrix id (Subtype.val : S → ι) = -(K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) :=
  Matrix.ext fun i j ↦ by simp [j.2]
@[simp, grind =] theorem rcmcOmega_submatrix_inr (K : Matrix ι ι ℝ) (S : Finset ι) :
    (rcmcOmega K S).submatrix id (Subtype.val : (Sᶜ : Finset ι) → ι) = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [Finset.mem_compl.mp i.2]
  · simp [Finset.mem_compl.mp j.2, hij, show i.1 ≠ j.1 from fun h ↦ hij (Subtype.ext h)]
theorem rcmcOmega_mulVec (K : Matrix ι ι ℝ) (S : Finset ι) (p : ι → ℝ) : rcmcOmega K S *ᵥ p =
    -((K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) *ᵥ (fun j : S ↦ p j.1)) + (fun i : (Sᶜ : Finset ι) ↦ p i.1) := by
  rw [mulVec_eq_submatrix_add S, rcmcOmega_submatrix_inl, rcmcOmega_submatrix_inr,
    Matrix.neg_mulVec, Matrix.one_mulVec]
/-- Block structure of `Ω^*` (`main.tex:573` writes `-K_{SS}⁻¹ K_{TS}` for `-K_{SS}⁻¹ K_{ST}`). -/
theorem piAdjoint_rcmcOmega {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) :
    (piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S)).submatrix (Subtype.val : S → ι) id =
        -(K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) ∧
      (piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S)).submatrix
        (Subtype.val : (Sᶜ : Finset ι) → ι) id = 1 := by
  have hπS : ∀ j : S, (π ∘ Subtype.val) j ≠ 0 := (hπ ·.1)
  have hπT : ∀ i : (Sᶜ : Finset ι), (π ∘ Subtype.val) i ≠ 0 := (hπ ·.1)
  refine ⟨?_, by rw [piAdjoint_submatrix, Function.comp_id, rcmcOmega_submatrix_inr,
    piAdjoint_one hπT]⟩
  rw [piAdjoint_submatrix, Function.comp_id, rcmcOmega_submatrix_inl,
    show piAdjoint (π ∘ Subtype.val) (π ∘ Subtype.val) (-(K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹)) =
      -piAdjoint (π ∘ Subtype.val) (π ∘ Subtype.val) (K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) by
      ext r c; simp [piAdjoint_apply],
    ← piAdjoint_inv_mul_subblock hπ hsa S, piAdjoint_piAdjoint hπS hπT]
/-- Slow-block matrix `M = I_T + K_{TS} K_{SS}⁻² K_{ST} ∈ ℝ^{T × T}` (`def:M`, `main.tex:385`). -/
def rcmcM (K : Matrix ι ι ℝ) (S : Finset ι) : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ :=
  1 + K⟦Sᶜ, S⟧ * (K⟦S, S⟧⁻¹ * K⟦S, S⟧⁻¹) * K⟦S, Sᶜ⟧
theorem rcmcM_def (K : Matrix ι ι ℝ) (S : Finset ι) :
    rcmcM K S = 1 + K⟦Sᶜ, S⟧ * (K⟦S, S⟧⁻¹ * K⟦S, S⟧⁻¹) * K⟦S, Sᶜ⟧ := by rfl
theorem rcmcM_eq_rcmcOmega_mul_piAdjoint {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) :
    rcmcM K S = rcmcOmega K S * piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S) := by
  obtain ⟨hadjS, hadjT⟩ := piAdjoint_rcmcOmega hπ hsa S
  rw [mul_eq_submatrix_add S, rcmcOmega_submatrix_inl, rcmcOmega_submatrix_inr, hadjS, hadjT,
    rcmcM_def, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul, add_comm]
  simp only [Matrix.mul_assoc]
private lemma rcmcM_sub_one_isEntrywiseNonneg {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) :
    (rcmcM K S - 1).IsEntrywiseNonneg := by
  obtain ⟨hST, hTS, hinv⟩ := subblocks_isEntrywiseNonneg hK hS
  have hsq : (K⟦S, S⟧⁻¹ * K⟦S, S⟧⁻¹).IsEntrywiseNonneg := by
    simpa [Matrix.neg_mul, Matrix.mul_neg] using hinv.mul hinv
  rw [rcmcM_def, add_sub_cancel_left]; exact (hTS.mul hsq).mul hST
theorem rcmcM_isEntrywiseNonneg {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) : (rcmcM K S).IsEntrywiseNonneg := by
  simpa using Matrix.isEntrywiseNonneg_one.add (rcmcM_sub_one_isEntrywiseNonneg hK hS)
theorem one_piLoewnerLe_rcmcM {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) : piLoewnerLe (π ∘ Subtype.val) 1 (rcmcM K S) := by
  rw [piLoewnerLe_def, rcmcM_def, add_sub_cancel_left,
    show K⟦Sᶜ, S⟧ * (K⟦S, S⟧⁻¹ * K⟦S, S⟧⁻¹) * K⟦S, Sᶜ⟧ = piAdjoint (π ∘ Subtype.val)
      (π ∘ Subtype.val) (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) * (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) by
      rw [piAdjoint_inv_mul_subblock (fun i ↦ (hπ i).ne') hsa S]; simp only [Matrix.mul_assoc]]
  exact isPiPosSemidef_piAdjoint_mul_self (fun i : S ↦ hπ i.1) (fun j : (Sᶜ : Finset ι) ↦ hπ j.1) _
theorem rcmcM_isPiSelfAdjoint {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) : IsPiSelfAdjoint (π ∘ Subtype.val) (rcmcM K S) := by
  simpa using ((piLoewnerLe_def _ _ _).mp (one_piLoewnerLe_rcmcM hπ hsa S)).isPiSelfAdjoint.add
    (IsPiSelfAdjoint.one (π ∘ Subtype.val))
theorem rcmcM_isPiPosDef {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) : IsPiPosDef (π ∘ Subtype.val) (rcmcM K S) := by
  simpa using (IsPiPosDef.one (π := π ∘ Subtype.val) (hπ ·.1)).add_isPiPosSemidef
    ((piLoewnerLe_def _ _ _).mp (one_piLoewnerLe_rcmcM hπ hsa S))
theorem rcmcM_isUnit {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) : IsUnit (rcmcM K S) :=
  (rcmcM_isPiPosDef hπ hsa S).isUnit (hπ ·.1)
theorem colSum_rcmcM_ge_one {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) (j : (Sᶜ : Finset ι)) :
    1 ≤ ∑ i : (Sᶜ : Finset ι), rcmcM K S i j := by
  have h0 : 1 ≤ rcmcM K S j j := by
    simpa [Matrix.one_apply_eq] using (rcmcM_sub_one_isEntrywiseNonneg hK hS).apply j j
  exact h0.trans (Finset.single_le_sum (fun i _ ↦ (rcmcM_isEntrywiseNonneg hK hS).apply i j)
    (Finset.mem_univ j))
theorem colSum_rcmcM_pos {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) (j : (Sᶜ : Finset ι)) :
    0 < ∑ i : (Sᶜ : Finset ι), rcmcM K S i j := zero_lt_one.trans_le (colSum_rcmcM_ge_one hK hS j)
/-- Slow-block matrix `V_{TT} ∈ ℝ^{T × T}` of Types A and B (`def:VTT`, `main.tex:378-381`). -/
def rcmcVTT (ty : RCMCType) (K : Matrix ι ι ℝ) (S : Finset ι) :
    Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ := match ty with
  | .typeA => Matrix.diagonal fun j ↦ (∑ i : (Sᶜ : Finset ι), rcmcM K S i j)⁻¹
  | .typeB => (rcmcM K S)⁻¹
theorem rcmcVTT_def (ty : RCMCType) (K : Matrix ι ι ℝ) (S : Finset ι) :
    rcmcVTT ty K S = match ty with
      | .typeA => Matrix.diagonal fun j ↦ (∑ i : (Sᶜ : Finset ι), rcmcM K S i j)⁻¹
      | .typeB => (rcmcM K S)⁻¹ := by rfl
@[simp, grind =] theorem rcmcVTT_typeA (K : Matrix ι ι ℝ) (S : Finset ι) :
    rcmcVTT .typeA K S = Matrix.diagonal fun j ↦ (∑ i : (Sᶜ : Finset ι), rcmcM K S i j)⁻¹ := by rfl
@[simp, grind =] theorem rcmcVTT_typeB (K : Matrix ι ι ℝ) (S : Finset ι) :
    rcmcVTT .typeB K S = (rcmcM K S)⁻¹ := by rfl
/-- General block contraction matrix `V` constructed from `V_{TT} ∈ ℝ^{T × T}` (`def:V`). -/
def rcmcFromVTT (K : Matrix ι ι ℝ) (S : Finset ι)
    (VTT : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) : Matrix ι ι ℝ :=
  (Matrix.fromBlocks (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ * VTT * K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹)
    (-(K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ * VTT)) (-(VTT * K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹)) VTT).submatrix
    (Matrix.finsetComplEquiv S).symm (Matrix.finsetComplEquiv S).symm
theorem rcmcFromVTT_def (K : Matrix ι ι ℝ) (S : Finset ι)
    (VTT : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) : rcmcFromVTT K S VTT =
      (Matrix.fromBlocks (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ * VTT * K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹)
        (-(K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ * VTT)) (-(VTT * K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹)) VTT).submatrix
        (Matrix.finsetComplEquiv S).symm (Matrix.finsetComplEquiv S).symm := by rfl
@[simp, grind =] theorem rcmcFromVTT_submatrix_finsetComplEquiv (K : Matrix ι ι ℝ) (S : Finset ι)
    (VTT : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) :
    (rcmcFromVTT K S VTT).submatrix (Matrix.finsetComplEquiv S) (Matrix.finsetComplEquiv S) =
      Matrix.fromBlocks (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ * VTT * K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹)
        (-(K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ * VTT)) (-(VTT * K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹)) VTT := by
  rw [rcmcFromVTT_def, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
@[simp, grind =] theorem rcmcFromVTT_submatrix_compl (K : Matrix ι ι ℝ) (S : Finset ι)
    (VTT : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) : (rcmcFromVTT K S VTT)⟦Sᶜ, Sᶜ⟧ = VTT := by
  ext i j
  simpa using congrFun (congrFun (rcmcFromVTT_submatrix_finsetComplEquiv K S VTT) (Sum.inr i))
    (Sum.inr j)
theorem rcmcFromVTT_eq_piAdjoint_rcmcOmega_mul {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπ : ∀ i, π i ≠ 0) (hsa : IsPiSelfAdjoint π K) (S : Finset ι)
    (VTT : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) : rcmcFromVTT K S VTT =
      piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S) * VTT * rcmcOmega K S := by
  obtain ⟨hadjS, hadjT⟩ := piAdjoint_rcmcOmega hπ hsa S; let e := Matrix.finsetComplEquiv S
  suffices h : (piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S) * VTT * rcmcOmega K S).submatrix e e =
      (rcmcFromVTT K S VTT).submatrix e e by
    simpa [Matrix.submatrix_submatrix, Equiv.comp_symm_eq] using
      (congrArg (fun M ↦ M.submatrix e.symm e.symm) h).symm
  rw [rcmcFromVTT_submatrix_finsetComplEquiv, submatrix_mul_finsetComplEquiv]
  simp only [submatrix_id_mul, hadjS, hadjT, rcmcOmega_submatrix_inl, rcmcOmega_submatrix_inr,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
/-- The RCMC contraction matrix `V` of Type A or Type B (`def:V`, `def:VTT`, `main.tex:371-381`). -/
def rcmcMatrix (ty : RCMCType) (K : Matrix ι ι ℝ) (S : Finset ι) : Matrix ι ι ℝ :=
  rcmcFromVTT K S (rcmcVTT ty K S)
theorem rcmcMatrix_def (ty : RCMCType) (K : Matrix ι ι ℝ) (S : Finset ι) :
    rcmcMatrix ty K S = rcmcFromVTT K S (rcmcVTT ty K S) := by rfl
theorem rcmcMatrix_eq_piAdjoint_rcmcOmega_mul {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπ : ∀ i, π i ≠ 0) (hsa : IsPiSelfAdjoint π K) (ty : RCMCType) (S : Finset ι) :
    rcmcMatrix ty K S =
      piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S) * rcmcVTT ty K S * rcmcOmega K S :=
  rcmcFromVTT_eq_piAdjoint_rcmcOmega_mul hπ hsa S (rcmcVTT ty K S)

/-! ### 2. Characterization of `(V1)`–`(V4)` (`§3.2`, `prop:V-v1-v3`, `prop:V-v0-v2`) -/

private lemma eq_piAdjoint_rcmcOmega_mulVec_of_mem_qssaSubspace {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {y : ι → ℝ}
    (hy : y ∈ qssaSubspace K S) :
    piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S) *ᵥ (fun j : (Sᶜ : Finset ι) ↦ y j.1) = y := by
  have hyS := (mem_qssaSubspace_iff_submatrix_eq hS y).mp hy
  obtain ⟨hadjS, hadjT⟩ := piAdjoint_rcmcOmega hK.pi_ne_zero hK.isPiSelfAdjoint S
  ext i; by_cases hi : i ∈ S
  · change ((piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S)).submatrix (Subtype.val : S → ι) id *ᵥ
      fun j ↦ y j.1) ⟨i, hi⟩ = (fun r : S ↦ y r.1) ⟨i, hi⟩
    rw [hadjS, hyS, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  · change ((piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S)).submatrix
      (Subtype.val : (Sᶜ : Finset ι) → ι) id *ᵥ fun j ↦ y j.1) ⟨i, Finset.mem_compl.mpr hi⟩ = _
    rw [hadjT, Matrix.one_mulVec]
/-- **`prop:V-v1-v3` (`main.tex:431-462`)**: `V` satisfies `(V3)` and `(V4)` iff
`V = rcmcFromVTT K S VTT` for some `π_T`-self-adjoint `VTT`. -/
theorem prop_V_v3_v4 {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) (V : Matrix ι ι ℝ) :
    (IsPiSelfAdjoint π V ∧ ∀ p : ι → ℝ, V *ᵥ p ∈ qssaSubspace K S) ↔
      ∃ VTT : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ,
        IsPiSelfAdjoint (π ∘ Subtype.val) VTT ∧ V = rcmcFromVTT K S VTT := by
  let Adj := piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S)
  have hπT : ∀ j : (Sᶜ : Finset ι), (π ∘ Subtype.val) j ≠ 0 := fun j ↦ hK.pi_ne_zero j.1
  constructor
  · rintro ⟨hV3, hV4⟩
    have hcol (M : Matrix ι ι ℝ) (j : ι) : M *ᵥ Pi.single j 1 = M.col j :=
      funext fun i ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hV_left : V = Adj * V.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) id := by
      ext i j; have hm := congrFun (eq_piAdjoint_rcmcOmega_mulVec_of_mem_qssaSubspace hK hS
        (hV4 (Pi.single j 1))) i
      change (Adj *ᵥ (V.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) id *ᵥ Pi.single j 1)) i =
        (V *ᵥ Pi.single j 1) i at hm; rw [Matrix.mulVec_mulVec, hcol, hcol] at hm; exact hm.symm
    have hV_right : V = V.submatrix id (Subtype.val : (Sᶜ : Finset ι) → ι) * rcmcOmega K S := by
      have hadj := congrArg (piAdjoint π π) hV_left
      have hsub := piAdjoint_submatrix_eq_of_isPiSelfAdjoint hK.pi_ne_zero hV3
        (Subtype.val : (Sᶜ : Finset ι) → ι) id; rw [Function.comp_id] at hsub
      rwa [(isPiSelfAdjoint_iff_piAdjoint hK.pi_ne_zero V).mp hV3,
        piAdjoint_mul π hπT π, hsub, piAdjoint_piAdjoint hπT hK.pi_ne_zero] at hadj
    have hVT : V.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) id = V⟦Sᶜ, Sᶜ⟧ * rcmcOmega K S :=
      congrArg (fun M : Matrix ι ι ℝ ↦ M.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) id) hV_right
    refine ⟨V⟦Sᶜ, Sᶜ⟧, hV3.submatrix Subtype.val, ?_⟩
    rw [rcmcFromVTT_eq_piAdjoint_rcmcOmega_mul hK.pi_ne_zero hK.isPiSelfAdjoint S,
      Matrix.mul_assoc, ← hVT, ← hV_left]
  · rintro ⟨VTT, hVTT, rfl⟩
    rw [rcmcFromVTT_eq_piAdjoint_rcmcOmega_mul hK.pi_ne_zero hK.isPiSelfAdjoint S VTT]
    obtain ⟨hadjS, hadjT⟩ := piAdjoint_rcmcOmega hK.pi_ne_zero hK.isPiSelfAdjoint S
    refine ⟨hVTT.piAdjoint_mul_mul hπT hK.pi_ne_zero (rcmcOmega K S), fun p ↦ ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      mem_qssaSubspace_iff_submatrix_eq hS]; let w := VTT *ᵥ (rcmcOmega K S *ᵥ p)
    change Adj.submatrix (Subtype.val : S → ι) id *ᵥ w =
      -(K⟦S, S⟧⁻¹ *ᵥ (K⟦S, Sᶜ⟧ *ᵥ (Adj.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) id *ᵥ w)))
    rw [hadjS, hadjT, Matrix.one_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
/-- Fast-slow column-sum identity `-1_Tᵀ K_{TS} K_{SS}⁻¹ = 1_Sᵀ` (`eq:ones_S-and-T`). -/
theorem vecMul_one_neg_mul_inv_submatrix {K : Matrix ι ι ℝ}
    (hcol : ∀ j : ι, ∑ i : ι, K i j = 0) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) :
    -((fun _ : (Sᶜ : Finset ι) ↦ (1 : ℝ)) ᵥ* (K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹)) = fun _ : S ↦ (1 : ℝ) := by
  have hdet : IsUnit K⟦S, S⟧.det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hsum : (fun _ : S ↦ (1 : ℝ)) ᵥ* K⟦S, S⟧ + (fun _ : (Sᶜ : Finset ι) ↦ (1 : ℝ)) ᵥ* K⟦Sᶜ, S⟧ =
      0 := by ext j; simp only [Pi.add_apply, Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply]
              rw [← hcol j.1, ← Equiv.sum_comp (Matrix.finsetComplEquiv S), Fintype.sum_sum_type]
              rfl
  have hmul := congrArg (· ᵥ* K⟦S, S⟧⁻¹) hsum
  rw [Matrix.add_vecMul, Matrix.zero_vecMul, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one, Matrix.vecMul_vecMul] at hmul
  exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_right hmul)
/-- **`prop:V-v0-v2` (`main.tex:468-499`)**: `(V1)` `V ≥ O ↔ VTT ≥ O` and
`(V2)` `(∀ j, ∑ i, V i j = 1) ↔ ∀ j : Sᶜ, ∑ i : Sᶜ, (rcmcM K S * VTT) i j = 1`. -/
theorem prop_V_v1_v2 {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) (VTT : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) :
    ((rcmcFromVTT K S VTT).IsEntrywiseNonneg ↔ VTT.IsEntrywiseNonneg) ∧
      ((∀ j : ι, ∑ i : ι, rcmcFromVTT K S VTT i j = 1) ↔
        ∀ j : (Sᶜ : Finset ι), ∑ i : (Sᶜ : Finset ι), (rcmcM K S * VTT) i j = 1) := by
  constructor
  · refine ⟨fun h ↦ Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ by
        rw [← rcmcFromVTT_submatrix_compl K S VTT]; exact h.apply i.1 j.1, fun hVTT ↦ ?_⟩
    obtain ⟨hST, hTS, hinv⟩ := subblocks_isEntrywiseNonneg hK hS
    have h12 : (-(K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ * VTT)).IsEntrywiseNonneg := by
      simpa [Matrix.neg_mul] using (hinv.mul hST).mul hVTT
    have h21 : (-(VTT * K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹)).IsEntrywiseNonneg := by
      simpa [Matrix.mul_neg] using (hVTT.mul hTS).mul hinv
    have h11 : (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ * VTT * K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹).IsEntrywiseNonneg := by
      simpa [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc] using h12.mul (hTS.mul hinv)
    rw [Matrix.isEntrywiseNonneg_iff]; intro i j; let e := Matrix.finsetComplEquiv S
    have hij : rcmcFromVTT K S VTT i j =
        (rcmcFromVTT K S VTT).submatrix e e (e.symm i) (e.symm j) := by simp [e]
    rw [hij, rcmcFromVTT_submatrix_finsetComplEquiv]
    rcases e.symm i with r | r <;> rcases e.symm j with c | c
    exacts [h11.apply r c, h12.apply r c, h21.apply r c, hVTT.apply r c]
  · obtain ⟨hadjS, hadjT⟩ := piAdjoint_rcmcOmega hK.pi_ne_zero hK.isPiSelfAdjoint S
    let uS : S → ℝ := fun _ ↦ 1; let uT : (Sᶜ : Finset ι) → ℝ := fun _ ↦ 1
    have huS := vecMul_one_neg_mul_inv_submatrix hK.colSum_eq_zero hS
    have h1Adj : (fun _ : ι ↦ (1 : ℝ)) ᵥ* piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S) =
        uT ᵥ* rcmcM K S := by
      rw [vecMul_eq_submatrix_add S, hadjS, hadjT, Matrix.vecMul_neg, Matrix.vecMul_one]
      change -(uS ᵥ* (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧)) + uT = uT ᵥ* rcmcM K S
      rw [show uS = -(uT ᵥ* (K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹)) from huS.symm, rcmcM_def, Matrix.vecMul_add,
        Matrix.vecMul_one, Matrix.neg_vecMul, neg_neg, add_comm, Matrix.vecMul_vecMul]
      simp only [Matrix.mul_assoc]
    have hcol (j : ι) : (∑ i : ι, rcmcFromVTT K S VTT i j) =
        ((uT ᵥ* (rcmcM K S * VTT)) ᵥ* rcmcOmega K S) j := by
      rw [rcmcFromVTT_eq_piAdjoint_rcmcOmega_mul hK.pi_ne_zero hK.isPiSelfAdjoint S VTT,
        show (∑ i : ι, (piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S) * VTT * rcmcOmega K S) i j) =
          ((fun _ : ι ↦ (1 : ℝ)) ᵥ*
            (piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S) * VTT * rcmcOmega K S)) j by
          simp [Matrix.vecMul, dotProduct], Matrix.mul_assoc, ← Matrix.vecMul_vecMul, h1Adj,
        Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.vecMul_vecMul]
    have hOmT (v : (Sᶜ : Finset ι) → ℝ) (c : (Sᶜ : Finset ι)) : (v ᵥ* rcmcOmega K S) c.1 = v c := by
      change (v ᵥ* (rcmcOmega K S).submatrix id (Subtype.val : (Sᶜ : Finset ι) → ι)) c = v c
      rw [rcmcOmega_submatrix_inr, Matrix.vecMul_one]
    have hMV (c : (Sᶜ : Finset ι)) :
        (uT ᵥ* (rcmcM K S * VTT)) c = ∑ i : (Sᶜ : Finset ι), (rcmcM K S * VTT) i c := by
      simp [Matrix.vecMul, dotProduct, uT]
    refine ⟨fun hall c ↦ by
        rw [← hMV, ← hOmT (uT ᵥ* (rcmcM K S * VTT)) c, ← hcol]; exact hall c.1, fun hT j ↦ ?_⟩
    rw [hcol, show uT ᵥ* (rcmcM K S * VTT) = uT from funext fun c ↦ (hMV c).trans (hT c)]
    by_cases hj : j ∈ S
    · change (uT ᵥ* (rcmcOmega K S).submatrix id (Subtype.val : S → ι)) ⟨j, hj⟩ = 1
      rw [rcmcOmega_submatrix_inl, Matrix.vecMul_neg, huS]
    · exact hOmT uT ⟨j, Finset.mem_compl.mpr hj⟩
theorem rcmcVTT_isPiSelfAdjoint {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (ty : RCMCType) (S : Finset ι) :
    IsPiSelfAdjoint (π ∘ Subtype.val) (rcmcVTT ty K S) := by
  cases ty
  · exact IsPiSelfAdjoint.diagonal _ _
  · exact (rcmcM_isPiSelfAdjoint hπ hsa S).inv (fun j : (Sᶜ : Finset ι) ↦ (hπ j.1).ne')
theorem rcmcMatrix_isPiSelfAdjoint {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (ty : RCMCType) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) : IsPiSelfAdjoint π (rcmcMatrix ty K S) :=
  ((prop_V_v3_v4 hK hS _).mpr
    ⟨rcmcVTT ty K S, rcmcVTT_isPiSelfAdjoint hK.pi_pos hK.isPiSelfAdjoint ty S, rfl⟩).1
theorem rcmcMatrix_mulVec_mem_qssaSubspace {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (ty : RCMCType) {S : Finset ι} (hS : IsUnit K⟦S, S⟧)
    (p : ι → ℝ) : rcmcMatrix ty K S *ᵥ p ∈ qssaSubspace K S :=
  ((prop_V_v3_v4 hK hS _).mpr
    ⟨rcmcVTT ty K S, rcmcVTT_isPiSelfAdjoint hK.pi_pos hK.isPiSelfAdjoint ty S, rfl⟩).2 p
theorem colSum_rcmcM_mul_rcmcVTT_eq_one {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (ty : RCMCType) {S : Finset ι} (hS : IsUnit K⟦S, S⟧)
    (j : (Sᶜ : Finset ι)) : ∑ i : (Sᶜ : Finset ι), (rcmcM K S * rcmcVTT ty K S) i j = 1 := by
  cases ty
  · simp only [rcmcVTT_typeA, Matrix.mul_diagonal, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (colSum_rcmcM_pos hK hS j).ne'
  · rw [rcmcVTT_typeB, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (rcmcM_isUnit hK.pi_pos hK.isPiSelfAdjoint S))]
    simp [Matrix.one_apply]
theorem rcmcMatrix_colSum_eq_one {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (ty : RCMCType) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) (j : ι) :
    ∑ i : ι, rcmcMatrix ty K S i j = 1 :=
  ((prop_V_v1_v2 hK hS (rcmcVTT ty K S)).2.mpr (colSum_rcmcM_mul_rcmcVTT_eq_one hK ty hS)) j
theorem rcmcMatrix_mulVec_pi {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (ty : RCMCType) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) : rcmcMatrix ty K S *ᵥ π = π := by
  have hsa := rcmcMatrix_isPiSelfAdjoint hK ty hS; ext i
  have hsum : ∑ j : ι, rcmcMatrix ty K S i j * π j = π i * ∑ j : ι, rcmcMatrix ty K S j i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hsa.apply i j
  simp [Matrix.mulVec, dotProduct, hsum, rcmcMatrix_colSum_eq_one hK ty hS i]
theorem rcmcMatrix_typeA_isEntrywiseNonneg {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) :
    (rcmcMatrix .typeA K S).IsEntrywiseNonneg :=
  (prop_V_v1_v2 hK hS _).1.mpr (Matrix.IsEntrywiseNonneg.diagonal fun j ↦
    inv_nonneg.mpr (colSum_rcmcM_pos hK hS j).le)
/-- **`prop:Vp-in-Delta` (`main.tex:505-508`, `ProbabilityTheory.IsProbDist` form)**. -/
theorem prop_Vp_in_Delta {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {p : ι → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    ProbabilityTheory.IsProbDist (rcmcMatrix .typeA K S *ᵥ p) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨(rcmcMatrix_typeA_isEntrywiseNonneg hK hS).mulVec_nonneg hp.nonneg, ?_⟩
  simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, rcmcMatrix_colSum_eq_one hK .typeA hS, one_mul, hp.sum_eq_one]
/-- **`prop:Vp-in-Delta` (`main.tex:505-508`, `Convexity.StdSimplex` form)**. -/
theorem prop_Vp_mem_stdSimplex {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧)
    {p : ι → ℝ} (hp : p ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ))) :
    rcmcMatrix .typeA K S *ᵥ p ∈
      Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) :=
  ProbabilityTheory.isProbDist_iff_mem_stdSimplex.mp
    (prop_Vp_in_Delta hK hS (ProbabilityTheory.isProbDist_iff_mem_stdSimplex.mpr hp))

/-! ### 3. Spectral & Loewner Bounds and Type B Projection (`§3.3`) -/

theorem rcmcVTT_typeA_inv {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) :
    (rcmcVTT .typeA K S)⁻¹ = Matrix.diagonal fun j ↦ ∑ i : (Sᶜ : Finset ι), rcmcM K S i j := by
  refine Matrix.inv_eq_right_inv ?_; rw [rcmcVTT_typeA, Matrix.diagonal_mul_diagonal,
    show (fun j : (Sᶜ : Finset ι) ↦ (∑ i, rcmcM K S i j)⁻¹ * ∑ i, rcmcM K S i j) = fun _ ↦ 1 from
      funext fun j ↦ inv_mul_cancel₀ (colSum_rcmcM_pos hK hS j).ne', Matrix.diagonal_one]
theorem rcmcVTT_typeB_inv {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) : (rcmcVTT .typeB K S)⁻¹ = rcmcM K S :=
  Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (rcmcM_isUnit hπ hsa S)))
theorem rcmcVTT_isPiPosDef {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (ty : RCMCType) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) :
    IsPiPosDef (π ∘ Subtype.val) (rcmcVTT ty K S) := by
  have hπT : ∀ j : (Sᶜ : Finset ι), 0 < (π ∘ Subtype.val) j := (hK.pi_pos ·.1)
  cases ty
  · rw [isPiPosDef_iff_posDef_piWhitenMat hπT, rcmcVTT_typeA, piWhitenMat_diagonal hπT]
    exact Matrix.PosDef.diagonal fun j ↦ inv_pos.mpr (colSum_rcmcM_pos hK hS j)
  · rw [isPiPosDef_iff_posDef_piWhitenMat hπT, rcmcVTT_typeB, piWhitenMat_inv hπT]
    exact ((isPiPosDef_iff_posDef_piWhitenMat hπT _).mp
      (rcmcM_isPiPosDef hK.pi_pos hK.isPiSelfAdjoint S)).inv
theorem rcmcVTT_isUnit {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (ty : RCMCType) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) : IsUnit (rcmcVTT ty K S) :=
  (rcmcVTT_isPiPosDef hK ty hS).isUnit (hK.pi_pos ·.1)
/-- **`lem:order-M-V_TT` (`main.tex:531-542`)**: `I_T ⪯_{π_T} M ⪯_{π_T} V_{TT}⁻¹`. -/
theorem lem_order_M_VTT {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (ty : RCMCType) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) :
    piLoewnerLe (π ∘ Subtype.val) 1 (rcmcM K S) ∧
      piLoewnerLe (π ∘ Subtype.val) (rcmcM K S) (rcmcVTT ty K S)⁻¹ := by
  refine ⟨one_piLoewnerLe_rcmcM hK.pi_pos hK.isPiSelfAdjoint S, ?_⟩; cases ty
  · rw [rcmcVTT_typeA_inv hK hS, piLoewnerLe_def]
    let D := Matrix.diagonal fun j : (Sᶜ : Finset ι) ↦ ∑ i : (Sᶜ : Finset ι), rcmcM K S i j
    have hsaA : IsPiSelfAdjoint (π ∘ Subtype.val) (D - rcmcM K S) :=
      (IsPiSelfAdjoint.diagonal _ _).sub (rcmcM_isPiSelfAdjoint hK.pi_pos hK.isPiSelfAdjoint S)
    rcases isEmpty_or_nonempty (Sᶜ : Finset ι) with hE | hNE
    · exact (isPiPosSemidef_def _ _).mpr ⟨hsaA, fun a ↦ by simp [piInner_def]⟩
    · let A := rcmcM K S - D
      have hsaMD : IsPiSelfAdjoint (π ∘ Subtype.val) A :=
        (rcmcM_isPiSelfAdjoint hK.pi_pos hK.isPiSelfAdjoint S).sub (IsPiSelfAdjoint.diagonal _ _)
      have hrcm : IsRateConstantMatrix A (normalizedSubweight π (Sᶜ : Finset ι)) := by
        refine isRateConstantMatrix_iff.mpr ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ by
            simpa [A, D, Matrix.diagonal_apply_ne _ hij] using
              (rcmcM_isEntrywiseNonneg hK hS).apply i j,
          fun j ↦ by simp [A, D, Matrix.diagonal_apply], normalizedSubweight_pos hK.pi_pos,
          sum_normalizedSubweight_eq_one hK.pi_pos, (isPiSelfAdjoint_def _ _).mpr fun i j ↦ ?_⟩
        have h1 := hsaMD.apply i j; simp only [Function.comp_apply] at h1
        simp only [normalizedSubweight_def, mul_div_assoc', div_mul_eq_mul_div, h1]
      have hnsd := (isPiPosSemidef_def _ _).mp ((isPiNegSemidef_def _ _).mp hrcm.isPiNegSemidef)
      refine (isPiPosSemidef_def _ _).mpr ⟨hsaA, fun a ↦ ?_⟩
      have hsum_pos : 0 < ∑ k : (Sᶜ : Finset ι), π k.1 :=
        Finset.sum_pos (fun k _ ↦ hK.pi_pos k.1) Finset.univ_nonempty
      have hsc : piInner (normalizedSubweight π (Sᶜ : Finset ι)) a ((D - rcmcM K S) *ᵥ a) =
          (∑ k : (Sᶜ : Finset ι), π k.1) * piInner (π ∘ Subtype.val) a ((D - rcmcM K S) *ᵥ a) := by
        simp only [piInner_def, normalizedSubweight_def, Function.comp_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hsum_pos.ne', hK.pi_ne_zero j.1]
      have h0 : 0 ≤ piInner (normalizedSubweight π (Sᶜ : Finset ι)) a ((D - rcmcM K S) *ᵥ a) := by
        simpa [A, neg_sub] using hnsd.2 a
      rw [hsc] at h0; exact nonneg_of_mul_nonneg_right h0 hsum_pos
  · rw [rcmcVTT_typeB_inv hK.pi_pos hK.isPiSelfAdjoint S]; exact piLoewnerLe_refl _ _
/-- **`lem:order-M-V_TT-rephrase` (`main.tex:547-549`)**. -/
theorem lem_order_M_VTT_rephrase {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (ty : RCMCType) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) :
    let πT : (Sᶜ : Finset ι) → ℝ := π ∘ Subtype.val; let R := piSqrt πT (rcmcVTT ty K S)
    piLoewnerLe πT (rcmcVTT ty K S) (R * rcmcM K S * R) ∧
      piLoewnerLe πT (R * rcmcM K S * R) 1 ∧ piLoewnerLe πT (rcmcVTT ty K S) 1 := by
  intro πT R; have hπT : ∀ j : (Sᶜ : Finset ι), 0 < πT j := (hK.pi_pos ·.1)
  have hVpd := rcmcVTT_isPiPosDef hK ty hS; have hRpd := isPiPosDef_piSqrt hπT hVpd
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp (hRpd.isUnit hπT)
  have hRadj := (isPiSelfAdjoint_iff_piAdjoint (fun j ↦ (hπT j).ne') R).mp hRpd.isPiSelfAdjoint
  have hRR : R * R = rcmcVTT ty K S := piSqrt_mul_piSqrt hπT hVpd.isPiPosSemidef
  obtain ⟨h1M, hMV⟩ := lem_order_M_VTT hK ty hS
  have hc1 := piLoewnerLe_congr hπT hπT h1M R; rw [hRadj, Matrix.mul_one, hRR] at hc1
  have hc2 := piLoewnerLe_congr hπT hπT hMV R
  have hrinv : R * (rcmcVTT ty K S)⁻¹ * R = 1 := by
    rw [← hRR, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hRdet,
      Matrix.one_mul, Matrix.nonsing_inv_mul R hRdet]
  rw [hRadj, hrinv] at hc2; exact ⟨hc1, hc2, piLoewnerLe_trans hc1 hc2⟩
/-- Eigenpair transport from `V_{TT}^{1/2} M V_{TT}^{1/2}` to `rcmcMatrix` (`main.tex:583`). -/
theorem rcmcMatrix_mulVec_eigenpair {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (ty : RCMCType) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {μ : ℝ} {u : (Sᶜ : Finset ι) → ℝ}
    (hu : (piSqrt (π ∘ Subtype.val) (rcmcVTT ty K S) * rcmcM K S *
      piSqrt (π ∘ Subtype.val) (rcmcVTT ty K S)) *ᵥ u = μ • u) :
    let πT : (Sᶜ : Finset ι) → ℝ := π ∘ Subtype.val
    let w := piAdjoint πT π (rcmcOmega K S) *ᵥ (piSqrt πT (rcmcVTT ty K S) *ᵥ u)
    rcmcMatrix ty K S *ᵥ w = μ • w := by
  intro πT w; let R := piSqrt πT (rcmcVTT ty K S); let Adj := piAdjoint πT π (rcmcOmega K S)
  have hRR : R * R = rcmcVTT ty K S :=
    piSqrt_mul_piSqrt (fun j : (Sᶜ : Finset ι) ↦ hK.pi_pos j.1)
      (rcmcVTT_isPiPosDef hK ty hS).isPiPosSemidef
  have hV : rcmcMatrix ty K S * Adj * R = Adj * R * (R * rcmcM K S * R) := by
    rw [rcmcMatrix_eq_piAdjoint_rcmcOmega_mul hK.pi_ne_zero hK.isPiSelfAdjoint ty S, ← hRR,
      rcmcM_eq_rcmcOmega_mul_piAdjoint hK.pi_ne_zero hK.isPiSelfAdjoint S]
    dsimp only [Adj, R, πT]; simp only [Matrix.mul_assoc]
  calc rcmcMatrix ty K S *ᵥ w = (rcmcMatrix ty K S * Adj * R) *ᵥ u := by
          dsimp only [w, Adj, R]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
    _ = (Adj * R) *ᵥ ((R * rcmcM K S * R) *ᵥ u) := by rw [hV, Matrix.mulVec_mulVec]
    _ = μ • w := by rw [hu, Matrix.mulVec_smul]; dsimp only [w, Adj, R]; rw [Matrix.mulVec_mulVec]
/-- **`prop:v-positive-semi-definite` (`main.tex:553-586`)**: `0 ⪯_π V ⪯_π I_n` and
`spectrum ℝ V ⊆ [0, 1]`. -/
theorem prop_v_positive_semi_definite {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (ty : RCMCType) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) :
    IsPiPosSemidef π (rcmcMatrix ty K S) ∧ piLoewnerLe π (rcmcMatrix ty K S) 1 ∧
      ∀ μ ∈ spectrum ℝ (rcmcMatrix ty K S), μ ∈ Set.Icc (0 : ℝ) 1 := by
  let πT : (Sᶜ : Finset ι) → ℝ := π ∘ Subtype.val
  have hπT : ∀ j : (Sᶜ : Finset ι), 0 < πT j := (hK.pi_pos ·.1)
  have hVTT_psd := (rcmcVTT_isPiPosDef hK ty hS).isPiPosSemidef
  let R := piSqrt πT (rcmcVTT ty K S); let B := R * rcmcOmega K S
  have hVB : rcmcMatrix ty K S = piAdjoint πT π B * B := by
    rw [rcmcMatrix_eq_piAdjoint_rcmcOmega_mul hK.pi_ne_zero hK.isPiSelfAdjoint ty S,
      ← piAdjoint_piSqrt_mul_self hπT (rcmcVTT ty K S) hVTT_psd (rcmcOmega K S)]
  have hpsd : IsPiPosSemidef π (rcmcMatrix ty K S) :=
    hVB ▸ isPiPosSemidef_piAdjoint_mul_self hπT hK.pi_pos B
  have hBB : B * piAdjoint πT π B = R * rcmcM K S * R := by
    have hRadj := (isPiSelfAdjoint_iff_piAdjoint (fun j ↦ (hπT j).ne') R).mp
      (isPiPosSemidef_piSqrt hπT _).isPiSelfAdjoint
    rw [show B = R * rcmcOmega K S from rfl,
      piAdjoint_mul πT (fun j ↦ (hπT j).ne') π R (rcmcOmega K S), hRadj, ← Matrix.mul_assoc,
      Matrix.mul_assoc R (rcmcOmega K S),
      ← rcmcM_eq_rcmcOmega_mul_piAdjoint hK.pi_ne_zero hK.isPiSelfAdjoint S]
  obtain ⟨hlo_RMR, hhi_RMR, _⟩ := lem_order_M_VTT_rephrase hK ty hS
  have h0_RMR : piLoewnerLe πT (-((1 : ℝ) • (1 : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ)))
      (R * rcmcM K S * R) := by
    refine piLoewnerLe_trans (B := 0) ?_
      (piLoewnerLe_trans ((piLoewnerLe_def _ _ _).mpr (by simpa using hVTT_psd)) hlo_RMR)
    rw [piLoewnerLe_def, one_smul, zero_sub, neg_neg]; exact IsPiPosSemidef.one fun j ↦ (hπT j).le
  have hopB_sq : piOpNorm πT π B ^ 2 ≤ 1 := by
    rw [← piOpNorm_mul_piAdjoint_self hπT hK.pi_pos B, hBB]
    exact piOpNorm_le_of_smul_one_piLoewnerLe hπT zero_le_one h0_RMR (by simpa using hhi_RMR)
  have hopB : piOpNorm πT π B ≤ 1 := by nlinarith [piOpNorm_nonneg πT π B]
  have hle1 : piLoewnerLe π (rcmcMatrix ty K S) 1 := by
    refine (piLoewnerLe_def _ _ _).mpr ((isPiPosSemidef_def _ _).mpr
      ⟨(IsPiSelfAdjoint.one π).sub hpsd.isPiSelfAdjoint, fun a ↦ ?_⟩)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_add_neg, piInner_add_right, piInner_neg_right,
      ← sub_eq_add_neg]
    have hquad : piInner π a (rcmcMatrix ty K S *ᵥ a) = piNorm πT (B *ᵥ a) ^ 2 := by
      rw [hVB, ← Matrix.mulVec_mulVec, piInner_mulVec_right π (fun j ↦ (hπT j).ne')
        (piAdjoint πT π B), piAdjoint_piAdjoint (fun j ↦ (hπT j).ne') hK.pi_ne_zero,
        piNorm_sq (fun j ↦ (hπT j).le)]
    have hbnd := pow_le_pow_left₀ (piNorm_nonneg πT _) ((piNorm_mulVec_le hπT hK.pi_pos B a).trans
      (by simpa using mul_le_mul_of_nonneg_right hopB (piNorm_nonneg π a))) 2
    rw [piNorm_sq hK.pi_nonneg, ← hquad] at hbnd; linarith
  refine ⟨hpsd, hle1, fun μ hμ ↦ ⟨((isPiPosSemidef_iff_spectrum_nonneg hK.pi_pos _).mp hpsd).2 μ hμ,
    ((piLoewnerLe_smul_one_iff hK.pi_pos 1).mp (by simpa using hle1)).2 μ hμ⟩⟩
/-- **Type B idempotence (`main.tex:589`)**: `V_B^2 = V_B`. -/
theorem rcmcMatrix_typeB_mul_self {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} : rcmcMatrix .typeB K S * rcmcMatrix .typeB K S = rcmcMatrix .typeB K S := by
  let Adj := piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S)
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp (rcmcM_isUnit hK.pi_pos hK.isPiSelfAdjoint S)
  rw [rcmcMatrix_eq_piAdjoint_rcmcOmega_mul hK.pi_ne_zero hK.isPiSelfAdjoint .typeB S,
    rcmcVTT_typeB]
  calc (Adj * (rcmcM K S)⁻¹ * rcmcOmega K S) * (Adj * (rcmcM K S)⁻¹ * rcmcOmega K S)
      = Adj * ((rcmcM K S)⁻¹ * (rcmcOmega K S * Adj)) * (rcmcM K S)⁻¹ * rcmcOmega K S := by
          simp only [Adj, Matrix.mul_assoc]
    _ = Adj * (rcmcM K S)⁻¹ * rcmcOmega K S := by
          rw [← rcmcM_eq_rcmcOmega_mul_piAdjoint hK.pi_ne_zero hK.isPiSelfAdjoint S,
            Matrix.nonsing_inv_mul _ hMdet, Matrix.mul_one]
/-- **Type B fixed-point characterization (`main.tex:590`)**: `V_B y = y ↔ y ∈ qssaSubspace K S`. -/
theorem rcmcMatrix_typeB_mulVec_eq_self_iff {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) (y : ι → ℝ) :
    rcmcMatrix .typeB K S *ᵥ y = y ↔ y ∈ qssaSubspace K S := by
  refine ⟨fun hy ↦ hy ▸ rcmcMatrix_mulVec_mem_qssaSubspace hK .typeB hS y, fun hy ↦ ?_⟩
  have hyS := (mem_qssaSubspace_iff_submatrix_eq hS y).mp hy
  let yT : (Sᶜ : Finset ι) → ℝ := (y ·.1)
  have hOm : rcmcOmega K S *ᵥ y = rcmcM K S *ᵥ yT := by
    rw [rcmcOmega_mulVec, hyS, Matrix.mulVec_neg, neg_neg, rcmcM_def, Matrix.add_mulVec,
      Matrix.one_mulVec, add_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [yT, subblock, Matrix.mul_assoc]
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp (rcmcM_isUnit hK.pi_pos hK.isPiSelfAdjoint S)
  rw [rcmcMatrix_eq_piAdjoint_rcmcOmega_mul hK.pi_ne_zero hK.isPiSelfAdjoint .typeB S,
    rcmcVTT_typeB, ← Matrix.mulVec_mulVec, hOm, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec yT (rcmcM K S)⁻¹ (rcmcM K S), Matrix.nonsing_inv_mul _ hMdet,
    Matrix.one_mulVec, eq_piAdjoint_rcmcOmega_mulVec_of_mem_qssaSubspace hK hS hy]
/-- **Type B `π`-orthogonality (`main.tex:590`)**: `x - V_B x ⊥_π qssaSubspace K S`. -/
theorem piInner_sub_rcmcMatrix_typeB_eq_zero {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) (x : ι → ℝ)
    {y : ι → ℝ} (hy : y ∈ qssaSubspace K S) :
    piInner π (x - rcmcMatrix .typeB K S *ᵥ x) y = 0 := by
  have hsa := (isPiSelfAdjoint_iff_forall_piInner hK.pi_ne_zero _).mp
    (rcmcMatrix_isPiSelfAdjoint hK .typeB hS)
  rw [sub_eq_add_neg, piInner_add_left, show piInner π (-(rcmcMatrix .typeB K S *ᵥ x)) y =
      -piInner π (rcmcMatrix .typeB K S *ᵥ x) y by
      rw [piInner_comm, piInner_neg_right, piInner_comm],
    ← hsa x y, (rcmcMatrix_typeB_mulVec_eq_self_iff hK hS y).mpr hy, add_neg_cancel]
/-- Every real eigenvalue of Type B contraction `V_B` is `0` or `1` (`main.tex:588`). -/
theorem rcmcMatrix_typeB_spectrum_subset_zero_one {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (rcmcMatrix .typeB K S)) : μ = 0 ∨ μ = 1 := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  have hv : rcmcMatrix .typeB K S *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hv_eig
  have hv2 : (μ * μ) • v = μ • v := by
    calc (μ * μ) • v = μ • (rcmcMatrix .typeB K S *ᵥ v) := by rw [hv, smul_smul]
      _ = rcmcMatrix .typeB K S *ᵥ (rcmcMatrix .typeB K S *ᵥ v) := by rw [← Matrix.mulVec_smul, hv]
      _ = μ • v := by rw [Matrix.mulVec_mulVec, rcmcMatrix_typeB_mul_self hK, hv]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
  have hsc := congrFun hv2 i; simp only [Pi.smul_apply, smul_eq_mul] at hsc
  have hzero : (μ - 1) * μ = 0 := by
    nlinarith [mul_right_cancel₀ hi (by linarith : (μ * μ - μ) * v i = 0 * v i)]
  exact (mul_eq_zero.mp hzero).elim (Or.inr ∘ sub_eq_zero.mp) Or.inl

/-! ### 4. Type B Woodbury Complement (`§4.3`, `eq:In-V`) and Concrete `Fin 3` Witness -/

/-- Dual fast-block capacitance matrix `N = I_S + K_{SS}⁻¹ K_{ST} K_{TS} K_{SS}⁻¹ ∈ ℝ^{S × S}`. -/
def rcmcN (K : Matrix ι ι ℝ) (S : Finset ι) : Matrix S S ℝ :=
  1 + K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ * K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹
theorem rcmcN_def (K : Matrix ι ι ℝ) (S : Finset ι) :
    rcmcN K S = 1 + K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ * K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹ := by rfl
/-- Complementary fast-block operator `Ψ = [I_S | K_{SS}⁻¹ K_{ST}] ∈ ℝ^{S × ι}` (`main.tex:913`). -/
def rcmcPsi (K : Matrix ι ι ℝ) (S : Finset ι) : Matrix S ι ℝ := Matrix.of fun i j ↦
  if hj : j ∈ S then (if i = ⟨j, hj⟩ then 1 else 0)
  else (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) i ⟨j, Finset.mem_compl.mpr hj⟩
theorem rcmcPsi_def (K : Matrix ι ι ℝ) (S : Finset ι) : rcmcPsi K S = Matrix.of fun i j ↦
    if hj : j ∈ S then (if i = ⟨j, hj⟩ then 1 else 0)
    else (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) i ⟨j, Finset.mem_compl.mpr hj⟩ := by rfl
@[simp, grind =] theorem rcmcPsi_submatrix_inl (K : Matrix ι ι ℝ) (S : Finset ι) :
    (rcmcPsi K S).submatrix id (Subtype.val : S → ι) = 1 :=
  Matrix.ext fun i j ↦ by simp [rcmcPsi_def, j.2, Matrix.one_apply]
@[simp, grind =] theorem rcmcPsi_submatrix_inr (K : Matrix ι ι ℝ) (S : Finset ι) :
    (rcmcPsi K S).submatrix id (Subtype.val : (Sᶜ : Finset ι) → ι) = K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ :=
  Matrix.ext fun i j ↦ by simp [rcmcPsi_def, Finset.mem_compl.mp j.2]
theorem rcmcPsi_mulVec (K : Matrix ι ι ℝ) (S : Finset ι) (p : ι → ℝ) : rcmcPsi K S *ᵥ p =
    (fun i : S ↦ p i.1) + (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) *ᵥ (fun j : (Sᶜ : Finset ι) ↦ p j.1) := by
  rw [mulVec_eq_submatrix_add S, rcmcPsi_submatrix_inl, rcmcPsi_submatrix_inr, Matrix.one_mulVec]
theorem piAdjoint_rcmcPsi {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) :
    (piAdjoint (π ∘ Subtype.val) π (rcmcPsi K S)).submatrix (Subtype.val : S → ι) id = 1 ∧
      (piAdjoint (π ∘ Subtype.val) π (rcmcPsi K S)).submatrix
        (Subtype.val : (Sᶜ : Finset ι) → ι) id = K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹ :=
  ⟨by rw [piAdjoint_submatrix, Function.comp_id, rcmcPsi_submatrix_inl,
        piAdjoint_one (π := π ∘ Subtype.val) fun i : S ↦ hπ i.1],
    by rw [piAdjoint_submatrix, Function.comp_id, rcmcPsi_submatrix_inr,
        piAdjoint_inv_mul_subblock hπ hsa S]⟩
theorem rcmcPsi_mul_piAdjoint {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) :
    rcmcPsi K S * piAdjoint (π ∘ Subtype.val) π (rcmcPsi K S) = rcmcN K S := by
  obtain ⟨hadjS, hadjT⟩ := piAdjoint_rcmcPsi hπ hsa S
  rw [mul_eq_submatrix_add S, rcmcPsi_submatrix_inl, rcmcPsi_submatrix_inr, hadjS, hadjT,
    rcmcN_def, Matrix.one_mul]; simp only [Matrix.mul_assoc]
theorem one_piLoewnerLe_rcmcN {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) : piLoewnerLe (π ∘ Subtype.val) 1 (rcmcN K S) := by
  rw [piLoewnerLe_def, rcmcN_def, add_sub_cancel_left,
    show K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ * K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹ = (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) *
      piAdjoint (π ∘ Subtype.val) (π ∘ Subtype.val) (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) by
      rw [piAdjoint_inv_mul_subblock (fun i ↦ (hπ i).ne') hsa S]; simp only [Matrix.mul_assoc]]
  exact isPiPosSemidef_mul_piAdjoint_self (fun i : S ↦ hπ i.1) (fun j : (Sᶜ : Finset ι) ↦ hπ j.1) _
theorem rcmcN_isPiPosDef {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) : IsPiPosDef (π ∘ Subtype.val) (rcmcN K S) := by
  simpa using (IsPiPosDef.one (π := π ∘ Subtype.val) (hπ ·.1)).add_isPiPosSemidef
    ((piLoewnerLe_def _ _ _).mp (one_piLoewnerLe_rcmcN hπ hsa S))
theorem rcmcN_isUnit {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) : IsUnit (rcmcN K S) :=
  (rcmcN_isPiPosDef hπ hsa S).isUnit (hπ ·.1)
theorem rcmcN_inv_piLoewnerLe_one {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) :
    piLoewnerLe (π ∘ Subtype.val) (rcmcN K S)⁻¹ 1 := by
  have hπS : ∀ i : S, 0 < (π ∘ Subtype.val) i := (hπ ·.1)
  simpa using piLoewnerLe_inv_of_isPiPosDef hπS (IsPiPosDef.one hπS)
    (one_piLoewnerLe_rcmcN hπ hsa S)
private lemma rcmcM_eq_one_add_mul (K : Matrix ι ι ℝ) (S : Finset ι) :
    rcmcM K S = 1 + (K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) * (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) := by
  rw [rcmcM_def]; simp only [Matrix.mul_assoc]
private lemma rcmcN_eq_one_add_mul (K : Matrix ι ι ℝ) (S : Finset ι) :
    rcmcN K S = 1 + (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) * (K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) := by
  rw [rcmcN_def]; simp only [Matrix.mul_assoc]
/-- **First Woodbury identity (`main.tex:893`)**. -/
theorem rcmcM_inv_eq {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) :
    (rcmcM K S)⁻¹ = 1 - K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹ * (rcmcN K S)⁻¹ * K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ := by
  have hw := Matrix.woodbury_inv_add_mul_of_isUnit
    (A₁ := (1 : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ)) (A₂ := K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹)
    (A₄ := K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) isUnit_one (rcmcM_eq_one_add_mul K S ▸ rcmcM_isUnit hπ hsa S)
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one] at hw
  rw [← rcmcM_eq_one_add_mul K S, ← rcmcN_eq_one_add_mul K S] at hw
  simpa only [Matrix.mul_assoc] using hw
/-- **Second Woodbury identity (`main.tex:894`)**. -/
theorem rcmcN_inv_eq {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) :
    (rcmcN K S)⁻¹ = 1 - K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ * (rcmcM K S)⁻¹ * K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹ := by
  have hw := Matrix.woodbury_inv_add_mul_of_isUnit (A₁ := (1 : Matrix S S ℝ))
    (A₂ := K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) (A₄ := K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹)
    isUnit_one (rcmcN_eq_one_add_mul K S ▸ rcmcN_isUnit hπ hsa S)
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one] at hw
  rw [← rcmcN_eq_one_add_mul K S, ← rcmcM_eq_one_add_mul K S] at hw
  simpa only [Matrix.mul_assoc] using hw
/-- **Third Woodbury push-through identity (`main.tex:895`)**. -/
theorem rcmcM_inv_mul_eq {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) :
    (rcmcM K S)⁻¹ * (K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) = (K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) * (rcmcN K S)⁻¹ := by
  have hw := Matrix.one_add_mul_inv_mul_eq (A₂ := K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹)
    (A₄ := K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) (rcmcM_eq_one_add_mul K S ▸ rcmcM_isUnit hπ hsa S)
  rwa [← rcmcM_eq_one_add_mul K S, ← rcmcN_eq_one_add_mul K S] at hw
/-- **Fourth Woodbury push-through identity (`main.tex:896`)**. -/
theorem mul_rcmcM_inv_eq {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) :
    (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) * (rcmcM K S)⁻¹ = (rcmcN K S)⁻¹ * (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) := by
  have hw := (Matrix.one_add_mul_inv_mul_eq (A₂ := K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧)
    (A₄ := K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) (rcmcN_eq_one_add_mul K S ▸ rcmcN_isUnit hπ hsa S)).symm
  rwa [← rcmcN_eq_one_add_mul K S, ← rcmcM_eq_one_add_mul K S] at hw
/-- **Type B Woodbury complement (`eq:In-V`, `main.tex:902-910`)**: `I_n - V_B = Ψ^* N⁻¹ Ψ`. -/
theorem one_sub_rcmcMatrix_typeB_eq {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hsa : IsPiSelfAdjoint π K) (S : Finset ι) : (1 : Matrix ι ι ℝ) - rcmcMatrix .typeB K S =
      piAdjoint (π ∘ Subtype.val) π (rcmcPsi K S) * (rcmcN K S)⁻¹ * rcmcPsi K S := by
  obtain ⟨hadjS, hadjT⟩ := piAdjoint_rcmcPsi (fun i ↦ (hπ i).ne') hsa S
  let e := Matrix.finsetComplEquiv S
  suffices h : ((1 : Matrix ι ι ℝ) - rcmcMatrix .typeB K S).submatrix e e =
      (piAdjoint (π ∘ Subtype.val) π (rcmcPsi K S) * (rcmcN K S)⁻¹ * rcmcPsi K S).submatrix e e by
    simpa [Matrix.submatrix_submatrix, Equiv.comp_symm_eq] using
      congrArg (fun M ↦ M.submatrix e.symm e.symm) h
  have h1e : (1 : Matrix ι ι ℝ).submatrix e e = Matrix.fromBlocks 1 0 0 1 := by
    rw [Matrix.submatrix_one_equiv, ← Matrix.fromBlocks_one]
  change (1 : Matrix ι ι ℝ).submatrix e e - (rcmcMatrix .typeB K S).submatrix e e = _
  rw [h1e, rcmcMatrix_def, rcmcFromVTT_submatrix_finsetComplEquiv, rcmcVTT_typeB,
    sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, submatrix_mul_finsetComplEquiv]
  simp only [submatrix_id_mul, hadjS, hadjT, rcmcPsi_submatrix_inl, rcmcPsi_submatrix_inr,
    Matrix.one_mul, Matrix.mul_one, zero_add, neg_neg, ← sub_eq_add_neg]
  congr 1
  exacts [(rcmcN_inv_eq hπ hsa S).symm, mul_rcmcM_inv_eq hπ hsa S,
    by rw [Matrix.mul_assoc, ← rcmcM_inv_mul_eq hπ hsa S, ← Matrix.mul_assoc],
    by simp [rcmcM_inv_eq hπ hsa S, Matrix.mul_assoc]]
/-- Concrete `Fin 3` witness verifying `0 ⪯_π V ⪯_π I` for both types, `V_A ≥ O`, `¬ V_B ≥ O`,
`V_B^2 = V_B`, `V_A ≠ V_B`, and `1 - V_B = Ψ^* N⁻¹ Ψ`. -/
theorem contractionMatrix_pos_witness_fin_three :
    let π : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-3 : ℝ), 3, 3], ![2, -4, 2], ![1, 1, -5]]
    let S : Finset (Fin 3) := {0}; let VA := rcmcMatrix .typeA K S; let VB := rcmcMatrix .typeB K S
    IsRateConstantMatrix K π ∧ IsUnit K⟦S, S⟧ ∧ IsPiPosSemidef π VA ∧ piLoewnerLe π VA 1 ∧
      IsPiPosSemidef π VB ∧ piLoewnerLe π VB 1 ∧ VA.IsEntrywiseNonneg ∧ ¬ VB.IsEntrywiseNonneg ∧
      VB * VB = VB ∧ VA ≠ VB ∧ (1 : Matrix (Fin 3) (Fin 3) ℝ) - VB =
        piAdjoint (π ∘ Subtype.val) π (rcmcPsi K S) * (rcmcN K S)⁻¹ * rcmcPsi K S := by
  dsimp only; let π : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-3 : ℝ), 3, 3], ![2, -4, 2], ![1, 1, -5]]
  let S : Finset (Fin 3) := {0}
  have hK : IsRateConstantMatrix K π := by
    refine isRateConstantMatrix_iff.mpr ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_,
      fun j ↦ by fin_cases j <;> simp [K, Fin.sum_univ_three] <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [π], by simp [π, Fin.sum_univ_three]; norm_num,
      (isPiSelfAdjoint_def _ _).mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [K, π] <;> norm_num⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [K]
  let i0 : S := ⟨0, Finset.mem_singleton_self 0⟩
  let _ : Unique S := ⟨⟨i0⟩, fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  have hS : IsUnit K⟦S, S⟧ := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_unique, Subsingleton.elim (default : S) i0]; change IsUnit (K 0 0); simp [K]
  have hc : K⟦S, S⟧⁻¹ i0 i0 = -1 / 3 := by
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hS)) i0) i0
    simp only [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim (default : S) i0,
      Matrix.one_apply_eq] at h; have hk00 : K⟦S, S⟧ i0 i0 = -3 := by simp [i0, K]
    rw [hk00] at h; linarith
  let t1 : (Sᶜ : Finset (Fin 3)) := ⟨1, by decide⟩; let t2 : (Sᶜ : Finset (Fin 3)) := ⟨2, by decide⟩
  have hunivT : (Finset.univ : Finset (Sᶜ : Finset (Fin 3))) = {t1, t2} := by decide
  have ht12 : t1 ≠ t2 := by decide
  have hM12 : rcmcM K S t1 t2 = 2 / 3 := by
    rw [rcmcM_def]; simp only [Matrix.add_apply, Matrix.one_apply_ne ht12, Matrix.mul_apply,
      Fintype.sum_unique, Subsingleton.elim (default : S) i0, hc]
    change (0 : ℝ) + K 1 0 * ((-1 / 3) * (-1 / 3)) * K 0 2 = 2 / 3; simp [K]; norm_num
  have hM22 : 1 ≤ rcmcM K S t2 t2 := by
    simpa [Matrix.one_apply_eq] using (rcmcM_sub_one_isEntrywiseNonneg hK hS).apply t2 t2
  have hVB_neg : ¬ (rcmcMatrix .typeB K S).IsEntrywiseNonneg := fun hnn ↦ by
    have hinv_nn := (prop_V_v1_v2 hK hS _).1.mp hnn; rw [rcmcVTT_typeB] at hinv_nn
    have hmul := Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (rcmcM_isUnit hK.pi_pos hK.isPiSelfAdjoint S))
    have hrow0 := congrFun (congrFun hmul t1) t2; have hrow1 := congrFun (congrFun hmul t1) t1
    simp only [Matrix.mul_apply, hunivT, Finset.sum_pair ht12, Matrix.one_apply_ne ht12,
      Matrix.one_apply_eq] at hrow0 hrow1
    have ha0 : (rcmcM K S)⁻¹ t1 t1 = 0 := by nlinarith [hinv_nn.apply t1 t1, hinv_nn.apply t1 t2]
    have hb0 : (rcmcM K S)⁻¹ t1 t2 = 0 := by nlinarith [hinv_nn.apply t1 t1, hinv_nn.apply t1 t2]
    rw [ha0, hb0] at hrow1; linarith
  obtain ⟨hVA_psd, hVA_le1, _⟩ := prop_v_positive_semi_definite hK .typeA hS
  obtain ⟨hVB_psd, hVB_le1, _⟩ := prop_v_positive_semi_definite hK .typeB hS
  have hVA_nn := rcmcMatrix_typeA_isEntrywiseNonneg hK hS
  exact ⟨hK, hS, hVA_psd, hVA_le1, hVB_psd, hVB_le1, hVA_nn, hVB_neg, rcmcMatrix_typeB_mul_self hK,
    fun heq ↦ hVB_neg (heq ▸ hVA_nn), one_sub_rcmcMatrix_typeB_eq hK.pi_pos hK.isPiSelfAdjoint S⟩
end Papers.arxiv_2312_05470
