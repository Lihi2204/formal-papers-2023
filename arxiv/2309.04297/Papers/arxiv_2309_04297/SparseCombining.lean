module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Vidal Alegría, Fredrik Rusek,
   "Trade-Offs in Decentralized Multi-Antenna Architectures: Sparse Combining Modules for WAX
   Decomposition", arXiv:2309.04297 (v1), https://arxiv.org/abs/2309.04297v1, DOI:
   https://doi.org/10.1109/TSP.2023.3302939. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See Papers/arxiv_2309_04297/README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2309_04297.EquivalentFormulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Validity-Preserving Combining Transformations and Sparse Combining Constructions

Formalizes Section IV-A, Section IV-B (Propositions 1–4), and Appendix B of `arXiv:2309.04297v1`
under standard Lean axioms: `hasWAXDecomp_mul_right_iff`, `hasFullRankWAXDecomp_mul_right_iff`,
`isValidWAXCombining_mul_right_iff`, `isUnit_kronecker_one`, `kronecker_one_mul_right`,
`reducedNullMatrix_mul_right`, `hasFullRankWAXDecomp_kronecker_mul_right_iff`, `prop_inv_trans_A`,
`mul_topPanelBlock_inv_eq_fromBotPanelBlock`, `hasWAXDecomp_permMatrix_kronecker_iff`,
`hasFullRankWAXDecomp_permMatrix_kronecker_iff`, `prop_perm_A`, `ab1TopPanel`,
`isUnit_topPanelBlock_tildeA1`, `ab1_faceSplit_eq_zero_iff`, `ab1_cond_iff_nat`,
`ab1_cond_iff_achievableTradeoff`, `prop_Ab1`, `prop_Ab1_witness`, `isUnit_topPanelBlock_tildeA2`,
`ab2GroupTopPanel`, `ab2GroupLen`, `ab2GroupRow`, `ab2_faceSplit_eq_zero_iff_groups`, `ab2Rhs`,
`ab2_reduced_system_iff`, `ab2W1Inv`, `ab2WiInv`, `ab2W1Inv_ab2WiInv_solves_reduced_system`,
`ab2ShiftedHcal`, `ab2ConstH0`, `ab2WiInv_eq_proj_decomp`, `ab2_cond_iff_nat`,
`ab2_cond_iff_achievableTradeoff`, `prop_Ab2`, `prop_Ab2_witness`. -/

public section

namespace Papers.arxiv_2309_04297

open Matrix MeasureTheory
open scoped Kronecker

/-! ### 1. Section IV-A: Validity-preserving combining transformations (Propositions 1 and 2) -/

section CombiningTransformations

private lemma wax_mul_right_ex {p l t k R : Type*} [Fintype p] [Fintype l] [Fintype t]
    [DecidableEq p] [DecidableEq t] [CommRing R] (A : Matrix (p × l) t R) (H : Matrix (p × l) k R)
    {Θ : Matrix t t R} (hΘ : IsUnit Θ) (W : p → Matrix l l R) :
    (∃ X, IsWAXDecomp (A * Θ) H W X) ↔ ∃ X, IsWAXDecomp A H W X := by
  have heq : ∀ X, IsWAXDecomp (A * Θ) H W X ↔ IsWAXDecomp A H W (Θ * X) := fun X ↦ by
    rw [isWAXDecomp_iff, isWAXDecomp_iff, ← Matrix.mul_assoc (panelDiag W) A Θ,
      Matrix.mul_assoc (panelDiag W * A) Θ X]
  refine ⟨fun ⟨X, h⟩ ↦ ⟨Θ * X, (heq X).mp h⟩, fun ⟨X, h⟩ ↦ ⟨Θ⁻¹ * X, (heq _).mpr ?_⟩⟩
  rwa [← Matrix.mul_assoc, mul_nonsing_inv Θ ((isUnit_iff_isUnit_det Θ).mp hΘ), Matrix.one_mul]
/-- Right-multiplying `A` by invertible `Θ` preserves WAX decomposability (`X' = Θ⁻¹ * X`). -/
theorem hasWAXDecomp_mul_right_iff {p l t k R : Type*} [Fintype p] [Fintype l] [Fintype t]
    [DecidableEq p] [DecidableEq t] [CommRing R] (A : Matrix (p × l) t R) (H : Matrix (p × l) k R)
    {Θ : Matrix t t R} (hΘ : IsUnit Θ) : HasWAXDecomp (A * Θ) H ↔ HasWAXDecomp A H := by
  rw [hasWAXDecomp_def, hasWAXDecomp_def]; exact exists_congr (wax_mul_right_ex A H hΘ)
/-- Right-multiplying `A` by invertible `Θ` preserves full-rank WAX decomposability. -/
theorem hasFullRankWAXDecomp_mul_right_iff {p l t k R : Type*} [Fintype p] [Fintype l] [Fintype t]
    [DecidableEq p] [DecidableEq l] [DecidableEq t] [CommRing R] (A : Matrix (p × l) t R)
    (H : Matrix (p × l) k R) {Θ : Matrix t t R} (hΘ : IsUnit Θ) :
    HasFullRankWAXDecomp (A * Θ) H ↔ HasFullRankWAXDecomp A H := by
  rw [hasFullRankWAXDecomp_def, hasFullRankWAXDecomp_def]; refine exists_congr fun W ↦ ?_
  exact ⟨fun ⟨X, hW, h⟩ ↦ let ⟨X', h'⟩ := (wax_mul_right_ex A H hΘ W).mp ⟨X, h⟩; ⟨X', hW, h'⟩,
    fun ⟨X, hW, h⟩ ↦ let ⟨X', h'⟩ := (wax_mul_right_ex A H hΘ W).mpr ⟨X, h⟩; ⟨X', hW, h'⟩⟩
/-- Right-multiplying `A` by invertible `Θ` preserves WAX combining validity (`main.tex` 325). -/
theorem isValidWAXCombining_mul_right_iff {p l t k : Type*} [Fintype p] [Fintype l] [Fintype t]
    [Fintype k] [DecidableEq p] [DecidableEq l] [DecidableEq t] [DecidableEq k]
    (A : Matrix (p × l) t ℂ) {Θ : Matrix t t ℂ} (hΘ : IsUnit Θ) :
    IsValidWAXCombining k (A * Θ) ↔ IsValidWAXCombining k A := by
  rw [isValidWAXCombining_def, isValidWAXCombining_def]
  exact Filter.eventually_congr (.of_forall fun ω ↦ hasWAXDecomp_mul_right_iff A _ hΘ)
/-- If `Θ : Matrix t t R` is invertible, then `Θ ⊗ₖ 1_l` is invertible. -/
theorem isUnit_kronecker_one {t l R : Type*} [Fintype t] [Fintype l] [DecidableEq t]
    [DecidableEq l] [CommRing R] {Θ : Matrix t t R} (hΘ : IsUnit Θ) :
    IsUnit (Θ ⊗ₖ (1 : Matrix l l R)) := isUnit_iff_exists_inv.mpr ⟨Θ⁻¹ ⊗ₖ (1 : Matrix l l R), by
    rw [← mul_kronecker_mul, mul_nonsing_inv Θ ((isUnit_iff_isUnit_det Θ).mp hΘ), Matrix.mul_one,
      one_kronecker_one]⟩
/-- Kronecker right-multiplication `(Atil * Θ) ⊗ₖ 1_l = (Atil ⊗ₖ 1_l) * (Θ ⊗ₖ 1_l)`. -/
theorem kronecker_one_mul_right {p t s l R : Type*} [Fintype t] [Fintype l] [DecidableEq l]
    [CommSemiring R] (Atil : Matrix p t R) (Θ : Matrix t s R) :
    (Atil * Θ) ⊗ₖ (1 : Matrix l l R) = (Atil ⊗ₖ (1 : Matrix l l R)) * (Θ ⊗ₖ 1) := by
  rw [← mul_kronecker_mul, Matrix.mul_one]
/-- Invariance of `reducedNullMatrix` under `Atil * Θ` (`\eqref{eq:B_def}`, `main.tex` l. 316). -/
theorem reducedNullMatrix_mul_right {p₁ p₂ R : Type*} [Fintype p₁] [DecidableEq p₁]
    [DecidableEq p₂] [CommRing R] {Atil : Matrix (p₁ ⊕ p₂) p₁ R} {Θ : Matrix p₁ p₁ R}
    (hT : IsUnit (topPanelBlock Atil)) (hΘ : IsUnit Θ) :
    reducedNullMatrix (Atil * Θ) = reducedNullMatrix Atil := by
  have hdetT := (isUnit_iff_isUnit_det _).mp hT; have hdetΘ := (isUnit_iff_isUnit_det _).mp hΘ
  have htop : topPanelBlock (Atil * Θ) = topPanelBlock Atil * Θ := by ext; simp [Matrix.mul_apply]
  have hbot : botPanelBlock (Atil * Θ) = botPanelBlock Atil * Θ := by ext; simp [Matrix.mul_apply]
  have hinv : (topPanelBlock Atil * Θ)⁻¹ = Θ⁻¹ * (topPanelBlock Atil)⁻¹ := inv_eq_right_inv (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Θ, mul_nonsing_inv Θ hdetΘ, Matrix.one_mul,
      mul_nonsing_inv _ hdetT])
  ext (m₁ | m₂) j
  · simp only [reducedNullMatrix_apply_inl, htop, hbot, hinv]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Θ, mul_nonsing_inv Θ hdetΘ, Matrix.one_mul]
  · simp
/-- **Proposition 1 (`\label{prop:inv_trans_A}`, deterministic form)** for `Atil ⊗ₖ 1_l`. -/
theorem hasFullRankWAXDecomp_kronecker_mul_right_iff {p t l k R : Type*} [Fintype p] [Fintype t]
    [Fintype l] [DecidableEq p] [DecidableEq t] [DecidableEq l] [CommRing R]
    (Atil : Matrix p t R) (H : Matrix (p × l) k R) {Θ : Matrix t t R} (hΘ : IsUnit Θ) :
    HasFullRankWAXDecomp ((Atil * Θ) ⊗ₖ (1 : Matrix l l R)) H ↔
      HasFullRankWAXDecomp (Atil ⊗ₖ (1 : Matrix l l R)) H := by
  rw [kronecker_one_mul_right]
  exact hasFullRankWAXDecomp_mul_right_iff _ H (isUnit_kronecker_one hΘ)
/-- **Proposition 1**: Right-multiplication invariance of `Atil`. -/
theorem prop_inv_trans_A {p t l k : Type*} [Fintype p] [Fintype t] [Fintype l] [Fintype k]
    [DecidableEq p] [DecidableEq t] [DecidableEq l] [DecidableEq k] (Atil : Matrix p t ℂ)
    {Θ : Matrix t t ℂ} (hΘ : IsUnit Θ) :
    IsValidWAXCombining k ((Atil * Θ) ⊗ₖ (1 : Matrix l l ℂ)) ↔
      IsValidWAXCombining k (Atil ⊗ₖ (1 : Matrix l l ℂ)) := by
  rw [kronecker_one_mul_right]
  exact isValidWAXCombining_mul_right_iff _ (isUnit_kronecker_one hΘ)
/-- Identity-top-block normalization (`\eqref{eq:At_Id}`, `main.tex` line 343). -/
theorem mul_topPanelBlock_inv_eq_fromBotPanelBlock {p₁ p₂ R : Type*} [Fintype p₁] [DecidableEq p₁]
    [CommRing R] {Atil : Matrix (p₁ ⊕ p₂) p₁ R} (hT : IsUnit (topPanelBlock Atil)) :
    Atil * (topPanelBlock Atil)⁻¹ =
      fromBotPanelBlock (botPanelBlock Atil * (topPanelBlock Atil)⁻¹) := by
  have hdet := (isUnit_iff_isUnit_det _).mp hT; ext (m₁ | m₂) j
  · simpa [Matrix.mul_apply] using congr_fun (congr_fun (mul_nonsing_inv _ hdet) m₁) j
  · simp [Matrix.mul_apply]
private lemma permMatrixHom_mul_eq_submatrix {p t R : Type*} [Fintype p] [DecidableEq p]
    [Semiring R] (σ : Equiv.Perm p) (Atil : Matrix p t R) :
    Matrix.permMatrixHom (R := R) σ * Atil = Atil.submatrix σ.symm id := by
  change (σ⁻¹.permMatrix R) * Atil = Atil.submatrix σ.symm id
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]; rfl
private lemma wax_sub_imp {p l t k R : Type*} [Fintype p] [Fintype l] [Fintype t] [DecidableEq p]
    [Semiring R] (σ : Equiv.Perm p) (A : Matrix (p × l) t R) (H : Matrix (p × l) k R)
    (W : p → Matrix l l R) (X : Matrix t k R)
    (h : IsWAXDecomp (A.submatrix (Prod.map σ.symm id) id) H W X) :
    IsWAXDecomp A (H.submatrix (Prod.map σ id) id) (fun m ↦ W (σ m)) X := by
  rw [isWAXDecomp_iff, Matrix.mul_assoc] at h ⊢; ext ⟨m, i⟩ j
  have hent := congr_fun (congr_fun h (σ m, i)) j
  simp only [submatrix_apply, Prod.map_apply, id_eq] at hent ⊢
  rw [hent, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single (σ m) (fun m' _ hm' ↦ Finset.sum_eq_zero fun i' _ ↦ by
      rw [panelDiag_apply_ne _ i i' hm'.symm, zero_mul]) (by simp),
    Finset.sum_eq_single m (fun m' _ hm' ↦ Finset.sum_eq_zero fun i' _ ↦ by
      rw [panelDiag_apply_ne _ i i' hm'.symm, zero_mul]) (by simp)]
  exact Finset.sum_congr rfl fun i' _ ↦ by simp [panelDiag_apply, Matrix.mul_apply]
private lemma sub_symm_self {p l q R : Type*} (σ : Equiv.Perm p) (M : Matrix (p × l) q R) :
    (M.submatrix (Prod.map σ id) id).submatrix (Prod.map σ.symm id) id = M := by
  ext ⟨m, i⟩ j; simp
private lemma wax_perm_iff {p l t k R : Type*} [Fintype p] [Fintype l] [Fintype t] [DecidableEq p]
    [DecidableEq l] [Semiring R] (σ : Equiv.Perm p) (Atil : Matrix p t R) (H : Matrix (p × l) k R)
    (W : p → Matrix l l R) (X : Matrix (t × l) k R) :
    IsWAXDecomp ((Matrix.permMatrixHom (R := R) σ * Atil) ⊗ₖ (1 : Matrix l l R)) H W X ↔
      IsWAXDecomp (Atil ⊗ₖ (1 : Matrix l l R)) (H.submatrix (Prod.map σ id) id)
        (fun m ↦ W (σ m)) X := by
  rw [show (Matrix.permMatrixHom (R := R) σ * Atil) ⊗ₖ (1 : Matrix l l R) =
      (Atil ⊗ₖ (1 : Matrix l l R)).submatrix (Prod.map σ.symm id) id by
    rw [permMatrixHom_mul_eq_submatrix]; ext ⟨m, i⟩ ⟨c, i'⟩; simp]
  refine ⟨wax_sub_imp σ _ H W X, fun h ↦ ?_⟩; rw [← sub_symm_self σ.symm (Atil ⊗ₖ 1)] at h
  simpa [sub_symm_self σ H] using wax_sub_imp σ.symm _ _ _ X h
/-- Deterministic panel-permutation re-indexing of WAX decomposition (`main.tex` line 330). -/
theorem hasWAXDecomp_permMatrix_kronecker_iff {p t l k R : Type*} [Fintype p] [Fintype t]
    [Fintype l] [DecidableEq p] [DecidableEq l] [Semiring R] (σ : Equiv.Perm p)
    (Atil : Matrix p t R) (H : Matrix (p × l) k R) :
    HasWAXDecomp ((Matrix.permMatrixHom (R := R) σ * Atil) ⊗ₖ (1 : Matrix l l R)) H ↔
      HasWAXDecomp (Atil ⊗ₖ (1 : Matrix l l R)) (H.submatrix (Prod.map σ id) id) := by
  rw [hasWAXDecomp_def, hasWAXDecomp_def]
  refine ⟨fun ⟨W, X, h⟩ ↦ ⟨_, X, (wax_perm_iff σ Atil H W X).mp h⟩,
    fun ⟨W', X, h⟩ ↦ ⟨fun m ↦ W' (σ.symm m), X, (wax_perm_iff σ Atil H _ X).mpr ?_⟩⟩
  rwa [show (fun m ↦ W' (σ.symm (σ m))) = W' from funext fun m ↦ by simp]
/-- Deterministic panel-permutation re-indexing of full-rank WAX decomp (`main.tex` l. 330). -/
theorem hasFullRankWAXDecomp_permMatrix_kronecker_iff {p t l k R : Type*} [Fintype p] [Fintype t]
    [Fintype l] [DecidableEq p] [DecidableEq l] [Semiring R] (σ : Equiv.Perm p)
    (Atil : Matrix p t R) (H : Matrix (p × l) k R) :
    HasFullRankWAXDecomp ((Matrix.permMatrixHom (R := R) σ * Atil) ⊗ₖ (1 : Matrix l l R)) H ↔
      HasFullRankWAXDecomp (Atil ⊗ₖ (1 : Matrix l l R)) (H.submatrix (Prod.map σ id) id) := by
  rw [hasFullRankWAXDecomp_def, hasFullRankWAXDecomp_def]
  refine ⟨fun ⟨W, X, hW, h⟩ ↦ ⟨_, X, fun m ↦ hW (σ m), (wax_perm_iff σ Atil H W X).mp h⟩,
    fun ⟨W', X, hW', h⟩ ↦ ⟨fun m ↦ W' (σ.symm m), X, fun m ↦ hW' (σ.symm m),
      (wax_perm_iff σ Atil H _ X).mpr ?_⟩⟩
  rwa [show (fun m ↦ W' (σ.symm (σ m))) = W' from funext fun m ↦ by simp]
/-- **Proposition 2**: Left-permutation invariance of `Atil ⊗ₖ 1_L`. -/
theorem prop_perm_A {p t l k : Type*} [Fintype p] [Fintype t] [Fintype l] [Fintype k]
    [DecidableEq p] [DecidableEq l] [DecidableEq k] (σ : Equiv.Perm p) (Atil : Matrix p t ℂ) :
    IsValidWAXCombining k ((Matrix.permMatrixHom (R := ℂ) σ * Atil) ⊗ₖ (1 : Matrix l l ℂ)) ↔
      IsValidWAXCombining k (Atil ⊗ₖ (1 : Matrix l l ℂ)) := by
  rw [isValidWAXCombining_iff_ae_volume, isValidWAXCombining_iff_ae_volume]
  let e := Equiv.prodCongr (Equiv.prodCongr σ.symm (Equiv.refl l)) (Equiv.refl k)
  let me := MeasurableEquiv.piCongrLeft (fun _ : (p × l) × k ↦ ℂ) e
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : (p × l) × k ↦ ℂ) e
  have hent : ∀ ω, (entryToMatrix ω).submatrix (Prod.map σ id) id = entryToMatrix (me ω) :=
    fun ω ↦ by
      ext ⟨m, i⟩ j; rw [submatrix_apply, entryToMatrix_apply, entryToMatrix_apply]
      change ω ((σ m, i), j) = Equiv.piCongrLeft (fun _ : (p × l) × k ↦ ℂ) e ω ((m, i), j)
      rw [show ((m, i), j) = e ((σ m, i), j) by simp [e], Equiv.piCongrLeft_apply_apply]
  exact ⟨fun h ↦ (hmp.symm.quasiMeasurePreserving.tendsto_ae.eventually h).mono fun ω hω ↦ by
      rwa [hasWAXDecomp_permMatrix_kronecker_iff, hent, me.apply_symm_apply] at hω,
    fun h ↦ (hmp.quasiMeasurePreserving.tendsto_ae.eventually h).mono fun ω hω ↦ by
      rwa [hasWAXDecomp_permMatrix_kronecker_iff, hent]⟩

end CombiningTransformations

private lemma faceSplit_bot_iff {p₁ p₂ l k R : Type*} [Fintype p₁] [Fintype p₂] [Fintype l]
    [DecidableEq p₁] [DecidableEq p₂] [CommRing R] (B : Matrix p₂ p₁ R)
    (V : p₁ ⊕ p₂ → Matrix l l R) (H : Matrix ((p₁ ⊕ p₂) × l) k R) :
    blockRowMatrix V * panelFaceSplit (reducedNullMatrix (fromBotPanelBlock B)) H = 0 ↔
      ∀ r : p₂, ∑ c : p₁, B r c • (V (.inl c) * panelBlock H (.inl c)) =
        V (.inr r) * panelBlock H (.inr r) := by
  rw [show blockRowMatrix V * panelFaceSplit (reducedNullMatrix (fromBotPanelBlock B)) H = 0 ↔
      ∀ r, ∑ m, reducedNullMatrix (fromBotPanelBlock B) m r • (V m * panelBlock H m) = 0 from
    ⟨fun h r ↦ by rw [← blockRowMatrix_mul_panelFaceSplit_colBlock, h]; ext; rfl, fun h ↦ by
      ext i ⟨r, j⟩; have hr := congr_fun (congr_fun (blockRowMatrix_mul_panelFaceSplit_colBlock V
        (reducedNullMatrix (fromBotPanelBlock B)) H r) i) j; rwa [h r] at hr⟩]
  refine forall_congr' fun r ↦ ?_; rw [Fintype.sum_sum_type]
  rw [Finset.sum_congr rfl fun c _ ↦ by rw [reducedNullMatrix_fromBotPanelBlock_inl],
    Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [hr']) (by simp),
    reducedNullMatrix_apply_inr, one_apply_eq, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]
private lemma isUnit_nonsing_inv {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (hM : IsUnit M) : IsUnit M⁻¹ :=
  isUnit_iff_exists_inv.mpr ⟨M, nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM)⟩
private lemma nonsing_inv_inv {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (hM : IsUnit M) : M⁻¹⁻¹ = M :=
  inv_eq_right_inv (nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM))
private lemma isUnit_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (h : M.det ≠ 0) : IsUnit M := (isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h)
private noncomputable def chanPoly (p l k : Type*) :
    Matrix (p × l) k (MvPolynomial ((p × l) × k) ℂ) := of fun row col ↦ MvPolynomial.X (row, col)
private lemma map_chanPoly {p l k : Type*} (ω : (p × l) × k → ℂ) :
    (chanPoly p l k).map (MvPolynomial.eval ω) = entryToMatrix ω := by ext; simp [chanPoly]
private lemma ae_det_ne_zero {σ n : Type*} [Fintype σ] [Fintype n] [DecidableEq n]
    (Mpoly : Matrix n n (MvPolynomial σ ℂ)) {M : (σ → ℂ) → Matrix n n ℂ}
    (hm : ∀ ω, (MvPolynomial.eval ω).mapMatrix Mpoly = M ω) {ω₀ : σ → ℂ}
    (hstar : (M ω₀).det ≠ 0) : ∀ᵐ ω : σ → ℂ ∂volume, (M ω).det ≠ 0 := by
  have hP : Mpoly.det ≠ 0 := fun h0 ↦ hstar (by rw [← hm ω₀, ← RingHom.map_det, h0, map_zero])
  exact (ae_mvPolynomial_eval_ne_zero hP).mono fun ω hω ↦ by rwa [← hm ω, ← RingHom.map_det]
private lemma valid_of_ae {Tp Φ L K : ℕ} {Atil : Matrix (Fin Tp ⊕ Fin Φ) (Fin Tp) ℂ}
    (hT : IsUnit (topPanelBlock Atil)) (m₀ : Fin Tp ⊕ Fin Φ)
    (hae : ∀ᵐ ω : ((Fin Tp ⊕ Fin Φ) × Fin L) × Fin K → ℂ ∂volume,
      ∃ V : Fin Tp ⊕ Fin Φ → Matrix (Fin L) (Fin L) ℂ, (∀ m, IsUnit (V m)) ∧
        blockRowMatrix V * panelFaceSplit (reducedNullMatrix Atil) (entryToMatrix ω) = 0) :
    IsValidWAXCombining (Fin K) (Atil ⊗ₖ (1 : Matrix (Fin L) (Fin L) ℂ)) ∧
      ∀ᵐ ω ∂stdComplexGaussianMeasure ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K),
        ∀ W₁ : Matrix (Fin L) (Fin L) ℂ, IsUnit W₁ → ∃ W X, W m₀ = W₁ ∧ (∀ m, IsUnit (W m)) ∧
          IsWAXDecomp (Atil ⊗ₖ (1 : Matrix (Fin L) (Fin L) ℂ)) (entryToMatrix ω) W X := by
  have hfull : ∀ᵐ ω ∂stdComplexGaussianMeasure ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K),
      HasFullRankWAXDecomp (Atil ⊗ₖ (1 : Matrix (Fin L) (Fin L) ℂ)) (entryToMatrix ω) :=
    (stdComplexGaussianMeasure_absolutelyContinuous_volume _ _).ae_le <|
      hae.mono fun ω ⟨V, hV, h0⟩ ↦ (hasFullRankWAXDecomp_kronecker_iff_faceSplit hT).mpr
        ⟨fun m ↦ (V m)⁻¹, fun m ↦ isUnit_nonsing_inv (hV m),
          by rwa [show (fun m ↦ (V m)⁻¹⁻¹) = V from funext fun m ↦ nonsing_inv_inv (hV m)]⟩
  exact ⟨(isValidWAXCombining_def (Fin K) _).mpr (hfull.mono fun _ h ↦ h.hasWAXDecomp),
    hfull.mono fun _ h _ hW₁ ↦ hasFullRankWAXDecomp_kronecker_arbitrary_panel h m₀ hW₁⟩

/-! ### 2. Section IV-B: First sparse combining construction (Proposition 3) -/

section SparseCombiningA1

/-- Top-panel index `1 + J + q * Φ + r` in the `r`-th equation of `\eqref{eq:system_Ab1}`. -/
def ab1TopPanel {Tp Φ : ℕ} (hTp : 0 < Tp) (q : Fin (waxQ1 Tp Φ)) (r : Fin Φ) : Fin Tp :=
  ⟨1 + waxJ Tp Φ + q.1 * Φ + r.1, by
    have := one_add_waxJ_add_waxQ1_mul hTp (Φ := Φ)
    have := Nat.mul_le_mul_right Φ q.2; have := r.2; linarith⟩
/-- `topPanelBlock (tildeA1 R Tp Φ)` equals `1` and is invertible. -/
theorem isUnit_topPanelBlock_tildeA1 (R : Type*) [CommRing R] (Tp Φ : ℕ) :
    IsUnit (topPanelBlock (tildeA1 R Tp Φ)) := by
  rw [tildeA1_def, topPanelBlock_fromBotPanelBlock]; exact isUnit_one
private lemma ab1Top_p {Tp Φ : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ) (q : Fin (waxQ1 Tp Φ))
    (r : Fin Φ) : (ab1TopPanel hTp q r).1 ≠ 0 ∧ 1 + waxJ Tp Φ ≤ (ab1TopPanel hTp q r).1 ∧
      ((ab1TopPanel hTp q r).1 - (1 + waxJ Tp Φ)) / Φ = q.1 ∧
      ((ab1TopPanel hTp q r).1 - (1 + waxJ Tp Φ)) % Φ = r.1 := by
  have hs : (ab1TopPanel hTp q r).1 - (1 + waxJ Tp Φ) = q.1 * Φ + r.1 := by
    dsimp [ab1TopPanel]; omega
  refine ⟨by dsimp [ab1TopPanel]; omega, by dsimp [ab1TopPanel]; omega, ?_,
    by rw [hs, Nat.mul_add_mod_of_lt r.2]⟩
  rw [hs, mul_comm q.1 Φ, Nat.mul_add_div hPhi, Nat.div_eq_of_lt r.2, add_zero]
/-- Decoupled panel equations `\eqref{eq:system_Ab1}` (`main.tex` line 383). -/
theorem ab1_faceSplit_eq_zero_iff {Tp Φ L : ℕ} {k R : Type*} [CommRing R] (hTp : 0 < Tp)
    (V : Fin Tp ⊕ Fin Φ → Matrix (Fin L) (Fin L) R) (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) k R) :
    blockRowMatrix V * panelFaceSplit (reducedNullMatrix (tildeA1 R Tp Φ)) H = 0 ↔
      ∀ r : Fin Φ, V (Sum.inl ⟨0, hTp⟩) * panelBlock H (Sum.inl ⟨0, hTp⟩) +
        ∑ q : Fin (waxQ1 Tp Φ), V (Sum.inl (ab1TopPanel hTp q r)) *
          panelBlock H (Sum.inl (ab1TopPanel hTp q r)) =
        V (Sum.inr r) * panelBlock H (Sum.inr r) := by
  rw [tildeA1_def, faceSplit_bot_iff]; refine forall_congr' fun r ↦ ?_
  have hPhi : 0 < Φ := Nat.zero_lt_of_lt r.2; let c₀ : Fin Tp := ⟨0, hTp⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
    show tildeAB1 R Tp Φ r c₀ • (V (.inl c₀) * panelBlock H (.inl c₀)) =
      V (.inl c₀) * panelBlock H (.inl c₀) by simp [c₀]]
  let S := Finset.univ.image (fun q : Fin (waxQ1 Tp Φ) ↦ ab1TopPanel hTp q r)
  have hsub : S ⊆ Finset.univ.erase c₀ := fun c hc ↦ by
    rcases Finset.mem_image.mp hc with ⟨q, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨fun h0 ↦ (ab1Top_p hTp hPhi q r).1 (congr_arg Fin.val h0),
      Finset.mem_univ _⟩
  rw [show (∑ c ∈ Finset.univ.erase c₀,
      tildeAB1 R Tp Φ r c • (V (.inl c) * panelBlock H (.inl c))) =
      ∑ q, V (.inl (ab1TopPanel hTp q r)) * panelBlock H (.inl (ab1TopPanel hTp q r)) by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun q₁ _ q₂ _ h ↦ Fin.ext <| by
        rw [← (ab1Top_p hTp hPhi q₁ r).2.2.1, ← (ab1Top_p hTp hPhi q₂ r).2.2.1,
          congr_arg Fin.val h]]
      refine Finset.sum_congr rfl fun q _ ↦ ?_; obtain ⟨_, hle, _, hmod⟩ := ab1Top_p hTp hPhi q r
      rw [tildeAB1_apply, ite_eq_left_iff.mpr fun h ↦ (h (.inr ⟨hle, hmod⟩)).elim, one_smul]
    · intro c hc hnot; have hc0 : c.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hc).1 (Fin.ext h)
      have hfalse : ¬ (c.1 = 0 ∨ (1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1)) := by
        rintro (h0 | ⟨hle, hmod⟩); · exact hc0 h0
        apply hnot; rw [Finset.mem_image]
        have := one_add_waxJ_add_waxQ1_mul hTp (Φ := Φ); have := c.2
        refine ⟨⟨(c.1 - (1 + waxJ Tp Φ)) / Φ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩,
          Finset.mem_univ _, Fin.ext ?_⟩; dsimp [ab1TopPanel]
        have hdiv := Nat.div_add_mod (c.1 - (1 + waxJ Tp Φ)) Φ; rw [mul_comm Φ _] at hdiv; omega
      rw [tildeAB1_apply, ite_eq_right_iff.mpr fun h ↦ (hfalse h).elim, zero_smul]]
/-- Arithmetic characterization of the Proposition 3 trade-off condition `\eqref{eq:cond_Ab1}`. -/
theorem ab1_cond_iff_nat (Tp Φ K L : ℕ) :
    (K : ℝ) / (1 + (waxQ1 Tp Φ : ℝ)) ≤ L ↔ K ≤ (waxQ1 Tp Φ + 1) * L := by
  rw [div_le_iff₀ (by positivity),
    show (L : ℝ) * (1 + (waxQ1 Tp Φ : ℝ)) = ((waxQ1 Tp Φ + 1) * L : ℕ) by push_cast; ring]
  exact Nat.cast_le
/-- Divisibility link `\eqref{eq:new_tradeoff}` (`main.tex` lines 389–391). -/
theorem ab1_cond_iff_achievableTradeoff {Tp Φ K L : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ)
    (hdvd : Φ ∣ Tp - 1) :
    (K : ℝ) / (1 + (waxQ1 Tp Φ : ℝ)) ≤ L ↔ achievableTradeoff (Tp + Φ) Tp K L := by
  rw [achievableTradeoff_def]
  have hJ : waxJ Tp Φ = 0 := (waxJ_eq_mod Tp Φ).trans (Nat.mod_eq_zero_of_dvd hdvd)
  have hTp_r : (Tp : ℝ) = 1 + (waxQ1 Tp Φ : ℝ) * Φ := by
    have hsum := one_add_waxJ_add_waxQ1_mul hTp (Φ := Φ); rw [hJ, add_zero] at hsum
    exact_mod_cast hsum.symm
  rw [show (K : ℝ) * (((Tp + Φ : ℕ) : ℝ) - Tp) / (((Tp + Φ : ℕ) : ℝ) - 1) =
    (K : ℝ) / (1 + (waxQ1 Tp Φ : ℝ)) by
      push_cast; rw [hTp_r, show 1 + (waxQ1 Tp Φ : ℝ) * Φ + Φ - 1 = (1 + waxQ1 Tp Φ) * Φ by ring,
        show 1 + (waxQ1 Tp Φ : ℝ) * Φ + Φ - (1 + waxQ1 Tp Φ * Φ) = Φ by ring]
      exact mul_div_mul_right (K : ℝ) (1 + (waxQ1 Tp Φ : ℝ)) (Nat.cast_ne_zero.mpr hPhi.ne')]
private def ab1Pnl {Tp Φ : ℕ} (hTp : 0 < Tp) (r : Fin Φ) (s : Fin (waxQ1 Tp Φ + 1)) :
    Fin Tp ⊕ Fin Φ := if hs : s.1 < waxQ1 Tp Φ then .inl (ab1TopPanel hTp ⟨s.1, hs⟩ r) else .inr r
private def ab1Pad {Tp Φ K L : ℕ} {R : Type*} [Zero R] [One R] (hTp : 0 < Tp) (r : Fin Φ)
    (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K) R) :
    Matrix (Fin (waxQ1 Tp Φ + 1) × Fin L) (Fin (waxQ1 Tp Φ + 1) × Fin L) R := of fun (s, i) col ↦
  if h : (finProdFinEquiv col).1 < K then H (ab1Pnl hTp r s, i) ⟨(finProdFinEquiv col).1, h⟩
  else if (s, i) = col then 1 else 0
private def ab1Tgt {Tp Φ K L : ℕ} {R : Type*} [Zero R] [One R] (hTp : 0 < Tp)
    (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K) R) :
    Matrix (Fin L) (Fin (waxQ1 Tp Φ + 1) × Fin L) R := of fun i col ↦
  if h : (finProdFinEquiv col).1 < K then H (.inl ⟨0, hTp⟩, i) ⟨(finProdFinEquiv col).1, h⟩
  else if i = col.2 then 1 else 0
private def ab1Blk {Tp Φ K L : ℕ} {R : Type*} [CommRing R] (hTp : 0 < Tp) (r : Fin Φ)
    (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K) R) (s : Fin (waxQ1 Tp Φ + 1)) :
    Matrix (Fin L) (Fin L) R := of fun i i' ↦ (ab1Tgt hTp H * (ab1Pad hTp r H).adjugate) i (s, i')
private lemma map_ab1Pad {Tp Φ K L : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hTp : 0 < Tp) (r : Fin Φ) (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K) R) :
    φ.mapMatrix (ab1Pad hTp r H) = ab1Pad hTp r (H.map φ) := by
  ext ⟨s, i⟩ col
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ab1Pad, of_apply]; split_ifs <;> simp
private lemma map_ab1Blk {Tp Φ K L : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hTp : 0 < Tp) (r : Fin Φ) (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K) R)
    (s : Fin (waxQ1 Tp Φ + 1)) : φ.mapMatrix (ab1Blk hTp r H s) = ab1Blk hTp r (H.map φ) s := by
  have htgt : (ab1Tgt hTp H).map φ = ab1Tgt hTp (H.map φ) := by
    ext i col; simp only [Matrix.map_apply, ab1Tgt, of_apply]; split_ifs <;> simp
  have hmul : (ab1Tgt hTp H * (ab1Pad hTp r H).adjugate).map φ =
      ab1Tgt hTp (H.map φ) * (ab1Pad hTp r (H.map φ)).adjugate := by
    rw [Matrix.map_mul, htgt]; congr 1; change φ.mapMatrix (ab1Pad hTp r H).adjugate = _
    rw [RingHom.map_adjugate, map_ab1Pad]
  ext i i'; simpa [ab1Blk] using congr_fun (congr_fun hmul i) (s, i')
/-- **Proposition 3**: Validity of `combiningA1` and arbitrary `W₁` a.e. -/
theorem prop_Ab1 {Tp Φ L K : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ)
    (hcond : (K : ℝ) / (1 + (waxQ1 Tp Φ : ℝ)) ≤ L) :
    IsValidWAXCombining (Fin K) (combiningA1 ℂ Tp Φ L) ∧
      ∀ᵐ ω ∂stdComplexGaussianMeasure ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K),
        ∀ W₁ : Matrix (Fin L) (Fin L) ℂ, IsUnit W₁ → ∃ W X, W (Sum.inl ⟨0, hTp⟩) = W₁ ∧
          (∀ m, IsUnit (W m)) ∧ IsWAXDecomp (combiningA1 ℂ Tp Φ L) (entryToMatrix ω) W X := by
  rw [combiningA1_def]; have hKN := (ab1_cond_iff_nat Tp Φ K L).mp hcond
  let Ω := ((Fin Tp ⊕ Fin Φ) × Fin L) × Fin K → ℂ
  let Hpoly := chanPoly (Fin Tp ⊕ Fin Φ) (Fin L) (Fin K)
  let Hstar : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K) ℂ := of fun (m, i) j ↦
    let col_j := finProdFinEquiv.symm ⟨j.1, lt_of_lt_of_le j.2 hKN⟩
    match m with
    | .inl c => if c.1 = 0 then (if i = col_j.2 then 1 else 0)
      else if 1 + waxJ Tp Φ ≤ c.1 ∧ ((c.1 - (1 + waxJ Tp Φ)) / Φ, i) = (col_j.1.1, col_j.2)
        then 1 else 0
    | .inr _ => if (waxQ1 Tp Φ, i) = (col_j.1.1, col_j.2) then 1 else 0
  let ωstar : Ω := fun (row, col) ↦ Hstar row col
  have hωstar : entryToMatrix ωstar = Hstar := by ext; simp [ωstar]
  have hpad_one : ∀ r : Fin Φ, ab1Pad hTp r Hstar = 1 := fun r ↦ by
    ext ⟨s, i⟩ col; dsimp only [ab1Pad]; rw [of_apply, Matrix.one_apply]
    by_cases hlt : (finProdFinEquiv col).1 < K
    · simp only [hlt, ↓reduceDIte]; have hcol := finProdFinEquiv.symm_apply_apply col
      rcases col with ⟨col1, col2⟩; by_cases hs : s.1 < waxQ1 Tp Φ
      · obtain ⟨hc0, hle, hq, _⟩ := ab1Top_p hTp hPhi ⟨s.1, hs⟩ r
        rw [show ab1Pnl hTp r s = .inl (ab1TopPanel hTp ⟨s.1, hs⟩ r) by simp [ab1Pnl, hs]]
        dsimp only [Hstar]; rw [of_apply]
        simp only [hcol, hc0, hle, hq, true_and, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff]
      · have hs_eq : waxQ1 Tp Φ = s.1 := by have := s.2; omega
        rw [show ab1Pnl hTp r s = .inr r by simp [ab1Pnl, hs]]
        dsimp only [Hstar]; rw [of_apply]; simp only [hcol, hs_eq, Prod.mk.injEq, Fin.ext_iff]
    · simp only [hlt, ↓reduceDIte]
  have htgt : ab1Tgt hTp Hstar = of fun i col ↦ if i = col.2 then (1 : ℂ) else 0 := by
    ext i col; dsimp only [ab1Tgt]; rw [of_apply, of_apply]
    by_cases hlt : (finProdFinEquiv col).1 < K <;>
      simp only [hlt, ↓reduceDIte, Hstar, of_apply, finProdFinEquiv.symm_apply_apply col,
        ↓reduceIte]
  have hae_pad : ∀ᵐ (ω : Ω) ∂volume, ∀ r, (ab1Pad hTp r (entryToMatrix ω)).det ≠ 0 :=
    ae_all_iff.mpr fun r ↦ ae_det_ne_zero (ab1Pad hTp r Hpoly)
      (fun ω ↦ by rw [map_ab1Pad, map_chanPoly]) (ω₀ := ωstar)
      (by rw [hωstar, hpad_one r, det_one]; exact one_ne_zero)
  have hae_blk : ∀ᵐ (ω : Ω) ∂volume, ∀ r s, (ab1Blk hTp r (entryToMatrix ω) s).det ≠ 0 := by
    simp only [ae_all_iff]; intro r s
    refine ae_det_ne_zero (ab1Blk hTp r Hpoly s) (fun ω ↦ by rw [map_ab1Blk, map_chanPoly])
      (ω₀ := ωstar) ?_
    rw [hωstar, show ab1Blk hTp r Hstar s = 1 by
      ext i i'; simp [ab1Blk, hpad_one r, adjugate_one, htgt, Matrix.one_apply], det_one]
    exact one_ne_zero
  refine valid_of_ae (isUnit_topPanelBlock_tildeA1 ℂ Tp Φ) (.inl ⟨0, hTp⟩) ?_
  filter_upwards [hae_pad, hae_blk] with ω hdet_pad hdet_blk; let H := entryToMatrix ω
  let U (r : Fin Φ) (s : Fin (waxQ1 Tp Φ + 1)) := ((ab1Pad hTp r H).det)⁻¹ • ab1Blk hTp r H s
  have hU_unit : ∀ r s, IsUnit (U r s) := fun r s ↦ isUnit_of_det_ne_zero <| by
    rw [det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero L (inv_ne_zero (hdet_pad r))) (hdet_blk r s)
  have hU_sum : ∀ r, ∑ s, U r s * panelBlock H (ab1Pnl hTp r s) =
      panelBlock H (.inl ⟨0, hTp⟩) := fun r ↦ by
    have hadj : (ab1Tgt hTp H * (ab1Pad hTp r H).adjugate) * ab1Pad hTp r H =
        (ab1Pad hTp r H).det • ab1Tgt hTp H := by
      rw [Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
    ext i j; let col_j := finProdFinEquiv.symm ⟨j.1, lt_of_lt_of_le j.2 hKN⟩
    have hcol_eq : finProdFinEquiv col_j = ⟨j.1, lt_of_lt_of_le j.2 hKN⟩ :=
      finProdFinEquiv.apply_symm_apply _
    have hcol_lt : (finProdFinEquiv col_j).1 < K := hcol_eq ▸ j.2
    have hcol_fin : (⟨(finProdFinEquiv col_j).1, hcol_lt⟩ : Fin K) = j :=
      Fin.ext (by simpa using congr_arg Fin.val hcol_eq)
    have hent := congr_fun (congr_fun hadj i) col_j
    rw [show ((ab1Tgt hTp H * (ab1Pad hTp r H).adjugate) * ab1Pad hTp r H) i col_j =
          (∑ s, ab1Blk hTp r H s * panelBlock H (ab1Pnl hTp r s)) i j by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun i' _ ↦ by
          simp only [ab1Blk, ab1Pad, of_apply, hcol_lt, ↓reduceDIte, hcol_fin, panelBlock_apply],
      show ((ab1Pad hTp r H).det • ab1Tgt hTp H) i col_j =
          (ab1Pad hTp r H).det * panelBlock H (.inl ⟨0, hTp⟩) i j by
        dsimp only [ab1Tgt]; simp only [Matrix.smul_apply, smul_eq_mul, of_apply, hcol_lt,
          ↓reduceDIte, hcol_fin, panelBlock_apply]] at hent
    simp only [U, Matrix.smul_mul, ← Finset.smul_sum, Matrix.smul_apply, smul_eq_mul]
    rw [hent, inv_mul_cancel_left₀ (hdet_pad r)]
  let V : Fin Tp ⊕ Fin Φ → Matrix (Fin L) (Fin L) ℂ := fun
    | .inl c => if c.1 = 0 then 1 else if hle : 1 + waxJ Tp Φ ≤ c.1 then
        -U ⟨(c.1 - (1 + waxJ Tp Φ)) % Φ, Nat.mod_lt _ hPhi⟩
          (Fin.castSucc ⟨(c.1 - (1 + waxJ Tp Φ)) / Φ, by
            have := one_add_waxJ_add_waxQ1_mul hTp (Φ := Φ); have := c.2
            exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩) else 1
    | .inr r => U r (Fin.last (waxQ1 Tp Φ))
  have hVu : ∀ m, IsUnit (V m) := fun
    | .inl c => by dsimp only [V]; split_ifs <;>
        first | exact isUnit_one | exact (hU_unit _ _).neg
    | .inr r => hU_unit r (Fin.last (waxQ1 Tp Φ))
  refine ⟨V, hVu, (ab1_faceSplit_eq_zero_iff hTp V H).mpr fun r ↦ ?_⟩
  have hVq : ∀ q, V (.inl (ab1TopPanel hTp q r)) = -U r q.castSucc := fun q ↦ by
    obtain ⟨hc0, hle, hdiv, hmod⟩ := ab1Top_p hTp hPhi q r
    dsimp only [V]; simp only [hc0, ↓reduceIte, hle, ↓reduceDIte]
    exact congrArg (- ·) (congrArg₂ U (Fin.ext hmod) (Fin.ext hdiv))
  have hr_eq := hU_sum r; rw [Fin.sum_univ_castSucc] at hr_eq
  simp only [show ∀ q : Fin (waxQ1 Tp Φ), ab1Pnl hTp r q.castSucc =
      .inl (ab1TopPanel hTp q r) from fun q ↦ by simp [ab1Pnl, q.2],
    show ab1Pnl hTp r (Fin.last (waxQ1 Tp Φ)) = .inr r by simp [ab1Pnl]] at hr_eq
  rw [show V (.inl ⟨0, hTp⟩) = 1 by simp [V], Matrix.one_mul,
    show V (.inr r) = U r (Fin.last (waxQ1 Tp Φ)) from rfl, ← hr_eq,
    show (∑ q, V (.inl (ab1TopPanel hTp q r)) * panelBlock H (.inl (ab1TopPanel hTp q r))) =
      -∑ q, U r q.castSucc * panelBlock H (.inl (ab1TopPanel hTp q r)) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [hVq q, Matrix.neg_mul]]; abel
/-- Concrete non-vacuity witness for Proposition 3 (`M_P = 5, T_P = 3, Φ = 2, K = 4, L = 2`). -/
theorem prop_Ab1_witness : waxQ1 3 2 = 1 ∧ achievableTradeoff 5 3 4 2 ∧
    IsValidWAXCombining (Fin 4) (combiningA1 ℂ 3 2 2) := by
  have hQ1 : waxQ1 3 2 = 1 := by rw [waxQ1_def]
  have hcond : (4 : ℝ) / (1 + (waxQ1 3 2 : ℝ)) ≤ (2 : ℝ) := by rw [hQ1]; norm_num
  exact ⟨hQ1, (ab1_cond_iff_achievableTradeoff (by decide) (by decide) (by decide)).mp hcond,
    (prop_Ab1 (by decide) (by decide) hcond).1⟩

end SparseCombiningA1

/-! ### 3. Section IV-B and Appendix B: Second sparse combining construction (Proposition 4) -/

section SparseCombiningA2

/-- `topPanelBlock (tildeA2 Tp Φ α)` equals `1` and is invertible. -/
theorem isUnit_topPanelBlock_tildeA2 {R : Type*} [CommRing R] (Tp Φ : ℕ) (α : ℕ → R) :
    IsUnit (topPanelBlock (tildeA2 Tp Φ α)) := by
  rw [tildeA2_def, topPanelBlock_fromBotPanelBlock]; exact isUnit_one
/-- Top-panel index `1 + g.1` associated with column group `g : Fin (Tp - 1)` in `tildeA2`. -/
def ab2GroupTopPanel {Tp : ℕ} (hTp : 1 < Tp) (g : Fin (Tp - 1)) : Fin Tp := ⟨1 + g.1, by omega⟩
/-- Number of equations `q_g ∈ {Q₂ - 1, Q₂}` in group `g : Fin (Tp - 1)` of `tildeA2`. -/
def ab2GroupLen (Tp Φ : ℕ) (g : Fin (Tp - 1)) : ℕ :=
  if g.1 < waxPi Tp Φ then waxQ2 Tp Φ else waxQ2 Tp Φ - 1
/-- Every group size `ab2GroupLen Tp Φ g` is at most `waxQ2 Tp Φ`. -/
theorem ab2GroupLen_le (Tp Φ : ℕ) (g : Fin (Tp - 1)) : ab2GroupLen Tp Φ g ≤ waxQ2 Tp Φ := by
  dsimp [ab2GroupLen]; split_ifs <;> omega
private lemma ab2Row_lt_iff {Tp Φ s : ℕ} (hTp : 1 < Tp) (hPhi : 0 < Φ) (g : Fin (Tp - 1)) :
    s * (Tp - 1) + g.1 < Φ ↔ s < ab2GroupLen Tp Φ g := by
  have h1 := waxQ2_sub_one_mul_add_waxPi hTp hPhi; have h2 := (waxPi_pos_and_le hTp hPhi).2
  have hq := waxQ2_pos hTp hPhi; have hg2 := g.2
  have h3 : waxQ2 Tp Φ * (Tp - 1) = (waxQ2 Tp Φ - 1) * (Tp - 1) + (Tp - 1) := by
    have := Nat.sub_add_cancel hq; nlinarith
  dsimp [ab2GroupLen]; split_ifs with hg <;> constructor <;> intro h
  · by_contra hge; have := Nat.mul_le_mul_right (Tp - 1) (Nat.le_of_not_lt hge); omega
  · have := Nat.mul_le_mul_right (Tp - 1) (show s ≤ waxQ2 Tp Φ - 1 by omega); omega
  · by_contra hge; have := Nat.mul_le_mul_right (Tp - 1) (Nat.le_of_not_lt hge); omega
  · have hmul := Nat.mul_le_mul_right (Tp - 1) h; rw [Nat.succ_mul] at hmul; omega
/-- Bottom-panel row index `s * (Tp - 1) + g` for the `s`-th equation of group `g`. -/
def ab2GroupRow {Tp Φ : ℕ} (hTp : 1 < Tp) (hPhi : 0 < Φ) (g : Fin (Tp - 1))
    (s : Fin (ab2GroupLen Tp Φ g)) : Fin Φ :=
  ⟨s.1 * (Tp - 1) + g.1, (ab2Row_lt_iff hTp hPhi g).mpr s.2⟩
private lemma ab2Row_dm {Tp Φ : ℕ} (hTp : 1 < Tp) (hPhi : 0 < Φ) (g : Fin (Tp - 1))
    (s : Fin (ab2GroupLen Tp Φ g)) : (ab2GroupRow hTp hPhi g s).1 / (Tp - 1) = s.1 ∧
      (ab2GroupRow hTp hPhi g s).1 % (Tp - 1) = g.1 :=
  ⟨by dsimp [ab2GroupRow]; rw [mul_comm s.1 (Tp - 1), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt g.2, add_zero], by dsimp [ab2GroupRow]; rw [Nat.mul_add_mod_of_lt g.2]⟩
private lemma div_lt_ab2Len {Tp Φ : ℕ} (hTp : 1 < Tp) (hPhi : 0 < Φ) (r : Fin Φ) :
    r.1 / (Tp - 1) < ab2GroupLen Tp Φ ⟨r.1 % (Tp - 1), Nat.mod_lt _ (by omega)⟩ :=
  (ab2Row_lt_iff hTp hPhi _).mp <| by
    dsimp only; have h := Nat.div_add_mod r.1 (Tp - 1); rw [mul_comm] at h; exact h.symm ▸ r.2
/-- Decoupling of `tildeA2` into `Tp - 1` column groups (`\eqref{eq:New_Ab2_form}`, l. 704). -/
theorem ab2_faceSplit_eq_zero_iff_groups {Tp Φ L : ℕ} {k R : Type*} [CommRing R]
    (hTp : 1 < Tp) (hPhi : 0 < Φ) (α : ℕ → R) (V : Fin Tp ⊕ Fin Φ → Matrix (Fin L) (Fin L) R)
    (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) k R) :
    blockRowMatrix V * panelFaceSplit (reducedNullMatrix (tildeA2 Tp Φ α)) H = 0 ↔
      ∀ (g : Fin (Tp - 1)) (s : Fin (ab2GroupLen Tp Φ g)),
        α s.1 • (V (Sum.inl ⟨0, Nat.zero_lt_of_lt hTp⟩) *
            panelBlock H (Sum.inl ⟨0, Nat.zero_lt_of_lt hTp⟩)) +
          V (Sum.inl (ab2GroupTopPanel hTp g)) * panelBlock H (Sum.inl (ab2GroupTopPanel hTp g)) =
        V (Sum.inr (ab2GroupRow hTp hPhi g s)) *
          panelBlock H (Sum.inr (ab2GroupRow hTp hPhi g s)) := by
  have hd : 0 < Tp - 1 := by omega
  have hTp0 : 0 < Tp := Nat.zero_lt_of_lt hTp; rw [tildeA2_def, faceSplit_bot_iff]
  have hrow : ∀ r : Fin Φ,
      (∑ c : Fin Tp, tildeAB2 Tp Φ α r c • (V (.inl c) * panelBlock H (.inl c))) =
        α (r.1 / (Tp - 1)) • (V (.inl ⟨0, hTp0⟩) * panelBlock H (.inl ⟨0, hTp0⟩)) +
          V (.inl (ab2GroupTopPanel hTp ⟨r.1 % (Tp - 1), Nat.mod_lt _ hd⟩)) *
            panelBlock H (.inl (ab2GroupTopPanel hTp ⟨r.1 % (Tp - 1), Nat.mod_lt _ hd⟩)) :=
    fun r ↦ by
      let c₀ : Fin Tp := ⟨0, hTp0⟩
      let c₁ : Fin Tp := ab2GroupTopPanel hTp ⟨r.1 % (Tp - 1), Nat.mod_lt _ hd⟩
      have hc₁_ne : c₁ ≠ c₀ := fun h ↦ by
        have hv := congr_arg Fin.val h; simp only [c₁, c₀, ab2GroupTopPanel] at hv; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
        show tildeAB2 Tp Φ α r c₀ = α (r.1 / (Tp - 1)) by simp [c₀]]; congr 1
      rw [Finset.sum_eq_single c₁ (fun c hc hne ↦ by
          have hc0 : c.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hc).1 (Fin.ext h)
          have hm : r.1 % (Tp - 1) ≠ c.1 - 1 := fun h ↦ hne (Fin.ext <| by
            simp only [c₁, ab2GroupTopPanel]; omega)
          simp [tildeAB2_apply, hc0, hm])
        (fun hnot ↦ (hnot (Finset.mem_erase.mpr ⟨hc₁_ne, Finset.mem_univ c₁⟩)).elim)]
      have hv : c₁.1 ≠ 0 ∧ r.1 % (Tp - 1) = c₁.1 - 1 := by simp only [c₁, ab2GroupTopPanel]; omega
      rw [show tildeAB2 Tp Φ α r c₁ = 1 by simp [tildeAB2_apply, hv.1, hv.2], one_smul]
  simp only [hrow]; refine ⟨fun h g s ↦ ?_, fun h r ↦ ?_⟩
  · have hr := h (ab2GroupRow hTp hPhi g s); obtain ⟨hdiv, hmod⟩ := ab2Row_dm hTp hPhi g s
    rwa [hdiv, show (⟨(ab2GroupRow hTp hPhi g s).1 % (Tp - 1), Nat.mod_lt _ hd⟩ :
      Fin (Tp - 1)) = g from Fin.ext hmod] at hr
  · let g : Fin (Tp - 1) := ⟨r.1 % (Tp - 1), Nat.mod_lt _ hd⟩
    let s : Fin (ab2GroupLen Tp Φ g) := ⟨r.1 / (Tp - 1), div_lt_ab2Len hTp hPhi r⟩
    have hrow_eq : ab2GroupRow hTp hPhi g s = r := Fin.ext <| by
      dsimp only [ab2GroupRow, g, s]
      have hdiv := Nat.div_add_mod r.1 (Tp - 1); rw [mul_comm] at hdiv; exact hdiv
    simpa [g, s, hrow_eq] using h g s
/-- Right-hand side matrix `[α₁(H̃₂ - H̃₀) ... α_q(H̃_{q+1} - H̃₀)]` in `\eqref{eq:W1_Ab2}`. -/
def ab2Rhs {q : ℕ} {l r_rem R : Type*} [Sub R] [Mul R] (α : ℕ → R) (Htil0 : Matrix l r_rem R)
    (Htil : Fin q → Matrix l r_rem R) : Matrix l (Fin q × r_rem) R :=
  of fun i (s, u) ↦ α s.1 * (Htil s i u - Htil0 i u)
/-- Entrywise evaluation of `ab2Rhs`. -/
@[simp, grind =] theorem ab2Rhs_apply {q : ℕ} {l r_rem R : Type*} [Sub R] [Mul R] (α : ℕ → R)
    (Htil0 : Matrix l r_rem R) (Htil : Fin q → Matrix l r_rem R) (i : l) (s : Fin q) (u : r_rem) :
    ab2Rhs α Htil0 Htil i (s, u) = α s.1 * (Htil s i u - Htil0 i u) := by rfl
/-- Equivalence between `\eqref{eq:set_eq_Ab2}` and `\eqref{eq:W1_Ab2}` (`main.tex` 748–757). -/
theorem ab2_reduced_system_iff {q : ℕ} {l r_rem R : Type*} [Fintype l] [DecidableEq l]
    [CommRing R] (α : ℕ → R) (Htil0 : Matrix l r_rem R) (Htil : Fin q → Matrix l r_rem R)
    (V₁ : Matrix l l R) (Vi : Fin q → Matrix l l R) :
    (∀ s : Fin q, V₁ + Vi s = α s.1 • (1 : Matrix l l R) ∧ Vi s * Htil s = α s.1 • Htil0) ↔
      (∀ s : Fin q, Vi s = α s.1 • (1 : Matrix l l R) - V₁) ∧
        V₁ * horizConcat Htil = ab2Rhs α Htil0 Htil := by
  have h1 : ∀ s : Fin q, V₁ + Vi s = α s.1 • (1 : Matrix l l R) ↔
      Vi s = α s.1 • (1 : Matrix l l R) - V₁ :=
    fun s ↦ ⟨eq_sub_of_add_eq', fun h ↦ by rw [h, add_sub_cancel]⟩
  have h2 : (∀ s : Fin q, V₁ * Htil s = α s.1 • (Htil s - Htil0)) ↔
      V₁ * horizConcat Htil = ab2Rhs α Htil0 Htil :=
    ⟨fun h ↦ by ext i ⟨s, u⟩; simpa [Matrix.mul_apply] using congr_fun (congr_fun (h s) i) u,
     fun h s ↦ by ext i u; simpa [Matrix.mul_apply] using congr_fun (congr_fun h i) (s, u)⟩
  refine ⟨fun h ↦ ⟨fun s ↦ (h1 s).mp (h s).1, h2.mp fun s ↦ ?_⟩,
    fun ⟨hVi, hcal⟩ s ↦ ⟨(h1 s).mpr (hVi s), ?_⟩⟩
  · have hs := (h s).2
    rw [(h1 s).mp (h s).1, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hs
    rw [smul_sub, ← hs]; abel
  · rw [hVi s, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, h2.mpr hcal s, smul_sub,
      sub_sub_cancel]
/-- Shifted-weight matrix `[(α₁ - α_i) H̃₂ ... (α_q - α_i) H̃_{q+1}]` in `\eqref{eq:Wi_Ab2}`. -/
def ab2ShiftedHcal {q : ℕ} {l r_rem R : Type*} [Sub R] [Mul R] (α : ℕ → R) (i_idx : Fin q)
    (Htil : Fin q → Matrix l r_rem R) : Matrix l (Fin q × r_rem) R :=
  of fun row (s, u) ↦ (α s.1 - α i_idx.1) * Htil s row u
/-- Entrywise evaluation of `ab2ShiftedHcal`. -/
@[simp, grind =] theorem ab2ShiftedHcal_apply {q : ℕ} {l r_rem R : Type*} [Sub R] [Mul R]
    (α : ℕ → R) (i_idx : Fin q) (Htil : Fin q → Matrix l r_rem R) (row : l) (s : Fin q)
    (u : r_rem) : ab2ShiftedHcal α i_idx Htil row (s, u) =
      (α s.1 - α i_idx.1) * Htil s row u := by rfl
/-- Constant-`H̃₀` block matrix `[α₁ H̃₀ ... α_q H̃₀]` in `\eqref{eq:Wi_Ab2}`. -/
def ab2ConstH0 {q : ℕ} {l r_rem R : Type*} [Mul R] (α : ℕ → R) (Htil0 : Matrix l r_rem R) :
    Matrix l (Fin q × r_rem) R := of fun row (s, u) ↦ α s.1 * Htil0 row u
/-- Entrywise evaluation of `ab2ConstH0`. -/
@[simp, grind =] theorem ab2ConstH0_apply {q : ℕ} {l r_rem R : Type*} [Mul R] (α : ℕ → R)
    (Htil0 : Matrix l r_rem R) (row : l) (s : Fin q) (u : r_rem) :
    ab2ConstH0 α Htil0 row (s, u) = α s.1 * Htil0 row u := by rfl
section PinvFormulas
variable {q : ℕ} {l r_rem R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype l] [Fintype r_rem]
/-- Moore–Penrose pseudoinverse solution formula `\eqref{eq:W1_isol_Ab2}` for `W̃₁⁻¹`. -/
noncomputable def ab2W1Inv (α : ℕ → R) (Htil0 : Matrix l r_rem R)
    (Htil : Fin q → Matrix l r_rem R) (N : Matrix l l R) : Matrix l l R :=
  ab2Rhs α Htil0 Htil * (horizConcat Htil).pinv + N
/-- Moore–Penrose pseudoinverse solution formula for `W̃_{s+2}⁻¹` (`main.tex` lines 771–773). -/
noncomputable def ab2WiInv [DecidableEq l] (α : ℕ → R) (Htil0 : Matrix l r_rem R)
    (Htil : Fin q → Matrix l r_rem R) (N : Matrix l l R) (s : Fin q) : Matrix l l R :=
  α s.1 • (1 : Matrix l l R) - ab2W1Inv α Htil0 Htil N
/-- Full-column-rank `horizConcat Htil` and `N * horizConcat Htil = 0` solves
`\eqref{eq:set_eq_Ab2}`. -/
theorem ab2W1Inv_ab2WiInv_solves_reduced_system [DecidableEq l] (α : ℕ → R)
    (Htil0 : Matrix l r_rem R) (Htil : Fin q → Matrix l r_rem R) {N : Matrix l l R}
    (hinj : Function.Injective (horizConcat Htil).mulVec) (hN : N * horizConcat Htil = 0) :
    ab2W1Inv α Htil0 Htil N * horizConcat Htil = ab2Rhs α Htil0 Htil ∧ ∀ s : Fin q,
        ab2W1Inv α Htil0 Htil N + ab2WiInv α Htil0 Htil N s = α s.1 • (1 : Matrix l l R) ∧
          ab2WiInv α Htil0 Htil N s * Htil s = α s.1 • Htil0 := by
  classical
  have hpinv : (horizConcat Htil).pinv * horizConcat Htil = 1 := by
    rw [pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc]
    exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
      ((isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr hinj))
  have hW1 : ab2W1Inv α Htil0 Htil N * horizConcat Htil = ab2Rhs α Htil0 Htil := by
    rw [ab2W1Inv, Matrix.add_mul, Matrix.mul_assoc, hpinv, Matrix.mul_one, hN, add_zero]
  exact ⟨hW1, (ab2_reduced_system_iff α Htil0 Htil _ _).mpr ⟨fun _ ↦ rfl, hW1⟩⟩
/-- Orthogonal null-space and row-space decomposition `\eqref{eq:Wi_Ab2}` (`main.tex` l. 776). -/
theorem ab2WiInv_eq_proj_decomp [DecidableEq l] (α : ℕ → R) (Htil0 : Matrix l r_rem R)
    (Htil : Fin q → Matrix l r_rem R) (N : Matrix l l R) (i_idx : Fin q) :
    ((1 : Matrix l l R) - horizConcat Htil * (horizConcat Htil).pinv) * horizConcat Htil = 0 ∧
      ab2WiInv α Htil0 Htil N i_idx =
        α i_idx.1 • ((1 : Matrix l l R) - horizConcat Htil * (horizConcat Htil).pinv) - N -
          ab2ShiftedHcal α i_idx Htil * (horizConcat Htil).pinv +
          ab2ConstH0 α Htil0 * (horizConcat Htil).pinv := by
  refine ⟨by rw [Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_self, sub_self], ?_⟩
  rw [ab2WiInv, ab2W1Inv, show ab2Rhs α Htil0 Htil =
      α i_idx.1 • horizConcat Htil + ab2ShiftedHcal α i_idx Htil - ab2ConstH0 α Htil0 by
    ext row ⟨s, u⟩
    simp [ab2Rhs_apply, horizConcat_apply, ab2ShiftedHcal_apply, ab2ConstH0_apply]; ring,
    Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, smul_sub]; abel
end PinvFormulas
/-- Arithmetic characterization of the Proposition 4 trade-off condition `\eqref{eq:cond_Ab2}`. -/
theorem ab2_cond_iff_nat {Tp Φ K L : ℕ} (hTp : 1 < Tp) (hPhi : 0 < Φ) (hLK : L ≤ K) :
    (K : ℝ) / (1 + 1 / (waxQ2 Tp Φ : ℝ)) ≤ L ↔ waxQ2 Tp Φ * (K - L) ≤ L := by
  have hQne : (waxQ2 Tp Φ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (waxQ2_pos hTp hPhi).ne'
  have hQr : (0 : ℝ) < waxQ2 Tp Φ := Nat.cast_pos.mpr (waxQ2_pos hTp hPhi)
  have hsub : ((K - L : ℕ) : ℝ) = (K : ℝ) - L := Nat.cast_sub hLK
  rw [one_add_div hQne, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  refine ⟨fun h ↦ by exact_mod_cast (show ((waxQ2 Tp Φ * (K - L) : ℕ) : ℝ) ≤ L by
      push_cast; rw [hsub]; linarith),
    fun h ↦ by have h' : ((waxQ2 Tp Φ * (K - L) : ℕ) : ℝ) ≤ L := by exact_mod_cast h
               push_cast at h'; rw [hsub] at h'; linarith⟩
/-- Divisibility link (`main.tex` l. 422): for `(Tp - 1) ∣ Φ`, `\eqref{eq:cond_Ab2}` matches
`achievableTradeoff`. -/
theorem ab2_cond_iff_achievableTradeoff {Tp Φ K L : ℕ} (hTp : 1 < Tp) (hPhi : 0 < Φ)
    (hdvd : (Tp - 1) ∣ Φ) :
    (K : ℝ) / (1 + 1 / (waxQ2 Tp Φ : ℝ)) ≤ L ↔ achievableTradeoff (Tp + Φ) Tp K L := by
  rw [achievableTradeoff_def]; rcases hdvd with ⟨m, rfl⟩; have hd : 0 < Tp - 1 := by omega
  have hQ_eq : waxQ2 Tp ((Tp - 1) * m) = m := by
    rw [waxQ2_def, show (Tp - 1) * m + (Tp - 1) - 1 = (Tp - 1) * m + (Tp - 2) by omega,
      Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), add_zero]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hQ_eq ▸ waxQ2_pos hTp hPhi).ne'
  have hd_ne : (Tp : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hTp.ne')
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [show (K : ℝ) / (1 + 1 / (waxQ2 Tp ((Tp - 1) * m) : ℝ)) =
    (K : ℝ) * (((Tp + (Tp - 1) * m : ℕ) : ℝ) - Tp) / (((Tp + (Tp - 1) * m : ℕ) : ℝ) - 1) by
      rw [hQ_eq]; push_cast [Nat.cast_sub (show 1 ≤ Tp by omega)]
      rw [show (Tp : ℝ) + (Tp - 1) * m - 1 = (Tp - 1) * (m + 1) by ring]; field_simp; ring]
private def ab2Sq {p : Type*} {L K : ℕ} {R : Type*} (hLK : L ≤ K)
    (H : Matrix (p × Fin L) (Fin K) R) (m : p) : Matrix (Fin L) (Fin L) R :=
  of fun i j ↦ H (m, i) ⟨j.1, lt_of_lt_of_le j.2 hLK⟩
private def ab2Rem {p : Type*} {L K : ℕ} {R : Type*} (H : Matrix (p × Fin L) (Fin K) R) (m : p) :
    Matrix (Fin L) (Fin (K - L)) R := of fun i u ↦ H (m, i) ⟨L + u.1, by omega⟩
private def ab2Gen {Tp Φ L K : ℕ} {R : Type*} [CommRing R] (hTp : 1 < Tp) (hPhi : 0 < Φ)
    (hLK : L ≤ K) (m_a m_b : Fin Tp ⊕ Fin Φ) (αR : ℕ → R) (diagR : R)
    (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K) R) (g : Fin (Tp - 1)) :
    Matrix (Fin L) (Fin L) R := of fun i col ↦
  if hcol : col.1 < ab2GroupLen Tp Φ g * (K - L) then
    have hr_pos : 0 < K - L := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hcol
    let s : Fin (ab2GroupLen Tp Φ g) :=
      ⟨col.1 / (K - L), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hcol)⟩
    let u : Fin (K - L) := ⟨col.1 % (K - L), Nat.mod_lt _ hr_pos⟩
    let m_s : Fin Tp ⊕ Fin Φ := .inr (ab2GroupRow hTp hPhi g s)
    αR s.1 * (ab2Sq hLK H m_b).det *
      ((ab2Sq hLK H m_a).det * ((ab2Sq hLK H m_s).adjugate * ab2Rem H m_s) i u -
        (ab2Sq hLK H m_s).det * ((ab2Sq hLK H m_a).adjugate * ab2Rem H m_a) i u)
  else if i = col then diagR else 0
private abbrev ab2Pad {Tp Φ L K : ℕ} {R : Type*} [CommRing R] (hTp : 1 < Tp) (hPhi : 0 < Φ)
    (hLK : L ≤ K) (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K) R) (g : Fin (Tp - 1)) :=
  ab2Gen hTp hPhi hLK (.inl (ab2GroupTopPanel hTp g)) (.inl ⟨0, Nat.zero_lt_of_lt hTp⟩)
    (fun _ ↦ 1) 1 H g
private abbrev ab2RhsP {Tp Φ L K : ℕ} {R : Type*} [CommRing R] (hTp : 1 < Tp) (hPhi : 0 < Φ)
    (hLK : L ≤ K) (αR : ℕ → R) (c₀R : R) (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K) R)
    (g : Fin (Tp - 1)) :=
  ab2Gen hTp hPhi hLK (.inl ⟨0, Nat.zero_lt_of_lt hTp⟩) (.inl (ab2GroupTopPanel hTp g)) αR c₀R H g
private lemma map_ab2Sq {p : Type*} {L K : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hLK : L ≤ K) (H : Matrix (p × Fin L) (Fin K) R) (m : p) :
    φ.mapMatrix (ab2Sq hLK H m) = ab2Sq hLK (H.map φ) m := by ext; simp [ab2Sq]
private lemma mapMatrix_smul {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    (φ : R →+* S) (c : R) (M : Matrix n n R) : φ.mapMatrix (c • M) = φ c • φ.mapMatrix M := by
  ext i j; simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]
private lemma map_ab2Gen {Tp Φ L K : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hTp : 1 < Tp) (hPhi : 0 < Φ) (hLK : L ≤ K) (m_a m_b : Fin Tp ⊕ Fin Φ) (αR : ℕ → R)
    (diagR : R) (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K) R) (g : Fin (Tp - 1)) :
    φ.mapMatrix (ab2Gen hTp hPhi hLK m_a m_b αR diagR H g) =
      ab2Gen hTp hPhi hLK m_a m_b (fun q ↦ φ (αR q)) (φ diagR) (H.map φ) g := by
  have hadj : ∀ m, ((ab2Sq hLK H m).adjugate * ab2Rem H m).map φ =
      (ab2Sq hLK (H.map φ) m).adjugate * ab2Rem (H.map φ) m := fun m ↦ by
    have hrem : (ab2Rem H m).map φ = ab2Rem (H.map φ) m := by ext; simp [ab2Rem]
    rw [Matrix.map_mul, hrem]; congr 1; change φ.mapMatrix (ab2Sq hLK H m).adjugate = _
    rw [RingHom.map_adjugate, map_ab2Sq]
  ext i col; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ab2Gen, of_apply]
  split_ifs with hcol
  · simp only [map_mul, map_sub, RingHom.map_det, map_ab2Sq]
    congr 3 <;> exact congr_fun (congr_fun (hadj _) i) _
  · rfl
  · simp
private lemma exists_fresh (Q : ℕ) (α : ℕ → ℂ) : ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ q < Q, c₀ ≠ α q := by
  let S_bad : Finset ℂ := insert 0 ((Finset.range Q).image α)
  have hex : ∃ n : Fin (S_bad.card + 1), ((n.1 : ℂ)) ∉ S_bad := by
    by_contra hall; push Not at hall
    have hcard := Fintype.card_le_of_injective (fun n : Fin (S_bad.card + 1) ↦
      (⟨(n.1 : ℂ), hall n⟩ : S_bad)) fun a b h ↦
        Fin.ext (Nat.cast_injective (congr_arg Subtype.val h))
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard; omega
  rcases hex with ⟨n, hn⟩
  refine ⟨(n.1 : ℂ), fun h0 ↦ hn (Finset.mem_insert.mpr (.inl h0)), fun q hq h ↦
    hn (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, h.symm⟩))⟩
private def ab2Testω {Tp Φ L K : ℕ} (rem0 : Fin L → Fin (K - L) → ℂ)
    (remS : ℕ → Fin L → Fin (K - L) → ℂ) : ((Fin Tp ⊕ Fin Φ) × Fin L) × Fin K → ℂ :=
  fun ((m, i), j) ↦ if hj : j.1 < L then (if i.1 = j.1 then 1 else 0) else
    let u : Fin (K - L) := ⟨j.1 - L, by omega⟩
    match m with | .inl c => if c.1 = 0 then rem0 i u else 0 | .inr r => remS (r.1 / (Tp - 1)) i u
private lemma ab2Sq_test {Tp Φ L K : ℕ} (hLK : L ≤ K) (rem0 : Fin L → Fin (K - L) → ℂ)
    (remS : ℕ → Fin L → Fin (K - L) → ℂ) (m : Fin Tp ⊕ Fin Φ) :
    ab2Sq hLK (entryToMatrix (ab2Testω rem0 remS)) m = 1 := by
  ext i j; simp [ab2Sq, ab2Testω, Matrix.one_apply, Fin.ext_iff]
private lemma ab2Gen_test {Tp Φ L K : ℕ} (hTp : 1 < Tp) (hPhi : 0 < Φ) (hLK : L ≤ K)
    (rem0 : Fin L → Fin (K - L) → ℂ) (remS : ℕ → Fin L → Fin (K - L) → ℂ)
    (c_a c_b : Fin Tp) (αC : ℕ → ℂ) (dC : ℂ) (g : Fin (Tp - 1)) (i col : Fin L) :
    ab2Gen hTp hPhi hLK (.inl c_a) (.inl c_b) αC dC
      (entryToMatrix (ab2Testω rem0 remS)) g i col =
      if hcol : col.1 < ab2GroupLen Tp Φ g * (K - L) then
        have hr_pos : 0 < K - L := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hcol
        let u : Fin (K - L) := ⟨col.1 % (K - L), Nat.mod_lt _ hr_pos⟩
        αC (col.1 / (K - L)) * (remS (col.1 / (K - L)) i u - if c_a.1 = 0 then rem0 i u else 0)
      else if i = col then dC else 0 := by
  have hrem : ∀ m : Fin Tp ⊕ Fin Φ, ab2Rem (entryToMatrix (ab2Testω rem0 remS)) m = of fun i' u ↦
      match m with | .inl c => if c.1 = 0 then rem0 i' u else 0
                   | .inr r => remS (r.1 / (Tp - 1)) i' u :=
    fun m ↦ by ext i' u; simp [ab2Rem, ab2Testω]
  simp only [ab2Gen, ab2Sq_test hLK rem0 remS, det_one, adjugate_one, Matrix.one_mul, mul_one,
    one_mul, hrem, of_apply]
  by_cases hcol : col.1 < ab2GroupLen Tp Φ g * (K - L)
  · simp only [hcol, ↓reduceDIte]
    rw [(ab2Row_dm hTp hPhi g
      ⟨col.1 / (K - L), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hcol)⟩).1]
  · simp only [hcol, ↓reduceDIte]
/-- **Proposition 4**: Validity of `combiningA2` and arbitrary `W₁` a.e.
under `\eqref{eq:cond_Ab2}` for nonzero pairwise distinct weights `α 0, ..., α (Q₂ - 1)`. -/
theorem prop_Ab2 {Tp Φ L K : ℕ} {α : ℕ → ℂ} (hTp : 1 < Tp) (hPhi : 0 < Φ) (hLK : L ≤ K)
    (hcond : (K : ℝ) / (1 + 1 / (waxQ2 Tp Φ : ℝ)) ≤ L) (hα_ne : ∀ q < waxQ2 Tp Φ, α q ≠ 0)
    (hα_inj : ∀ q₁ < waxQ2 Tp Φ, ∀ q₂ < waxQ2 Tp Φ, q₁ ≠ q₂ → α q₁ ≠ α q₂) :
    IsValidWAXCombining (Fin K) (combiningA2 Tp Φ L α) ∧
      ∀ᵐ ω ∂stdComplexGaussianMeasure ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K),
        ∀ W₁ : Matrix (Fin L) (Fin L) ℂ, IsUnit W₁ →
          ∃ W X, W (Sum.inl ⟨0, Nat.zero_lt_of_lt hTp⟩) = W₁ ∧ (∀ m, IsUnit (W m)) ∧
            IsWAXDecomp (combiningA2 Tp Φ L α) (entryToMatrix ω) W X := by
  rw [combiningA2_def]
  have hTp0 : 0 < Tp := Nat.zero_lt_of_lt hTp; have hd : 0 < Tp - 1 := by omega
  have hQ2_le : waxQ2 Tp Φ * (K - L) ≤ L := (ab2_cond_iff_nat hTp hPhi hLK).mp hcond
  obtain ⟨c₀, hc₀_ne, hc₀_α⟩ := exists_fresh (waxQ2 Tp Φ) α
  let Ω := ((Fin Tp ⊕ Fin Φ) × Fin L) × Fin K → ℂ
  let Hpoly := chanPoly (Fin Tp ⊕ Fin Φ) (Fin L) (Fin K)
  let qL (g : Fin (Tp - 1)) := ab2GroupLen Tp Φ g
  let αP : ℕ → MvPolynomial (((Fin Tp ⊕ Fin Φ) × Fin L) × Fin K) ℂ := fun q ↦ MvPolynomial.C (α q)
  let c₀P : MvPolynomial (((Fin Tp ⊕ Fin Φ) × Fin L) × Fin K) ℂ := MvPolynomial.C c₀
  have hm_pad : ∀ g (ω : Ω), (MvPolynomial.eval ω).mapMatrix (ab2Pad hTp hPhi hLK Hpoly g) =
      ab2Pad hTp hPhi hLK (entryToMatrix ω) g := fun g ω ↦ by
    rw [ab2Pad, map_ab2Gen, map_one, map_chanPoly]
  have hm_rhs : ∀ g (ω : Ω),
      (MvPolynomial.eval ω).mapMatrix (ab2RhsP hTp hPhi hLK αP c₀P Hpoly g) =
        ab2RhsP hTp hPhi hLK α c₀ (entryToMatrix ω) g := fun g ω ↦ by
    rw [ab2RhsP, map_ab2Gen, map_chanPoly]; simp [αP, c₀P]
  let remS₁ (s : ℕ) (i : Fin L) (u : Fin (K - L)) : ℂ := if i.1 = s * (K - L) + u.1 then 1 else 0
  have hrem₁ : ∀ (αC : ℕ → ℂ) (dC : ℂ) (c_a c_b : Fin Tp) (g : Fin (Tp - 1)),
      ab2Gen hTp hPhi hLK (.inl c_a) (.inl c_b) αC dC (entryToMatrix (ab2Testω 0 remS₁)) g =
        diagonal fun col ↦ if col.1 < qL g * (K - L) then αC (col.1 / (K - L)) else dC :=
    fun αC dC c_a c_b g ↦ by
      ext i col; rw [ab2Gen_test]
      by_cases hcol : col.1 < ab2GroupLen Tp Φ g * (K - L)
      · have hce : (col.1 / (K - L)) * (K - L) + col.1 % (K - L) = col.1 := by
          have := Nat.div_add_mod col.1 (K - L); linarith
        by_cases heq : i = col; · subst heq; simp [hcol, qL, remS₁, hce]
        · rw [diagonal_apply_ne _ heq]; simp [hcol, remS₁, hce, Fin.ext_iff.not.mp heq]
      · by_cases heq : i = col; · subst heq; simp [hcol, qL]
        · rw [diagonal_apply_ne _ heq]; simp [hcol, heq]
  have hae_sq : ∀ᵐ (ω : Ω) ∂volume, ∀ m, (ab2Sq hLK (entryToMatrix ω) m).det ≠ 0 :=
    ae_all_iff.mpr fun m ↦ ae_det_ne_zero (ab2Sq hLK Hpoly m)
      (fun ω ↦ by rw [map_ab2Sq, map_chanPoly]) (ω₀ := ab2Testω 0 remS₁)
      (by rw [ab2Sq_test, det_one]; exact one_ne_zero)
  have hae_pad : ∀ᵐ (ω : Ω) ∂volume, ∀ g, (ab2Pad hTp hPhi hLK (entryToMatrix ω) g).det ≠ 0 :=
    ae_all_iff.mpr fun g ↦ ae_det_ne_zero _ (hm_pad g) (ω₀ := ab2Testω 0 remS₁)
      (by rw [ab2Pad, hrem₁, det_diagonal, Finset.prod_ne_zero_iff]; simp)
  have hae_rhs : ∀ᵐ (ω : Ω) ∂volume,
      ∀ g, (ab2RhsP hTp hPhi hLK α c₀ (entryToMatrix ω) g).det ≠ 0 :=
    ae_all_iff.mpr fun g ↦ ae_det_ne_zero _ (hm_rhs g) (ω₀ := ab2Testω 0 remS₁) <| by
      rw [ab2RhsP, hrem₁, det_diagonal, Finset.prod_ne_zero_iff]; intro col _; split_ifs with hcol
      · exact hα_ne _ ((Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hcol)).trans_le
          (ab2GroupLen_le Tp Φ g))
      · exact hc₀_ne
  have hae_vs : ∀ᵐ (ω : Ω) ∂volume, ∀ (g : Fin (Tp - 1)) (s : Fin (qL g)),
      (α s.1 • ab2Pad hTp hPhi hLK (entryToMatrix ω) g -
        ab2RhsP hTp hPhi hLK α c₀ (entryToMatrix ω) g).det ≠ 0 := by
    simp only [ae_all_iff]; intro g r_idx
    have hr_lt_Q : r_idx.1 < waxQ2 Tp Φ := r_idx.2.trans_le (ab2GroupLen_le Tp Φ g)
    let rem0₂ (i : Fin L) (u : Fin (K - L)) : ℂ := if i.1 = r_idx.1 * (K - L) + u.1 then 1 else 0
    let remS₂ (s : ℕ) (i : Fin L) (u : Fin (K - L)) : ℂ :=
      if s = r_idx.1 then 0 else if i.1 = s * (K - L) + u.1 then 1
      else if i.1 = r_idx.1 * (K - L) + u.1 then -(α s * (α r_idx.1 - α s)⁻¹) else 0
    refine ae_det_ne_zero
      (αP r_idx.1 • ab2Pad hTp hPhi hLK Hpoly g - ab2RhsP hTp hPhi hLK αP c₀P Hpoly g)
      (fun ω ↦ by rw [map_sub, mapMatrix_smul, MvPolynomial.eval_C, hm_pad, hm_rhs])
      (ω₀ := ab2Testω rem0₂ remS₂) ?_
    let d₂ (col : Fin L) : ℂ := if col.1 < qL g * (K - L) then
      (if col.1 / (K - L) = r_idx.1 then α r_idx.1 else α r_idx.1 - α (col.1 / (K - L)))
      else α r_idx.1 - c₀
    have hdiag : α r_idx.1 • ab2Pad hTp hPhi hLK (entryToMatrix (ab2Testω rem0₂ remS₂)) g -
        ab2RhsP hTp hPhi hLK α c₀ (entryToMatrix (ab2Testω rem0₂ remS₂)) g = diagonal d₂ := by
      ext i col; rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ab2Pad, ab2RhsP,
        ab2Gen_test, ab2Gen_test]
      by_cases hcol : col.1 < ab2GroupLen Tp Φ g * (K - L)
      · have hr_pos : 0 < K - L := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hcol
        have hce : (col.1 / (K - L)) * (K - L) + col.1 % (K - L) = col.1 := by
          have := Nat.div_add_mod col.1 (K - L); linarith
        have hc1 : (ab2GroupTopPanel hTp g).1 ≠ 0 := by dsimp [ab2GroupTopPanel]; omega
        simp only [hcol, ↓reduceDIte, one_mul, hc1, ↓reduceIte, sub_zero]
        by_cases hs : col.1 / (K - L) = r_idx.1
        · have hrc : r_idx.1 * (K - L) + col.1 % (K - L) = col.1 := hs ▸ hce
          by_cases heq : i = col; · subst heq; simp [d₂, qL, hcol, rem0₂, remS₂, hs, hrc]
          · rw [diagonal_apply_ne _ heq]; simp [rem0₂, remS₂, hs, hrc, Fin.ext_iff.not.mp heq]
        · have hs_lt_Q : col.1 / (K - L) < waxQ2 Tp Φ :=
            (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hcol)).trans_le (ab2GroupLen_le Tp Φ g)
          have hsub_ne := sub_ne_zero.mpr (hα_inj _ hr_lt_Q _ hs_lt_Q (Ne.symm hs))
          by_cases heq : i = col
          · subst heq; rw [diagonal_apply_eq]
            have hne_r : i.1 ≠ r_idx.1 * (K - L) + i.1 % (K - L) := fun h ↦ hs <|
              Nat.eq_of_mul_eq_mul_right hr_pos (by linarith)
            simp [d₂, qL, hcol, rem0₂, remS₂, hs, hce, hne_r]
          · rw [diagonal_apply_ne _ heq]; dsimp only [rem0₂, remS₂]
            simp only [hs, ↓reduceIte, hce, Fin.ext_iff.not.mp heq]
            by_cases hir : i.1 = r_idx.1 * (K - L) + col.1 % (K - L)
            · simp only [hir, ↓reduceIte]
              linear_combination -α (col.1 / (K - L)) * mul_inv_cancel₀ hsub_ne
            · simp [hir]
      · by_cases heq : i = col; · subst heq; simp [d₂, qL, hcol]
        · rw [diagonal_apply_ne _ heq]; simp [hcol, heq]
    rw [hdiag, det_diagonal, Finset.prod_ne_zero_iff]; intro col _; dsimp only [d₂]
    split_ifs with hcol hs; · exact hα_ne _ hr_lt_Q
    · exact sub_ne_zero.mpr (hα_inj _ hr_lt_Q _
        ((Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hcol)).trans_le (ab2GroupLen_le Tp Φ g))
        (Ne.symm hs))
    · exact sub_ne_zero.mpr (hc₀_α _ hr_lt_Q).symm
  refine valid_of_ae (isUnit_topPanelBlock_tildeA2 Tp Φ α) (.inl ⟨0, hTp0⟩) ?_
  filter_upwards [hae_sq, hae_pad, hae_rhs, hae_vs] with ω hsq hpad hrhs hvs
  let H := entryToMatrix ω; let Sblk (m : Fin Tp ⊕ Fin Φ) := ab2Sq hLK H m
  have hdetS : ∀ m, IsUnit (Sblk m).det := fun m ↦ isUnit_iff_ne_zero.mpr (hsq m)
  have huS_inv : ∀ m, IsUnit (Sblk m)⁻¹ :=
    fun m ↦ isUnit_nonsing_inv (isUnit_of_det_ne_zero (hsq m))
  have huPad_inv : ∀ g, IsUnit (ab2Pad hTp hPhi hLK H g)⁻¹ :=
    fun g ↦ isUnit_nonsing_inv (isUnit_of_det_ne_zero (hpad g))
  let W1_til (g : Fin (Tp - 1)) := ab2RhsP hTp hPhi hLK α c₀ H g * (ab2Pad hTp hPhi hLK H g)⁻¹
  have hW1_unit : ∀ g, IsUnit (W1_til g) :=
    fun g ↦ (isUnit_of_det_ne_zero (hrhs g)).mul (huPad_inv g)
  have hWs_unit : ∀ g (s : Fin (qL g)), IsUnit (α s.1 • 1 - W1_til g) := fun g s ↦ by
    rw [← show (α s.1 • ab2Pad hTp hPhi hLK H g - ab2RhsP hTp hPhi hLK α c₀ H g) *
        (ab2Pad hTp hPhi hLK H g)⁻¹ = α s.1 • 1 - W1_til g by
      rw [Matrix.sub_mul, Matrix.smul_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hpad g))]]
    exact (isUnit_of_det_ne_zero (hvs g s)).mul (huPad_inv g)
  have hW1_mul : ∀ g, W1_til g * ab2Pad hTp hPhi hLK H g = ab2RhsP hTp hPhi hLK α c₀ H g :=
    fun g ↦ by dsimp only [W1_til]; rw [Matrix.mul_assoc,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hpad g)), Matrix.mul_one]
  have hadj_rem : ∀ m, (ab2Sq hLK H m).adjugate * ab2Rem H m =
      (ab2Sq hLK H m).det • ((ab2Sq hLK H m)⁻¹ * ab2Rem H m) := fun m ↦ by
    rw [← Matrix.one_mul (_ * _), ← nonsing_inv_mul _ (hdetS m),
      Matrix.mul_assoc (ab2Sq hLK H m)⁻¹, ← Matrix.mul_assoc (ab2Sq hLK H m), mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  let V : Fin Tp ⊕ Fin Φ → Matrix (Fin L) (Fin L) ℂ := fun
    | .inl c => if c.1 = 0 then 1 * (Sblk (.inl c))⁻¹
        else (-W1_til ⟨c.1 - 1, by omega⟩) * (Sblk (.inl c))⁻¹
    | .inr r =>
        (α (r.1 / (Tp - 1)) • 1 - W1_til ⟨r.1 % (Tp - 1), Nat.mod_lt _ hd⟩) * (Sblk (.inr r))⁻¹
  have hVu : ∀ m, IsUnit (V m) := fun
    | .inl c => by dsimp only [V]; split_ifs; · rw [Matrix.one_mul]; exact huS_inv _
                   · exact (hW1_unit _).neg.mul (huS_inv _)
    | .inr r => (hWs_unit ⟨r.1 % (Tp - 1), Nat.mod_lt _ hd⟩
        ⟨r.1 / (Tp - 1), div_lt_ab2Len hTp hPhi r⟩).mul (huS_inv _)
  refine ⟨V, hVu, (ab2_faceSplit_eq_zero_iff_groups hTp hPhi α V H).mpr fun g s ↦ ?_⟩
  let m₀ : Fin Tp ⊕ Fin Φ := .inl ⟨0, hTp0⟩
  let m₁ : Fin Tp ⊕ Fin Φ := .inl (ab2GroupTopPanel hTp g)
  let m_s : Fin Tp ⊕ Fin Φ := .inr (ab2GroupRow hTp hPhi g s)
  have hV1 : V m₁ = (-W1_til g) * (Sblk m₁)⁻¹ := by
    have hc1 : (ab2GroupTopPanel hTp g).1 ≠ 0 := by dsimp [ab2GroupTopPanel]; omega
    have hsub : (⟨(ab2GroupTopPanel hTp g).1 - 1, by omega⟩ : Fin (Tp - 1)) = g :=
      Fin.ext (by dsimp [ab2GroupTopPanel]; omega)
    dsimp only [V, m₁]; simp only [hc1, ↓reduceIte, hsub]
  have hVs : V m_s = (α s.1 • 1 - W1_til g) * (Sblk m_s)⁻¹ := by
    obtain ⟨hdiv, hmod⟩ := ab2Row_dm hTp hPhi g s; dsimp only [V, m_s]
    rw [hdiv, show (⟨(ab2GroupRow hTp hPhi g s).1 % (Tp - 1), Nat.mod_lt _ hd⟩ :
      Fin (Tp - 1)) = g from Fin.ext hmod]
  ext i j; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    show V m₀ = 1 * (Sblk m₀)⁻¹ by simp [V, m₀], hV1, hVs]
  by_cases hj : j.1 < L
  · have hpnl_sq : ∀ m (U : Matrix (Fin L) (Fin L) ℂ),
        (U * (Sblk m)⁻¹ * panelBlock H m) i j = U i ⟨j.1, hj⟩ := fun m U ↦ by
      rw [show (U * (Sblk m)⁻¹ * panelBlock H m) i j = (U * ((Sblk m)⁻¹ * Sblk m)) i ⟨j.1, hj⟩ by
          rw [Matrix.mul_assoc]; simp only [Matrix.mul_apply, panelBlock_apply, Sblk, ab2Sq,
            of_apply], nonsing_inv_mul _ (hdetS m), Matrix.mul_one]
    rw [hpnl_sq m₀ 1, hpnl_sq m₁ (-W1_til g), hpnl_sq m_s (α s.1 • 1 - W1_til g),
      Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · have hj_ge : L ≤ j.1 := Nat.le_of_not_lt hj
    let u : Fin (K - L) := ⟨j.1 - L, by omega⟩; have hr_pos : 0 < K - L := Nat.zero_lt_of_lt u.2
    have hju : (⟨L + u.1, by omega⟩ : Fin K) = j := Fin.ext (by dsimp only [u]; omega)
    have hpnl_rem : ∀ m (U : Matrix (Fin L) (Fin L) ℂ), (U * (Sblk m)⁻¹ * panelBlock H m) i j =
          (U * ((Sblk m)⁻¹ * ab2Rem H m)) i u := fun m U ↦ by
      rw [Matrix.mul_assoc]; simp only [Matrix.mul_apply, panelBlock_apply, ab2Rem, of_apply, hju]
    have h1 : (s.1 + 1) * (K - L) ≤ ab2GroupLen Tp Φ g * (K - L) := Nat.mul_le_mul_right _ s.2
    have h2 := (Nat.mul_le_mul_right (K - L) (ab2GroupLen_le Tp Φ g)).trans hQ2_le
    have h3 : (s.1 + 1) * (K - L) = s.1 * (K - L) + (K - L) := by ring
    have hc_lt : s.1 * (K - L) + u.1 < ab2GroupLen Tp Φ g * (K - L) := by have := u.2; omega
    let c : Fin L := ⟨s.1 * (K - L) + u.1, lt_of_lt_of_le hc_lt h2⟩
    have hc_div : c.1 / (K - L) = s.1 := by
      dsimp only [c]; rw [mul_comm s.1 _, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt u.2, add_zero]
    let Htil (m : Fin Tp ⊕ Fin Φ) := (Sblk m)⁻¹ * ab2Rem H m
    let D : ℂ := (Sblk m₀).det * (Sblk m₁).det * (Sblk m_s).det
    have hgen_col : ∀ (m_a m_b : Fin Tp ⊕ Fin Φ) (αC : ℕ → ℂ) (dC : ℂ) i',
        ab2Gen hTp hPhi hLK m_a m_b αC dC H g i' c = αC s.1 * (Sblk m_b).det * (Sblk m_a).det *
          (Sblk m_s).det * (Htil m_s i' u - Htil m_a i' u) := fun m_a m_b αC dC i' ↦ by
      have hc_s : (⟨c.1 / (K - L), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc_lt)⟩ :
          Fin (ab2GroupLen Tp Φ g)) = s := Fin.ext hc_div
      have hc_u : (⟨c.1 % (K - L), Nat.mod_lt _ hr_pos⟩ : Fin (K - L)) = u :=
        Fin.ext (Nat.mul_add_mod_of_lt u.2)
      dsimp only [ab2Gen]; rw [of_apply]
      simp only [c, hc_lt, ↓reduceDIte, hc_s, hc_u, hadj_rem, Matrix.smul_apply, smul_eq_mul]
      rw [hc_div]; dsimp only [Htil, Sblk, m_s]; ring
    have hent := congr_fun (congr_fun (hW1_mul g) i) c
    rw [show (W1_til g * ab2Pad hTp hPhi hLK H g) i c =
        D * ((W1_til g * Htil m_s) i u - (W1_til g * Htil m₁) i u) by
      rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ ↦ by
        dsimp only [ab2Pad]; rw [hgen_col]; dsimp [D]; ring,
      show ab2RhsP hTp hPhi hLK α c₀ H g i c = D * (α s.1 * (Htil m_s i u - Htil m₀ i u)) by
        dsimp only [ab2RhsP]; rw [hgen_col]; dsimp [D]; ring] at hent
    have hrel := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hdetS m₀).ne_zero
      (hdetS m₁).ne_zero) (hdetS m_s).ne_zero) hent
    rw [hpnl_rem m₀ 1, hpnl_rem m₁ (-W1_til g), hpnl_rem m_s (α s.1 • 1 - W1_til g),
      Matrix.one_mul, Matrix.neg_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    change α s.1 * Htil m₀ i u + -(W1_til g * Htil m₁) i u =
      α s.1 * Htil m_s i u - (W1_til g * Htil m_s) i u
    linear_combination hrel
/-- Concrete non-vacuity witness for Proposition 4 (`M_P = 5, T_P = 2, Φ = 3, K = 4, L = 3`). -/
theorem prop_Ab2_witness : waxQ2 2 3 = 3 ∧ achievableTradeoff 5 2 4 3 ∧
    IsValidWAXCombining (Fin 4) (combiningA2 2 3 3 (fun q ↦ (q : ℂ) + 1)) := by
  have hQ2 : waxQ2 2 3 = 3 := by rw [waxQ2_def]
  have hcond : (4 : ℝ) / (1 + 1 / (waxQ2 2 3 : ℝ)) ≤ (3 : ℝ) := by rw [hQ2]; norm_num
  exact ⟨hQ2, (ab2_cond_iff_achievableTradeoff (by decide) (by decide) (by decide)).mp hcond,
    (prop_Ab2 (by decide) (by decide) (by decide) hcond (fun q _ ↦ Nat.cast_add_one_ne_zero q)
      (fun _ _ _ _ hne h ↦ hne (Nat.cast_injective (add_right_cancel h)))).1⟩

end SparseCombiningA2

end Papers.arxiv_2309_04297
