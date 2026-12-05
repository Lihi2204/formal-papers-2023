module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Tom Drescher, Tim Netzer,
   "Classifying linear matrix inequalities via abstract operator systems", arXiv:2301.11054v1,
   https://arxiv.org/abs/2301.11054, DOI: https://doi.org/10.1016/j.laa.2023.10.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSystem.Basic
public import PaperLib.Analysis.OperatorSystem.Defs
public import PaperLib.Analysis.OperatorSystem.FreeShadow
public import PaperLib.Analysis.OperatorSystem.Polyhedral
public import PaperLib.Analysis.OperatorSystem.PolyhedralSystem
public import PaperLib.Optimization.Conic.ProperCone
public import Papers.arxiv_2301_11054.CircularConeDeriv
public import Papers.arxiv_2301_11054.CircularConeGeometry

import PaperLib.Analysis.OperatorSystem.Duality
import PaperLib.Analysis.OperatorSystem.FreeDuality
import PaperLib.Analysis.OperatorSystem.ShadowDuality
import PaperLib.Optimization.Conic.Duality
import Papers.arxiv_2301_11054.PolyhedralCones

/-!
# Classification of LMIs and Operator Systems over General Cones

This module formalizes Sections 3.1 and 3.2 of Berger, Drescher, and Netzer,
*Classifying linear matrix inequalities via abstract operator systems* (`arXiv:2301.11054v1`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.11054».weakest_lmi_of_largestOver_eq_freeSpectrahedron`,
  `Papers.«arxiv-2301.11054».strongest_lmi_of_smallestOver_eq_freeSpectrahedron`.
- `Papers.«arxiv-2301.11054».isFreeSpectrahedron_largestOver_iff_polyhedral`,
  `Papers.«arxiv-2301.11054».isFreeSpectrahedron_smallestOver_iff_simplex_of_polyhedral`,
  `Papers.«arxiv-2301.11054».largestOver_eq_diagonal_freeSpectrahedron_of_polyhedral`,
  `Papers.«arxiv-2301.11054».exists_strictly_stronger_lmi_sequence`.
- `Papers.«arxiv-2301.11054».interior_largestOver_subset_iUnion_freeNumericalRange`,
  `Papers.«arxiv-2301.11054».interior_largestOver_subset_iUnion_freeSpectrahedralShadow`,
  `Papers.«arxiv-2301.11054».subset_spectrahedralCone_iff_mem_largestOver_dual`.
- `Papers.«arxiv-2301.11054».nonvacuity_generalCones_classification`,
  `Papers.«arxiv-2301.11054».nonvacuity_generalCones_gencon`.

## Source correspondence

- `OSaNRfinal.tex:154-166` (`\label{ssec:class}`): LMI weakest/strongest characterizations,
  Fritz–Netzer–Thom polyhedral/simplicial criteria, and infinite strictly stronger LMI chains.
- `OSaNRfinal.tex:168-180` (`\label{thm:gencon}`): interior coverage of `largestOver C hC` by
  free numerical ranges (`(i)`) and free spectrahedral shadows (`(ii)`).
- `OSaNRfinal.tex:184-196` (`\label{thm:genspeccontain}`): characterization of `C ⊆ S₁(N)` via
  `largestOver C^\vee`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_11054

open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  OperatorSystemOrder Topology

open OperatorSystemOrder

/-! ### Private Matrix, Cone, and Operator-System Helpers -/

private lemma isHermitian_sum_ofReal_smul {ι n : Type*} [Fintype ι]
    (c : ι → ℝ) (H : ι → Matrix n n ℂ) (hH : ∀ i, (H i).IsHermitian) :
    (∑ i, (c i : ℂ) • H i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hH i).eq]

private lemma isHermitian_kronecker {m n : Type*} {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul]
  rw [mul_comm]
  have ha : star (A i₂ i₁) = A i₁ i₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i₁) i₂
  have hb : star (B j₂ j₁) = B j₁ j₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB j₁) j₂
  rw [ha, hb]

private lemma isHermitian_sum_kronecker {ι m n : Type*} [Fintype ι]
    {A : ι → Matrix m m ℂ} (hA : ∀ i, (A i).IsHermitian)
    {B : ι → Matrix n n ℂ} (hB : ∀ i, (B i).IsHermitian) :
    (∑ i, A i ⊗ₖ B i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (isHermitian_kronecker (hA i) (hB i)).eq

private lemma posSemidef_iff_forall_re_dotProduct_nonneg {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H.PosSemidef ↔ ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ (H *ᵥ v)).re := by
  refine ⟨fun h v ↦ h.re_dotProduct_nonneg v, fun h ↦
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_⟩
  rw [Complex.nonneg_iff]
  exact ⟨h v, ((Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
    (hH.star_dotProduct_mulVec_comm v v)).symm⟩

private lemma re_dotProduct_sum_ofReal_smul {ι n : Type*} [Fintype ι] [Fintype n]
    (c : ι → ℝ) (H : ι → Matrix n n ℂ) (v : n → ℂ) :
    (star v ⬝ᵥ ((∑ i, (c i : ℂ) • H i) *ᵥ v)).re =
      ∑ i, c i * (star v ⬝ᵥ (H i *ᵥ v)).re := by
  have hmul : star v ⬝ᵥ ((∑ i, (c i : ℂ) • H i) *ᵥ v) =
      ∑ i, (c i : ℂ) * (star v ⬝ᵥ (H i *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc (∑ p : n, star (v p) * ∑ q : n, (∑ i, (c i : ℂ) * H i p q) * v q)
        = ∑ p : n, ∑ i, (c i : ℂ) * (star (v p) * ∑ q : n, H i p q * v q) :=
          Finset.sum_congr rfl fun p _ ↦ by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := Finset.sum_comm.trans <|
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hmul, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.mul_re]

private lemma inner_quadVec_eq_re_dotProduct {d s : ℕ}
    (N : Fin d → Matrix (Fin s) (Fin s) ℂ)
    (a : EuclideanSpace ℝ (Fin d)) (v : Fin s → ℂ) :
    inner ℝ a (WithLp.toLp 2 fun i : Fin d ↦ (star v ⬝ᵥ (N i *ᵥ v)).re) =
      (star v ⬝ᵥ ((∑ i : Fin d, (a.ofLp i : ℂ) • N i) *ᵥ v)).re := by
  rw [re_dotProduct_sum_ofReal_smul, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]

private def negContinuousLinearEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E ≃L[ℝ] E where
  toEquiv := Equiv.neg E
  map_add' _ _ := by simp [add_comm]
  map_smul' _ _ := by simp
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

private lemma isRegular_comap_equiv {E F : Type*} [AddCommGroup E] [TopologicalSpace E]
    [Module ℝ E] [AddCommGroup F] [TopologicalSpace F] [Module ℝ F]
    {K : ProperCone ℝ F} (hK : K.IsRegular) (e : E ≃L[ℝ] F) :
    (K.comap e.toContinuousLinearMap).IsRegular :=
  ⟨hK.isSalient.comap_of_injective e.injective, by
    rw [ProperCone.isSolid_iff]
    obtain ⟨u, hu⟩ := hK.isSolid
    refine ⟨e.symm u, ?_⟩
    have hpre : (K.comap e.toContinuousLinearMap : Set E) =
        e.toHomeomorph ⁻¹' (K : Set F) := rfl
    rw [hpre, ← Homeomorph.preimage_interior]
    simpa using hu⟩

private lemma posSemidef_sum_kronecker_levelOne_iff {d r : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (a : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, M i ⊗ₖ
      (coordHermMatrixEquiv d 1
        (Matrix.hermOneContinuousLinearEquiv.symm
          ((euclideanSelfAdjointEquiv d).symm a)) i :
        Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef ↔
      (∑ i : Fin d, (a.ofLp i : ℂ) • M i).PosSemidef := by
  let a₁ := Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv d).symm a)
  let eqv : Fin r ≃ Fin r × Fin 1 :=
    { toFun := fun k ↦ (k, 0), invFun := Prod.fst
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, q⟩ ↦ by fin_cases q; rfl }
  rw [← Matrix.posSemidef_submatrix_equiv eqv]
  suffices h : (∑ i : Fin d, M i ⊗ₖ
      (coordHermMatrixEquiv d 1 a₁ i : Matrix (Fin 1) (Fin 1) ℂ)).submatrix eqv eqv =
      ∑ i : Fin d, (a.ofLp i : ℂ) • M i by rw [h]
  ext k l
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kronecker_apply, eqv,
    Equiv.coe_fn_mk, coordHermMatrixEquiv_one_apply, Matrix.smul_apply, smul_eq_mul, a₁]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact mul_comm _ _

private lemma posSemidef_sum_kronecker_blockDiag_iff {m t r₁ r₂ : ℕ}
    (X : Fin m → Matrix (Fin t) (Fin t) ℂ) (hX : ∀ k, (X k).IsHermitian)
    (A₁ : Fin m → Matrix (Fin r₁) (Fin r₁) ℂ) (hA₁ : ∀ k, (A₁ k).IsHermitian)
    (A₂ : Fin m → Matrix (Fin r₂) (Fin r₂) ℂ) (hA₂ : ∀ k, (A₂ k).IsHermitian) :
    (∑ k : Fin m, X k ⊗ₖ (Matrix.fromBlocks (A₁ k) 0 0 (A₂ k)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).PosSemidef ↔
      (∑ k : Fin m, X k ⊗ₖ A₁ k).PosSemidef ∧ (∑ k : Fin m, X k ⊗ₖ A₂ k).PosSemidef := by
  let M (k : Fin m) := (Matrix.fromBlocks (A₁ k) 0 0 (A₂ k)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
  have hM (k : Fin m) : (M k).IsHermitian := by
    change ((Matrix.fromBlocks (A₁ k) 0 0 (A₂ k)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ = _
    rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_zero, (hA₁ k).eq, (hA₂ k).eq]
  let KM := ∑ k : Fin m, X k ⊗ₖ M k
  let K₁ := ∑ k : Fin m, X k ⊗ₖ A₁ k
  let K₂ := ∑ k : Fin m, X k ⊗ₖ A₂ k
  rw [posSemidef_iff_forall_re_dotProduct_nonneg (isHermitian_sum_kronecker hX hM),
    posSemidef_iff_forall_re_dotProduct_nonneg (isHermitian_sum_kronecker hX hA₁),
    posSemidef_iff_forall_re_dotProduct_nonneg (isHermitian_sum_kronecker hX hA₂)]
  let eProd : (Fin t × Fin r₁) ⊕ (Fin t × Fin r₂) ≃ Fin t × Fin (r₁ + r₂) :=
    (Equiv.prodSumDistrib (Fin t) (Fin r₁) (Fin r₂)).symm.trans
      (Equiv.prodCongr (Equiv.refl (Fin t)) finSumFinEquiv)
  have hquad (w : Fin t × Fin (r₁ + r₂) → ℂ) :
      (star w ⬝ᵥ (KM *ᵥ w)).re =
        (star (fun pa ↦ w (eProd (Sum.inl pa))) ⬝ᵥ
          (K₁ *ᵥ fun pa ↦ w (eProd (Sum.inl pa)))).re +
        (star (fun pb ↦ w (eProd (Sum.inr pb))) ⬝ᵥ
          (K₂ *ᵥ fun pb ↦ w (eProd (Sum.inr pb)))).re := by
    have hc : star w ⬝ᵥ (KM *ᵥ w) =
        star (fun pa ↦ w (eProd (Sum.inl pa))) ⬝ᵥ
          (K₁ *ᵥ fun pa ↦ w (eProd (Sum.inl pa))) +
        star (fun pb ↦ w (eProd (Sum.inr pb))) ⬝ᵥ
          (K₂ *ᵥ fun pb ↦ w (eProd (Sum.inr pb))) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← eProd.sum_comp, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun ⟨p, a₁⟩ _ ↦ ?_) (Finset.sum_congr rfl fun ⟨p, b₁⟩ _ ↦ ?_)
      · congr 1; rw [← eProd.sum_comp, Fintype.sum_sum_type]
        have hr : ∑ x : Fin t × Fin r₂,
            KM (eProd (Sum.inl (p, a₁))) (eProd (Sum.inr x)) * w (eProd (Sum.inr x)) = 0 :=
          Finset.sum_eq_zero fun ⟨q, b₂⟩ _ ↦ by simp [KM, M, eProd, Matrix.sum_apply]
        rw [hr, add_zero]
        exact Finset.sum_congr rfl fun ⟨q, a₂⟩ _ ↦ by simp [KM, K₁, M, eProd, Matrix.sum_apply]
      · congr 1; rw [← eProd.sum_comp, Fintype.sum_sum_type]
        have hl : ∑ x : Fin t × Fin r₁,
            KM (eProd (Sum.inr (p, b₁))) (eProd (Sum.inl x)) * w (eProd (Sum.inl x)) = 0 :=
          Finset.sum_eq_zero fun ⟨q, a₂⟩ _ ↦ by simp [KM, M, eProd, Matrix.sum_apply]
        rw [hl, zero_add]
        exact Finset.sum_congr rfl fun ⟨q, b₂⟩ _ ↦ by simp [KM, K₂, M, eProd, Matrix.sum_apply]
    rw [hc, Complex.add_re]
  refine ⟨fun h ↦ ⟨fun w₁ ↦ ?_, fun w₂ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ w ↦ by rw [hquad w]; exact add_nonneg (h₁ _) (h₂ _)⟩
  · let w : Fin t × Fin (r₁ + r₂) → ℂ := fun x ↦ Sum.elim w₁ 0 (eProd.symm x)
    have hw := h w; rw [hquad w] at hw
    have hw₁ : (fun pa ↦ w (eProd (Sum.inl pa))) = w₁ := funext fun _ ↦ by simp [w]
    have hw₂ : (fun pb ↦ w (eProd (Sum.inr pb))) = 0 := funext fun _ ↦ by simp [w]
    simpa [hw₁, hw₂] using hw
  · let w : Fin t × Fin (r₁ + r₂) → ℂ := fun x ↦ Sum.elim 0 w₂ (eProd.symm x)
    have hw := h w; rw [hquad w] at hw
    have hw₁ : (fun pa ↦ w (eProd (Sum.inl pa))) = 0 := funext fun _ ↦ by simp [w]
    have hw₂ : (fun pb ↦ w (eProd (Sum.inr pb))) = w₂ := funext fun _ ↦ by simp [w]
    simpa [hw₁, hw₂] using hw

private lemma mem_freeSpectrahedralSet_blockDiag {d r₁ r₂ s : ℕ}
    (M₁ : Fin d → Matrix (Fin r₁) (Fin r₁) ℂ) (hM₁ : ∀ i, (M₁ i).IsHermitian)
    (M₂ : Fin d → Matrix (Fin r₂) (Fin r₂) ℂ) (hM₂ : ∀ i, (M₂ i).IsHermitian)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :
    A ∈ Matrix.freeSpectrahedralSet
      (fun i ↦ (Matrix.fromBlocks (M₁ i) 0 0 (M₂ i)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm) s ↔
      A ∈ Matrix.freeSpectrahedralSet M₁ s ∧ A ∈ Matrix.freeSpectrahedralSet M₂ s := by
  simp only [Matrix.mem_freeSpectrahedralSet_iff]
  exact posSemidef_sum_kronecker_blockDiag_iff
    (fun i ↦ (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ))
    (fun i ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv d s A i).prop)
    M₁ hM₁ M₂ hM₂

/-! ### Section 3.1: Operator Systems and Classification of LMIs -/

section Classification

/-- **Weakest LMI realization**: if `largestOver C hC = freeSpectrahedron N hN hRegN`, then
every Hermitian matrix tuple `M` defining `C` compresses onto `N` via finitely many Kraus
matrices `V j` with `∑ j, (V j)ᴴ * M i * V j = N i`. -/
theorem weakest_lmi_of_largestOver_eq_freeSpectrahedron {d r₁ r₂ : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))} (hC : C.IsRegular)
    {N : Fin d → Matrix (Fin r₂) (Fin r₂) ℂ} (hN : ∀ i, (N i).IsHermitian)
    (hRegN : (ProperCone.spectrahedralCone N hN).IsRegular)
    (hlrg : largestOver C hC = freeSpectrahedron N hN hRegN)
    (M : Fin d → Matrix (Fin r₁) (Fin r₁) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hMC : ProperCone.spectrahedralCone M hM = C) :
    ∃ (m : ℕ) (V : Fin m → Matrix (Fin r₁) (Fin r₂) ℂ),
      ∀ i : Fin d, ∑ j : Fin m, (V j)ᴴ * M i * V j = N i := by
  have hRegM : (ProperCone.spectrahedralCone M hM).IsRegular := hMC.symm ▸ hC
  have hle : freeSpectrahedron M hM hRegM ≤ freeSpectrahedron N hN hRegN := by
    rw [← hlrg, le_largestOver_iff, levelOne_freeSpectrahedron, hMC]
  exact (freeSpectrahedron_le_iff_exists_kraus M hM hRegM N hN hRegN).mp hle

/-- **Strongest LMI realization**: if `smallestOver C hC = freeSpectrahedron M hM hRegM`, then
from `M` one obtains every Hermitian matrix tuple `N` defining `C` via finitely many Kraus
compressions `∑ j, (V j)ᴴ * M i * V j = N i`. -/
theorem strongest_lmi_of_smallestOver_eq_freeSpectrahedron {d r₁ r₂ : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))} (hC : C.IsRegular)
    {M : Fin d → Matrix (Fin r₁) (Fin r₁) ℂ} (hM : ∀ i, (M i).IsHermitian)
    (hRegM : (ProperCone.spectrahedralCone M hM).IsRegular)
    (hsml : smallestOver C hC = freeSpectrahedron M hM hRegM)
    (N : Fin d → Matrix (Fin r₂) (Fin r₂) ℂ) (hN : ∀ i, (N i).IsHermitian)
    (hNC : ProperCone.spectrahedralCone N hN = C) :
    ∃ (m : ℕ) (V : Fin m → Matrix (Fin r₁) (Fin r₂) ℂ),
      ∀ i : Fin d, ∑ j : Fin m, (V j)ᴴ * M i * V j = N i := by
  have hRegN : (ProperCone.spectrahedralCone N hN).IsRegular := hNC.symm ▸ hC
  have hle : freeSpectrahedron M hM hRegM ≤ freeSpectrahedron N hN hRegN := by
    rw [← hsml, smallestOver_le_iff, levelOne_freeSpectrahedron, hNC]
  exact (freeSpectrahedron_le_iff_exists_kraus M hM hRegM N hN hRegN).mp hle

/-- **Fritz–Netzer–Thom criterion (largest system)**: `largestOver C hC` is a free spectrahedron
if and only if `C` is polyhedral. -/
theorem isFreeSpectrahedron_largestOver_iff_polyhedral {d : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular) :
    (largestOver C hC).IsFreeSpectrahedron ↔ C.IsPolyhedralCone :=
  OperatorSystemOrder.isFreeSpectrahedron_largestOver_iff_isPolyhedralCone C hC

/-- **Fritz–Netzer–Thom criterion (smallest system over a polyhedral cone)**: when `C` is
polyhedral, `smallestOver C hC` is a free spectrahedron if and only if `C` is a simplex cone. -/
theorem isFreeSpectrahedron_smallestOver_iff_simplex_of_polyhedral {d : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular) (hpoly : C.IsPolyhedralCone) :
    (smallestOver C hC).IsFreeSpectrahedron ↔ C.IsSimplexCone :=
  OperatorSystemOrder.isFreeSpectrahedron_smallestOver_iff_isSimplexCone C hC hpoly

/-- **Diagonal weakest LMI for a polyhedral cone**: if `C` is cut out by linear inequalities
`0 ≤ ⟪f j, x⟫_ℝ` (`j : Fin k`), then `largestOver C hC` equals the diagonal free spectrahedron
built from the coordinates of `f`. -/
theorem largestOver_eq_diagonal_freeSpectrahedron_of_polyhedral {d k : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular)
    {f : Fin k → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ C ↔ ∀ j : Fin k, 0 ≤ inner ℝ (f j) x) :
    largestOver C hC = freeSpectrahedron
      (fun i : Fin d ↦ Matrix.diagonal fun j : Fin k ↦ ((f j).ofLp i : ℂ))
      (fun _ ↦ Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ Complex.conj_ofReal _)
      ((ProperCone.spectrahedralCone_diagonal_eq C hf).symm ▸ hC) :=
  OperatorSystemOrder.largestOver_eq_diagonal_freeSpectrahedron C hC hf

private structure LMIState {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) where
  r : ℕ
  M : Fin d → Matrix (Fin r) (Fin r) ℂ
  hM : ∀ i, (M i).IsHermitian
  hMC : ProperCone.spectrahedralCone M hM = C

/-- **Infinite strictly stronger LMI sequence**: if `smallestOver C hC` is not a free
spectrahedron and `N₀` defines `C` as a spectrahedral cone, then iterating separation yields a
sequence `(M k)` of LMI definitions of `C` with strictly decreasing free spectrahedra, none of
which arises from an earlier one by sums of matrix compressions. -/
theorem exists_strictly_stronger_lmi_sequence {d r₀ : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))} (hC : C.IsRegular)
    (hnot : ¬ (smallestOver C hC).IsFreeSpectrahedron)
    (N₀ : Fin d → Matrix (Fin r₀) (Fin r₀) ℂ) (hN₀ : ∀ i, (N₀ i).IsHermitian)
    (hN₀C : ProperCone.spectrahedralCone N₀ hN₀ = C) :
    ∃ (r : ℕ → ℕ) (M : ∀ k, Fin d → Matrix (Fin (r k)) (Fin (r k)) ℂ)
      (hM : ∀ k i, (M k i).IsHermitian)
      (hReg : ∀ k, (ProperCone.spectrahedralCone (M k) (hM k)).IsRegular),
      (∀ k, ProperCone.spectrahedralCone (M k) (hM k) = C) ∧
      (∀ k, freeSpectrahedron (M (k + 1)) (hM (k + 1)) (hReg (k + 1)) <
        freeSpectrahedron (M k) (hM k) (hReg k)) ∧
      (∀ j k : ℕ, j < k →
        ¬ ∃ (m : ℕ) (V : Fin m → Matrix (Fin (r j)) (Fin (r k)) ℂ),
          ∀ i : Fin d, ∑ l : Fin m, (V l)ᴴ * M j i * V l = M k i) := by
  let nextState (s : LMIState C) :
      { s' : LMIState C //
        freeSpectrahedron s'.M s'.hM (s'.hMC.symm ▸ hC) <
          freeSpectrahedron s.M s.hM (s.hMC.symm ▸ hC) } :=
    let h := exists_strictly_stronger_lmi_of_not_isFreeSpectrahedron_smallestOver hC hnot
      s.M s.hM s.hMC
    ⟨⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.choose_spec.1⟩,
      h.choose_spec.choose_spec.choose_spec.choose_spec.2.2⟩
  let seq : ℕ → LMIState C := Nat.rec ⟨r₀, N₀, hN₀, hN₀C⟩ fun _ s ↦ (nextState s).1
  have hdec : ∀ k,
      freeSpectrahedron (seq (k + 1)).M (seq (k + 1)).hM ((seq (k + 1)).hMC.symm ▸ hC) <
        freeSpectrahedron (seq k).M (seq k).hM ((seq k).hMC.symm ▸ hC) :=
    fun k ↦ (nextState (seq k)).2
  refine ⟨fun k ↦ (seq k).r, fun k ↦ (seq k).M, fun k ↦ (seq k).hM,
    fun k ↦ (seq k).hMC.symm ▸ hC, fun k ↦ (seq k).hMC, hdec, ?_⟩
  have hanti : StrictAnti fun k ↦
      freeSpectrahedron (seq k).M (seq k).hM ((seq k).hMC.symm ▸ hC) :=
    strictAnti_nat_of_succ_lt hdec
  intro j k hjk hkraus
  have hle := (freeSpectrahedron_le_iff_exists_kraus (seq j).M (seq j).hM
    ((seq j).hMC.symm ▸ hC) (seq k).M (seq k).hM ((seq k).hMC.symm ▸ hC)).mpr hkraus
  exact not_le_of_gt (hanti hjk) hle

end Classification

/-! ### Section 3.2: General Cones and Spectrahedral Containment -/

section GeneralCones

/-- For a regular proper cone `C ⊆ ℝ^d` and Hermitian matrices
`N : Fin d → Matrix (Fin s) (Fin s) ℂ`, `C ⊆ S₁(N)` holds if and only if
`canonicalTupleGen N hN ∈ (largestOver (ProperCone.innerDual (C : Set _)) _).cone s`. -/
theorem subset_spectrahedralCone_iff_mem_largestOver_dual {d s : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular)
    (N : Fin d → Matrix (Fin s) (Fin s) ℂ) (hN : ∀ i, (N i).IsHermitian) :
    (C : Set (EuclideanSpace ℝ (Fin d))) ⊆ ProperCone.spectrahedralCone N hN ↔
      canonicalTupleGen N hN ∈
        (largestOver (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
          (ProperCone.isRegular_innerDual_iff.mpr hC)).cone s := by
  calc (C : Set (EuclideanSpace ℝ (Fin d))) ⊆ ProperCone.spectrahedralCone N hN
      ↔ ∀ a ∈ C, (∑ i : Fin d, (a.ofLp i : ℂ) • N i).PosSemidef := by
        simp only [Set.subset_def, SetLike.mem_coe, ProperCone.mem_spectrahedralCone_iff]
    _ ↔ ∀ a ∈ C, ∀ v : Fin s → ℂ,
          0 ≤ (star v ⬝ᵥ ((∑ i : Fin d, (a.ofLp i : ℂ) • N i) *ᵥ v)).re :=
        forall₂_congr fun a _ ↦
          posSemidef_iff_forall_re_dotProduct_nonneg (isHermitian_sum_ofReal_smul a.ofLp N hN)
    _ ↔ ∀ v : Fin s → ℂ, ∀ a ∈ C,
          0 ≤ inner ℝ a (WithLp.toLp 2 fun i : Fin d ↦ (star v ⬝ᵥ (N i *ᵥ v)).re) := by
        refine ⟨fun h v a ha ↦ ?_, fun h a ha v ↦ ?_⟩
        · rw [inner_quadVec_eq_re_dotProduct N a v]; exact h a ha v
        · rw [← inner_quadVec_eq_re_dotProduct N a v]; exact h v a ha
    _ ↔ ∀ v : Fin s → ℂ, (WithLp.toLp 2 fun i : Fin d ↦ (star v ⬝ᵥ (N i *ᵥ v)).re) ∈
          ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))) :=
        forall_congr' fun _ ↦ ProperCone.mem_innerDual.symm
    _ ↔ canonicalTupleGen N hN ∈
          (largestOver (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
            (ProperCone.isRegular_innerDual_iff.mpr hC)).cone s := by
        rw [mem_largestOver_cone_iff]
        exact forall_congr' fun v ↦ by simp [coordHermMatrixEquiv_canonicalTupleGen]

private theorem interior_subset_of_dense_directed_union {d : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular)
    (ℱ : Set (OperatorSystemOrder (EuclideanSpace ℂ (Fin d))))
    (hne : ℱ.Nonempty)
    (hover : ∀ D ∈ ℱ,
      D.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap = C)
    (hdir : ∀ D₁ ∈ ℱ, ∀ D₂ ∈ ℱ, ∃ D₃ ∈ ℱ, D₁ ≤ D₃ ∧ D₂ ≤ D₃)
    (hdual_inter : ∀ (s : ℕ)
      (B : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))),
      (∀ D ∈ ℱ, B ∈ D.freeDual.cone s) →
        B ∈ (smallestOver (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
          (ProperCone.isRegular_innerDual_iff.mpr hC)).cone s)
    (s : ℕ) :
    interior ((largestOver C hC).cone s :
      Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))) ⊆
      ⋃ D ∈ ℱ, (D.cone s : Set _) := by
  let C_dual := ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d)))
  let hC_dual : C_dual.IsRegular := ProperCone.isRegular_innerDual_iff.mpr hC
  let U (t : ℕ) : Set (selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin d)))) :=
    ⋃ D ∈ ℱ, (D.cone t : Set _)
  obtain ⟨D₀, hD₀⟩ := hne
  have hU_zero (t : ℕ) : (0 : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin d)))) ∈
      U t :=
    Set.mem_biUnion hD₀ (D₀.cone t).zero_mem
  have hU_add (t : ℕ) {x y} (hx : x ∈ U t) (hy : y ∈ U t) : x + y ∈ U t := by
    rcases Set.mem_iUnion₂.mp hx with ⟨D₁, hD₁, hx₁⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨D₂, hD₂, hy₂⟩
    obtain ⟨D₃, hD₃, h13, h23⟩ := hdir D₁ hD₁ D₂ hD₂
    exact Set.mem_biUnion hD₃ ((D₃.cone t).add_mem (h13 t hx₁) (h23 t hy₂))
  have hU_smul (t : ℕ) {c : ℝ} (hc : 0 ≤ c) {x} (hx : x ∈ U t) : c • x ∈ U t := by
    rcases Set.mem_iUnion₂.mp hx with ⟨D, hD, hxD⟩
    exact Set.mem_biUnion hD ((D.cone t).smul_mem hxD hc)
  have hU_convex : Convex ℝ (U s) := fun x hx y hy a b ha hb _ ↦
    hU_add s (hU_smul s ha hx) (hU_smul s hb hy)
  let U_cone (t : ℕ) :
      ProperCone ℝ (selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin d)))) :=
    { carrier := closure (U t)
      zero_mem' := subset_closure (hU_zero t)
      add_mem' := fun {x y} hx hy ↦ by
        have hsub : (fun p : _ × _ ↦ p.1 + p.2) '' (U t ×ˢ U t) ⊆ U t := by
          rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact hU_add t ha hb
        have hxy : (x, y) ∈ closure (U t ×ˢ U t) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
        exact (closure_mono hsub) <|
          (image_closure_subset_closure_image continuous_add) ⟨(x, y), hxy, rfl⟩
      smul_mem' := fun c {x} hx ↦ by
        have hsub : ((c : ℝ) • ·) '' U t ⊆ U t := by
          rintro _ ⟨a, ha, rfl⟩; exact hU_smul t c.2 ha
        exact (closure_mono hsub) <|
          (image_closure_subset_closure_image (continuous_const_smul (c : ℝ))) ⟨x, hx, rfl⟩
      isClosed' := isClosed_closure }
  have hU_sub_lrg (t : ℕ) : U t ⊆ ((largestOver C hC).cone t : Set _) := by
    intro A hA
    rcases Set.mem_iUnion₂.mp hA with ⟨D, hD, hAD⟩
    have hD_le : D ≤ largestOver C hC := (le_largestOver_iff C hC D).mpr (le_of_eq (hover D hD))
    exact hD_le t hAD
  have hU_bar_sub_lrg (t : ℕ) :
      (U_cone t : Set (selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin d))))) ⊆
        ((largestOver C hC).cone t : Set _) := by
    change closure (U t) ⊆ _
    exact closure_minimal (hU_sub_lrg t) (ProperCone.isClosed ((largestOver C hC).cone t))
  let U_bar : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)) :=
    { cone := U_cone
      isRegular' := fun t ↦
        ⟨((largestOver C hC).isSalient t).anti (hU_bar_sub_lrg t),
          (D₀.isSolid t).mono fun _ hA ↦ subset_closure (Set.mem_biUnion hD₀ hA)⟩
      hermCongr_mem' := fun {t u A} hA W ↦ by
        have hsub : Matrix.hermCongr W '' U t ⊆ U u := by
          rintro _ ⟨B, hB, rfl⟩
          rcases Set.mem_iUnion₂.mp hB with ⟨D, hD, hBD⟩
          exact Set.mem_biUnion hD (D.hermCongr_mem hBD W)
        exact (closure_mono hsub) <|
          (image_closure_subset_closure_image (Matrix.hermCongr W).continuous) ⟨A, hA, rfl⟩ }
  have hU_bar_le_lrg : U_bar ≤ largestOver C hC := fun t _ hA ↦ hU_bar_sub_lrg t hA
  have hD_le_U_bar : ∀ D ∈ ℱ, D ≤ U_bar :=
    fun D hD t _ hA ↦ subset_closure (Set.mem_biUnion hD hA)
  have hU_bar_dual : U_bar.freeDual = smallestOver C_dual hC_dual := by
    refine le_antisymm ?_ ?_
    · intro t B hB
      exact hdual_inter t B fun D hD ↦ freeDual_anti (hD_le_U_bar D hD) t hB
    · rw [← freeDual_largestOver C hC]
      exact freeDual_anti hU_bar_le_lrg
  have hU_bar_eq_lrg : U_bar = largestOver C hC := by
    have h1 := congrArg freeDual hU_bar_dual
    rw [freeDual_freeDual, freeDual_smallestOver C_dual hC_dual] at h1
    rw [h1]; ext t A
    simp only [mem_largestOver_cone_iff, C_dual, ProperCone.innerDual_innerDual]
  have hcone_eq : ((largestOver C hC).cone s : Set _) = closure (U s) := by
    rw [← hU_bar_eq_lrg]; rfl
  have hU_nonempty_int : (interior (U s)).Nonempty := by
    obtain ⟨x, hx⟩ := D₀.isSolid s
    exact ⟨x, interior_mono (fun _ hA ↦ Set.mem_biUnion hD₀ hA) hx⟩
  rw [hcone_eq, hU_convex.interior_closure_eq_interior_of_nonempty_interior hU_nonempty_int]
  exact interior_subset

private lemma not_mem_interior_zero_of_isSalient {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ProperCone ℝ E} (hK : K.IsSalient) {a : E} (ha0 : a ≠ 0) :
    (0 : E) ∉ interior (K : Set E) := by
  intro h0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  let δ := ε / (2 * ‖a‖)
  have hδ : 0 < δ := by positivity
  have hpos : δ • a ∈ K := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hδ.le]
    dsimp only [δ]; field_simp; linarith)
  have hneg : -(δ • a) ∈ K := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le]
    dsimp only [δ]; field_simp; linarith)
  exact ha0 ((smul_eq_zero.mp (hK hpos hneg)).resolve_left hδ.ne')

private lemma generator_ne_zero_of_nontrivial {d r : ℕ}
    {D : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))}
    {G : selfAdjoint (Matrix (Fin r) (Fin r) (EuclideanSpace ℂ (Fin d)))}
    (hG_min : ∀ E : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)), G ∈ E.cone r → D ≤ E)
    {a : EuclideanSpace ℝ (Fin d)} (ha0 : a ≠ 0) : G ≠ 0 := by
  intro hG0
  let K₀ := D.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap
  have hK₀_reg : K₀.IsRegular :=
    isRegular_comap_equiv D.isRegular_levelOneCone (euclideanSelfAdjointEquiv d).symm
  let P₁ := ProperCone.nonnegOrthant (Fin d)
  have hP₁ : P₁.IsRegular := ProperCone.isRegular_nonnegOrthant (Fin d)
  let P₂ := P₁.comap (negContinuousLinearEquiv (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
  have hP₂ : P₂.IsRegular :=
    isRegular_comap_equiv hP₁ (negContinuousLinearEquiv (EuclideanSpace ℝ (Fin d)))
  have hle1 : D ≤ largestOver P₁ hP₁ := hG_min _ (hG0 ▸ ((largestOver P₁ hP₁).cone r).zero_mem)
  have hle2 : D ≤ largestOver P₂ hP₂ := hG_min _ (hG0 ▸ ((largestOver P₂ hP₂).cone r).zero_mem)
  have hK1 : K₀ ≤ P₁ := (le_largestOver_iff P₁ hP₁ D).mp hle1
  have hK2 : K₀ ≤ P₂ := (le_largestOver_iff P₂ hP₂ D).mp hle2
  obtain ⟨x, hx⟩ := hK₀_reg.isSolid
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  let δ := ε / (2 * ‖a‖)
  have hδ : 0 < δ := by positivity
  have hy_K0 : x + δ • a ∈ K₀ := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    dsimp only [δ]; field_simp; linarith)
  have hx0 : x = 0 :=
    hP₁.isSalient (hK1 (interior_subset hx)) (show -x ∈ P₁ from hK2 (interior_subset hx))
  have hy0 : x + δ • a = 0 :=
    hP₁.isSalient (hK1 hy_K0) (show -(x + δ • a) ∈ P₁ from hK2 hy_K0)
  rw [hx0, zero_add] at hy0
  exact ha0 ((smul_eq_zero.mp hy0).resolve_left hδ.ne')

private lemma isSalient_spectrahedralCone_of_generator {d r : ℕ}
    {D : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))}
    {G : selfAdjoint (Matrix (Fin r) (Fin r) (EuclideanSpace ℂ (Fin d)))}
    (hG_mem : G ∈ D.cone r)
    (hG_min : ∀ E : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)), G ∈ E.cone r → D ≤ E)
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM_eq : ∀ i, M i = (coordHermMatrixEquiv d r G i : Matrix (Fin r) (Fin r) ℂ))
    (hM : ∀ i, (M i).IsHermitian) :
    (ProperCone.spectrahedralCone M hM).IsSalient := by
  let K₀ : ProperCone ℝ (EuclideanSpace ℝ (Fin d)) :=
    D.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap
  have hK₀_reg : K₀.IsRegular :=
    isRegular_comap_equiv D.isRegular_levelOneCone (euclideanSelfAdjointEquiv d).symm
  let K₀d : ProperCone ℝ (EuclideanSpace ℝ (Fin d)) :=
    ProperCone.innerDual (K₀ : Set (EuclideanSpace ℝ (Fin d)))
  have hK₀d_reg : K₀d.IsRegular := ProperCone.isRegular_innerDual_iff.mpr hK₀_reg
  intro a ha hna
  rw [ProperCone.mem_spectrahedralCone_iff] at ha hna
  let S : Matrix (Fin r) (Fin r) ℂ := ∑ i : Fin d, (a.ofLp i : ℂ) • M i
  have hS_herm : S.IsHermitian := isHermitian_sum_ofReal_smul a.ofLp M hM
  have hnegS : -S = ∑ i : Fin d, (((-a).ofLp i : ℝ) : ℂ) • M i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [neg_smul]
  have hS0 : S = 0 := by
    have h1 : Matrix.HermFrobenius.ofIsHermitian S hS_herm ∈ ProperCone.hermPsdCone (Fin r) := ha
    have h2 : -Matrix.HermFrobenius.ofIsHermitian S hS_herm ∈
        ProperCone.hermPsdCone (Fin r) := by
      change (-S).PosSemidef; rw [hnegS]; exact hna
    exact congrArg Matrix.HermFrobenius.toMatrix
      ((ProperCone.isRegular_hermPsdCone (Fin r)).isSalient h1 h2)
  let q (v : Fin r → ℂ) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i : Fin d ↦ (star v ⬝ᵥ (M i *ᵥ v)).re
  have ha_orth (v : Fin r → ℂ) : inner ℝ a (q v) = 0 := by
    rw [inner_quadVec_eq_re_dotProduct M a v]; change (star v ⬝ᵥ (S *ᵥ v)).re = 0
    rw [hS0, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
  have hq_mem (v : Fin r → ℂ) : q v ∈ K₀ := by
    have hle_lrg : D ≤ largestOver K₀ hK₀_reg := (le_largestOver_iff K₀ hK₀_reg D).mpr le_rfl
    have hqv := (mem_largestOver_cone_iff.mp (hle_lrg r hG_mem)) v
    simpa [q, hM_eq] using hqv
  by_contra ha0
  obtain ⟨u₀, hu₀⟩ := hK₀d_reg.isSolid
  have hnot_zero_int := not_mem_interior_zero_of_isSalient hK₀_reg.isSalient ha0
  have hlin_ind : ∀ c₁ c₂ : ℝ, c₁ • u₀ + c₂ • a = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hcomb
    by_cases hc₁ : c₁ = 0
    · subst hc₁; rw [zero_smul, zero_add] at hcomb
      exact ⟨rfl, (smul_eq_zero.mp hcomb).resolve_right ha0⟩
    · exfalso
      have hu₀_eq : u₀ = (-c₂ / c₁) • a := by
        have h1 : c₁ • u₀ = -(c₂ • a) := eq_neg_of_add_eq_zero_left hcomb
        calc u₀ = c₁⁻¹ • (c₁ • u₀) := (inv_smul_smul₀ hc₁ u₀).symm
          _ = c₁⁻¹ • (-(c₂ • a)) := by rw [h1]
          _ = (-c₂ / c₁) • a := by rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring
      have hq0 (v : Fin r → ℂ) : q v = 0 := by
        by_contra hqv
        have hpos := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hu₀
          (by simpa [K₀d, ProperCone.innerDual_innerDual] using hq_mem v) hqv
        have hzero : inner ℝ u₀ (q v) = 0 := by
          rw [hu₀_eq, inner_smul_left, RCLike.conj_to_real, ha_orth v, mul_zero]
        linarith
      have hM0 (i : Fin d) : M i = 0 := by
        refine eq_zero_of_forall_hermitian_quad_re_zero (hM i) fun v ↦ ?_
        exact congrFun (congrArg WithLp.ofLp (hq0 v)) i
      have hG0 : G = 0 := by
        apply (coordHermMatrixEquiv d r).injective; ext i p q
        rw [← hM_eq i, hM0 i]; rfl
      exact generator_ne_zero_of_nontrivial hG_min ha0 hG0
  obtain ⟨z₀, hz₀⟩ := hK₀_reg.isSolid
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hnot_zero_int (h ▸ hz₀)
  let α : ℝ := inner ℝ u₀ z₀
  let β : ℝ := inner ℝ a z₀
  have hα : 0 < α := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hu₀
    (by simpa [K₀d, ProperCone.innerDual_innerDual] using interior_subset hz₀) hz₀_ne
  let w : EuclideanSpace ℝ (Fin d) := α • a - β • u₀
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hcomb : (-β) • u₀ + α • a = 0 := by
      rw [neg_smul, add_comm, ← sub_eq_add_neg]; exact hw0
    exact hα.ne' (hlin_ind (-β) α hcomb).2
  have hw_z₀ : inner ℝ w z₀ = 0 := by
    simp only [w, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    change α * β - β * α = 0; ring
  have hex_x₀ : ∃ x₀ ∈ K₀, inner ℝ w x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hmem_orth : w ∈ (Submodule.span ℝ (K₀ : Set (EuclideanSpace ℝ (Fin d))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
        (fun c y _ h₁ ↦ by rw [inner_smul_left, RCLike.conj_to_real, h₁, mul_zero]) hv
      rw [real_inner_comm]; exact hall y hy
    have hww : inner ℝ w w = 0 := (Submodule.mem_orthogonal _ w).mp hmem_orth w
      (by rw [hK₀_reg.isSolid.span_eq_top]; trivial)
    exact hw_ne (inner_self_eq_zero.mp hww)
  obtain ⟨x₀, hx₀, hwx₀⟩ := hex_x₀
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ hwx₀ (by simp [h])
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz₀)
  let η : ℝ := if 0 < inner ℝ w x₀ then -(δ / (2 * ‖x₀‖)) else δ / (2 * ‖x₀‖)
  let z₁ : EuclideanSpace ℝ (Fin d) := z₀ + η • x₀
  have hz₁_int : z₁ ∈ interior (K₀ : Set _) := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have hnorm_x₀ : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    have hη_abs : |η| = δ / (2 * ‖x₀‖) := by
      by_cases hw_pos : 0 < inner ℝ w x₀ <;>
        simp [η, hw_pos, abs_of_pos (by positivity : 0 < δ / (2 * ‖x₀‖))]
    rw [Real.norm_eq_abs, hη_abs]; field_simp; linarith)
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ hnot_zero_int (h ▸ hz₁_int)
  have hw_z₁ : inner ℝ w z₁ < 0 := by
    rw [inner_add_right, hw_z₀, zero_add, inner_smul_right]
    by_cases hw_pos : 0 < inner ℝ w x₀
    · simp only [η, hw_pos, ↓reduceIte, neg_mul]
      exact neg_lt_zero.mpr (mul_pos (by positivity [norm_pos_iff.mpr hx₀_ne]) hw_pos)
    · simp only [η, hw_pos, ↓reduceIte]
      have hw_neg : inner ℝ w x₀ < 0 := lt_of_le_of_ne (le_of_not_gt hw_pos) hwx₀
      exact mul_neg_of_pos_of_neg (by positivity [norm_pos_iff.mpr hx₀_ne]) hw_neg
  let α₁ : ℝ := inner ℝ u₀ z₁
  let β₁ : ℝ := inner ℝ a z₁
  have hα₁ : 0 < α₁ := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hu₀
    (by simpa [K₀d, ProperCone.innerDual_innerDual] using interior_subset hz₁_int) hz₁_ne
  have hratio : β₁ / α₁ < β / α := by
    have hw_exp : α * β₁ - β * α₁ < 0 := by
      simpa [w, inner_sub_left, inner_smul_left, RCLike.conj_to_real] using hw_z₁
    exact (div_lt_div_iff₀ hα₁ hα).mpr (by linarith)
  let t : ℝ := if β / α + β₁ / α₁ = 0 then (β / α) / 2 else (β / α + β₁ / α₁) / 2
  have ht_lt : β₁ / α₁ < t ∧ t < β / α := by
    by_cases hsum : β / α + β₁ / α₁ = 0
    · have hβ_pos : 0 < β / α := by linarith
      simp only [t, hsum, ↓reduceIte]; constructor <;> linarith
    · simp only [t, hsum, ↓reduceIte]; constructor <;> linarith
  let y : EuclideanSpace ℝ (Fin d) := if 0 < t then t • u₀ - a else (-t) • u₀ + a
  have hy_q (v : Fin r → ℂ) : 0 ≤ inner ℝ y (q v) := by
    have hu₀_q : 0 ≤ inner ℝ u₀ (q v) := by
      rw [real_inner_comm]
      exact ProperCone.mem_innerDual.mp (interior_subset hu₀) (hq_mem v)
    by_cases ht_pos : 0 < t
    · simp only [y, ht_pos, ↓reduceIte, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        ha_orth v, sub_zero]
      exact mul_nonneg ht_pos.le hu₀_q
    · simp only [y, ht_pos, ↓reduceIte, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        ha_orth v, add_zero]
      exact mul_nonneg (neg_nonneg.mpr (le_of_not_gt ht_pos)) hu₀_q
  let z_good := if 0 < t then z₁ else z₀
  let z_bad := if 0 < t then z₀ else z₁
  have hz_good_int : z_good ∈ interior (K₀ : Set _) := by
    by_cases ht_pos : 0 < t <;> simp [z_good, ht_pos, hz₁_int, hz₀]
  have hz_bad_mem : z_bad ∈ K₀ := by
    by_cases ht_pos : 0 < t
    · simp only [z_bad, ht_pos, ↓reduceIte]; exact interior_subset hz₀
    · simp only [z_bad, ht_pos, ↓reduceIte]; exact interior_subset hz₁_int
  have hy_good : 0 < inner ℝ y z_good := by
    by_cases ht_pos : 0 < t
    · simp only [y, z_good, ht_pos, ↓reduceIte, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real]
      change 0 < t * α₁ - β₁
      have hlt := (div_lt_iff₀ hα₁).mp ht_lt.1
      linarith
    · simp only [y, z_good, ht_pos, ↓reduceIte, inner_add_left, inner_smul_left,
        RCLike.conj_to_real]
      change 0 < (-t) * α + β
      have hlt := (lt_div_iff₀ hα).mp ht_lt.2
      linarith
  have hy_bad : inner ℝ y z_bad < 0 := by
    by_cases ht_pos : 0 < t
    · simp only [y, z_bad, ht_pos, ↓reduceIte, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real]
      change t * α - β < 0
      have hlt := (lt_div_iff₀ hα).mp ht_lt.2
      linarith
    · simp only [y, z_bad, ht_pos, ↓reduceIte, inner_add_left, inner_smul_left,
        RCLike.conj_to_real]
      change (-t) * α₁ + β₁ < 0
      have hlt := (div_lt_iff₀ hα₁).mp ht_lt.1
      linarith
  let Ky : ProperCone ℝ (EuclideanSpace ℝ (Fin d)) :=
    ProperCone.innerDual ({y} : Set (EuclideanSpace ℝ (Fin d)))
  let K : ProperCone ℝ (EuclideanSpace ℝ (Fin d)) := K₀ ⊓ Ky
  have hK_sol : K.IsSolid := by
    refine ⟨z_good, ?_⟩
    have hK_coe : (K : Set (EuclideanSpace ℝ (Fin d))) = (K₀ : Set _) ∩ (Ky : Set _) := rfl
    rw [hK_coe, interior_inter]
    refine ⟨hz_good_int, mem_interior.mpr ⟨{w | 0 < inner ℝ y w}, fun w hw ↦ ?_,
      isOpen_lt continuous_const (continuous_const.inner continuous_id), hy_good⟩⟩
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact le_of_lt hw
  have hK_reg : K.IsRegular := ⟨hK₀_reg.isSalient.anti inf_le_left, hK_sol⟩
  let E := largestOver K hK_reg
  have hG_E : G ∈ E.cone r := by
    rw [mem_largestOver_cone_iff]; intro v
    refine ⟨?_, fun x hx ↦ ?_⟩
    · simpa [q, hM_eq] using hq_mem v
    · rw [Set.mem_singleton_iff.mp hx]
      simpa [q, hM_eq] using hy_q v
  have hD_le_E : D ≤ E := hG_min E hG_E
  have hK0_le_K : K₀ ≤ K := (le_largestOver_iff K hK_reg D).mp hD_le_E
  have hbad_Ky : z_bad ∈ Ky := (hK0_le_K hz_bad_mem).2
  have hge : 0 ≤ inner ℝ y z_bad := hbad_Ky (Set.mem_singleton y)
  linarith

private lemma exists_eq_freeNumericalRange_of_isFreeNumericalRange {d : ℕ}
    {D : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))} (hD : D.IsFreeNumericalRange) :
    ∃ (r : ℕ) (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
      (hReg : (ProperCone.spectrahedralCone M hM).IsRegular),
      D = freeNumericalRange M hM hReg := by
  obtain ⟨r, _, G, hG_mem, hG_min⟩ := D.isFreeNumericalRange_iff_exists_single_generator.mp hD
  let M : Fin d → Matrix (Fin r) (Fin r) ℂ :=
    fun i ↦ (coordHermMatrixEquiv d r G i : Matrix (Fin r) (Fin r) ℂ)
  have hM : ∀ i, (M i).IsHermitian :=
    fun i ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv d r G i).prop
  have hG_eq : canonicalTupleGen M hM = G := by
    apply (coordHermMatrixEquiv d r).injective; ext i : 1
    exact Subtype.ext (coordHermMatrixEquiv_canonicalTupleGen M hM i)
  let K₀ : ProperCone ℝ (EuclideanSpace ℝ (Fin d)) :=
    D.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap
  have hK₀_reg : K₀.IsRegular :=
    isRegular_comap_equiv D.isRegular_levelOneCone (euclideanSelfAdjointEquiv d).symm
  let K₀d : ProperCone ℝ (EuclideanSpace ℝ (Fin d)) :=
    ProperCone.innerDual (K₀ : Set (EuclideanSpace ℝ (Fin d)))
  have hK₀d_reg : K₀d.IsRegular := ProperCone.isRegular_innerDual_iff.mpr hK₀_reg
  have hK₀d_le : K₀d ≤ ProperCone.spectrahedralCone M hM := by
    intro y hy
    have hy1 : y ∈ (D.freeDual).levelOneCone.comap
        (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap := by
      rwa [levelOne_freeDual]
    have hB1 : Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv d).symm y) ∈
        D.freeDual.cone 1 :=
      (D.freeDual.mem_levelOneCone_iff).mp hy1
    have hpsd := (mem_freeDualSet_iff.mp (mem_freeDual_cone_iff.mp hB1)) r G hG_mem
    rw [ProperCone.mem_spectrahedralCone_iff]
    exact (posSemidef_sum_kronecker_levelOne_iff M y).mp hpsd
  have hSol : (ProperCone.spectrahedralCone M hM).IsSolid := hK₀d_reg.isSolid.mono hK₀d_le
  have hSal : (ProperCone.spectrahedralCone M hM).IsSalient :=
    isSalient_spectrahedralCone_of_generator hG_mem hG_min M (fun _ ↦ rfl) hM
  have hReg : (ProperCone.spectrahedralCone M hM).IsRegular := ⟨hSal, hSol⟩
  refine ⟨r, M, hM, hReg, le_antisymm ?_ ?_⟩
  · exact hG_min (freeNumericalRange M hM hReg)
      (hG_eq ▸ (freeNumericalRange_le_iff M hM hReg (freeNumericalRange M hM hReg)).mp le_rfl)
  · exact (freeNumericalRange_le_iff M hM hReg D).mpr (hG_eq ▸ hG_mem)

/-- If `C^\vee` is a spectrahedron, then the union of all free numerical ranges over `C` covers
the interior of `largestOver C hC` at every matrix level `s`. -/
theorem interior_largestOver_subset_iUnion_freeNumericalRange {d : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular)
    (hdual : ∃ (r : ℕ) (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
      (hM : ∀ i, (M i).IsHermitian),
      ProperCone.spectrahedralCone M hM =
        ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
    (s : ℕ) :
    interior ((largestOver C hC).cone s :
      Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))) ⊆
      ⋃ D ∈ {D : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)) |
          D.IsFreeNumericalRange ∧
          D.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap = C},
        (D.cone s : Set _) := by
  let C_dual := ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d)))
  have hC_dual : C_dual.IsRegular := ProperCone.isRegular_innerDual_iff.mpr hC
  obtain ⟨r₀, M₀, hM₀, hM₀_eq⟩ := hdual
  have hReg₀ : (ProperCone.spectrahedralCone M₀ hM₀).IsRegular := hM₀_eq.symm ▸ hC_dual
  let ℱ : Set (OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) :=
    {D | D.IsFreeNumericalRange ∧
      D.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap = C}
  have hmem_fnr {r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
      (hM_eq : ProperCone.spectrahedralCone M hM = C_dual) :
      freeNumericalRange M hM (hM_eq.symm ▸ hC_dual) ∈ ℱ := by
    refine ⟨isFreeNumericalRange_freeNumericalRange M hM _, ?_⟩
    rw [← freeDual_freeSpectrahedron M hM (hM_eq.symm ▸ hC_dual), levelOne_freeDual,
      levelOne_freeSpectrahedron, hM_eq]
    exact ProperCone.innerDual_innerDual C
  have hne : ℱ.Nonempty := ⟨freeNumericalRange M₀ hM₀ hReg₀, hmem_fnr M₀ hM₀ hM₀_eq⟩
  have hdir : ∀ D₁ ∈ ℱ, ∀ D₂ ∈ ℱ, ∃ D₃ ∈ ℱ, D₁ ≤ D₃ ∧ D₂ ≤ D₃ := by
    rintro D₁ ⟨hD₁_nr, hD₁_lv⟩ D₂ ⟨hD₂_nr, hD₂_lv⟩
    obtain ⟨r₁, M₁, hM₁, hReg₁, rfl⟩ :=
      exists_eq_freeNumericalRange_of_isFreeNumericalRange hD₁_nr
    obtain ⟨r₂, M₂, hM₂, hReg₂, rfl⟩ :=
      exists_eq_freeNumericalRange_of_isFreeNumericalRange hD₂_nr
    have hM₁_eq : ProperCone.spectrahedralCone M₁ hM₁ = C_dual := by
      have h1 := congrArg (fun E : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)) ↦
          E.freeDual.levelOneCone.comap
            (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap)
        (freeDual_freeNumericalRange M₁ hM₁ hReg₁)
      rw [freeDual_freeDual, levelOne_freeDual, hD₁_lv, levelOne_freeSpectrahedron] at h1
      have h1d := congrArg (fun K : ProperCone ℝ (EuclideanSpace ℝ (Fin d)) ↦
        ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin d)))) h1
      simpa only [ProperCone.innerDual_innerDual] using h1d.symm
    have hM₂_eq : ProperCone.spectrahedralCone M₂ hM₂ = C_dual := by
      have h2 := congrArg (fun E : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)) ↦
          E.freeDual.levelOneCone.comap
            (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap)
        (freeDual_freeNumericalRange M₂ hM₂ hReg₂)
      rw [freeDual_freeDual, levelOne_freeDual, hD₂_lv, levelOne_freeSpectrahedron] at h2
      have h2d := congrArg (fun K : ProperCone ℝ (EuclideanSpace ℝ (Fin d)) ↦
        ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin d)))) h2
      simpa only [ProperCone.innerDual_innerDual] using h2d.symm
    let M₁₂ : Fin d → Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℂ := fun i ↦
      (Matrix.fromBlocks (M₁ i) 0 0 (M₂ i)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    have hM₁₂ (i : Fin d) : (M₁₂ i).IsHermitian := by
      change ((Matrix.fromBlocks (M₁ i) 0 0 (M₂ i)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ = _
      rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose,
        Matrix.conjTranspose_zero, Matrix.conjTranspose_zero, (hM₁ i).eq, (hM₂ i).eq]
    have hM₁₂_eq : ProperCone.spectrahedralCone M₁₂ hM₁₂ = C_dual := by
      ext x
      let Ax := Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv d).symm x)
      have h1 := mem_freeSpectrahedralSet_blockDiag M₁ hM₁ M₂ hM₂ Ax
      rw [mem_freeSpectrahedralSet_one_iff, mem_freeSpectrahedralSet_one_iff,
        mem_freeSpectrahedralSet_one_iff] at h1
      have hx_eq : euclideanSelfAdjointEquiv d (Matrix.hermOneContinuousLinearEquiv Ax) = x := by
        simp [Ax]
      have h1' : x ∈ ProperCone.spectrahedralCone M₁₂ hM₁₂ ↔
          x ∈ ProperCone.spectrahedralCone M₁ hM₁ ∧ x ∈ ProperCone.spectrahedralCone M₂ hM₂ := by
        simpa [hx_eq, Matrix.mem_spectrahedralCone_iff, ProperCone.mem_spectrahedralCone_iff]
          using h1
      rw [hM₁_eq, hM₂_eq, and_self] at h1'
      exact h1'
    have hReg₁₂ : (ProperCone.spectrahedralCone M₁₂ hM₁₂).IsRegular := hM₁₂_eq.symm ▸ hC_dual
    refine ⟨freeNumericalRange M₁₂ hM₁₂ hReg₁₂, hmem_fnr M₁₂ hM₁₂ hM₁₂_eq, ?_, ?_⟩
    · rw [← freeDual_freeSpectrahedron M₁ hM₁ hReg₁, ← freeDual_freeSpectrahedron M₁₂ hM₁₂ hReg₁₂,
        freeDual_le_freeDual_iff]
      intro t A hA
      rw [mem_freeSpectrahedron_cone_iff, mem_freeSpectrahedralSet_blockDiag M₁ hM₁ M₂ hM₂] at hA
      exact mem_freeSpectrahedron_cone_iff.mpr hA.1
    · rw [← freeDual_freeSpectrahedron M₂ hM₂ hReg₂, ← freeDual_freeSpectrahedron M₁₂ hM₁₂ hReg₁₂,
        freeDual_le_freeDual_iff]
      intro t A hA
      rw [mem_freeSpectrahedron_cone_iff, mem_freeSpectrahedralSet_blockDiag M₁ hM₁ M₂ hM₂] at hA
      exact mem_freeSpectrahedron_cone_iff.mpr hA.2
  have hdual_inter : ∀ (t : ℕ)
      (B : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin d)))),
      (∀ D ∈ ℱ, B ∈ D.freeDual.cone t) → B ∈ (smallestOver C_dual hC_dual).cone t := by
    intro t B hB
    by_contra hnot
    obtain ⟨E, hE_fs, hle_E, hB_not⟩ :=
      exists_freeSpectrahedron_separating (smallestOver C_dual hC_dual) t B hnot
    obtain ⟨r₁, M₁, hM₁, hReg₁, _, _, _, rfl⟩ :=
      exists_eq_freeSpectrahedron_of_isFreeSpectrahedron hE_fs
    have hCdual_le : C_dual ≤ ProperCone.spectrahedralCone M₁ hM₁ := by
      rwa [smallestOver_le_iff, levelOne_freeSpectrahedron] at hle_E
    let M₁₀ : Fin d → Matrix (Fin (r₁ + r₀)) (Fin (r₁ + r₀)) ℂ := fun i ↦
      (Matrix.fromBlocks (M₁ i) 0 0 (M₀ i)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    have hM₁₀ (i : Fin d) : (M₁₀ i).IsHermitian := by
      change ((Matrix.fromBlocks (M₁ i) 0 0 (M₀ i)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ = _
      rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose,
        Matrix.conjTranspose_zero, Matrix.conjTranspose_zero, (hM₁ i).eq, (hM₀ i).eq]
    have hM₁₀_eq : ProperCone.spectrahedralCone M₁₀ hM₁₀ = C_dual := by
      ext x
      let Ax := Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv d).symm x)
      have h1 := mem_freeSpectrahedralSet_blockDiag M₁ hM₁ M₀ hM₀ Ax
      rw [mem_freeSpectrahedralSet_one_iff, mem_freeSpectrahedralSet_one_iff,
        mem_freeSpectrahedralSet_one_iff] at h1
      have hx_eq : euclideanSelfAdjointEquiv d (Matrix.hermOneContinuousLinearEquiv Ax) = x := by
        simp [Ax]
      have h1' : x ∈ ProperCone.spectrahedralCone M₁₀ hM₁₀ ↔
          x ∈ ProperCone.spectrahedralCone M₁ hM₁ ∧ x ∈ ProperCone.spectrahedralCone M₀ hM₀ := by
        simpa [hx_eq, Matrix.mem_spectrahedralCone_iff, ProperCone.mem_spectrahedralCone_iff]
          using h1
      rw [hM₀_eq] at h1'
      exact ⟨fun hx ↦ (h1'.mp hx).2, fun hx ↦ h1'.mpr ⟨hCdual_le hx, hx⟩⟩
    have hB_mem := hB (freeNumericalRange M₁₀ hM₁₀ (hM₁₀_eq.symm ▸ hC_dual))
      (hmem_fnr M₁₀ hM₁₀ hM₁₀_eq)
    rw [freeDual_freeNumericalRange, mem_freeSpectrahedron_cone_iff,
      mem_freeSpectrahedralSet_blockDiag M₁ hM₁ M₀ hM₀] at hB_mem
    exact hB_not (mem_freeSpectrahedron_cone_iff.mpr hB_mem.1)
  exact interior_subset_of_dense_directed_union C hC ℱ hne (fun _ h ↦ h.2) hdir hdual_inter s

private lemma isOpen_euclidProj_image {d e : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + e)))}
    (hU : IsOpen U) :
    IsOpen ((fun ab : EuclideanSpace ℝ (Fin (d + e)) ↦
      WithLp.toLp 2 fun i : Fin d ↦ ab.ofLp (Fin.castAdd e i)) '' U) := by
  rw [Metric.isOpen_iff]
  rintro a ⟨ab, hab, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU ab hab
  refine ⟨ε, hε, fun a' ha' ↦ ?_⟩
  let ab' : EuclideanSpace ℝ (Fin (d + e)) :=
    WithLp.toLp 2 (Fin.addCases a'.ofLp (fun α ↦ ab.ofLp (Fin.natAdd d α)))
  have hproj : (WithLp.toLp 2 fun i : Fin d ↦ ab'.ofLp (Fin.castAdd e i)) = a' := by
    apply (WithLp.ext_iff 2).mpr; ext i; simp [ab']
  refine ⟨ab', hball ?_, hproj⟩
  rw [Metric.mem_ball, dist_eq_norm] at ha' ⊢
  rw [← sq_lt_sq₀ (norm_nonneg _) hε.le] at ha' ⊢
  rw [PiLp.norm_sq_eq_of_L2] at ha' ⊢
  have hsum : (∑ k : Fin (d + e), ‖(ab' - ab).ofLp k‖ ^ 2) =
      ∑ i : Fin d, ‖(a' - WithLp.toLp 2 fun i : Fin d ↦ ab.ofLp (Fin.castAdd e i)).ofLp i‖ ^ 2 := by
    rw [Fin.sum_univ_add]
    have hz : ∑ α : Fin e, ‖(ab' - ab).ofLp (Fin.natAdd d α)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by simp [ab']
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [ab']
  rwa [hsum]

private lemma interior_levelOne_shadow_eq_image_interior {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular)
    (E : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)))
    (hE_1 : (E.cone 1 : Set _) = Matrix.freeSpectrahedralShadowSet MN 1) :
    interior (E.levelOneCone.comap
      (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap : Set _) =
      (fun ab : EuclideanSpace ℝ (Fin (d + e)) ↦
        WithLp.toLp 2 fun i : Fin d ↦ ab.ofLp (Fin.castAdd e i)) ''
        interior (ProperCone.spectrahedralCone MN hMN : Set _) := by
  let π : EuclideanSpace ℝ (Fin (d + e)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun ab ↦ WithLp.toLp 2 fun i ↦ ab.ofLp (Fin.castAdd e i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (Fin.castAdd e i)) }
  let S : Set (EuclideanSpace ℝ (Fin (d + e))) := (ProperCone.spectrahedralCone MN hMN : Set _)
  have hcone1_eq : (E.levelOneCone.comap
      (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap : Set _) = π '' S := by
    ext a
    simp only [SetLike.mem_coe, ProperCone.mem_comap, E.mem_levelOneCone_iff,
      ContinuousLinearEquiv.coe_coe]
    rw [← SetLike.mem_coe, hE_1, Matrix.mem_freeSpectrahedralShadowSet_iff]
    constructor
    · rintro ⟨AB, hAB, hEq⟩
      let ab := euclideanSelfAdjointEquiv (d + e) (Matrix.hermOneContinuousLinearEquiv AB)
      refine ⟨ab, ?_, ?_⟩
      · rw [SetLike.mem_coe, ProperCone.mem_spectrahedralCone_iff,
          ← Matrix.mem_spectrahedralCone_iff, ← mem_freeSpectrahedralSet_one_iff]
        simpa [ab] using hAB
      · apply (WithLp.ext_iff 2).mpr; ext i
        have hci := congrFun (congrFun (congrArg Subtype.val (hEq i)) 0) 0
        rw [coordHermMatrixEquiv_one_apply, coordHermMatrixEquiv_one_apply,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at hci
        exact Complex.ofReal_injective hci.symm
    · rintro ⟨ab, hab, ha_eq⟩
      refine ⟨Matrix.hermOneContinuousLinearEquiv.symm
        ((euclideanSelfAdjointEquiv (d + e)).symm ab), ?_, fun i ↦ ?_⟩
      · rw [mem_freeSpectrahedralSet_one_iff, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply, Matrix.mem_spectrahedralCone_iff]
        exact ProperCone.mem_spectrahedralCone_iff.mp hab
      · apply Subtype.ext; ext p q; fin_cases p; fin_cases q
        rw [coordHermMatrixEquiv_one_apply, coordHermMatrixEquiv_one_apply,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, ← ha_eq]
        rfl
  let U := π '' interior S
  have hU_open : IsOpen U := isOpen_euclidProj_image isOpen_interior
  have hU_conv : Convex ℝ U :=
    (ProperCone.spectrahedralCone MN hMN).convex.interior.linear_image π.toLinearMap
  have hU_ne : (interior U).Nonempty := by
    obtain ⟨ab₀, hab₀⟩ := hRegMN.isSolid
    rw [hU_open.interior_eq]; exact ⟨π ab₀, ab₀, hab₀, rfl⟩
  have hS_cl : closure (interior S) = S :=
    ((ProperCone.spectrahedralCone MN hMN).convex.closure_interior_eq_closure_of_nonempty_interior
      hRegMN.isSolid).trans (ProperCone.spectrahedralCone MN hMN).isClosed.closure_eq
  have hU_cl : closure U = π '' S := by
    refine subset_antisymm (closure_minimal (Set.image_mono interior_subset) ?_) ?_
    · rw [← hcone1_eq]; exact ProperCone.isClosed _
    · rw [← hS_cl]; exact image_closure_subset_closure_image π.continuous
  rw [hcone1_eq, ← hU_cl, hU_conv.interior_closure_eq_interior_of_nonempty_interior hU_ne,
    hU_open.interior_eq]
  rfl

private lemma isFreeSpectrahedralShadow_inf {d : ℕ}
    {E₁ E₂ : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))}
    (hE₁ : E₁.IsFreeSpectrahedralShadow) (hE₂ : E₂.IsFreeSpectrahedralShadow)
    (hSol : (E₁.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap ⊓
      E₂.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap).IsSolid) :
    ∃ E₁₂ : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)),
      E₁₂.IsFreeSpectrahedralShadow ∧
      (∀ t, E₁₂.cone t = E₁.cone t ⊓ E₂.cone t) ∧
      E₁₂ ≤ E₁ ∧ E₁₂ ≤ E₂ := by
  let K₁₂ := E₁.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap ⊓
    E₂.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap
  have hK₁₂_reg : K₁₂.IsRegular :=
    ⟨(isRegular_comap_equiv E₁.isRegular_levelOneCone
      (euclideanSelfAdjointEquiv d).symm).isSalient.anti inf_le_left, hSol⟩
  have hsml_E₁ : smallestOver K₁₂ hK₁₂_reg ≤ E₁ :=
    (smallestOver_le_iff K₁₂ hK₁₂_reg E₁).mpr inf_le_left
  have hsml_E₂ : smallestOver K₁₂ hK₁₂_reg ≤ E₂ :=
    (smallestOver_le_iff K₁₂ hK₁₂_reg E₂).mpr inf_le_right
  let E₁₂ : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)) :=
    { cone := fun t ↦ E₁.cone t ⊓ E₂.cone t
      isRegular' := fun t ↦
        ⟨(E₁.isSalient t).anti inf_le_left,
          ((smallestOver K₁₂ hK₁₂_reg).isSolid t).mono (le_inf (hsml_E₁ t) (hsml_E₂ t))⟩
      hermCongr_mem' := fun hA W ↦ ⟨E₁.hermCongr_mem hA.1 W, E₂.hermCongr_mem hA.2 W⟩ }
  refine ⟨E₁₂, ?_, fun _ ↦ rfl, fun _ _ hA ↦ hA.1, fun _ _ hA ↦ hA.2⟩
  rw [isFreeSpectrahedralShadow_iff] at hE₁ hE₂ ⊢
  obtain ⟨e₁, r₁, MN₁, hMN₁, hReg₁, hE₁_eq⟩ := hE₁
  obtain ⟨e₂, r₂, MN₂, hMN₂, hReg₂, hE₂_eq⟩ := hE₂
  let A₁ : Fin (d + (e₁ + e₂)) → Matrix (Fin r₁) (Fin r₁) ℂ :=
    Fin.addCases (fun i ↦ MN₁ (Fin.castAdd e₁ i))
      (Fin.addCases (fun α ↦ MN₁ (Fin.natAdd d α)) (fun _ ↦ 0))
  let A₂ : Fin (d + (e₁ + e₂)) → Matrix (Fin r₂) (Fin r₂) ℂ :=
    Fin.addCases (fun i ↦ MN₂ (Fin.castAdd e₂ i))
      (Fin.addCases (fun _ ↦ 0) (fun β ↦ MN₂ (Fin.natAdd d β)))
  have hA₁ (k : Fin (d + (e₁ + e₂))) : (A₁ k).IsHermitian := by
    obtain ⟨i | γ, rfl⟩ := finSumFinEquiv.surjective k
    · simpa [A₁, finSumFinEquiv_apply_left] using hMN₁ _
    · obtain ⟨α | β, rfl⟩ := finSumFinEquiv.surjective γ
      · simpa [A₁, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left] using hMN₁ _
      · simp [A₁, finSumFinEquiv_apply_right, Matrix.isHermitian_zero]
  have hA₂ (k : Fin (d + (e₁ + e₂))) : (A₂ k).IsHermitian := by
    obtain ⟨i | γ, rfl⟩ := finSumFinEquiv.surjective k
    · simpa [A₂, finSumFinEquiv_apply_left] using hMN₂ _
    · obtain ⟨α | β, rfl⟩ := finSumFinEquiv.surjective γ
      · simp [A₂, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Matrix.isHermitian_zero]
      · simpa [A₂, finSumFinEquiv_apply_right] using hMN₂ _
  let MN₁₂ : Fin (d + (e₁ + e₂)) → Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℂ := fun k ↦
    (Matrix.fromBlocks (A₁ k) 0 0 (A₂ k)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hMN₁₂ (k : Fin (d + (e₁ + e₂))) : (MN₁₂ k).IsHermitian := by
    change ((Matrix.fromBlocks (A₁ k) 0 0 (A₂ k)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ = _
    rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_zero, (hA₁ k).eq, (hA₂ k).eq]
  let restr₁ (abc : EuclideanSpace ℝ (Fin (d + (e₁ + e₂)))) : EuclideanSpace ℝ (Fin (d + e₁)) :=
    WithLp.toLp 2 (Fin.addCases
      (fun i ↦ abc.ofLp (Fin.castAdd (e₁ + e₂) i))
      (fun α ↦ abc.ofLp (Fin.natAdd d (Fin.castAdd e₂ α))))
  let restr₂ (abc : EuclideanSpace ℝ (Fin (d + (e₁ + e₂)))) : EuclideanSpace ℝ (Fin (d + e₂)) :=
    WithLp.toLp 2 (Fin.addCases
      (fun i ↦ abc.ofLp (Fin.castAdd (e₁ + e₂) i))
      (fun β ↦ abc.ofLp (Fin.natAdd d (Fin.natAdd e₁ β))))
  have hcont_r₁ : Continuous restr₁ := (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun k ↦ by
      obtain ⟨i | α, rfl⟩ := finSumFinEquiv.surjective k
      · simpa [restr₁, finSumFinEquiv_apply_left] using PiLp.continuous_apply 2 _ _
      · simpa [restr₁, finSumFinEquiv_apply_right] using PiLp.continuous_apply 2 _ _
  have hcont_r₂ : Continuous restr₂ := (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun k ↦ by
      obtain ⟨i | β, rfl⟩ := finSumFinEquiv.surjective k
      · simpa [restr₂, finSumFinEquiv_apply_left] using PiLp.continuous_apply 2 _ _
      · simpa [restr₂, finSumFinEquiv_apply_right] using PiLp.continuous_apply 2 _ _
  have hmem_spec₁₂ (abc : EuclideanSpace ℝ (Fin (d + (e₁ + e₂)))) :
      abc ∈ ProperCone.spectrahedralCone MN₁₂ hMN₁₂ ↔
        restr₁ abc ∈ ProperCone.spectrahedralCone MN₁ hMN₁ ∧
        restr₂ abc ∈ ProperCone.spectrahedralCone MN₂ hMN₂ := by
    let ab₁ := Matrix.hermOneContinuousLinearEquiv.symm
      ((euclideanSelfAdjointEquiv (d + e₁)).symm (restr₁ abc))
    let ab₂ := Matrix.hermOneContinuousLinearEquiv.symm
      ((euclideanSelfAdjointEquiv (d + e₂)).symm (restr₂ abc))
    let X := Matrix.hermOneContinuousLinearEquiv.symm
      ((euclideanSelfAdjointEquiv (d + (e₁ + e₂))).symm abc)
    let Xm (k : Fin (d + (e₁ + e₂))) : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.of fun _ _ ↦ (abc.ofLp k : ℂ)
    have hXm (k) : (Xm k).IsHermitian := by
      ext p q; simp [Xm, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    have hpsd := posSemidef_sum_kronecker_blockDiag_iff Xm hXm A₁ hA₁ A₂ hA₂
    have hL : (∑ k : Fin (d + (e₁ + e₂)), Xm k ⊗ₖ MN₁₂ k).PosSemidef ↔
        (∑ k : Fin (d + (e₁ + e₂)), (abc.ofLp k : ℂ) • MN₁₂ k).PosSemidef := by
      let eqv : Fin (r₁ + r₂) ≃ Fin 1 × Fin (r₁ + r₂) :=
        { toFun := fun k ↦ (0, k), invFun := Prod.snd
          left_inv := fun _ ↦ rfl, right_inv := fun ⟨p, _⟩ ↦ by fin_cases p; rfl }
      rw [← Matrix.posSemidef_submatrix_equiv eqv]
      suffices hs : (∑ k, Xm k ⊗ₖ MN₁₂ k).submatrix eqv eqv =
          ∑ k, (abc.ofLp k : ℂ) • MN₁₂ k by rw [hs]
      ext a b; simp [Xm, eqv, Matrix.submatrix_apply, Matrix.sum_apply]
    have hR₁ : (∑ k : Fin (d + (e₁ + e₂)), Xm k ⊗ₖ A₁ k).PosSemidef ↔
        (∑ k : Fin (d + e₁), ((restr₁ abc).ofLp k : ℂ) • MN₁ k).PosSemidef := by
      let eqv : Fin r₁ ≃ Fin 1 × Fin r₁ :=
        { toFun := fun k ↦ (0, k), invFun := Prod.snd
          left_inv := fun _ ↦ rfl, right_inv := fun ⟨p, _⟩ ↦ by fin_cases p; rfl }
      rw [← Matrix.posSemidef_submatrix_equiv eqv]
      suffices hs : (∑ k, Xm k ⊗ₖ A₁ k).submatrix eqv eqv =
          ∑ k : Fin (d + e₁), ((restr₁ abc).ofLp k : ℂ) • MN₁ k by rw [hs]
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kronecker_apply, eqv,
        Equiv.coe_fn_mk, Xm, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
      have hz : ∑ β : Fin e₂, (abc.ofLp (Fin.natAdd d (Fin.natAdd e₁ β)) : ℂ) *
          A₁ (Fin.natAdd d (Fin.natAdd e₁ β)) a b = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [A₁]
      rw [hz, add_zero]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [A₁, restr₁]
      · exact Finset.sum_congr rfl fun α _ ↦ by simp [A₁, restr₁]
    have hR₂ : (∑ k : Fin (d + (e₁ + e₂)), Xm k ⊗ₖ A₂ k).PosSemidef ↔
        (∑ k : Fin (d + e₂), ((restr₂ abc).ofLp k : ℂ) • MN₂ k).PosSemidef := by
      let eqv : Fin r₂ ≃ Fin 1 × Fin r₂ :=
        { toFun := fun k ↦ (0, k), invFun := Prod.snd
          left_inv := fun _ ↦ rfl, right_inv := fun ⟨p, _⟩ ↦ by fin_cases p; rfl }
      rw [← Matrix.posSemidef_submatrix_equiv eqv]
      suffices hs : (∑ k, Xm k ⊗ₖ A₂ k).submatrix eqv eqv =
          ∑ k : Fin (d + e₂), ((restr₂ abc).ofLp k : ℂ) • MN₂ k by rw [hs]
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kronecker_apply, eqv,
        Equiv.coe_fn_mk, Xm, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
      have hz : ∑ α : Fin e₁, (abc.ofLp (Fin.natAdd d (Fin.castAdd e₂ α)) : ℂ) *
          A₂ (Fin.natAdd d (Fin.castAdd e₂ α)) a b = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [A₂]
      rw [hz, zero_add]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [A₂, restr₂]
      · exact Finset.sum_congr rfl fun β _ ↦ by simp [A₂, restr₂]
    rw [ProperCone.mem_spectrahedralCone_iff, ProperCone.mem_spectrahedralCone_iff,
      ProperCone.mem_spectrahedralCone_iff, ← hL, ← hR₁, ← hR₂]
    exact hpsd
  have hReg₁₂ : (ProperCone.spectrahedralCone MN₁₂ hMN₁₂).IsRegular := by
    refine ⟨fun abc hpos hneg ↦ ?_, ?_⟩
    · have h1 := (hmem_spec₁₂ abc).mp hpos
      have h2 := (hmem_spec₁₂ (-abc)).mp hneg
      have hr1 : restr₁ (-abc) = -restr₁ abc := by
        apply (WithLp.ext_iff 2).mpr; ext k
        obtain ⟨i | α, rfl⟩ := finSumFinEquiv.surjective k <;>
          simp [restr₁, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      have hr2 : restr₂ (-abc) = -restr₂ abc := by
        apply (WithLp.ext_iff 2).mpr; ext k
        obtain ⟨i | β, rfl⟩ := finSumFinEquiv.surjective k <;>
          simp [restr₂, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      have h10 := hReg₁.isSalient h1.1 (hr1 ▸ h2.1)
      have h20 := hReg₂.isSalient h1.2 (hr2 ▸ h2.2)
      apply (WithLp.ext_iff 2).mpr; ext k
      obtain ⟨i | γ, rfl⟩ := finSumFinEquiv.surjective k
      · simpa [restr₁, finSumFinEquiv_apply_left] using
          congrFun (congrArg WithLp.ofLp h10) (Fin.castAdd e₁ i)
      · obtain ⟨α | β, rfl⟩ := finSumFinEquiv.surjective γ
        · simpa [restr₁, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left] using
            congrFun (congrArg WithLp.ofLp h10) (Fin.natAdd d α)
        · simpa [restr₂, finSumFinEquiv_apply_right] using
            congrFun (congrArg WithLp.ofLp h20) (Fin.natAdd d β)
    · obtain ⟨a, ha⟩ := hSol
      have ha_inter : a ∈
          interior (E₁.levelOneCone.comap
            (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap : Set _) ∩
          interior (E₂.levelOneCone.comap
            (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap : Set _) := by
        rwa [← interior_inter]
      rw [interior_levelOne_shadow_eq_image_interior MN₁ hMN₁ hReg₁ E₁ (hE₁_eq 1),
        interior_levelOne_shadow_eq_image_interior MN₂ hMN₂ hReg₂ E₂ (hE₂_eq 1)] at ha_inter
      rcases ha_inter with ⟨⟨ab₁, hab₁, ha₁⟩, ⟨ab₂, hab₂, ha₂⟩⟩
      let abc : EuclideanSpace ℝ (Fin (d + (e₁ + e₂))) := WithLp.toLp 2 <|
        Fin.addCases a.ofLp (Fin.addCases
          (fun α ↦ ab₁.ofLp (Fin.natAdd d α))
          (fun β ↦ ab₂.ofLp (Fin.natAdd d β)))
      have hr1 : restr₁ abc = ab₁ := by
        apply (WithLp.ext_iff 2).mpr; ext k
        obtain ⟨i | α, rfl⟩ := finSumFinEquiv.surjective k
        · have hi := congrFun (congrArg WithLp.ofLp ha₁) i
          simpa [restr₁, abc, finSumFinEquiv_apply_left] using hi.symm
        · simp [restr₁, abc, finSumFinEquiv_apply_right]
      have hr2 : restr₂ abc = ab₂ := by
        apply (WithLp.ext_iff 2).mpr; ext k
        obtain ⟨i | β, rfl⟩ := finSumFinEquiv.surjective k
        · have hi := congrFun (congrArg WithLp.ofLp ha₂) i
          simpa [restr₂, abc, finSumFinEquiv_apply_left] using hi.symm
        · simp [restr₂, abc, finSumFinEquiv_apply_right]
      let P : EuclideanSpace ℝ (Fin (d + (e₁ + e₂))) →
          EuclideanSpace ℝ (Fin (d + e₁)) × EuclideanSpace ℝ (Fin (d + e₂)) :=
        fun x ↦ (restr₁ x, restr₂ x)
      have hP_pre : P ⁻¹' (interior (ProperCone.spectrahedralCone MN₁ hMN₁ : Set _) ×ˢ
          interior (ProperCone.spectrahedralCone MN₂ hMN₂ : Set _)) ⊆
          (ProperCone.spectrahedralCone MN₁₂ hMN₁₂ : Set _) :=
        fun x hx ↦ (hmem_spec₁₂ x).mpr ⟨interior_subset hx.1, interior_subset hx.2⟩
      exact ⟨abc, mem_interior.mpr ⟨_, hP_pre,
        (isOpen_interior.prod isOpen_interior).preimage (hcont_r₁.prodMk hcont_r₂),
        ⟨by simpa [P, hr1] using hab₁, by simpa [P, hr2] using hab₂⟩⟩⟩
  refine ⟨e₁ + e₂, r₁ + r₂, MN₁₂, hMN₁₂, hReg₁₂, fun t ↦ Set.ext fun A ↦ ?_⟩
  change A ∈ E₁.cone t ∧ A ∈ E₂.cone t ↔ A ∈ Matrix.freeSpectrahedralShadowSet MN₁₂ t
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, hE₁_eq t, hE₂_eq t,
    Matrix.mem_freeSpectrahedralShadowSet_iff, Matrix.mem_freeSpectrahedralShadowSet_iff,
    Matrix.mem_freeSpectrahedralShadowSet_iff]
  let drop₁ (ABC : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin (d + (e₁ + e₂)))))) :
      selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin (d + e₁)))) :=
    (coordHermMatrixEquiv (d + e₁) t).symm <| Fin.addCases
      (fun i ↦ coordHermMatrixEquiv (d + (e₁ + e₂)) t ABC (Fin.castAdd (e₁ + e₂) i))
      (fun α ↦ coordHermMatrixEquiv (d + (e₁ + e₂)) t ABC (Fin.natAdd d (Fin.castAdd e₂ α)))
  let drop₂ (ABC : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin (d + (e₁ + e₂)))))) :
      selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin (d + e₂)))) :=
    (coordHermMatrixEquiv (d + e₂) t).symm <| Fin.addCases
      (fun i ↦ coordHermMatrixEquiv (d + (e₁ + e₂)) t ABC (Fin.castAdd (e₁ + e₂) i))
      (fun β ↦ coordHermMatrixEquiv (d + (e₁ + e₂)) t ABC (Fin.natAdd d (Fin.natAdd e₁ β)))
  have hmem_set₁₂
      (ABC : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin (d + (e₁ + e₂)))))) :
      ABC ∈ Matrix.freeSpectrahedralSet MN₁₂ t ↔
        drop₁ ABC ∈ Matrix.freeSpectrahedralSet MN₁ t ∧
        drop₂ ABC ∈ Matrix.freeSpectrahedralSet MN₂ t := by
    simp only [Matrix.mem_freeSpectrahedralSet_iff]
    let X (k : Fin (d + (e₁ + e₂))) : Matrix (Fin t) (Fin t) ℂ :=
      (coordHermMatrixEquiv (d + (e₁ + e₂)) t ABC k : Matrix (Fin t) (Fin t) ℂ)
    have hX (k) : (X k).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv (d + (e₁ + e₂)) t ABC k).prop
    have hpsd := posSemidef_sum_kronecker_blockDiag_iff X hX A₁ hA₁ A₂ hA₂
    have hR₁ : (∑ k : Fin (d + (e₁ + e₂)), X k ⊗ₖ A₁ k) =
        ∑ k : Fin (d + e₁), (coordHermMatrixEquiv (d + e₁) t (drop₁ ABC) k :
          Matrix (Fin t) (Fin t) ℂ) ⊗ₖ MN₁ k := by
      rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
      have hz : ∑ β : Fin e₂, X (Fin.natAdd d (Fin.natAdd e₁ β)) ⊗ₖ
          A₁ (Fin.natAdd d (Fin.natAdd e₁ β)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [A₁]
      rw [hz, add_zero]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [X, A₁, drop₁]
      · exact Finset.sum_congr rfl fun α _ ↦ by simp [X, A₁, drop₁]
    have hR₂ : (∑ k : Fin (d + (e₁ + e₂)), X k ⊗ₖ A₂ k) =
        ∑ k : Fin (d + e₂), (coordHermMatrixEquiv (d + e₂) t (drop₂ ABC) k :
          Matrix (Fin t) (Fin t) ℂ) ⊗ₖ MN₂ k := by
      rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
      have hz : ∑ α : Fin e₁, X (Fin.natAdd d (Fin.castAdd e₂ α)) ⊗ₖ
          A₂ (Fin.natAdd d (Fin.castAdd e₂ α)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [A₂]
      rw [hz, zero_add]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [X, A₂, drop₂]
      · exact Finset.sum_congr rfl fun β _ ↦ by simp [X, A₂, drop₂]
    rwa [hR₁, hR₂] at hpsd
  constructor
  · rintro ⟨⟨AB₁, hAB₁, hEq₁⟩, ⟨AB₂, hAB₂, hEq₂⟩⟩
    let ABC : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin (d + (e₁ + e₂))))) :=
      (coordHermMatrixEquiv (d + (e₁ + e₂)) t).symm <| Fin.addCases
        (fun i ↦ coordHermMatrixEquiv d t A i)
        (Fin.addCases
          (fun α ↦ coordHermMatrixEquiv (d + e₁) t AB₁ (Fin.natAdd d α))
          (fun β ↦ coordHermMatrixEquiv (d + e₂) t AB₂ (Fin.natAdd d β)))
    have hd₁ : drop₁ ABC = AB₁ := by
      apply (coordHermMatrixEquiv (d + e₁) t).injective; ext k : 1
      obtain ⟨i | α, rfl⟩ := finSumFinEquiv.surjective k
      · simp [drop₁, ABC, finSumFinEquiv_apply_left, hEq₁ i]
      · simp [drop₁, ABC, finSumFinEquiv_apply_right]
    have hd₂ : drop₂ ABC = AB₂ := by
      apply (coordHermMatrixEquiv (d + e₂) t).injective; ext k : 1
      obtain ⟨i | β, rfl⟩ := finSumFinEquiv.surjective k
      · simp [drop₂, ABC, finSumFinEquiv_apply_left, hEq₂ i]
      · simp [drop₂, ABC, finSumFinEquiv_apply_right]
    refine ⟨ABC, (hmem_set₁₂ ABC).mpr ⟨hd₁ ▸ hAB₁, hd₂ ▸ hAB₂⟩, fun i ↦ ?_⟩
    simp [ABC]
  · rintro ⟨ABC, hABC, hEq⟩
    obtain ⟨h1, h2⟩ := (hmem_set₁₂ ABC).mp hABC
    refine ⟨⟨drop₁ ABC, h1, fun i ↦ ?_⟩, ⟨drop₂ ABC, h2, fun i ↦ ?_⟩⟩
    · simp [drop₁, hEq i]
    · simp [drop₂, hEq i]

/-- If `C` is a classical spectrahedral shadow of a regular spectrahedral cone, then the union
of all free spectrahedral shadows over `C` covers the interior of `largestOver C hC` at every
matrix level `s`. -/
theorem interior_largestOver_subset_iUnion_freeSpectrahedralShadow {d : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular)
    (hsh : ∃ (e r : ℕ) (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ)
      (hMN : ∀ k, (MN k).IsHermitian),
      (ProperCone.spectrahedralCone MN hMN).IsRegular ∧
      (C : Set (EuclideanSpace ℝ (Fin d))) =
        (fun ab : EuclideanSpace ℝ (Fin (d + e)) ↦
          WithLp.toLp 2 (fun i : Fin d ↦ ab.ofLp (Fin.castAdd e i))) ''
          (ProperCone.spectrahedralCone MN hMN : Set (EuclideanSpace ℝ (Fin (d + e)))))
    (s : ℕ) :
    interior ((largestOver C hC).cone s :
      Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))) ⊆
      ⋃ D ∈ {D : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)) |
          D.IsFreeSpectrahedralShadow ∧
          D.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap = C},
        (D.cone s : Set _) := by
  let C_dual := ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d)))
  have hC_dual : C_dual.IsRegular := ProperCone.isRegular_innerDual_iff.mpr hC
  obtain ⟨e₀, r₀, MN₀, hMN₀, hReg₀, hC_img⟩ := hsh
  have hclosed_eq : ProperCone.closedShadowCone MN₀ hMN₀ = C := by
    apply SetLike.ext'
    rw [ProperCone.coe_closedShadowCone, ← ProperCone.coe_spectrahedralCone MN₀ hMN₀, ← hC_img]
    exact C.isClosed.closure_eq
  have hSal₀ : (ProperCone.closedShadowCone MN₀ hMN₀).IsSalient := hclosed_eq ▸ hC.isSalient
  let E₀ : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)) :=
    freeDualShadow MN₀ hMN₀ hReg₀ hSal₀
  have hE₀_sh : E₀.IsFreeSpectrahedralShadow :=
    isFreeSpectrahedralShadow_freeDualShadow MN₀ hMN₀ hReg₀ hSal₀
  have hE₀_lv : E₀.levelOneCone.comap
      (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap = C_dual := by
    have h1 := levelOne_freeDualShadowCone_eq_innerDual MN₀ hMN₀ hReg₀
    rw [hclosed_eq] at h1
    ext x
    rw [ProperCone.mem_comap, mem_levelOneCone_iff, ContinuousLinearEquiv.coe_coe,
      freeDualShadow_cone]
    exact ProperCone.ext_iff.mp h1 x
  let ℱ : Set (OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) :=
    {D | D.IsFreeSpectrahedralShadow ∧
      D.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap = C}
  have hne : ℱ.Nonempty := by
    refine ⟨E₀.freeDual, hE₀_sh.freeDual, ?_⟩
    rw [levelOne_freeDual, hE₀_lv]
    exact ProperCone.innerDual_innerDual C
  have hdir : ∀ D₁ ∈ ℱ, ∀ D₂ ∈ ℱ, ∃ D₃ ∈ ℱ, D₁ ≤ D₃ ∧ D₂ ≤ D₃ := by
    rintro D₁ ⟨hD₁_sh, hD₁_lv⟩ D₂ ⟨hD₂_sh, hD₂_lv⟩
    have hE₁_lv : D₁.freeDual.levelOneCone.comap
        (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap = C_dual := by
      rw [levelOne_freeDual, hD₁_lv]
    have hE₂_lv : D₂.freeDual.levelOneCone.comap
        (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap = C_dual := by
      rw [levelOne_freeDual, hD₂_lv]
    have hSol : (D₁.freeDual.levelOneCone.comap
        (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap ⊓
      D₂.freeDual.levelOneCone.comap
        (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap).IsSolid := by
      rw [hE₁_lv, hE₂_lv, inf_idem]; exact hC_dual.isSolid
    obtain ⟨E₁₂, hE₁₂_sh, hE₁₂_cone, hE₁₂_1, hE₁₂_2⟩ :=
      isFreeSpectrahedralShadow_inf hD₁_sh.freeDual hD₂_sh.freeDual hSol
    have hE₁₂_lv : E₁₂.levelOneCone.comap
        (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap = C_dual := by
      ext x
      have hc1 : E₁₂.cone 1 = D₁.freeDual.cone 1 ⊓ D₂.freeDual.cone 1 := hE₁₂_cone 1
      simp only [ProperCone.mem_comap, mem_levelOneCone_iff, ContinuousLinearEquiv.coe_coe]
      change Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv d).symm x) ∈
          E₁₂.cone 1 ↔ _
      rw [hc1, ClosedSubmodule.mem_inf, ← D₁.freeDual.mem_levelOneCone_iff,
        ← D₂.freeDual.mem_levelOneCone_iff]
      change x ∈ D₁.freeDual.levelOneCone.comap
          (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap ∧
        x ∈ D₂.freeDual.levelOneCone.comap
          (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap ↔ _
      rw [hE₁_lv, hE₂_lv, and_self]
    refine ⟨E₁₂.freeDual, ⟨hE₁₂_sh.freeDual, ?_⟩, ?_, ?_⟩
    · rw [levelOne_freeDual, hE₁₂_lv]; exact ProperCone.innerDual_innerDual C
    · rw [← freeDual_freeDual D₁, freeDual_le_freeDual_iff]; exact hE₁₂_1
    · rw [← freeDual_freeDual D₂, freeDual_le_freeDual_iff]; exact hE₁₂_2
  have hdual_inter : ∀ (t : ℕ)
      (B : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin d)))),
      (∀ D ∈ ℱ, B ∈ D.freeDual.cone t) → B ∈ (smallestOver C_dual hC_dual).cone t := by
    intro t B hB
    by_contra hnot
    obtain ⟨E, hE_fs, hle_E, hB_not⟩ :=
      exists_freeSpectrahedron_separating (smallestOver C_dual hC_dual) t B hnot
    have hCdual_le : C_dual ≤
        E.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap :=
      (smallestOver_le_iff C_dual hC_dual E).mp hle_E
    have hSol : (E.levelOneCone.comap
        (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap ⊓
      E₀.levelOneCone.comap
        (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap).IsSolid := by
      rw [hE₀_lv, inf_eq_right.mpr hCdual_le]; exact hC_dual.isSolid
    obtain ⟨E₁₂, hE₁₂_sh, hE₁₂_cone, hE₁₂_1, _⟩ :=
      isFreeSpectrahedralShadow_inf hE_fs.isFreeSpectrahedralShadow hE₀_sh hSol
    have hE₁₂_lv : E₁₂.levelOneCone.comap
        (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap = C_dual := by
      ext x
      have hc1 : E₁₂.cone 1 = E.cone 1 ⊓ E₀.cone 1 := hE₁₂_cone 1
      simp only [ProperCone.mem_comap, mem_levelOneCone_iff, ContinuousLinearEquiv.coe_coe]
      change Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv d).symm x) ∈
          E₁₂.cone 1 ↔ _
      rw [hc1, ClosedSubmodule.mem_inf, ← E.mem_levelOneCone_iff, ← E₀.mem_levelOneCone_iff]
      change x ∈ E.levelOneCone.comap
          (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap ∧
        x ∈ E₀.levelOneCone.comap
          (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap ↔ _
      rw [hE₀_lv]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hCdual_le h, h⟩⟩
    have hD_mem : E₁₂.freeDual ∈ ℱ := ⟨hE₁₂_sh.freeDual, by
      rw [levelOne_freeDual, hE₁₂_lv]; exact ProperCone.innerDual_innerDual C⟩
    have hB_mem := hB E₁₂.freeDual hD_mem
    rw [freeDual_freeDual] at hB_mem
    exact hB_not (hE₁₂_1 t hB_mem)
  exact interior_subset_of_dense_directed_union C hC ℱ hne (fun _ h ↦ h.2) hdir hdual_inter s

end GeneralCones

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Concrete `d = 3` non-degenerate witness instantiating the Section 3.1 weakest-LMI and
infinite strictly stronger LMI chain hypotheses on `regPolyCone 4` and `regPolyDiagLmi 4`. -/
theorem nonvacuity_generalCones_classification :
    let C := regPolyCone 4
    let hC := isRegular_regPolyCone (by decide)
    ¬ (smallestOver C hC).IsFreeSpectrahedron ∧
      (∃ (r : ℕ → ℕ) (M : ∀ k, Fin 3 → Matrix (Fin (r k)) (Fin (r k)) ℂ)
        (hM : ∀ k i, (M k i).IsHermitian)
        (hReg : ∀ k, (ProperCone.spectrahedralCone (M k) (hM k)).IsRegular),
        (∀ k, ProperCone.spectrahedralCone (M k) (hM k) = C) ∧
        (∀ k, freeSpectrahedron (M (k + 1)) (hM (k + 1)) (hReg (k + 1)) <
          freeSpectrahedron (M k) (hM k) (hReg k)) ∧
        (∀ j k : ℕ, j < k →
          ¬ ∃ (m : ℕ) (V : Fin m → Matrix (Fin (r j)) (Fin (r k)) ℂ),
            ∀ i : Fin 3, ∑ l : Fin m, (V l)ᴴ * M j i * V l = M k i)) ∧
      (∃ (m : ℕ) (V : Fin m → Matrix (Fin 4) (Fin 4) ℂ),
        ∀ i : Fin 3, ∑ j : Fin m, (V j)ᴴ * regPolyDiagLmi 4 i * V j = regPolyDiagLmi 4 i) := by
  let C := regPolyCone 4
  have hC : C.IsRegular := isRegular_regPolyCone (by decide)
  have hnot : ¬ (smallestOver C hC).IsFreeSpectrahedron := fun hfs ↦
    not_isSimplexCone_regPolyCone_four
      ((isFreeSpectrahedron_smallestOver_iff_simplex_of_polyhedral C hC
        (isPolyhedralCone_regPolyCone 4)).mp hfs)
  have hlrg := largestOver_eq_diagonal_freeSpectrahedron_of_polyhedral C hC
    (fun _ ↦ mem_regPolyCone_iff)
  have hw := weakest_lmi_of_largestOver_eq_freeSpectrahedron hC _ _ hlrg
    (regPolyDiagLmi 4) (isHermitian_regPolyDiagLmi 4) (spectrahedralCone_regPolyDiagLmi 4)
  refine ⟨hnot,
    exists_strictly_stronger_lmi_sequence hC hnot (regPolyDiagLmi 4)
      (isHermitian_regPolyDiagLmi 4) (spectrahedralCone_regPolyDiagLmi 4),
    by simpa only [← regPolyDiagLmi_apply 4] using hw⟩

/-- Concrete `d = 3` non-degenerate witness instantiating both parts of
`interior_largestOver_subset_iUnion_freeNumericalRange` and
`interior_largestOver_subset_iUnion_freeSpectrahedralShadow` on `circularCone`. -/
theorem nonvacuity_generalCones_gencon (s : ℕ) :
    (interior ((largestOver circularCone isRegular_circularCone).cone s :
      Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin 3))))) ⊆
      ⋃ D ∈ {D : OperatorSystemOrder (EuclideanSpace ℂ (Fin 3)) |
          D.IsFreeNumericalRange ∧
          D.levelOneCone.comap (euclideanSelfAdjointEquiv 3).symm.toContinuousLinearMap =
            circularCone},
        (D.cone s : Set _)) ∧
    (interior ((largestOver circularCone isRegular_circularCone).cone s :
      Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin 3))))) ⊆
      ⋃ D ∈ {D : OperatorSystemOrder (EuclideanSpace ℂ (Fin 3)) |
          D.IsFreeSpectrahedralShadow ∧
          D.levelOneCone.comap (euclideanSelfAdjointEquiv 3).symm.toContinuousLinearMap =
            circularCone},
        (D.cone s : Set _)) := by
  have hEq : ProperCone.spectrahedralCone
      (fun k : Fin (3 + 0) ↦ circularPauliTuple (Fin.castAdd 0 k))
      (fun _ ↦ isHermitian_circularPauliTuple _) = circularCone := by
    convert spectrahedralCone_circularPauliTuple using 1
    ext a
    simp [ProperCone.mem_spectrahedralCone_iff]
  refine ⟨interior_largestOver_subset_iUnion_freeNumericalRange circularCone isRegular_circularCone
      ⟨2, circularPauliTuple, isHermitian_circularPauliTuple,
        spectrahedralCone_circularPauliTuple.trans innerDual_circularCone.symm⟩ s,
    interior_largestOver_subset_iUnion_freeSpectrahedralShadow circularCone
      isRegular_circularCone ⟨0, 2, fun k ↦ circularPauliTuple (Fin.castAdd 0 k),
        fun k ↦ isHermitian_circularPauliTuple _, hEq.symm ▸ isRegular_circularCone, ?_⟩ s⟩
  rw [hEq]
  ext a
  constructor
  · intro ha
    refine ⟨a, ha, ?_⟩
    apply (WithLp.ext_iff 2).mpr; ext i; rfl
  · rintro ⟨ab, hab, hEq'⟩
    have h_ab : ab = a := (WithLp.ext_iff 2).mpr <| funext fun i ↦ by
      simpa using congrFun (congrArg WithLp.ofLp hEq') i
    exact h_ab ▸ hab

end Papers.arxiv_2301_11054

end
