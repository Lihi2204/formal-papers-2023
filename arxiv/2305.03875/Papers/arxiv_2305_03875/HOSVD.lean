module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pickard, Can Chen, Cooper Stansbury,
   Amit Surana, Anthony M. Bloch, Indika Rajapakse, "Kronecker Product of Tensors and
   Hypergraphs: Structure and Dynamics", arXiv:2305.03875v2, https://arxiv.org/abs/2305.03875,
   DOI: https://doi.org/10.1137/23m1592547. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03875.TuckerAndCPD
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Higher-Order SVD, Mode Ranks, and Multilinear Ranks of Tensor Kronecker Products

Formalization of the Higher-Order SVD (HOSVD), $p$-mode singular values, $p$-ranks, and multilinear
ranks of tensor Kronecker products from Sections 2.1.3 and 2.6
(`main.tex`, lines 318–323 and 542–573; Property 2.17) of Pickard,
Chen, Stansbury, Surana, Bloch, and Rajapakse,
*Kronecker Product of Tensors and Hypergraphs: Structure and Dynamics* (`arXiv:2305.03875v2`).

## Source correspondence

- Section 2.1.3 (`main.tex:318–323`): `modeSingularValue`, `IsAllOrthogonal`, `IsModeOrdered`,
  `IsHOSVD`, `coreSliceRank`, `modeRank`, `multilinearRank`,
  `IsHOSVD.modeRank_eval_eq_coreSliceRank`.
- Property 2.17 (`\label{prop: kron hosvd}`, `main.tex:542–573`): `hosvdKronecker`,
  `hosvdKronecker_eval`, `IsHOSVD.hosvdKronecker`, `isModeOrdered_finTensorKronecker_iff`,
  `isHOSVD_finTuckerKronecker_of_wellConditioned`,
  `not_wellConditioned_swapped_ineq_of_strictAnti`,
  `exists_isHOSVD_finTuckerKronecker_not_swapped_ineq`,
  `not_isModeOrdered_finTensorKronecker_illConditioned`,
  `modeSingularValue_finTensorKronecker`, `modeRank_finTensorKronecker`,
  `multilinearRank_finTensorKronecker_le`, `multilinearRank_finTensorKronecker_eq_iff`,
  `multilinearRank_finTensorKronecker_of_isSymmetric`,
  `exists_multilinearRank_finTensorKronecker_lt_fin_three`. See `README.md`
  (`## Formalization Notes`) for statement precision notes.
-/

public section

open Matrix Hypermatrix
open scoped Finset Kronecker

namespace Papers.arxiv_2305_03875

private theorem ncard_finProdFinEquiv_mul_ne_zero {a b : ℕ}
    (f : Fin a → ℝ) (g : Fin b → ℝ) (h : Fin (a * b) → ℝ)
    (hfg : ∀ (i : Fin a) (j : Fin b), h (finProdFinEquiv (i, j)) = f i * g j) :
    Set.ncard {k : Fin (a * b) | h k ≠ 0} =
      Set.ncard {i : Fin a | f i ≠ 0} * Set.ncard {j : Fin b | g j ≠ 0} := by
  rw [← Set.ncard_prod, ← Set.ncard_image_of_injective _ finProdFinEquiv.injective]
  congr 1; ext k; obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k; simp [hfg]

private theorem modeUnfold_apply_eq_subtensor {k : ℕ} {n : Fin k → ℕ} {R : Type*}
    (S : ((p : Fin k) → Fin (n p)) → R) (p : Fin k) (α : Fin (n p))
    (rem : (j : {j : Fin k // j ≠ p}) → Fin (n j)) :
    Matrix.modeUnfold p S α rem = subtensor S p α rem := by
  simp only [Matrix.modeUnfold_apply, subtensor_apply]
  refine congr_arg S (funext fun j ↦ ?_)
  by_cases hj : j = p
  · subst hj; simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hj]

private theorem modeUnfold_mul_transpose_apply {k : ℕ} {n : Fin k → ℕ}
    (S : ((p : Fin k) → Fin (n p)) → ℝ) (p : Fin k) (α β : Fin (n p)) :
    (Matrix.modeUnfold p S * (Matrix.modeUnfold p S)ᵀ) α β =
      Matrix.frobeniusInner (subtensor S p α) (subtensor S p β) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.frobeniusInner_def,
    modeUnfold_apply_eq_subtensor]

/-! ### Higher-Order SVD (HOSVD), core singular values, and unfolding ranks -/

/-- Mode-$p$ singular value $\gamma_\alpha^{(p)} = \|\mathsf{S}_{j_p = \alpha}\|_F$ of `S`. -/
noncomputable def modeSingularValue {k : ℕ} {n : Fin k → ℕ}
    (S : ((p : Fin k) → Fin (n p)) → ℝ) (p : Fin k) (α : Fin (n p)) : ℝ :=
  Matrix.frobeniusNorm (subtensor S p α)
theorem modeSingularValue_def {k : ℕ} {n : Fin k → ℕ} (S : ((p : Fin k) → Fin (n p)) → ℝ)
    (p : Fin k) (α : Fin (n p)) : modeSingularValue S p α = frobeniusNorm (subtensor S p α) :=
  by rfl
/-- Mode-$p$ singular values are nonnegative. -/
theorem modeSingularValue_nonneg {k : ℕ} {n : Fin k → ℕ} (S : ((p : Fin k) → Fin (n p)) → ℝ)
    (p : Fin k) (α : Fin (n p)) : 0 ≤ modeSingularValue S p α := by
  rw [modeSingularValue_def]; exact Matrix.frobeniusNorm_nonneg (subtensor S p α)
@[simp] theorem modeSingularValue_eq_zero_iff {k : ℕ} {n : Fin k → ℕ}
    (S : ((p : Fin k) → Fin (n p)) → ℝ) (p : Fin k) (α : Fin (n p)) :
    modeSingularValue S p α = 0 ↔ subtensor S p α = 0 := Matrix.frobeniusNorm_eq_zero _
/-- All-orthogonality of a core tensor: distinct mode-$p$ sub-tensors are Frobenius-orthogonal. -/
def IsAllOrthogonal {k : ℕ} {n : Fin k → ℕ} (S : ((p : Fin k) → Fin (n p)) → ℝ) : Prop :=
  ∀ (p : Fin k) (α β : Fin (n p)), α ≠ β → AreOrthogonalTensors (subtensor S p α) (subtensor S p β)
@[simp, grind =] theorem isAllOrthogonal_iff {k : ℕ} {n : Fin k → ℕ}
    {S : ((p : Fin k) → Fin (n p)) → ℝ} : IsAllOrthogonal S ↔
      ∀ (p : Fin k) (α β : Fin (n p)), α ≠ β →
        AreOrthogonalTensors (subtensor S p α) (subtensor S p β) := by rfl
/-- Modewise nonincreasing Frobenius-norm ordering of a core tensor across all modes. -/
def IsModeOrdered {k : ℕ} {n : Fin k → ℕ} (S : ((p : Fin k) → Fin (n p)) → ℝ) : Prop :=
  ∀ p : Fin k, Antitone (modeSingularValue S p)
@[simp, grind =] theorem isModeOrdered_iff {k : ℕ} {n : Fin k → ℕ}
    {S : ((p : Fin k) → Fin (n p)) → ℝ} :
    IsModeOrdered S ↔ ∀ p : Fin k, Antitone (modeSingularValue S p) := by rfl
/-- Higher-Order SVD (HOSVD) predicate: orthonormal factors with an all-orthogonal ordered core. -/
def IsHOSVD {k : ℕ} {n m : Fin k → ℕ} (D : Matrix.TuckerDecomp k n m ℝ) : Prop :=
  D.IsOrthogonal ∧ IsAllOrthogonal D.core ∧ IsModeOrdered D.core
@[simp, grind =] theorem isHOSVD_iff {k : ℕ} {n m : Fin k → ℕ} {D : Matrix.TuckerDecomp k n m ℝ} :
    IsHOSVD D ↔ D.IsOrthogonal ∧ IsAllOrthogonal D.core ∧ IsModeOrdered D.core := by rfl
/-- Number of nonvanishing $p$-mode singular values (nonzero mode-$p$ slices) of a core `S`. -/
noncomputable def coreSliceRank {k : ℕ} {n : Fin k → ℕ} (S : ((p : Fin k) → Fin (n p)) → ℝ)
    (p : Fin k) : ℕ := Set.ncard {α : Fin (n p) | modeSingularValue S p α ≠ 0}
theorem coreSliceRank_def {k : ℕ} {n : Fin k → ℕ} (S : ((p : Fin k) → Fin (n p)) → ℝ)
    (p : Fin k) : coreSliceRank S p = Set.ncard {α : Fin (n p) | modeSingularValue S p α ≠ 0} :=
  by rfl
/-- Mode-$p$ rank ($p$-rank) of a tensor `T`: matrix rank of `Matrix.modeUnfold p T`. -/
noncomputable def modeRank {k : ℕ} {n : Fin k → ℕ} (T : ((p : Fin k) → Fin (n p)) → ℝ)
    (p : Fin k) : ℕ := (Matrix.modeUnfold p T).rank
theorem modeRank_def {k : ℕ} {n : Fin k → ℕ} (T : ((p : Fin k) → Fin (n p)) → ℝ) (p : Fin k) :
    modeRank T p = (Matrix.modeUnfold p T).rank := by rfl
/-- Multilinear rank of a tensor `T`: maximum of `modeRank T p` across all modes `p`. -/
noncomputable def multilinearRank {k : ℕ} {n : Fin k → ℕ} (T : ((p : Fin k) → Fin (n p)) → ℝ) :
    ℕ := Finset.univ.sup (modeRank T)
theorem multilinearRank_def {k : ℕ} {n : Fin k → ℕ} (T : ((p : Fin k) → Fin (n p)) → ℝ) :
    multilinearRank T = Finset.univ.sup (modeRank T) := by rfl
/-- Every $p$-mode rank is bounded above by `multilinearRank T`. -/
theorem modeRank_le_multilinearRank {k : ℕ} {n : Fin k → ℕ} (T : ((p : Fin k) → Fin (n p)) → ℝ)
    (p : Fin k) : modeRank T p ≤ multilinearRank T := Finset.le_sup (f := modeRank T) (by simp)
/-- Orthogonal Tucker factors preserve every $p$-mode rank between `D.eval` and `D.core`. -/
theorem modeRank_eval_eq_modeRank_core_of_isOrthogonal {k : ℕ} {n m : Fin k → ℕ}
    {D : Matrix.TuckerDecomp k n m ℝ} (hD : D.IsOrthogonal) (p : Fin k) :
    modeRank D.eval p = modeRank D.core p := by
  let U := D.factors p
  let V := Matrix.modeKronOp (fun j : {j : Fin k // j ≠ p} ↦ D.factors j.1)
  have hU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp (hD p)
  have hV : Vᵀ * V = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.IsOrthonormalCols.modeKronOp fun j ↦ hD j.1)
  have hunf : Matrix.modeUnfold p D.eval = U * Matrix.modeUnfold p D.core * Vᵀ := by
    rw [Matrix.TuckerDecomp.eval_def, Matrix.modeUnfold_multilinearContract]
  have hrec : Uᵀ * Matrix.modeUnfold p D.eval * V = Matrix.modeUnfold p D.core := by
    calc Uᵀ * Matrix.modeUnfold p D.eval * V
      _ = (Uᵀ * U) * (Matrix.modeUnfold p D.core * (Vᵀ * V)) := by
          rw [hunf]; simp only [Matrix.mul_assoc]
      _ = Matrix.modeUnfold p D.core := by rw [hU, hV, Matrix.mul_one, Matrix.one_mul]
  rw [modeRank_def, modeRank_def]; refine le_antisymm ?_ ?_
  · rw [hunf]; exact (Matrix.rank_mul_le_left _ Vᵀ).trans (Matrix.rank_mul_le_right U _)
  · rw [← hrec]; exact (Matrix.rank_mul_le_left _ V).trans (Matrix.rank_mul_le_right Uᵀ _)
/-- For an all-orthogonal tensor `S`, `modeRank S p` equals `coreSliceRank S p`. -/
theorem IsAllOrthogonal.modeRank_eq_coreSliceRank {k : ℕ} {n : Fin k → ℕ}
    {S : ((p : Fin k) → Fin (n p)) → ℝ} (hS : IsAllOrthogonal S) (p : Fin k) :
    modeRank S p = coreSliceRank S p := by
  classical
  let P : Fin (n p) → Prop := fun α ↦ modeSingularValue S p α ≠ 0
  let I := {α : Fin (n p) // P α}
  let A := Matrix.modeUnfold p S
  let A₀ := A.submatrix (Subtype.val : I → Fin (n p)) id
  let E : Matrix (Fin (n p)) I ℝ := Matrix.of fun α i ↦ if α = i.1 then 1 else 0
  have hAE : A = E * A₀ := by
    ext α rem
    simp only [Matrix.mul_apply, E, A₀, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    by_cases hα : P α
    · rw [Finset.sum_eq_single (⟨α, hα⟩ : I)]
      · simp
      · intro i _ hne; have hval : α ≠ i.1 := fun h ↦ hne (Subtype.ext h.symm); simp [hval]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · have hzero : modeSingularValue S p α = 0 := not_ne_iff.mp hα
      have hA0 : A α rem = 0 := by
        change Matrix.modeUnfold p S α rem = 0
        rw [modeUnfold_apply_eq_subtensor, (modeSingularValue_eq_zero_iff S p α).mp hzero]; rfl
      rw [hA0, eq_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hval : α ≠ i.1 := fun h ↦ i.2 (h ▸ hzero); simp [hval]
  have hle : A.rank ≤ Fintype.card I := by
    rw [hAE]; exact (Matrix.rank_mul_le_left E A₀).trans E.rank_le_card_width
  have hG : A₀ * A₀ᵀ = Matrix.diagonal (fun i : I ↦ (modeSingularValue S p i.1) ^ 2) := by
    ext i₁ i₂
    have hentry : (A₀ * A₀ᵀ) i₁ i₂ = (A * Aᵀ) i₁.1 i₂.1 := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, A₀]
    rw [hentry, modeUnfold_mul_transpose_apply]
    by_cases hij : i₁ = i₂
    · subst hij; rw [Matrix.diagonal_apply_eq, modeSingularValue_def, sq_frobeniusNorm_eq_inner]
    · have hne : i₁.1 ≠ i₂.1 := Subtype.coe_injective.ne hij
      rw [Matrix.diagonal_apply_ne _ hij, (areOrthogonalTensors_iff _ _).mp (hS p i₁.1 i₂.1 hne)]
  let Dinv : Matrix I I ℝ := Matrix.diagonal fun i : I ↦ ((modeSingularValue S p i.1) ^ 2)⁻¹
  have hId : A₀ * A₀ᵀ * Dinv = (1 : Matrix I I ℝ) := by
    rw [hG, Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i : I ↦ (modeSingularValue S p i.1) ^ 2 *
        ((modeSingularValue S p i.1) ^ 2)⁻¹) = fun _ ↦ 1 :=
      funext fun i ↦ mul_inv_cancel₀ (pow_ne_zero 2 i.2)
    rw [hdiag, Matrix.diagonal_one]
  have hge : Fintype.card I ≤ A.rank := by
    calc Fintype.card I
      _ = (1 : Matrix I I ℝ).rank := Matrix.rank_one.symm
      _ = (A₀ * A₀ᵀ * Dinv).rank := by rw [hId]
      _ ≤ (A₀ * A₀ᵀ).rank := Matrix.rank_mul_le_left _ _
      _ ≤ A₀.rank := Matrix.rank_mul_le_left _ _
      _ ≤ A.rank := Matrix.rank_submatrix_le A Subtype.val id
  have hcard : coreSliceRank S p = Fintype.card I := by
    have hrange : {α : Fin (n p) | modeSingularValue S p α ≠ 0} =
        Set.range (Subtype.val : I → Fin (n p)) := by ext α; simp [P]
    calc coreSliceRank S p
      _ = Set.ncard {α : Fin (n p) | modeSingularValue S p α ≠ 0} := rfl
      _ = Set.ncard (Set.range (Subtype.val : I → Fin (n p))) := congr_arg Set.ncard hrange
      _ = Nat.card I := Set.ncard_range_of_injective Subtype.coe_injective
      _ = Fintype.card I := Nat.card_eq_fintype_card
  rw [modeRank_def, hcard]; exact le_antisymm hle hge
/-- For any HOSVD `D`, the $p$-rank of `D.eval` equals the number of nonvanishing $p$-mode singular
values of its core `D.core`. -/
theorem IsHOSVD.modeRank_eval_eq_coreSliceRank {k : ℕ} {n m : Fin k → ℕ}
    {D : Matrix.TuckerDecomp k n m ℝ} (hD : IsHOSVD D) (p : Fin k) :
    modeRank D.eval p = coreSliceRank D.core p := by
  rw [modeRank_eval_eq_modeRank_core_of_isOrthogonal hD.1 p, hD.2.1.modeRank_eq_coreSliceRank p]

/-! ### Kronecker HOSVD and mode-ordering characterization -/

/-- Multiplicativity of $p$-mode singular values under `finTensorKronecker`. -/
theorem modeSingularValue_finTensorKronecker {k : ℕ} {n m : Fin k → ℕ}
    (S : ((p : Fin k) → Fin (n p)) → ℝ) (R_core : ((p : Fin k) → Fin (m p)) → ℝ)
    (p : Fin k) (α : Fin (n p)) (γ : Fin (m p)) :
    modeSingularValue (finTensorKronecker S R_core) p (finProdFinEquiv (α, γ)) =
      modeSingularValue S p α * modeSingularValue R_core p γ := by
  simp only [modeSingularValue_def, subtensor_finTensorKronecker, frobeniusNorm_finTensorKronecker]
/-- All-orthogonality is unconditionally preserved under `finTensorKronecker`. -/
theorem IsAllOrthogonal.finTensorKronecker {k : ℕ} {n m : Fin k → ℕ}
    {S : ((p : Fin k) → Fin (n p)) → ℝ} {R_core : ((p : Fin k) → Fin (m p)) → ℝ}
    (hS : IsAllOrthogonal S) (hR : IsAllOrthogonal R_core) :
    IsAllOrthogonal (Papers.arxiv_2305_03875.finTensorKronecker S R_core) := by
  intro p ε₁ ε₂ hne
  obtain ⟨⟨α₁, γ₁⟩, rfl⟩ := finProdFinEquiv.surjective ε₁
  obtain ⟨⟨α₂, γ₂⟩, rfl⟩ := finProdFinEquiv.surjective ε₂
  rw [areOrthogonalTensors_iff, subtensor_finTensorKronecker, subtensor_finTensorKronecker,
    frobeniusInner_finTensorKronecker]
  have hpair : (α₁, γ₁) ≠ (α₂, γ₂) := fun h ↦ hne (congr_arg finProdFinEquiv h)
  by_cases hα : α₁ = α₂
  · rw [(areOrthogonalTensors_iff _ _).mp (hR p γ₁ γ₂ fun hγ ↦ hpair (Prod.ext hα hγ)), mul_zero]
  · rw [(areOrthogonalTensors_iff _ _).mp (hS p α₁ α₂ hα), zero_mul]
/-- Exact characterization of unpermuted mode ordering for `finTensorKronecker S R_core` when
`R_core` is mode-ordered with positive mode dimensions. -/
theorem isModeOrdered_finTensorKronecker_iff {k : ℕ} {n m : Fin k → ℕ}
    {S : ((p : Fin k) → Fin (n p)) → ℝ} {R_core : ((p : Fin k) → Fin (m p)) → ℝ}
    (hR : IsModeOrdered R_core) (hm : ∀ p : Fin k, 0 < m p) :
    IsModeOrdered (finTensorKronecker S R_core) ↔
      ∀ (p : Fin k) (i : ℕ) (hi : i + 1 < n p),
        modeSingularValue S p ⟨i + 1, hi⟩ * modeSingularValue R_core p ⟨0, hm p⟩ ≤
          modeSingularValue S p ⟨i, Nat.lt_of_succ_lt hi⟩ *
            modeSingularValue R_core p ⟨m p - 1, Nat.sub_lt (hm p) zero_lt_one⟩ := by
  constructor
  · intro hord p i hi
    have hle : finProdFinEquiv (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨m p - 1, Nat.sub_lt (hm p) zero_lt_one⟩)
        ≤ finProdFinEquiv (⟨i + 1, hi⟩, ⟨0, hm p⟩) := by
      rw [Fin.le_def, val_finProdFinEquiv_eq_mul_add, val_finProdFinEquiv_eq_mul_add]
      have hmp := hm p
      exact (calc i * m p + (m p - 1) < i * m p + m p := by omega
        _ = (i + 1) * m p + 0 := by ring).le
    have hstep := hord p hle
    rwa [modeSingularValue_finTensorKronecker, modeSingularValue_finTensorKronecker] at hstep
  · intro hadj p ε₁ ε₂ hle
    have hpair : ∀ (a b : ℕ) (hb : b < n p) (hab : a < b),
        modeSingularValue S p ⟨b, hb⟩ * modeSingularValue R_core p ⟨0, hm p⟩ ≤
          modeSingularValue S p ⟨a, Nat.lt_trans hab hb⟩ *
            modeSingularValue R_core p ⟨m p - 1, Nat.sub_lt (hm p) zero_lt_one⟩ := by
      intro a b; induction b with
      | zero => intro _ hab; omega
      | succ b ih =>
        intro hb hab; rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
        · exact hadj p a hb
        · have hR_ord := hR p (Fin.mk_le_mk.mpr (Nat.zero_le (m p - 1)) :
            (⟨0, hm p⟩ : Fin (m p)) ≤ ⟨m p - 1, Nat.sub_lt (hm p) zero_lt_one⟩)
          exact ((hadj p b hb).trans (mul_le_mul_of_nonneg_left hR_ord
            (modeSingularValue_nonneg S p _))).trans (ih (Nat.lt_of_succ_lt hb) hlt)
    obtain ⟨⟨α₁, γ₁⟩, rfl⟩ := finProdFinEquiv.surjective ε₁
    obtain ⟨⟨α₂, γ₂⟩, rfl⟩ := finProdFinEquiv.surjective ε₂
    rw [modeSingularValue_finTensorKronecker, modeSingularValue_finTensorKronecker]
    rw [Fin.le_def, val_finProdFinEquiv_eq_mul_add, val_finProdFinEquiv_eq_mul_add] at hle
    have hαle : α₁.1 ≤ α₂.1 := by
      by_contra hgt
      have hsucc := Nat.mul_le_mul_right (m p) (show α₂.1 + 1 ≤ α₁.1 by omega)
      have hγ₂ := γ₂.isLt; nlinarith
    rcases eq_or_lt_of_le hαle with hαeq | hαlt
    · have hα : α₁ = α₂ := Fin.ext hαeq; subst hα
      exact mul_le_mul_of_nonneg_left (hR p (Fin.mk_le_mk.mpr (by omega)))
        (modeSingularValue_nonneg S p α₁)
    · calc modeSingularValue S p α₂ * modeSingularValue R_core p γ₂
          ≤ modeSingularValue S p α₂ * modeSingularValue R_core p ⟨0, hm p⟩ :=
            mul_le_mul_of_nonneg_left (hR p (Fin.mk_le_mk.mpr (Nat.zero_le _)))
              (modeSingularValue_nonneg S p α₂)
        _ ≤ modeSingularValue S p α₁ *
              modeSingularValue R_core p ⟨m p - 1, Nat.sub_lt (hm p) zero_lt_one⟩ :=
            hpair α₁.1 α₂.1 α₂.2 hαlt
        _ ≤ modeSingularValue S p α₁ * modeSingularValue R_core p γ₁ :=
            mul_le_mul_of_nonneg_left (hR p (Fin.mk_le_mk.mpr (by have := γ₁.isLt; omega)))
              (modeSingularValue_nonneg S p α₁)
/-- Well-conditioned sufficiency for unpermuted HOSVD preservation under `finTuckerKronecker`. -/
theorem isHOSVD_finTuckerKronecker_of_wellConditioned {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ}
    {D₁ : Matrix.TuckerDecomp k n₁ m₁ ℝ} {D₂ : Matrix.TuckerDecomp k n₂ m₂ ℝ}
    (h₁ : IsHOSVD D₁) (h₂ : IsHOSVD D₂) (hm₂ : ∀ p : Fin k, 0 < m₂ p)
    (hcond : ∀ (p : Fin k) (i : ℕ) (hi : i + 1 < m₁ p),
      modeSingularValue D₁.core p ⟨i + 1, hi⟩ * modeSingularValue D₂.core p ⟨0, hm₂ p⟩ ≤
        modeSingularValue D₁.core p ⟨i, Nat.lt_of_succ_lt hi⟩ *
          modeSingularValue D₂.core p ⟨m₂ p - 1, Nat.sub_lt (hm₂ p) zero_lt_one⟩) :
    IsHOSVD (finTuckerKronecker D₁ D₂) := by
  rw [isHOSVD_iff, finTuckerKronecker_core]
  exact ⟨isOrthogonal_finTuckerKronecker h₁.1 h₂.1, h₁.2.1.finTensorKronecker h₂.2.1,
    (isModeOrdered_finTensorKronecker_iff h₂.2.2 hm₂).mpr hcond⟩
/-- Pairwise-index well-conditioned sufficiency for unpermuted HOSVD preservation. -/
theorem isHOSVD_finTuckerKronecker_of_pairwise_wellConditioned {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ}
    {D₁ : Matrix.TuckerDecomp k n₁ m₁ ℝ} {D₂ : Matrix.TuckerDecomp k n₂ m₂ ℝ}
    (h₁ : IsHOSVD D₁) (h₂ : IsHOSVD D₂) (hm₂ : ∀ p : Fin k, 0 < m₂ p)
    (hcond : ∀ (p : Fin k) (i₁ i₂ : Fin (m₁ p)), i₁ < i₂ →
      modeSingularValue D₁.core p i₂ * modeSingularValue D₂.core p ⟨0, hm₂ p⟩ ≤
        modeSingularValue D₁.core p i₁ *
          modeSingularValue D₂.core p ⟨m₂ p - 1, Nat.sub_lt (hm₂ p) zero_lt_one⟩) :
    IsHOSVD (finTuckerKronecker D₁ D₂) :=
  isHOSVD_finTuckerKronecker_of_wellConditioned h₁ h₂ hm₂ fun p i hi ↦
    hcond p ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
/-- Whenever `S` has strictly decreasing adjacent $p$-mode singular values at `i` and `R_core` is
mode-ordered with positive leading $p$-mode singular value, the index-swapped inequality fails. -/
theorem not_wellConditioned_swapped_ineq_of_strictAnti {k : ℕ} {n m : Fin k → ℕ}
    {S : ((p : Fin k) → Fin (n p)) → ℝ} {R_core : ((p : Fin k) → Fin (m p)) → ℝ}
    (hR : IsModeOrdered R_core) {p : Fin k} (hm : 0 < m p) {i : ℕ} (hi : i + 1 < n p)
    (hstrict : modeSingularValue S p ⟨i + 1, hi⟩ < modeSingularValue S p ⟨i, Nat.lt_of_succ_lt hi⟩)
    (hR0 : 0 < modeSingularValue R_core p ⟨0, hm⟩) :
    ¬ (modeSingularValue S p ⟨i, Nat.lt_of_succ_lt hi⟩ * modeSingularValue R_core p ⟨0, hm⟩ ≤
        modeSingularValue S p ⟨i + 1, hi⟩ *
          modeSingularValue R_core p ⟨m p - 1, Nat.sub_lt hm zero_lt_one⟩) := by
  have hR_le := hR p (Fin.mk_le_mk.mpr (Nat.zero_le (m p - 1)) :
    (⟨0, hm⟩ : Fin (m p)) ≤ ⟨m p - 1, Nat.sub_lt hm zero_lt_one⟩)
  exact not_le_of_gt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hR_le (modeSingularValue_nonneg S p _))
    (mul_lt_mul_of_pos_right hstrict hR0))
private def diagCore2 (a b : ℝ) : ((_ : Fin 2) → Fin 2) → ℝ :=
  fun idx ↦ if idx 0 = idx 1 then (if idx 0 = 0 then a else b) else 0
private theorem isHOSVDCore_diagCore2 {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    IsAllOrthogonal (diagCore2 a b) ∧ IsModeOrdered (diagCore2 a b) ∧
      ∀ p : Fin 2, modeSingularValue (diagCore2 a b) p 0 = a ∧
        modeSingularValue (diagCore2 a b) p 1 = b := by
  have ha : 0 ≤ a := hb.trans hab
  have heq_rem : ∀ (p : Fin 2) (r₁ r₂ : {q : Fin 2 // q ≠ p}), r₁ = r₂ := by decide
  have hinner : ∀ (p : Fin 2) (α β : Fin 2),
      Matrix.frobeniusInner (subtensor (diagCore2 a b) p α) (subtensor (diagCore2 a b) p β) =
        if α = β then (if α = 0 then a ^ 2 else b ^ 2) else 0 := by
    intro p α β
    let q₀ : {q : Fin 2 // q ≠ p} :=
      if h : p = 0 then ⟨1, fun h1 ↦ absurd (h1.trans h) (by decide)⟩ else ⟨0, fun h0 ↦ h h0.symm⟩
    let e : Fin 2 ≃ ((q : {q : Fin 2 // q ≠ p}) → Fin 2) :=
      { toFun := fun x _ ↦ x, invFun := fun rem ↦ rem q₀, left_inv := fun _ ↦ rfl
        right_inv := fun rem ↦ funext fun r ↦ congr_arg rem (heq_rem p q₀ r) }
    rw [Matrix.frobeniusInner_def, ← e.sum_comp, Fin.sum_univ_two]
    fin_cases p <;> fin_cases α <;> fin_cases β <;>
      simp [subtensor_apply, diagCore2, e, Equiv.piSplitAt] <;> ring
  have hsv : ∀ p : Fin 2, modeSingularValue (diagCore2 a b) p 0 = a ∧
      modeSingularValue (diagCore2 a b) p 1 = b := fun p ↦
    ⟨by rw [modeSingularValue_def, Matrix.frobeniusNorm_def, hinner p 0 0]; simp [Real.sqrt_sq ha],
     by rw [modeSingularValue_def, Matrix.frobeniusNorm_def, hinner p 1 1]; simp [Real.sqrt_sq hb]⟩
  refine ⟨fun p α β hne ↦ by rw [areOrthogonalTensors_iff, hinner p α β]; simp [hne],
    fun p α β hle ↦ ?_, hsv⟩
  obtain ⟨h0, h1⟩ := hsv p; fin_cases α <;> fin_cases β <;> simp_all
/-- Concrete $2 \times 2$ HOSVD witness where `finTuckerKronecker D₁ D₂` is already a valid
unpermuted HOSVD ($\mathsf{S} = \mathrm{diag}(3, 2)$, $\mathsf{R} = \mathrm{diag}(10, 9)$), yet
the index-swapped inequality fails. -/
theorem exists_isHOSVD_finTuckerKronecker_not_swapped_ineq :
    ∃ (D₁ D₂ : Matrix.TuckerDecomp 2 (fun _ ↦ 2) (fun _ ↦ 2) ℝ),
      IsHOSVD D₁ ∧ IsHOSVD D₂ ∧ IsHOSVD (finTuckerKronecker D₁ D₂) ∧
        ¬ (modeSingularValue D₁.core 0 0 * modeSingularValue D₂.core 0 0 ≤
            modeSingularValue D₁.core 0 1 * modeSingularValue D₂.core 0 1) := by
  have ⟨hS0, hS1, hS⟩ := isHOSVDCore_diagCore2 (a := 3) (b := 2) (by positivity) (by norm_num)
  have ⟨hR0, hR1, hR⟩ := isHOSVDCore_diagCore2 (a := 10) (b := 9) (by positivity) (by norm_num)
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; simp
  let D₁ : Matrix.TuckerDecomp 2 (fun _ ↦ 2) (fun _ ↦ 2) ℝ := ⟨diagCore2 3 2, fun _ ↦ 1⟩
  let D₂ : Matrix.TuckerDecomp 2 (fun _ ↦ 2) (fun _ ↦ 2) ℝ := ⟨diagCore2 10 9, fun _ ↦ 1⟩
  have hD₁ : IsHOSVD D₁ := ⟨fun _ ↦ h1, hS0, hS1⟩
  have hD₂ : IsHOSVD D₂ := ⟨fun _ ↦ h1, hR0, hR1⟩
  have hprod : IsHOSVD (finTuckerKronecker D₁ D₂) := by
    refine isHOSVD_finTuckerKronecker_of_wellConditioned hD₁ hD₂ (fun _ ↦ by decide) fun p i hi ↦ ?_
    obtain rfl : i = 0 := by omega
    change modeSingularValue (diagCore2 3 2) p 1 * modeSingularValue (diagCore2 10 9) p 0 ≤
      modeSingularValue (diagCore2 3 2) p 0 * modeSingularValue (diagCore2 10 9) p 1
    rw [(hS p).2, (hR p).1, (hS p).1, (hR p).2]; norm_num
  refine ⟨D₁, D₂, hD₁, hD₂, hprod, not_wellConditioned_swapped_ineq_of_strictAnti hR1
    (p := 0) (by decide) (i := 0) (by decide) ?_ ?_⟩
  · change modeSingularValue (diagCore2 3 2) 0 1 < modeSingularValue (diagCore2 3 2) 0 0
    rw [(hS 0).2, (hS 0).1]; norm_num
  · change 0 < modeSingularValue (diagCore2 10 9) 0 0; rw [(hR 0).1]; norm_num
/-- Explicit $2 \times 2$ counterexample showing that for ill-conditioned HOSVD cores
($\mathsf{S} = \mathrm{diag}(2, 1)$ and $\mathsf{R} = \mathrm{diag}(10, 1)$), unpermuted
`finTensorKronecker S R_core` fails `IsModeOrdered`. -/
theorem not_isModeOrdered_finTensorKronecker_illConditioned :
    ∃ (S R_core : ((_ : Fin 2) → Fin 2) → ℝ),
      IsAllOrthogonal S ∧ IsModeOrdered S ∧ IsAllOrthogonal R_core ∧ IsModeOrdered R_core ∧
        ¬ IsModeOrdered (finTensorKronecker S R_core) := by
  have ⟨hS0, hS1, hS⟩ := isHOSVDCore_diagCore2 (a := 2) (b := 1) (by norm_num) (by norm_num)
  have ⟨hR0, hR1, hR⟩ := isHOSVDCore_diagCore2 (a := 10) (b := 1) (by norm_num) (by norm_num)
  refine ⟨diagCore2 2 1, diagCore2 10 1, hS0, hS1, hR0, hR1, fun hord ↦ ?_⟩
  have hb := (isModeOrdered_finTensorKronecker_iff hR1 fun _ ↦ by decide).mp hord 0 0 (by decide)
  change modeSingularValue (diagCore2 2 1) 0 1 * modeSingularValue (diagCore2 10 1) 0 0 ≤
    modeSingularValue (diagCore2 2 1) 0 0 * modeSingularValue (diagCore2 10 1) 0 1 at hb
  rw [(hS 0).2, (hR 0).1, (hS 0).1, (hR 0).2] at hb; norm_num at hb

/-- Mode-$p$ singular values of `permuteCore S σ` equal those of `S` reindexed by `σ p`. -/
@[simp] theorem modeSingularValue_permuteCore {k : ℕ} {m : Fin k → ℕ}
    (S : ((p : Fin k) → Fin (m p)) → ℝ) (σ : (p : Fin k) → Equiv.Perm (Fin (m p)))
    (p : Fin k) (α : Fin (m p)) :
    modeSingularValue (permuteCore S σ) p α = modeSingularValue S p (σ p α) := by
  simp only [modeSingularValue_def, Matrix.frobeniusNorm_def, frobeniusInner_subtensor_permuteCore]
/-- All-orthogonality is preserved under arbitrary modewise permutations. -/
theorem IsAllOrthogonal.permuteCore {k : ℕ} {m : Fin k → ℕ}
    {S : ((p : Fin k) → Fin (m p)) → ℝ} (hS : IsAllOrthogonal S)
    (σ : (p : Fin k) → Equiv.Perm (Fin (m p))) :
    IsAllOrthogonal (Papers.arxiv_2305_03875.permuteCore S σ) := fun p α β hne ↦ by
  rw [areOrthogonalTensors_iff, frobeniusInner_subtensor_permuteCore]
  exact (areOrthogonalTensors_iff _ _).mp (hS p (σ p α) (σ p β) ((σ p).injective.ne hne))
/-- Core slice count `coreSliceRank` is invariant under `permuteCore`. -/
@[simp] theorem coreSliceRank_permuteCore {k : ℕ} {m : Fin k → ℕ}
    (S : ((p : Fin k) → Fin (m p)) → ℝ) (σ : (p : Fin k) → Equiv.Perm (Fin (m p))) (p : Fin k) :
    coreSliceRank (permuteCore S σ) p = coreSliceRank S p := by
  rw [coreSliceRank_def, coreSliceRank_def, ← Set.ncard_image_of_injective _ (σ p).injective]
  congr 1; ext β; simp only [Set.mem_image, Set.mem_ofPred_eq, modeSingularValue_permuteCore]
  exact ⟨by rintro ⟨α, hα, rfl⟩; exact hα, fun hβ ↦ ⟨(σ p).symm β, by simpa using hβ, by simp⟩⟩
/-- Mode-$p$ unfolding rank `modeRank` is invariant under `permuteCore`. -/
@[simp] theorem modeRank_permuteCore {k : ℕ} {m : Fin k → ℕ}
    (S : ((p : Fin k) → Fin (m p)) → ℝ) (σ : (p : Fin k) → Equiv.Perm (Fin (m p))) (p : Fin k) :
    modeRank (permuteCore S σ) p = modeRank S p := by
  let ec := Equiv.piCongrRight fun q : {q : Fin k // q ≠ p} ↦ σ q.1
  have hunf : Matrix.modeUnfold p (permuteCore S σ) =
      (Matrix.modeUnfold p S).submatrix (σ p) ec := by
    ext α rem
    simp only [Matrix.modeUnfold_apply, permuteCore_apply, Matrix.submatrix_apply, ec,
      Equiv.piCongrRight_apply]
    congr 1; funext j; by_cases hj : j = p
    · subst hj; simp
    · simp [hj]
  rw [modeRank_def, modeRank_def, hunf, Matrix.rank_submatrix]
/-- Multilinear rank is invariant under `permuteCore`. -/
@[simp] theorem multilinearRank_permuteCore {k : ℕ} {m : Fin k → ℕ}
    (S : ((p : Fin k) → Fin (m p)) → ℝ) (σ : (p : Fin k) → Equiv.Perm (Fin (m p))) :
    multilinearRank (permuteCore S σ) = multilinearRank S := by
  rw [multilinearRank_def, multilinearRank_def]; congr 1; funext p; exact modeRank_permuteCore S σ p
/-- Mode-$p$ permutation sorting `finTensorKronecker S R_core` singular values nonincreasingly. -/
noncomputable def hosvdModePerm {k : ℕ} {m₁ m₂ : Fin k → ℕ}
    (S : ((p : Fin k) → Fin (m₁ p)) → ℝ) (R_core : ((p : Fin k) → Fin (m₂ p)) → ℝ)
    (p : Fin k) : Equiv.Perm (Fin (m₁ p * m₂ p)) :=
  Tuple.sort fun α ↦ OrderDual.toDual (modeSingularValue (finTensorKronecker S R_core) p α)
/-- Modewise-sorted HOSVD Kronecker construction via `hosvdModePerm`. -/
noncomputable def hosvdKronecker {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ}
    (D₁ : Matrix.TuckerDecomp k n₁ m₁ ℝ) (D₂ : Matrix.TuckerDecomp k n₂ m₂ ℝ) :
    Matrix.TuckerDecomp k (fun p ↦ n₁ p * n₂ p) (fun p ↦ m₁ p * m₂ p) ℝ :=
  permuteTuckerCoreAndFactors (finTuckerKronecker D₁ D₂) (hosvdModePerm D₁.core D₂.core)
/-- `hosvdKronecker D₁ D₂` evaluates to `finTensorKronecker D₁.eval D₂.eval`. -/
@[simp] theorem hosvdKronecker_eval {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ}
    (D₁ : Matrix.TuckerDecomp k n₁ m₁ ℝ) (D₂ : Matrix.TuckerDecomp k n₂ m₂ ℝ) :
    (hosvdKronecker D₁ D₂).eval = finTensorKronecker D₁.eval D₂.eval := by
  rw [hosvdKronecker, permuteTuckerCoreAndFactors_eval, finTuckerKronecker_eval]
/-- Given HOSVDs `D₁` and `D₂`, `hosvdKronecker D₁ D₂` is a valid HOSVD. -/
theorem IsHOSVD.hosvdKronecker {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ}
    {D₁ : Matrix.TuckerDecomp k n₁ m₁ ℝ} {D₂ : Matrix.TuckerDecomp k n₂ m₂ ℝ}
    (h₁ : IsHOSVD D₁) (h₂ : IsHOSVD D₂) :
    IsHOSVD (Papers.arxiv_2305_03875.hosvdKronecker D₁ D₂) := by
  rw [isHOSVD_iff, Papers.arxiv_2305_03875.hosvdKronecker, permuteTuckerCoreAndFactors_core,
    finTuckerKronecker_core]
  refine ⟨isOrthogonal_permuteTuckerCoreAndFactors (isOrthogonal_finTuckerKronecker h₁.1 h₂.1) _,
    (h₁.2.1.finTensorKronecker h₂.2.1).permuteCore _, fun p α β hle ↦ ?_⟩
  rw [modeSingularValue_permuteCore, modeSingularValue_permuteCore, hosvdModePerm]
  exact Tuple.monotone_sort
    (fun γ ↦ OrderDual.toDual (modeSingularValue (finTensorKronecker D₁.core D₂.core) p γ)) hle
/-! ### Multiplicativity of $p$-rank and multilinear-rank bounds -/
/-- Multiplicativity of core nonzero-slice count `coreSliceRank` under `finTensorKronecker`. -/
theorem coreSliceRank_finTensorKronecker {k : ℕ} {n m : Fin k → ℕ}
    (S : ((p : Fin k) → Fin (n p)) → ℝ) (R_core : ((p : Fin k) → Fin (m p)) → ℝ) (p : Fin k) :
    coreSliceRank (finTensorKronecker S R_core) p =
      coreSliceRank S p * coreSliceRank R_core p :=
  ncard_finProdFinEquiv_mul_ne_zero (modeSingularValue S p) (modeSingularValue R_core p)
    (modeSingularValue (finTensorKronecker S R_core) p)
    (modeSingularValue_finTensorKronecker S R_core p)
/-- Core slice count of `(hosvdKronecker D₁ D₂).core` factors multiplicatively. -/
theorem coreSliceRank_hosvdKronecker_core {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ}
    (D₁ : Matrix.TuckerDecomp k n₁ m₁ ℝ) (D₂ : Matrix.TuckerDecomp k n₂ m₂ ℝ) (p : Fin k) :
    coreSliceRank (hosvdKronecker D₁ D₂).core p =
      coreSliceRank D₁.core p * coreSliceRank D₂.core p := by
  rw [hosvdKronecker, permuteTuckerCoreAndFactors_core, coreSliceRank_permuteCore,
    finTuckerKronecker_core, coreSliceRank_finTensorKronecker]
/-- Multiplicativity of $p$-mode unfolding rank `modeRank` under `finTensorKronecker` for arbitrary
real tensors `B` and `C`. -/
theorem modeRank_finTensorKronecker {k : ℕ} {n m : Fin k → ℕ}
    (B : ((p : Fin k) → Fin (n p)) → ℝ) (C : ((p : Fin k) → Fin (m p)) → ℝ) (p : Fin k) :
    modeRank (finTensorKronecker B C) p = modeRank B p * modeRank C p := by
  let er : Fin (n p * m p) ≃ Fin (n p) × Fin (m p) := finProdFinEquiv.symm
  let ec : ((j : {j : Fin k // j ≠ p}) → Fin (n j * m j)) ≃
      (((j : {j : Fin k // j ≠ p}) → Fin (n j)) × ((j : {j : Fin k // j ≠ p}) → Fin (m j))) :=
    { toFun := fun rest ↦ (fun j ↦ (finProdFinEquiv.symm (rest j)).1,
        fun j ↦ (finProdFinEquiv.symm (rest j)).2)
      invFun := fun pair j ↦ finProdFinEquiv (pair.1 j, pair.2 j)
      left_inv := fun rest ↦ funext fun j ↦ finProdFinEquiv.apply_symm_apply (rest j)
      right_inv := fun pair ↦ Prod.ext
        (funext fun j ↦ congr_arg Prod.fst (finProdFinEquiv.symm_apply_apply _))
        (funext fun j ↦ congr_arg Prod.snd (finProdFinEquiv.symm_apply_apply _)) }
  have hunf : Matrix.modeUnfold p (finTensorKronecker B C) =
      (Matrix.modeUnfold p B ⊗ₖ Matrix.modeUnfold p C).submatrix er ec := by
    ext ab rest
    simp only [Matrix.modeUnfold_apply, finTensorKronecker_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, er, ec, Equiv.coe_fn_mk]
    congr 1
    · congr 1; funext j; by_cases hj : j = p
      · subst hj; simp
      · simp [hj]
    · congr 1; funext j; by_cases hj : j = p
      · subst hj; simp
      · simp [hj]
  rw [modeRank_def, modeRank_def, modeRank_def, hunf, Matrix.rank_submatrix, Matrix.rank_kronecker]
/-- Mode-$p$ rank of `(hosvdKronecker D₁ D₂).core` equals `modeRank D₁.core p * modeRank D₂.core p`.
-/
theorem modeRank_hosvdKronecker_core {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ}
    (D₁ : Matrix.TuckerDecomp k n₁ m₁ ℝ) (D₂ : Matrix.TuckerDecomp k n₂ m₂ ℝ) (p : Fin k) :
    modeRank (hosvdKronecker D₁ D₂).core p = modeRank D₁.core p * modeRank D₂.core p := by
  rw [hosvdKronecker, permuteTuckerCoreAndFactors_core, modeRank_permuteCore,
    finTuckerKronecker_core, modeRank_finTensorKronecker]
/-- Submultiplicativity of multilinear rank under `finTensorKronecker` for arbitrary real tensors.
-/
theorem multilinearRank_finTensorKronecker_le {k : ℕ} {n m : Fin k → ℕ}
    (B : ((p : Fin k) → Fin (n p)) → ℝ) (C : ((p : Fin k) → Fin (m p)) → ℝ) :
    multilinearRank (finTensorKronecker B C) ≤ multilinearRank B * multilinearRank C :=
  Finset.sup_le fun p _ ↦ by
    rw [modeRank_finTensorKronecker]
    exact Nat.mul_le_mul (modeRank_le_multilinearRank B p) (modeRank_le_multilinearRank C p)
/-- For $k \ge 1$, the multilinear rank of `finTensorKronecker B C` equals
`multilinearRank B * multilinearRank C` iff some common mode $p_0$ simultaneously maximizes the
$p$-rank of both tensors. -/
theorem multilinearRank_finTensorKronecker_eq_iff {k : ℕ} {n m : Fin k → ℕ} (hk : 1 ≤ k)
    (B : ((p : Fin k) → Fin (n p)) → ℝ) (C : ((p : Fin k) → Fin (m p)) → ℝ) :
    multilinearRank (finTensorKronecker B C) = multilinearRank B * multilinearRank C ↔
      ∃ p₀ : Fin k, modeRank B p₀ = multilinearRank B ∧ modeRank C p₀ = multilinearRank C := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine ⟨fun heq ↦ ?_, fun ⟨p₀, hpB, hpC⟩ ↦ ?_⟩
  · by_cases hB0 : multilinearRank B = 0
    · obtain ⟨p₀, -, hp₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (modeRank C)
      have hle := modeRank_le_multilinearRank B p₀; exact ⟨p₀, by omega, hp₀.symm⟩
    · by_cases hC0 : multilinearRank C = 0
      · obtain ⟨p₀, -, hp₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (modeRank B)
        have hle := modeRank_le_multilinearRank C p₀; exact ⟨p₀, hp₀.symm, by omega⟩
      · obtain ⟨p₀, -, hp₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
          (modeRank (finTensorKronecker B C))
        rw [multilinearRank_def] at heq; rw [heq, modeRank_finTensorKronecker] at hp₀
        have hpos : 0 < modeRank B p₀ * modeRank C p₀ :=
          hp₀ ▸ Nat.mul_pos (Nat.pos_of_ne_zero hB0) (Nat.pos_of_ne_zero hC0)
        have hBle := modeRank_le_multilinearRank B p₀
        have hCle := modeRank_le_multilinearRank C p₀
        have h1 := Nat.pos_of_mul_pos_left hpos; have h2 := Nat.pos_of_mul_pos_right hpos
        exact ⟨p₀, by nlinarith, by nlinarith⟩
  · refine le_antisymm (multilinearRank_finTensorKronecker_le B C) ?_
    rw [← hpB, ← hpC, ← modeRank_finTensorKronecker]
    exact modeRank_le_multilinearRank (finTensorKronecker B C) p₀
private def compPermRemEquiv {k n : ℕ} (σ : Equiv.Perm (Fin k)) (p : Fin k) :
    ((r : {r : Fin k // r ≠ p}) → Fin n) ≃ ((s : {s : Fin k // s ≠ σ.symm p}) → Fin n) where
  toFun rem s := rem ⟨σ s.1, fun h ↦ s.2 (by simpa using congr_arg σ.symm h)⟩
  invFun rem' r := rem' ⟨σ.symm r.1, fun h ↦ r.2 (by simpa using congr_arg σ h)⟩
  left_inv rem := funext fun r ↦ congr_arg rem (Subtype.ext (σ.apply_symm_apply r.1))
  right_inv rem' := funext fun s ↦ congr_arg rem' (Subtype.ext (σ.symm_apply_apply s.1))
private theorem subtensor_comp_perm {k n : ℕ} {R : Type*} (T : Hypermatrix k (Fin n) R)
    (σ : Equiv.Perm (Fin k)) (p : Fin k) (α : Fin n)
    (rem : (r : {r : Fin k // r ≠ p}) → Fin n) :
    subtensor (fun idx ↦ T (idx ∘ σ)) p α rem =
      subtensor T (σ.symm p) α (compPermRemEquiv σ p rem) := by
  simp only [subtensor_apply]; congr 1; funext s
  by_cases hs : s = σ.symm p
  · subst hs; simp [Equiv.piSplitAt]
  · have hσ : σ s ≠ p := fun h ↦ hs (by simpa using congr_arg σ.symm h)
    simp [Equiv.piSplitAt, hs, hσ, compPermRemEquiv]
private theorem frobeniusInner_subtensor_comp_perm {k n : ℕ} (T : Hypermatrix k (Fin n) ℝ)
    (σ : Equiv.Perm (Fin k)) (p : Fin k) (α β : Fin n) :
    Matrix.frobeniusInner (subtensor (fun idx ↦ T (idx ∘ σ)) p α)
        (subtensor (fun idx ↦ T (idx ∘ σ)) p β) =
      Matrix.frobeniusInner (subtensor T (σ.symm p) α) (subtensor T (σ.symm p) β) := by
  simp only [Matrix.frobeniusInner_def, subtensor_comp_perm]
  exact (compPermRemEquiv σ p).sum_comp fun rem ↦
    subtensor T (σ.symm p) α rem * subtensor T (σ.symm p) β rem
private theorem modeSingularValue_comp_perm {k n : ℕ} (T : Hypermatrix k (Fin n) ℝ)
    (σ : Equiv.Perm (Fin k)) (p : Fin k) (α : Fin n) :
    modeSingularValue (fun idx ↦ T (idx ∘ σ)) p α = modeSingularValue T (σ.symm p) α := by
  simp only [modeSingularValue_def, Matrix.frobeniusNorm_def, frobeniusInner_subtensor_comp_perm]
private theorem modeRank_comp_perm {k n : ℕ} (T : Hypermatrix k (Fin n) ℝ)
    (σ : Equiv.Perm (Fin k)) (p : Fin k) :
    modeRank (fun idx ↦ T (idx ∘ σ)) p = modeRank T (σ.symm p) := by
  have hunf : Matrix.modeUnfold p (fun idx ↦ T (idx ∘ σ)) =
      (Matrix.modeUnfold (σ.symm p) T).submatrix (Equiv.refl (Fin n)) (compPermRemEquiv σ p) := by
    ext α rem
    simp only [Matrix.submatrix_apply, Equiv.refl_apply, modeUnfold_apply_eq_subtensor,
      subtensor_comp_perm]
  rw [modeRank_def, modeRank_def, hunf, Matrix.rank_submatrix]
/-- Mode singular values of a supersymmetric tensor are independent of the mode. -/
theorem modeSingularValue_eq_of_isSymmetric {k n : ℕ} {S : Hypermatrix k (Fin n) ℝ}
    (hS : S.IsSymmetric) (p q : Fin k) (α : Fin n) :
    modeSingularValue S p α = modeSingularValue S q α := by
  have hperm : (fun idx ↦ S (idx ∘ Equiv.swap p q)) = S := funext (hS (Equiv.swap p q))
  simpa [hperm] using modeSingularValue_comp_perm S (Equiv.swap p q) p α
/-- Mode-$p$ unfolding ranks of a supersymmetric tensor coincide across all modes. -/
theorem modeRank_eq_of_isSymmetric {k n : ℕ} {B : Hypermatrix k (Fin n) ℝ}
    (hB : B.IsSymmetric) (p q : Fin k) : modeRank B p = modeRank B q := by
  have hperm : (fun idx ↦ B (idx ∘ Equiv.swap p q)) = B := funext (hB (Equiv.swap p q))
  simpa [hperm] using modeRank_comp_perm B (Equiv.swap p q) p
/-- Multilinear rank is strictly multiplicative for supersymmetric tensors. -/
theorem multilinearRank_finTensorKronecker_of_isSymmetric {k n m : ℕ}
    {B : Hypermatrix k (Fin n) ℝ} {C : Hypermatrix k (Fin m) ℝ}
    (hB : B.IsSymmetric) (hC : C.IsSymmetric) :
    multilinearRank (finTensorKronecker B C) = multilinearRank B * multilinearRank C := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [multilinearRank_def]
  · rw [multilinearRank_finTensorKronecker_eq_iff hk]
    exact ⟨⟨0, hk⟩,
      le_antisymm (modeRank_le_multilinearRank B _)
        (Finset.sup_le fun p _ ↦ (modeRank_eq_of_isSymmetric hB p ⟨0, hk⟩).le),
      le_antisymm (modeRank_le_multilinearRank C _)
        (Finset.sup_le fun p _ ↦ (modeRank_eq_of_isSymmetric hC p ⟨0, hk⟩).le)⟩
/-- For every order-$2$ real tensor (matrix), mode-$0$ rank (row rank) equals mode-$1$ rank
(column rank). -/
theorem modeRank_fin_two_eq {n : Fin 2 → ℕ} (B : ((p : Fin 2) → Fin (n p)) → ℝ) :
    modeRank B 0 = modeRank B 1 := by
  let e0 : ((j : {j : Fin 2 // j ≠ 0}) → Fin (n j)) ≃ Fin (n 1) :=
    { toFun := fun f ↦ f ⟨1, by decide⟩
      invFun := fun b ⟨j, hj⟩ ↦ by
        have h1 : (⟨j, hj⟩ : {j : Fin 2 // j ≠ 0}) = ⟨1, by decide⟩ := by
          fin_cases j
          · exact absurd rfl hj
          · rfl
        exact h1 ▸ b
      left_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by
        fin_cases j
        · exact absurd rfl hj
        · rfl
      right_inv := fun _ ↦ rfl }
  let e1 : ((j : {j : Fin 2 // j ≠ 1}) → Fin (n j)) ≃ Fin (n 0) :=
    { toFun := fun f ↦ f ⟨0, by decide⟩
      invFun := fun a ⟨j, hj⟩ ↦ by
        have h0 : (⟨j, hj⟩ : {j : Fin 2 // j ≠ 1}) = ⟨0, by decide⟩ := by
          fin_cases j
          · rfl
          · exact absurd rfl hj
        exact h0 ▸ a
      left_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by
        fin_cases j
        · rfl
        · exact absurd rfl hj
      right_inv := fun _ ↦ rfl }
  have htr : ((Matrix.modeUnfold 0 B).submatrix (Equiv.refl _) e0.symm)ᵀ =
      (Matrix.modeUnfold 1 B).submatrix (Equiv.refl _) e1.symm := by
    ext b a
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Equiv.refl_apply,
      Matrix.modeUnfold_apply]
    congr 1; funext j; fin_cases j <;> rfl
  rw [modeRank_def, modeRank_def, ← Matrix.rank_submatrix (Matrix.modeUnfold 0 B) (Equiv.refl _)
    e0.symm, ← Matrix.rank_transpose, htr, Matrix.rank_submatrix]
/-- At order $k = 2$ (matrices), multilinear rank is always multiplicative under
`finTensorKronecker`. -/
theorem multilinearRank_finTensorKronecker_fin_two_eq {n m : Fin 2 → ℕ}
    (B : ((p : Fin 2) → Fin (n p)) → ℝ) (C : ((p : Fin 2) → Fin (m p)) → ℝ) :
    multilinearRank (finTensorKronecker B C) = multilinearRank B * multilinearRank C := by
  have hsup : ∀ {d : Fin 2 → ℕ} (X : ((p : Fin 2) → Fin (d p)) → ℝ),
      modeRank X 0 = multilinearRank X := fun X ↦
    le_antisymm (modeRank_le_multilinearRank X 0) (Finset.sup_le fun p _ ↦ by
      fin_cases p
      · exact le_rfl
      · exact (modeRank_fin_two_eq X).symm.le)
  exact (multilinearRank_finTensorKronecker_eq_iff (by decide) B C).mpr ⟨0, hsup B, hsup C⟩
private def modeSplitCube3 (idx : Fin 3 → Fin 4) : ℝ :=
  if (idx 1).1 < 2 ∧ (idx 2).1 < 2 ∧ (idx 0).1 = 2 * (idx 1).1 + (idx 2).1 then 1 else 0

private theorem isAllOrthogonal_and_modeRanks_modeSplitCube3 :
    IsAllOrthogonal modeSplitCube3 ∧
      modeRank modeSplitCube3 0 = 4 ∧
      modeRank modeSplitCube3 1 = 2 ∧
      modeRank modeSplitCube3 2 = 2 := by
  have horth : IsAllOrthogonal modeSplitCube3 := by
    intro p α β hne; rw [areOrthogonalTensors_iff, Matrix.frobeniusInner_def]
    refine Finset.sum_eq_zero fun rem _ ↦ ?_; by_contra hmul
    rcases mul_ne_zero_iff.mp hmul with ⟨h1, h2⟩
    simp only [subtensor_apply, modeSplitCube3, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h1 h2
    apply hne; apply Fin.ext; fin_cases p
    · simpa [Equiv.piSplitAt] using h1.2.2.trans h2.2.2.symm
    · have ha := h1.2.2; have hb := h2.2.2; simp only [Equiv.piSplitAt] at ha hb
      change (rem ⟨0, by decide⟩).1 = 2 * α.1 + (rem ⟨2, by decide⟩).1 at ha
      change (rem ⟨0, by decide⟩).1 = 2 * β.1 + (rem ⟨2, by decide⟩).1 at hb; omega
    · have ha := h1.2.2; have hb := h2.2.2; simp only [Equiv.piSplitAt] at ha hb
      change (rem ⟨0, by decide⟩).1 = 2 * (rem ⟨1, by decide⟩).1 + α.1 at ha
      change (rem ⟨0, by decide⟩).1 = 2 * (rem ⟨1, by decide⟩).1 + β.1 at hb; omega
  have hr0 : coreSliceRank modeSplitCube3 0 = 4 := by
    have hall : {α : Fin 4 | modeSingularValue modeSplitCube3 0 α ≠ 0} = Set.univ := by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ne_eq,
        modeSingularValue_eq_zero_iff]
      intro hzero
      let rem : (j : {j : Fin 3 // j ≠ 0}) → Fin 4 := fun j ↦
        if j.1 = 1 then ⟨α.1 / 2, by omega⟩ else ⟨α.1 % 2, by omega⟩
      have hval := congr_fun hzero rem
      rw [subtensor_apply, Pi.zero_apply] at hval; dsimp only [modeSplitCube3] at hval
      have h0 : ((Equiv.piSplitAt (0 : Fin 3) (fun _ ↦ Fin 4)).symm (α, rem) 0).1 = α.1 := by
        simp [Equiv.piSplitAt]
      have h1 : ((Equiv.piSplitAt (0 : Fin 3) (fun _ ↦ Fin 4)).symm (α, rem) 1).1 = α.1 / 2 := by
        simp [Equiv.piSplitAt, rem]
      have h2 : ((Equiv.piSplitAt (0 : Fin 3) (fun _ ↦ Fin 4)).symm (α, rem) 2).1 = α.1 % 2 := by
        simp [Equiv.piSplitAt, rem]
      rw [h0, h1, h2] at hval; split_ifs at hval with hcond
      · exact one_ne_zero hval
      · exact hcond ⟨by omega, by omega, by omega⟩
    rw [coreSliceRank_def, hall, Set.ncard_univ]; simp
  have hr1 : coreSliceRank modeSplitCube3 1 = 2 := by
    have hset : {α : Fin 4 | modeSingularValue modeSplitCube3 1 α ≠ 0} = {0, 1} := by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq,
        modeSingularValue_eq_zero_iff]
      refine ⟨fun hne ↦ by
          by_contra hge; have hlt : ¬ α.1 < 2 := by fin_cases α <;> simp_all
          exact hne (funext fun r ↦ by
            simp [subtensor_apply, modeSplitCube3, Equiv.piSplitAt, hlt]),
        fun hmem hzero ↦ ?_⟩
      have hlt : α.1 < 2 := by rcases hmem with rfl | rfl <;> decide
      let rem : (j : {j : Fin 3 // j ≠ 1}) → Fin 4 := fun j ↦
        if j.1 = 0 then ⟨2 * α.1, by omega⟩ else 0
      have hval := congr_fun hzero rem
      rw [subtensor_apply, Pi.zero_apply] at hval; dsimp only [modeSplitCube3] at hval
      have h0 : ((Equiv.piSplitAt (1 : Fin 3) (fun _ ↦ Fin 4)).symm (α, rem) 0).1 = 2 * α.1 := by
        simp [Equiv.piSplitAt, rem]
      have h1 : ((Equiv.piSplitAt (1 : Fin 3) (fun _ ↦ Fin 4)).symm (α, rem) 1).1 = α.1 := by
        simp [Equiv.piSplitAt]
      have h2 : ((Equiv.piSplitAt (1 : Fin 3) (fun _ ↦ Fin 4)).symm (α, rem) 2).1 = 0 := by
        simp [Equiv.piSplitAt, rem]
      rw [h0, h1, h2] at hval; split_ifs at hval with hcond
      · exact one_ne_zero hval
      · exact hcond ⟨hlt, by decide, by omega⟩
    rw [coreSliceRank_def, hset, Set.ncard_pair (by decide)]
  have hr2 : coreSliceRank modeSplitCube3 2 = 2 := by
    have hset : {α : Fin 4 | modeSingularValue modeSplitCube3 2 α ≠ 0} = {0, 1} := by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq,
        modeSingularValue_eq_zero_iff]
      refine ⟨fun hne ↦ by
          by_contra hge; have hlt : ¬ α.1 < 2 := by fin_cases α <;> simp_all
          exact hne (funext fun r ↦ by
            simp [subtensor_apply, modeSplitCube3, Equiv.piSplitAt, hlt]),
        fun hmem hzero ↦ ?_⟩
      have hlt : α.1 < 2 := by rcases hmem with rfl | rfl <;> decide
      let rem : (j : {j : Fin 3 // j ≠ 2}) → Fin 4 := fun j ↦
        if j.1 = 0 then ⟨α.1, by omega⟩ else 0
      have hval := congr_fun hzero rem
      rw [subtensor_apply, Pi.zero_apply] at hval; dsimp only [modeSplitCube3] at hval
      have h0 : ((Equiv.piSplitAt (2 : Fin 3) (fun _ ↦ Fin 4)).symm (α, rem) 0).1 = α.1 := by
        simp [Equiv.piSplitAt, rem]
      have h1 : ((Equiv.piSplitAt (2 : Fin 3) (fun _ ↦ Fin 4)).symm (α, rem) 1).1 = 0 := by
        simp [Equiv.piSplitAt, rem]
      have h2 : ((Equiv.piSplitAt (2 : Fin 3) (fun _ ↦ Fin 4)).symm (α, rem) 2).1 = α.1 := by
        simp [Equiv.piSplitAt]
      rw [h0, h1, h2] at hval; split_ifs at hval with hcond
      · exact one_ne_zero hval
      · exact hcond ⟨by decide, hlt, by omega⟩
    rw [coreSliceRank_def, hset, Set.ncard_pair (by decide)]
  exact ⟨horth, (horth.modeRank_eq_coreSliceRank 0).trans hr0,
    (horth.modeRank_eq_coreSliceRank 1).trans hr1, (horth.modeRank_eq_coreSliceRank 2).trans hr2⟩
/-- Concrete $k = 3$ witness on `Hypermatrix 3 (Fin 4) ℝ` showing strict submultiplicativity of
multilinear rank under `finTensorKronecker`: `B` has $p$-ranks `(4, 2, 2)`
(`multilinearRank B = 4`), `C` has $p$-ranks `(2, 2, 4)` (`multilinearRank C = 4`), and
`finTensorKronecker B C` has $p$-ranks `(8, 4, 8)`, so
`multilinearRank (finTensorKronecker B C) = 8 < 16 = 4 * 4`. -/
theorem exists_multilinearRank_finTensorKronecker_lt_fin_three :
    ∃ B C : Hypermatrix 3 (Fin 4) ℝ,
      IsAllOrthogonal B ∧ IsAllOrthogonal C ∧
      multilinearRank B = 4 ∧ multilinearRank C = 4 ∧
      multilinearRank (finTensorKronecker B C) = 8 ∧
      multilinearRank (finTensorKronecker B C) < multilinearRank B * multilinearRank C := by
  obtain ⟨hB_orth, hB0, hB1, hB2⟩ := isAllOrthogonal_and_modeRanks_modeSplitCube3
  let B : Hypermatrix 3 (Fin 4) ℝ := modeSplitCube3
  let C : Hypermatrix 3 (Fin 4) ℝ := fun idx ↦ modeSplitCube3 (idx ∘ Equiv.swap 0 2)
  have hC_orth : IsAllOrthogonal C := fun p α β hne ↦ by
    rw [areOrthogonalTensors_iff, frobeniusInner_subtensor_comp_perm]
    exact (areOrthogonalTensors_iff _ _).mp (hB_orth _ α β hne)
  have hC0 : modeRank C 0 = 2 := (modeRank_comp_perm modeSplitCube3 (Equiv.swap 0 2) 0).trans hB2
  have hC1 : modeRank C 1 = 2 := (modeRank_comp_perm modeSplitCube3 (Equiv.swap 0 2) 1).trans hB1
  have hC2 : modeRank C 2 = 4 := (modeRank_comp_perm modeSplitCube3 (Equiv.swap 0 2) 2).trans hB0
  have hmB : multilinearRank B = 4 := le_antisymm
    (Finset.sup_le fun p _ ↦ by fin_cases p <;> simp [B, hB0, hB1, hB2])
    (hB0.symm.trans_le (modeRank_le_multilinearRank B 0))
  have hmC : multilinearRank C = 4 := le_antisymm
    (Finset.sup_le fun p _ ↦ by fin_cases p <;> simp [hC0, hC1, hC2])
    (hC2.symm.trans_le (modeRank_le_multilinearRank C 2))
  have hmBC : multilinearRank (finTensorKronecker B C) = 8 := by
    refine le_antisymm (Finset.sup_le fun p _ ↦ ?_) ?_
    · rw [modeRank_finTensorKronecker]; fin_cases p <;> simp [B, hB0, hB1, hB2, hC0, hC1, hC2]
    · have hp0 : modeRank (finTensorKronecker B C) 0 = 8 := by
        rw [modeRank_finTensorKronecker, hB0, hC0]
      exact hp0.symm.trans_le (modeRank_le_multilinearRank (finTensorKronecker B C) 0)
  exact ⟨B, C, hB_orth, hC_orth, hmB, hmC, hmBC, by rw [hmB, hmC, hmBC]; decide⟩
end Papers.arxiv_2305_03875
