module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Idema, C. Vuik, "A comparison of Krylov
   methods for Shifted Skew-Symmetric Systems", arXiv:2304.04092,
   https://arxiv.org/abs/2304.04092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Papers.arxiv_2304_04092.GCR

/-!
# Huang--Wathen--Li (HWL) Method and Exact-Arithmetic CGNR Equivalence

This module formalizes the Huang--Wathen--Li (HWL) iterative method for skew-symmetric systems
and the CGNR (Conjugate Gradient on the Normal Equations) algorithm, proving their exact-arithmetic
iterate equivalence for arbitrary skew-symmetric matrices and coincidence with CG on the normal
equations `(Sᵀ * S) x = Sᵀ b` when invertible.

## Main declarations

- `posDef_transpose_mul_self_of_isUnit`: positive definiteness of `Aᵀ * A` for invertible `A`.
- `HwlIterate`, `hwlAlphaFrom`, `hwlStep`, `hwlSeq`, `hwlAlpha`, `hwlBeta`: HWL algorithm.
- `CgnrIterate`, `cgnrAlphaFrom`, `cgnrStep`, `cgnrSeq`, `cgnrAlpha`, `cgnrBeta`: CGNR algorithm.
- `cgnrSeq_r_eq_sub`, `cgnrSeq_z_eq`, `cgnrSeq_inner_z_eq_zero`,
  `cgnrSeq_z_inner_krylovSubspace_eq_zero`, `cgnrSeq_x_eq_cgIterate`: CGNR orthogonality and
  coincidence with normal-equation CG.
- `hwlSeq_eq_cgnrSeq_of_isSkewSymm`, `hwlSeq_x_eq_cgnrSeq_x`, `hwlSeq_x_eq_cgIterate`: exact
  equivalence between HWL and CGNR on all skew-symmetric systems and with CG when invertible.
- `witness_hwl_cgnr_finTwoJ`, `witness_hwl_cgnr_singular_finThree`: `Fin 2` invertible and
  `Fin 3` singular non-vacuity witnesses.

## Source correspondence

Corresponds to `mrs3paper.tex` (`arXiv:2304.04092`):
- Section 2.1 and Section 2.5, Algorithm `\label{algo:hwl}` and
  exact-arithmetic CGNR equivalence.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2304_04092

section Helpers

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma inv_toEuclideanLin_apply {A : Matrix I I ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ I) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧ A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul A hdet, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply]⟩

private lemma inner_toEuclideanLin_transpose {A : Matrix I I ℝ} (u v : EuclideanSpace ℝ I) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma map_krylovSubspace_le_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Module.End ℝ E) (v : E) (k : ℕ) :
    (f.krylovSubspace v k).map f ≤ f.krylovSubspace v (k + 1) := by
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  change f ((f ^ j) v) ∈ f.krylovSubspace v (k + 1)
  rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
  exact f.pow_apply_mem_krylovSubspace v (Nat.succ_lt_succ hj)

private lemma krylovSubspace_succ_eq_sup_map {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Module.End ℝ E) (v : E) (k : ℕ) :
    f.krylovSubspace v (k + 1) = (ℝ ∙ v) ⊔ (f.krylovSubspace v k).map f := by
  refine le_antisymm ?_ (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (f.mem_krylovSubspace_self (Nat.succ_pos k))) (map_krylovSubspace_le_succ f v k))
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨_ | j, hj, rfl⟩
  · exact Submodule.mem_sup_left (by simp [Submodule.mem_span_singleton_self])
  · refine Submodule.mem_sup_right ⟨(f ^ j) v,
      f.pow_apply_mem_krylovSubspace v (Nat.lt_of_succ_lt_succ hj), ?_⟩
    change f ((f ^ j) v) = (f ^ (j + 1)) v
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]

end Helpers

/-! ### 1. Huang--Wathen--Li (HWL) and Exact-Arithmetic CGNR Equivalence -/

section HWL

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma toEuclideanLin_mul_same (A B : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

/-- For an invertible matrix `A : Matrix I I ℝ`, the normal-equations matrix `Aᵀ * A` is
symmetric positive definite (`(Aᵀ * A).PosDef`). -/
theorem posDef_transpose_mul_self_of_isUnit {A : Matrix I I ℝ} (hA : IsUnit A) :
    (Aᵀ * A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · have hAx : A *ᵥ x ≠ 0 := fun h0 ↦ by
      have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
      have hx0 : x = A⁻¹ *ᵥ (A *ᵥ x) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at hx0
      exact hx hx0
    have hdot : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [star_trivial, hdot]
    by_contra hle
    push Not at hle
    have hsum0 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _] at hsum0
    exact hAx (funext fun i ↦ mul_self_eq_zero.mp (hsum0 i (Finset.mem_univ i)))

/-- Iterate produced at step `j` of the Huang--Wathen--Li (HWL) method. -/
@[ext]
structure HwlIterate (I : Type*) where
  /-- Current approximate solution `x_j`. -/
  x : EuclideanSpace ℝ I
  /-- Current residual `r_j = b - S x_j`. -/
  r : EuclideanSpace ℝ I
  /-- Current search direction `p_j`. -/
  p : EuclideanSpace ℝ I

/-- Step-size `α_j = ⟪r_j, S p_j⟫ / ⟪S p_j, S p_j⟫` in HWL. -/
def hwlAlphaFrom (S : Matrix I I ℝ) (st : HwlIterate I) : ℝ :=
  let Sp := S.toEuclideanLin st.p
  let d := ⟪Sp, Sp⟫_ℝ
  if d = 0 then 0 else ⟪st.r, Sp⟫_ℝ / d

/-- Single step of HWL. -/
def hwlStep (S : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (st : HwlIterate I) :
    HwlIterate I :=
  let α := hwlAlphaFrom S st
  let xNext := st.x + α • st.p
  let rNext := b - S.toEuclideanLin xNext
  let Sp := S.toEuclideanLin st.p
  let d := ⟪Sp, Sp⟫_ℝ
  let β := if d = 0 then 0 else ⟪S.toEuclideanLin Sp, S.toEuclideanLin rNext⟫_ℝ / d
  ⟨xNext, rNext, S.toEuclideanLin rNext + β • st.p⟩

/-- The `j`-th iterate of HWL, initialized with `r₀ = b - S x₀` and `p₀ = S r₀`. -/
def hwlSeq (S : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) : ℕ → HwlIterate I
  | 0 => let r₀ := b - S.toEuclideanLin x₀; ⟨x₀, r₀, S.toEuclideanLin r₀⟩
  | j + 1 => hwlStep S b (hwlSeq S b x₀ j)

/-- Step-size `α_j` at step `j` of HWL. -/
def hwlAlpha (S : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  hwlAlphaFrom S (hwlSeq S b x₀ j)

/-- Acceleration coefficient `β_j` at step `j` of HWL. -/
def hwlBeta (S : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  let st := hwlSeq S b x₀ j
  let st' := hwlSeq S b x₀ (j + 1)
  let Sp := S.toEuclideanLin st.p
  let d := ⟪Sp, Sp⟫_ℝ
  if d = 0 then 0 else ⟪S.toEuclideanLin Sp, S.toEuclideanLin st'.r⟫_ℝ / d

theorem hwlSeq_def (S : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    hwlSeq S b x₀ = fun j ↦ match j with
      | 0 => let r₀ := b - S.toEuclideanLin x₀; ⟨x₀, r₀, S.toEuclideanLin r₀⟩
      | j + 1 => hwlStep S b (hwlSeq S b x₀ j) := by
  funext j; cases j <;> rfl

@[simp, grind =]
theorem hwlSeq_zero (S : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    hwlSeq S b x₀ 0 = let r₀ := b - S.toEuclideanLin x₀; ⟨x₀, r₀, S.toEuclideanLin r₀⟩ := by rfl

@[simp, grind =]
theorem hwlSeq_succ (S : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    hwlSeq S b x₀ (j + 1) = hwlStep S b (hwlSeq S b x₀ j) := by rfl

/-- Iterate produced at step `j` of CGNR (Conjugate Gradient on the Normal Equations for
Residual). -/
@[ext]
structure CgnrIterate (I : Type*) where
  /-- Current approximate solution `x_j`. -/
  x : EuclideanSpace ℝ I
  /-- Current residual `r_j = b - A x_j`. -/
  r : EuclideanSpace ℝ I
  /-- Normal-equation residual `z_j = Aᵀ r_j`. -/
  z : EuclideanSpace ℝ I
  /-- Current search direction `p_j`. -/
  p : EuclideanSpace ℝ I

/-- Step-size `α_j = ⟪z_j, z_j⟫ / ⟪A p_j, A p_j⟫` in CGNR. -/
def cgnrAlphaFrom (A : Matrix I I ℝ) (st : CgnrIterate I) : ℝ :=
  let Ap := A.toEuclideanLin st.p
  let d := ⟪Ap, Ap⟫_ℝ
  if d = 0 then 0 else ⟪st.z, st.z⟫_ℝ / d

/-- Single step of CGNR. -/
def cgnrStep (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (st : CgnrIterate I) :
    CgnrIterate I :=
  let α := cgnrAlphaFrom A st
  let xNext := st.x + α • st.p
  let rNext := b - A.toEuclideanLin xNext
  let zNext := Aᵀ.toEuclideanLin rNext
  let zn := ⟪st.z, st.z⟫_ℝ
  let β := if zn = 0 then 0 else ⟪zNext, zNext⟫_ℝ / zn
  ⟨xNext, rNext, zNext, zNext + β • st.p⟩

/-- The `j`-th iterate of CGNR, initialized with `r₀ = b - A x₀` and `p₀ = z₀ = Aᵀ r₀`. -/
def cgnrSeq (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) : ℕ → CgnrIterate I
  | 0 => let r₀ := b - A.toEuclideanLin x₀; let z₀ := Aᵀ.toEuclideanLin r₀; ⟨x₀, r₀, z₀, z₀⟩
  | j + 1 => cgnrStep A b (cgnrSeq A b x₀ j)

/-- Step-size `α_j` at step `j` of CGNR. -/
def cgnrAlpha (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  cgnrAlphaFrom A (cgnrSeq A b x₀ j)

/-- Acceleration coefficient `β_j` at step `j` of CGNR. -/
def cgnrBeta (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  let st := cgnrSeq A b x₀ j
  let st' := cgnrSeq A b x₀ (j + 1)
  let zn := ⟪st.z, st.z⟫_ℝ
  if zn = 0 then 0 else ⟪st'.z, st'.z⟫_ℝ / zn

theorem cgnrSeq_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    cgnrSeq A b x₀ = fun j ↦ match j with
      | 0 => let r₀ := b - A.toEuclideanLin x₀; let z₀ := Aᵀ.toEuclideanLin r₀; ⟨x₀, r₀, z₀, z₀⟩
      | j + 1 => cgnrStep A b (cgnrSeq A b x₀ j) := by
  funext j; cases j <;> rfl

@[simp, grind =]
theorem cgnrSeq_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    cgnrSeq A b x₀ 0 =
      let r₀ := b - A.toEuclideanLin x₀; let z₀ := Aᵀ.toEuclideanLin r₀; ⟨x₀, r₀, z₀, z₀⟩ := by
  rfl

@[simp, grind =]
theorem cgnrSeq_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    cgnrSeq A b x₀ (j + 1) = cgnrStep A b (cgnrSeq A b x₀ j) := by rfl

private def CgnrInv (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (n : ℕ) : Prop :=
  (∀ k ≤ n, (cgnrSeq A b x₀ k).r = b - A.toEuclideanLin (cgnrSeq A b x₀ k).x) ∧
  (∀ k ≤ n, (cgnrSeq A b x₀ k).z = Aᵀ.toEuclideanLin (cgnrSeq A b x₀ k).r) ∧
  (∀ i j, i < j → j ≤ n → ⟪(cgnrSeq A b x₀ j).z, (cgnrSeq A b x₀ i).z⟫_ℝ = 0) ∧
  (∀ i j, i < j → j ≤ n →
    ⟪A.toEuclideanLin (cgnrSeq A b x₀ j).p, A.toEuclideanLin (cgnrSeq A b x₀ i).p⟫_ℝ = 0) ∧
  (∀ k ≤ n, ⟪(cgnrSeq A b x₀ k).z, (cgnrSeq A b x₀ k).p⟫_ℝ =
    ⟪(cgnrSeq A b x₀ k).z, (cgnrSeq A b x₀ k).z⟫_ℝ) ∧
  (∀ k < n, (cgnrSeq A b x₀ k).z = 0 →
    (cgnrSeq A b x₀ (k + 1)).r = (cgnrSeq A b x₀ k).r ∧
      (cgnrSeq A b x₀ (k + 1)).z = 0 ∧ (cgnrSeq A b x₀ (k + 1)).p = 0) ∧
  (∀ k ≤ n, (cgnrSeq A b x₀ k).z ≠ 0 → A.toEuclideanLin (cgnrSeq A b x₀ k).p ≠ 0) ∧
  (∀ k ≤ n, (cgnrSeq A b x₀ k).z = 0 → (cgnrSeq A b x₀ k).p = 0)

private lemma cgnrInv_succ_step {A : Matrix I I ℝ} {b x₀ : EuclideanSpace ℝ I} {n : ℕ}
    (ih : CgnrInv A b x₀ n)
    (h1 : (cgnrSeq A b x₀ (n + 1)).r = b - A.toEuclideanLin (cgnrSeq A b x₀ (n + 1)).x)
    (h2 : (cgnrSeq A b x₀ (n + 1)).z = Aᵀ.toEuclideanLin (cgnrSeq A b x₀ (n + 1)).r)
    (h3 : ∀ i < n + 1, ⟪(cgnrSeq A b x₀ (n + 1)).z, (cgnrSeq A b x₀ i).z⟫_ℝ = 0)
    (h4 : ∀ i < n + 1,
      ⟪A.toEuclideanLin (cgnrSeq A b x₀ (n + 1)).p, A.toEuclideanLin (cgnrSeq A b x₀ i).p⟫_ℝ = 0)
    (h5 : ⟪(cgnrSeq A b x₀ (n + 1)).z, (cgnrSeq A b x₀ (n + 1)).p⟫_ℝ =
      ⟪(cgnrSeq A b x₀ (n + 1)).z, (cgnrSeq A b x₀ (n + 1)).z⟫_ℝ)
    (h6 : (cgnrSeq A b x₀ n).z = 0 →
      (cgnrSeq A b x₀ (n + 1)).r = (cgnrSeq A b x₀ n).r ∧
        (cgnrSeq A b x₀ (n + 1)).z = 0 ∧ (cgnrSeq A b x₀ (n + 1)).p = 0)
    (h7 : (cgnrSeq A b x₀ (n + 1)).z ≠ 0 → A.toEuclideanLin (cgnrSeq A b x₀ (n + 1)).p ≠ 0)
    (h8 : (cgnrSeq A b x₀ (n + 1)).z = 0 → (cgnrSeq A b x₀ (n + 1)).p = 0) :
    CgnrInv A b x₀ (n + 1) := by
  have ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := ih
  refine ⟨fun k hk ↦ (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ h1) (fun h ↦ c1 k (by omega)),
    fun k hk ↦ (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ h2) (fun h ↦ c2 k (by omega)),
    fun i j hij hj ↦ (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ h3 i (h ▸ hij))
      (fun h ↦ c3 i j hij (by omega)),
    fun i j hij hj ↦ (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ h4 i (h ▸ hij))
      (fun h ↦ c4 i j hij (by omega)),
    fun k hk ↦ (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ h5) (fun h ↦ c5 k (by omega)),
    fun k hk hk0 ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hk)).elim
      (fun h ↦ h ▸ h6 (h ▸ hk0)) (fun h ↦ c6 k h hk0),
    fun k hk hk0 ↦ (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ h7 (h ▸ hk0))
      (fun h ↦ c7 k (by omega) hk0),
    fun k hk hk0 ↦ (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ h8 (h ▸ hk0))
      (fun h ↦ c8 k (by omega) hk0)⟩

private theorem cgnrSeq_invariants (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ∀ n : ℕ, CgnrInv A b x₀ n
  | 0 => by
      refine ⟨fun k hk ↦ by cases Nat.eq_zero_of_le_zero hk; rfl,
        fun k hk ↦ by cases Nat.eq_zero_of_le_zero hk; rfl,
        fun _ _ _ _ ↦ by omega, fun _ _ _ _ ↦ by omega,
        fun k hk ↦ by cases Nat.eq_zero_of_le_zero hk; rfl,
        fun _ _ ↦ by omega, fun k hk hne h0 ↦ ?_,
        fun k hk hz0 ↦ by cases Nat.eq_zero_of_le_zero hk; exact hz0⟩
      cases Nat.eq_zero_of_le_zero hk
      have hz0 : ⟪(cgnrSeq A b x₀ 0).z, (cgnrSeq A b x₀ 0).z⟫_ℝ = 0 := by
        change ⟪Aᵀ.toEuclideanLin (cgnrSeq A b x₀ 0).r, (cgnrSeq A b x₀ 0).p⟫_ℝ = 0
        rw [← inner_toEuclideanLin_transpose, h0, inner_zero_right]
      exact hne (inner_self_eq_zero.mp hz0)
  | n + 1 => by
      have ih := cgnrSeq_invariants A b x₀ n
      have ⟨ihr, ihz, ihzz, ihApAp, ihzp, ihzero, ihAp_ne, ihzp0⟩ := ih
      set st := cgnrSeq A b x₀ n
      set st1 := cgnrSeq A b x₀ (n + 1)
      have hx1 : st1.x = st.x + cgnrAlpha A b x₀ n • st.p := rfl
      have hr1 : st1.r = b - A.toEuclideanLin st1.x := rfl
      have hz1 : st1.z = Aᵀ.toEuclideanLin st1.r := rfl
      have hp1 : st1.p = st1.z + cgnrBeta A b x₀ n • st.p := rfl
      have hr1_step : st1.r = st.r - cgnrAlpha A b x₀ n • A.toEuclideanLin st.p := by
        rw [hr1, hx1, map_add, map_smul, ihr n le_rfl]; abel
      have hz1_step : st1.z =
          st.z - cgnrAlpha A b x₀ n • Aᵀ.toEuclideanLin (A.toEuclideanLin st.p) := by
        rw [hz1, hr1_step, map_sub, map_smul, ihz n le_rfl]
      by_cases hzn0 : st.z = 0
      · have hpn0 : st.p = 0 := ihzp0 n le_rfl hzn0
        have hα0 : cgnrAlpha A b x₀ n = 0 := by
          change cgnrAlphaFrom A st = 0
          simp [cgnrAlphaFrom, hzn0]
        have hr1_eq : (cgnrSeq A b x₀ (n + 1)).r = (cgnrSeq A b x₀ n).r := by
          change st1.r = st.r; rw [hr1_step, hα0, zero_smul, sub_zero]
        have hz1_0 : (cgnrSeq A b x₀ (n + 1)).z = 0 := by
          change st1.z = 0; rw [hz1, hr1_eq, ← ihz n le_rfl, hzn0]
        have hβ0 : cgnrBeta A b x₀ n = 0 := by
          change (if ⟪st.z, st.z⟫_ℝ = 0 then 0 else ⟪st1.z, st1.z⟫_ℝ / ⟪st.z, st.z⟫_ℝ) = 0
          simp [hzn0]
        have hp1_0 : (cgnrSeq A b x₀ (n + 1)).p = 0 := by
          change st1.p = 0; rw [hp1, hz1_0, hβ0, zero_smul, add_zero]
        exact cgnrInv_succ_step ih hr1 hz1 (fun _ _ ↦ by rw [hz1_0, inner_zero_left])
          (fun _ _ ↦ by rw [hp1_0, map_zero, inner_zero_left])
          (by rw [hz1_0, inner_zero_left, inner_zero_left]) (fun _ ↦ ⟨hr1_eq, hz1_0, hp1_0⟩)
          (fun h ↦ (h hz1_0).elim) (fun _ ↦ hp1_0)
      · have hz_ne : ∀ k ≤ n, (cgnrSeq A b x₀ k).z ≠ 0 := by
          intro k hk h0
          have hstep : ∀ m, k ≤ m → m ≤ n → (cgnrSeq A b x₀ m).z = 0 := by
            intro m hm1 hm2
            induction m, hm1 using Nat.le_induction with
            | base => exact h0
            | succ t _ iht => exact (ihzero t (by omega) (iht (by omega))).2.1
          exact hzn0 (hstep n hk le_rfl)
        have hAp_all := fun k hk ↦ ihAp_ne k hk (hz_ne k hk)
        have hα_pos : ∀ k ≤ n, 0 < cgnrAlpha A b x₀ k := by
          intro k hk
          have hnum : 0 < ⟪(cgnrSeq A b x₀ k).z, (cgnrSeq A b x₀ k).z⟫_ℝ :=
            real_inner_self_pos.mpr (hz_ne k hk)
          have hden : 0 < ⟪A.toEuclideanLin (cgnrSeq A b x₀ k).p,
              A.toEuclideanLin (cgnrSeq A b x₀ k).p⟫_ℝ :=
            real_inner_self_pos.mpr (hAp_all k hk)
          change 0 < cgnrAlphaFrom A (cgnrSeq A b x₀ k)
          simp only [cgnrAlphaFrom, hden.ne', ↓reduceIte]
          exact div_pos hnum hden
        have hzz_new : ∀ i, i < n + 1 → ⟪st1.z, (cgnrSeq A b x₀ i).z⟫_ℝ = 0 := by
          intro i hi
          rw [hz1_step, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
            ← inner_toEuclideanLin_transpose]
          have hAzi : A.toEuclideanLin (cgnrSeq A b x₀ i).z =
              A.toEuclideanLin (cgnrSeq A b x₀ i).p -
                (if h : i = 0 then 0 else
                  cgnrBeta A b x₀ (i - 1) • A.toEuclideanLin (cgnrSeq A b x₀ (i - 1)).p) := by
            cases i with
            | zero => simp
            | succ m =>
                have hpm : (cgnrSeq A b x₀ (m + 1)).p = (cgnrSeq A b x₀ (m + 1)).z +
                    cgnrBeta A b x₀ m • (cgnrSeq A b x₀ m).p := rfl
                simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
                rw [hpm, map_add, map_smul, add_sub_cancel_right]
          rw [hAzi, inner_sub_right]
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
          · have hprev_orth : ⟪A.toEuclideanLin st.p, if h : n = 0 then 0 else
                cgnrBeta A b x₀ (n - 1) • A.toEuclideanLin (cgnrSeq A b x₀ (n - 1)).p⟫_ℝ = 0 := by
              split_ifs with h0
              · exact inner_zero_right _
              · rw [inner_smul_right, ihApAp (n - 1) n (by omega) le_rfl, mul_zero]
            have hden : ⟪A.toEuclideanLin st.p, A.toEuclideanLin st.p⟫_ℝ ≠ 0 :=
              (real_inner_self_pos.mpr (hAp_all n le_rfl)).ne'
            have hα_eq : cgnrAlpha A b x₀ n =
                ⟪st.z, st.z⟫_ℝ / ⟪A.toEuclideanLin st.p, A.toEuclideanLin st.p⟫_ℝ := by
              change (if ⟪A.toEuclideanLin st.p, A.toEuclideanLin st.p⟫_ℝ = 0 then 0 else
                ⟪st.z, st.z⟫_ℝ / ⟪A.toEuclideanLin st.p, A.toEuclideanLin st.p⟫_ℝ) = _
              split_ifs with h0
              · exact (hden h0).elim
              · rfl
            rw [heq, hprev_orth, sub_zero, hα_eq, div_mul_cancel₀ _ hden, sub_self]
          · have h1 : ⟪A.toEuclideanLin st.p, A.toEuclideanLin (cgnrSeq A b x₀ i).p⟫_ℝ = 0 :=
              ihApAp i n hlt le_rfl
            have h2 : ⟪A.toEuclideanLin st.p, if h : i = 0 then 0 else
                cgnrBeta A b x₀ (i - 1) • A.toEuclideanLin (cgnrSeq A b x₀ (i - 1)).p⟫_ℝ = 0 := by
              split_ifs with h0
              · exact inner_zero_right _
              · rw [inner_smul_right, ihApAp (i - 1) n (by omega) le_rfl, mul_zero]
            rw [ihzz i n hlt le_rfl, h1, h2, sub_zero, mul_zero, sub_zero]
        have hATAp_span : ∀ k < n + 1,
            Aᵀ.toEuclideanLin (A.toEuclideanLin (cgnrSeq A b x₀ k).p) =
              (cgnrAlpha A b x₀ k)⁻¹ • ((cgnrSeq A b x₀ k).z - (cgnrSeq A b x₀ (k + 1)).z) := by
          intro k hk
          have hz_step : (cgnrSeq A b x₀ (k + 1)).z = (cgnrSeq A b x₀ k).z -
              cgnrAlpha A b x₀ k • Aᵀ.toEuclideanLin (A.toEuclideanLin (cgnrSeq A b x₀ k).p) := by
            have hrk : (cgnrSeq A b x₀ (k + 1)).r = (cgnrSeq A b x₀ k).r -
                cgnrAlpha A b x₀ k • A.toEuclideanLin (cgnrSeq A b x₀ k).p := by
              have hrk1 : (cgnrSeq A b x₀ (k + 1)).r =
                  b - A.toEuclideanLin ((cgnrSeq A b x₀ k).x +
                    cgnrAlpha A b x₀ k • (cgnrSeq A b x₀ k).p) := rfl
              rw [hrk1, map_add, map_smul, ihr k (by omega)]; abel
            have hzk1 : (cgnrSeq A b x₀ (k + 1)).z =
                Aᵀ.toEuclideanLin (cgnrSeq A b x₀ (k + 1)).r := rfl
            rw [hzk1, hrk, map_sub, map_smul, ihz k (by omega)]
          have hαk := (hα_pos k (Nat.lt_succ_iff.mp hk)).ne'
          rw [hz_step, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hαk, one_smul]
        have hApAp_new : ∀ i, i < n + 1 →
            ⟪A.toEuclideanLin st1.p, A.toEuclideanLin (cgnrSeq A b x₀ i).p⟫_ℝ = 0 := by
          intro i hi
          have hz1_ATAp : ⟪A.toEuclideanLin st1.z, A.toEuclideanLin (cgnrSeq A b x₀ i).p⟫_ℝ =
              (cgnrAlpha A b x₀ i)⁻¹ *
                (⟪st1.z, (cgnrSeq A b x₀ i).z⟫_ℝ - ⟪st1.z, (cgnrSeq A b x₀ (i + 1)).z⟫_ℝ) := by
            rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm,
              hATAp_span i hi, inner_smul_right, inner_sub_right]
          rw [hp1, map_add, map_smul, inner_add_left, inner_smul_left, starRingEnd_apply,
            star_trivial, hz1_ATAp]
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
          · have hzn_norm : ⟪st.z, st.z⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hzn0).ne'
            have hβ_eq : cgnrBeta A b x₀ n = ⟪st1.z, st1.z⟫_ℝ / ⟪st.z, st.z⟫_ℝ := by
              change (if ⟪st.z, st.z⟫_ℝ = 0 then 0 else ⟪st1.z, st1.z⟫_ℝ / ⟪st.z, st.z⟫_ℝ) = _
              split_ifs with h0
              · exact (hzn_norm h0).elim
              · rfl
            have hden : ⟪A.toEuclideanLin st.p, A.toEuclideanLin st.p⟫_ℝ ≠ 0 :=
              (real_inner_self_pos.mpr (hAp_all n le_rfl)).ne'
            have hα_inv : (cgnrAlpha A b x₀ n)⁻¹ =
                ⟪A.toEuclideanLin st.p, A.toEuclideanLin st.p⟫_ℝ / ⟪st.z, st.z⟫_ℝ := by
              change (if ⟪A.toEuclideanLin st.p, A.toEuclideanLin st.p⟫_ℝ = 0 then 0 else
                ⟪st.z, st.z⟫_ℝ / ⟪A.toEuclideanLin st.p, A.toEuclideanLin st.p⟫_ℝ)⁻¹ = _
              split_ifs with h0
              · exact (hden h0).elim
              · rw [inv_div]
            rw [heq, hzz_new n (Nat.lt_succ_self n), zero_sub, mul_neg]
            change -((cgnrAlpha A b x₀ n)⁻¹ * ⟪st1.z, st1.z⟫_ℝ) +
              cgnrBeta A b x₀ n * ⟪A.toEuclideanLin st.p, A.toEuclideanLin st.p⟫_ℝ = 0
            rw [hα_inv, hβ_eq]; field_simp [hzn_norm]; ring
          · rw [hzz_new i hi, hzz_new (i + 1) (by omega), sub_self, mul_zero,
              ihApAp i n hlt le_rfl, mul_zero, add_zero]
        have hzp1 : ⟪st1.z, st1.p⟫_ℝ = ⟪st1.z, st1.z⟫_ℝ := by
          have hz1_p_prev : ⟪st1.z, st.p⟫_ℝ = 0 := by
            have hp_mem : ∀ k ≤ n, ⟪st1.z, (cgnrSeq A b x₀ k).p⟫_ℝ = 0 := by
              intro k hk
              induction k with
              | zero => exact hzz_new 0 (Nat.succ_pos n)
              | succ m ihm =>
                  have hp_m : (cgnrSeq A b x₀ (m + 1)).p = (cgnrSeq A b x₀ (m + 1)).z +
                      cgnrBeta A b x₀ m • (cgnrSeq A b x₀ m).p := rfl
                  rw [hp_m, inner_add_right, inner_smul_right, hzz_new (m + 1) (by omega),
                    ihm (by omega), mul_zero, add_zero]
            exact hp_mem n le_rfl
          rw [hp1, inner_add_right, inner_smul_right, hz1_p_prev, mul_zero, add_zero]
        have hAp_ne1 : st1.z ≠ 0 → A.toEuclideanLin st1.p ≠ 0 := fun hz1_ne h0 ↦ by
          have hnorm0 : ⟪st1.z, st1.z⟫_ℝ = 0 := by
            rw [← hzp1, hz1, ← inner_toEuclideanLin_transpose, h0, inner_zero_right]
          exact hz1_ne (inner_self_eq_zero.mp hnorm0)
        have hzp0_1 : st1.z = 0 → st1.p = 0 := fun hz1_0 ↦ by
          have hβ0 : cgnrBeta A b x₀ n = 0 := by
            change (if ⟪st.z, st.z⟫_ℝ = 0 then 0 else ⟪st1.z, st1.z⟫_ℝ / ⟪st.z, st.z⟫_ℝ) = 0
            simp [hz1_0]
          rw [hp1, hz1_0, hβ0, zero_smul, add_zero]
        exact cgnrInv_succ_step ih hr1 hz1 hzz_new hApAp_new hzp1 (fun h ↦ (hzn0 h).elim)
          hAp_ne1 hzp0_1

/-- Residual identity `r_j = b - A x_j` in CGNR. -/
theorem cgnrSeq_r_eq_sub (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    (cgnrSeq A b x₀ j).r = b - A.toEuclideanLin (cgnrSeq A b x₀ j).x :=
  (cgnrSeq_invariants A b x₀ j).1 j le_rfl

/-- Normal-equation residual identity `z_j = Aᵀ r_j` in CGNR. -/
theorem cgnrSeq_z_eq (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    (cgnrSeq A b x₀ j).z = Aᵀ.toEuclideanLin (cgnrSeq A b x₀ j).r :=
  (cgnrSeq_invariants A b x₀ j).2.1 j le_rfl

/-- Orthogonality of normal residuals `⟪z_j, z_i⟫_ℝ = 0` (`i ≠ j`) in CGNR. -/
theorem cgnrSeq_inner_z_eq_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {i j : ℕ}
    (hij : i ≠ j) : ⟪(cgnrSeq A b x₀ j).z, (cgnrSeq A b x₀ i).z⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (cgnrSeq_invariants A b x₀ j).2.2.1 i j hlt le_rfl
  · rw [real_inner_comm]; exact (cgnrSeq_invariants A b x₀ i).2.2.1 j i hgt le_rfl

private lemma cgnrSeq_krylov_memberships (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ∀ j : ℕ,
      (cgnrSeq A b x₀ j).x - x₀ ∈
        Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
          (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)) j ∧
      (cgnrSeq A b x₀ j).z ∈
        Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
          (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)) (j + 1) ∧
      (cgnrSeq A b x₀ j).p ∈
        Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
          (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)) (j + 1)
  | 0 => ⟨by simp, Module.End.mem_krylovSubspace_self (Nat.le_refl 1),
      Module.End.mem_krylovSubspace_self (Nat.le_refl 1)⟩
  | j + 1 => by
      obtain ⟨ihx, ihz, ihp⟩ := cgnrSeq_krylov_memberships A b x₀ j
      set r₀ := Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)
      set K := Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin r₀
      have hx1 : (cgnrSeq A b x₀ (j + 1)).x - x₀ =
          ((cgnrSeq A b x₀ j).x - x₀) + cgnrAlpha A b x₀ j • (cgnrSeq A b x₀ j).p := by
        change ((cgnrSeq A b x₀ j).x + cgnrAlpha A b x₀ j • (cgnrSeq A b x₀ j).p) - x₀ = _; abel
      have hx_mem : (cgnrSeq A b x₀ (j + 1)).x - x₀ ∈ K (j + 1) := by
        rw [hx1]
        exact Submodule.add_mem _ (Module.End.krylovSubspace_mono _ _ (Nat.le_succ _) ihx)
          (Submodule.smul_mem _ _ ihp)
      have hz_step : (cgnrSeq A b x₀ (j + 1)).z = (cgnrSeq A b x₀ j).z -
          cgnrAlpha A b x₀ j • (Aᵀ * A).toEuclideanLin (cgnrSeq A b x₀ j).p := by
        have hr1 : (cgnrSeq A b x₀ (j + 1)).r = (cgnrSeq A b x₀ j).r -
            cgnrAlpha A b x₀ j • A.toEuclideanLin (cgnrSeq A b x₀ j).p := by
          change b - A.toEuclideanLin ((cgnrSeq A b x₀ j).x +
            cgnrAlpha A b x₀ j • (cgnrSeq A b x₀ j).p) = _
          rw [map_add, map_smul, cgnrSeq_r_eq_sub A b x₀ j]; abel
        change Aᵀ.toEuclideanLin (cgnrSeq A b x₀ (j + 1)).r = _
        rw [hr1, map_sub, map_smul, ← cgnrSeq_z_eq A b x₀ j, toEuclideanLin_mul_same]
      have hz_mem : (cgnrSeq A b x₀ (j + 1)).z ∈ K (j + 2) := by
        rw [hz_step]
        exact Submodule.sub_mem _ (Module.End.krylovSubspace_mono _ _ (Nat.le_succ _) ihz)
          (Submodule.smul_mem _ _ (map_krylovSubspace_le_succ _ _ _ (Submodule.mem_map_of_mem ihp)))
      have hp_mem : (cgnrSeq A b x₀ (j + 1)).p ∈ K (j + 2) := by
        change (cgnrSeq A b x₀ (j + 1)).z + cgnrBeta A b x₀ j • (cgnrSeq A b x₀ j).p ∈ _
        exact Submodule.add_mem _ hz_mem
          (Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono _ _ (Nat.le_succ _) ihp))
      exact ⟨hx_mem, hz_mem, hp_mem⟩

private lemma krylovSubspace_le_span_cgnrSeq_z (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ∀ j : ℕ, (∀ m < j, (cgnrSeq A b x₀ m).z ≠ 0) →
      Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
          (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)) j ≤
        Submodule.span ℝ ((fun k ↦ (cgnrSeq A b x₀ k).z) '' Set.Iio j)
  | 0, _ => by simp
  | 1, _ => by
      rw [Module.End.krylovSubspace_one, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨0, Set.mem_Iio.mpr Nat.zero_lt_one, rfl⟩
  | n + 2, hz => by
      have ih := krylovSubspace_le_span_cgnrSeq_z A b x₀ (n + 1) fun m hm ↦ hz m (by omega)
      have inv := cgnrSeq_invariants A b x₀ (n + 1)
      change Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin _ (n + 1 + 1) ≤ _
      rw [krylovSubspace_succ_eq_sup_map]
      refine sup_le ?_ ((Submodule.map_mono ih).trans ?_)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨0, Set.mem_Iio.mpr (Nat.succ_pos _), rfl⟩
      · rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        dsimp only
        have hk_lt : k < n + 1 := hk
        have hMp : ∀ m ≤ k, (Aᵀ * A).toEuclideanLin (cgnrSeq A b x₀ m).p ∈
            Submodule.span ℝ ((fun t ↦ (cgnrSeq A b x₀ t).z) '' Set.Iio (n + 2)) := by
          intro m hm
          have hAp_ne := inv.2.2.2.2.2.2.1 m (hm.trans hk_lt.le) (hz m (by omega))
          have hden : ⟪A.toEuclideanLin (cgnrSeq A b x₀ m).p,
              A.toEuclideanLin (cgnrSeq A b x₀ m).p⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hAp_ne).ne'
          have hnum : ⟪(cgnrSeq A b x₀ m).z, (cgnrSeq A b x₀ m).z⟫_ℝ ≠ 0 :=
            (real_inner_self_pos.mpr (hz m (by omega))).ne'
          have hαm : cgnrAlpha A b x₀ m ≠ 0 := by
            change cgnrAlphaFrom A (cgnrSeq A b x₀ m) ≠ 0
            simp only [cgnrAlphaFrom, hden, ↓reduceIte]
            exact div_ne_zero hnum hden
          have hz_step : (cgnrSeq A b x₀ (m + 1)).z = (cgnrSeq A b x₀ m).z -
              cgnrAlpha A b x₀ m • (Aᵀ * A).toEuclideanLin (cgnrSeq A b x₀ m).p := by
            have hr1 : (cgnrSeq A b x₀ (m + 1)).r = (cgnrSeq A b x₀ m).r -
                cgnrAlpha A b x₀ m • A.toEuclideanLin (cgnrSeq A b x₀ m).p := by
              have hr1' : (cgnrSeq A b x₀ (m + 1)).r =
                  b - A.toEuclideanLin ((cgnrSeq A b x₀ m).x +
                    cgnrAlpha A b x₀ m • (cgnrSeq A b x₀ m).p) := rfl
              rw [hr1', map_add, map_smul, cgnrSeq_r_eq_sub A b x₀ m]; abel
            change Aᵀ.toEuclideanLin (cgnrSeq A b x₀ (m + 1)).r = _
            rw [hr1, map_sub, map_smul, ← cgnrSeq_z_eq A b x₀ m, toEuclideanLin_mul_same]
          rw [show (Aᵀ * A).toEuclideanLin (cgnrSeq A b x₀ m).p =
              (cgnrAlpha A b x₀ m)⁻¹ • ((cgnrSeq A b x₀ m).z - (cgnrSeq A b x₀ (m + 1)).z) by
            rw [hz_step, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hαm, one_smul]]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _
            (Submodule.subset_span ⟨m, Set.mem_Iio.mpr (by omega), rfl⟩)
            (Submodule.subset_span ⟨m + 1, Set.mem_Iio.mpr (by omega), rfl⟩))
        cases k with
        | zero => exact hMp 0 le_rfl
        | succ m =>
            have hz_eq : (cgnrSeq A b x₀ (m + 1)).z =
                (cgnrSeq A b x₀ (m + 1)).p - cgnrBeta A b x₀ m • (cgnrSeq A b x₀ m).p := by
              have hp : (cgnrSeq A b x₀ (m + 1)).p =
                  (cgnrSeq A b x₀ (m + 1)).z + cgnrBeta A b x₀ m • (cgnrSeq A b x₀ m).p := rfl
              rw [hp]; abel
            rw [hz_eq, map_sub, map_smul]
            exact Submodule.sub_mem _ (hMp (m + 1) le_rfl)
              (Submodule.smul_mem _ _ (hMp m (Nat.le_succ m)))

/-- Normal-equation Galerkin orthogonality of CGNR:
`⟪z_j, w⟫_ℝ = 0` for all `w ∈ K_j(Aᵀ A, Aᵀ r₀)`. -/
theorem cgnrSeq_z_inner_krylovSubspace_eq_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    (j : ℕ) :
    ∀ w ∈ Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
        (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)) j,
      ⟪(cgnrSeq A b x₀ j).z, w⟫_ℝ = 0 := by
  by_cases hz0 : ∃ m < j, (cgnrSeq A b x₀ m).z = 0
  · rcases hz0 with ⟨m, hm, hm0⟩
    have hzj0 : (cgnrSeq A b x₀ j).z = 0 := by
      have inv := cgnrSeq_invariants A b x₀ j
      induction j with
      | zero => omega
      | succ k ih =>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
          · exact (inv.2.2.2.2.2.1 m (Nat.lt_succ_self m) hm0).2.1
          · exact (inv.2.2.2.2.2.1 k (Nat.lt_succ_self k)
              (ih hlt (cgnrSeq_invariants A b x₀ k))).2.1
    intro w _; simp [hzj0]
  · push Not at hz0
    intro w hw
    have hw_mem := krylovSubspace_le_span_cgnrSeq_z A b x₀ j hz0 hw
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
        rw [inner_add_right, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw_mem
    rintro _ ⟨k, hk, rfl⟩
    exact cgnrSeq_inner_z_eq_zero A b x₀ (ne_of_lt (Set.mem_Iio.mp hk))

/-- When `IsUnit A`, CGNR produces the exact Conjugate Gradient iterate `cgIterate` for the
normal equations `(Aᵀ * A) x = Aᵀ b`. -/
theorem cgnrSeq_x_eq_cgIterate {A : Matrix I I ℝ} (hA : IsUnit A) (b x₀ : EuclideanSpace ℝ I)
    (j : ℕ) :
    (cgnrSeq A b x₀ j).x = (Aᵀ * A).cgIterate (Aᵀ.toEuclideanLin b) x₀ j := by
  have hM := posDef_transpose_mul_self_of_isUnit hA
  have hr₀_eq : Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin x₀ =
      Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀) := by
    rw [map_sub, toEuclideanLin_mul_same]
  have hx_mem := (cgnrSeq_krylov_memberships A b x₀ j).1
  rw [← hr₀_eq] at hx_mem
  have horth : ∀ w ∈ Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
      (Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin x₀) j,
      ⟪Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin (cgnrSeq A b x₀ j).x, w⟫_ℝ = 0 := by
    intro w hw
    rw [hr₀_eq] at hw
    have hz_eq : Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin (cgnrSeq A b x₀ j).x =
        (cgnrSeq A b x₀ j).z := by
      rw [cgnrSeq_z_eq A b x₀ j, cgnrSeq_r_eq_sub A b x₀ j, map_sub, toEuclideanLin_mul_same]
    rw [hz_eq]
    exact cgnrSeq_z_inner_krylovSubspace_eq_zero A b x₀ j w hw
  exact ((Matrix.existsUnique_cgIterate_orthog hM (Aᵀ.toEuclideanLin b) x₀ j).2
    (cgnrSeq A b x₀ j).x hx_mem).2.mp horth

/-- **Exact-arithmetic equivalence of HWL and CGNR** for any real skew-symmetric matrix `S`
(even if singular): at every step `j`, `hwlSeq S b x₀ j` and `cgnrSeq S b x₀ j` satisfy
`x_hwl = x_cgnr`, `r_hwl = r_cgnr`, `z_cgnr = -S r_hwl`, and `p_cgnr = -p_hwl`. -/
theorem hwlSeq_eq_cgnrSeq_of_isSkewSymm {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) :
    ∀ j : ℕ,
      (hwlSeq S b x₀ j).x = (cgnrSeq S b x₀ j).x ∧
      (hwlSeq S b x₀ j).r = (cgnrSeq S b x₀ j).r ∧
      (cgnrSeq S b x₀ j).z = -S.toEuclideanLin (hwlSeq S b x₀ j).r ∧
      (cgnrSeq S b x₀ j).p = -(hwlSeq S b x₀ j).p
  | 0 => by
      have hT : Sᵀ = -S := hS.transpose_eq
      refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [hwlSeq_zero, cgnrSeq_zero, hT]
  | j + 1 => by
      obtain ⟨ihx, ihr, ihz, ihp⟩ := hwlSeq_eq_cgnrSeq_of_isSkewSymm hS b x₀ j
      set hs := hwlSeq S b x₀ j
      set cs := cgnrSeq S b x₀ j
      have hT : Sᵀ = -S := hS.transpose_eq
      have inv := cgnrSeq_invariants S b x₀ (j + 1)
      have hSp_eq : S.toEuclideanLin cs.p = -S.toEuclideanLin hs.p := by rw [ihp, map_neg]
      have hd_eq : ⟪S.toEuclideanLin hs.p, S.toEuclideanLin hs.p⟫_ℝ =
          ⟪S.toEuclideanLin cs.p, S.toEuclideanLin cs.p⟫_ℝ := by
        rw [hSp_eq, inner_neg_left, inner_neg_right, neg_neg]
      have hα_eq : hwlAlpha S b x₀ j = -cgnrAlpha S b x₀ j := by
        have hnum : ⟪hs.r, S.toEuclideanLin hs.p⟫_ℝ = -⟪cs.z, cs.z⟫_ℝ := by
          have h1 : ⟪cs.z, cs.z⟫_ℝ = ⟪cs.z, cs.p⟫_ℝ := (inv.2.2.2.2.1 j (Nat.le_succ _)).symm
          have h2 : ⟪cs.z, cs.p⟫_ℝ = ⟪S.toEuclideanLin hs.r, hs.p⟫_ℝ := by
            rw [ihz, ihp, inner_neg_left, inner_neg_right, neg_neg]
          have h3 : ⟪S.toEuclideanLin hs.r, hs.p⟫_ℝ = -⟪hs.r, S.toEuclideanLin hs.p⟫_ℝ := by
            rw [real_inner_comm, inner_toEuclideanLin_transpose, hT, map_neg,
              LinearMap.neg_apply, inner_neg_left, real_inner_comm]
          linarith
        change hwlAlphaFrom S hs = -cgnrAlphaFrom S cs
        simp only [hwlAlphaFrom, cgnrAlphaFrom, ← hd_eq]
        split_ifs with h0
        · simp
        · rw [hnum, neg_div]
      have hx_eq : (hwlSeq S b x₀ (j + 1)).x = (cgnrSeq S b x₀ (j + 1)).x := by
        change hs.x + hwlAlpha S b x₀ j • hs.p = cs.x + cgnrAlpha S b x₀ j • cs.p
        rw [ihx, hα_eq, ihp, neg_smul, smul_neg]
      have hr_eq : (hwlSeq S b x₀ (j + 1)).r = (cgnrSeq S b x₀ (j + 1)).r := by
        change b - S.toEuclideanLin (hwlSeq S b x₀ (j + 1)).x =
          b - S.toEuclideanLin (cgnrSeq S b x₀ (j + 1)).x
        rw [hx_eq]
      have hz_eq : (cgnrSeq S b x₀ (j + 1)).z = -S.toEuclideanLin (hwlSeq S b x₀ (j + 1)).r := by
        change Sᵀ.toEuclideanLin (cgnrSeq S b x₀ (j + 1)).r = _
        rw [hT, map_neg, LinearMap.neg_apply, hr_eq]
      have hβ_eq : hwlBeta S b x₀ j = cgnrBeta S b x₀ j := by
        by_cases hzn0 : cs.z = 0
        · have hp_c0 : cs.p = 0 := inv.2.2.2.2.2.2.2 j (Nat.le_succ _) hzn0
          have hp_h0 : hs.p = 0 := by rw [← neg_neg hs.p, ← ihp, hp_c0, neg_zero]
          change (if ⟪S.toEuclideanLin hs.p, S.toEuclideanLin hs.p⟫_ℝ = 0 then 0 else _) =
            if ⟪cs.z, cs.z⟫_ℝ = 0 then 0 else _
          simp [hp_h0, hzn0]
        · have hSp_ne : S.toEuclideanLin cs.p ≠ 0 := inv.2.2.2.2.2.2.1 j (Nat.le_succ _) hzn0
          have hd_pos : 0 < ⟪S.toEuclideanLin hs.p, S.toEuclideanLin hs.p⟫_ℝ := by
            rw [hd_eq]; exact real_inner_self_pos.mpr hSp_ne
          have hzn_pos : 0 < ⟪cs.z, cs.z⟫_ℝ := real_inner_self_pos.mpr hzn0
          have hαc_eq : cgnrAlpha S b x₀ j =
              ⟪cs.z, cs.z⟫_ℝ / ⟪S.toEuclideanLin hs.p, S.toEuclideanLin hs.p⟫_ℝ := by
            change cgnrAlphaFrom S cs = _
            rw [cgnrAlphaFrom, ← hd_eq]
            split_ifs with h0
            · exact (hd_pos.ne' h0).elim
            · rfl
          have hz1_step : (cgnrSeq S b x₀ (j + 1)).z =
              cs.z - cgnrAlpha S b x₀ j • S.toEuclideanLin (S.toEuclideanLin hs.p) := by
            have hr_step : (cgnrSeq S b x₀ (j + 1)).r =
                cs.r - cgnrAlpha S b x₀ j • S.toEuclideanLin cs.p := by
              change b - S.toEuclideanLin (cs.x + cgnrAlpha S b x₀ j • cs.p) = _
              rw [map_add, map_smul, inv.1 j (Nat.le_succ _)]; abel
            calc
              (cgnrSeq S b x₀ (j + 1)).z = Sᵀ.toEuclideanLin (cgnrSeq S b x₀ (j + 1)).r := rfl
              _ = Sᵀ.toEuclideanLin cs.r -
                    cgnrAlpha S b x₀ j • Sᵀ.toEuclideanLin (S.toEuclideanLin cs.p) := by
                  rw [hr_step, map_sub, map_smul]
              _ = cs.z - cgnrAlpha S b x₀ j • S.toEuclideanLin (S.toEuclideanLin hs.p) := by
                  rw [← inv.2.1 j (Nat.le_succ _), hT, map_neg, LinearMap.neg_apply, hSp_eq,
                    map_neg, neg_neg]
          have hzz1 : ⟪(cgnrSeq S b x₀ (j + 1)).z, (cgnrSeq S b x₀ (j + 1)).z⟫_ℝ =
              cgnrAlpha S b x₀ j *
                ⟪S.toEuclideanLin (S.toEuclideanLin hs.p),
                  S.toEuclideanLin (hwlSeq S b x₀ (j + 1)).r⟫_ℝ := by
            conv_lhs => rhs; rw [hz1_step]
            rw [inner_sub_right, inner_smul_right, inv.2.2.1 j (j + 1) (Nat.lt_succ_self j) le_rfl,
              zero_sub, hz_eq, inner_neg_left, real_inner_comm]
            ring
          change (if ⟪S.toEuclideanLin hs.p, S.toEuclideanLin hs.p⟫_ℝ = 0 then 0 else
              ⟪S.toEuclideanLin (S.toEuclideanLin hs.p),
                S.toEuclideanLin (hwlSeq S b x₀ (j + 1)).r⟫_ℝ /
                  ⟪S.toEuclideanLin hs.p, S.toEuclideanLin hs.p⟫_ℝ) =
            if ⟪cs.z, cs.z⟫_ℝ = 0 then 0 else
              ⟪(cgnrSeq S b x₀ (j + 1)).z, (cgnrSeq S b x₀ (j + 1)).z⟫_ℝ / ⟪cs.z, cs.z⟫_ℝ
          split_ifs with h0 h1
          all_goals try exact (hd_pos.ne' ‹_›).elim
          all_goals try exact (hzn_pos.ne' ‹_›).elim
          rw [hzz1, hαc_eq]
          field_simp [hd_pos.ne', hzn_pos.ne']
      have hp_eq : (cgnrSeq S b x₀ (j + 1)).p = -(hwlSeq S b x₀ (j + 1)).p := by
        change (cgnrSeq S b x₀ (j + 1)).z + cgnrBeta S b x₀ j • cs.p =
          -(S.toEuclideanLin (hwlSeq S b x₀ (j + 1)).r + hwlBeta S b x₀ j • hs.p)
        rw [hz_eq, hβ_eq, ihp, smul_neg, neg_add]
      exact ⟨hx_eq, hr_eq, hz_eq, hp_eq⟩

/-- Iterates of HWL and CGNR coincide identically for any skew-symmetric matrix `S`. -/
theorem hwlSeq_x_eq_cgnrSeq_x {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    (hwlSeq S b x₀ j).x = (cgnrSeq S b x₀ j).x :=
  (hwlSeq_eq_cgnrSeq_of_isSkewSymm hS b x₀ j).1

/-- When `S` is skew-symmetric and invertible (`IsUnit S`), HWL produces the exact CG iterate
for the normal equations `(Sᵀ * S) x = Sᵀ b` (equivalently `-(S * S) x = -S b`). -/
theorem hwlSeq_x_eq_cgIterate {S : Matrix I I ℝ} (hS : IsSkewSymm S) (hSu : IsUnit S)
    (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    (hwlSeq S b x₀ j).x = (Sᵀ * S).cgIterate (Sᵀ.toEuclideanLin b) x₀ j := by
  rw [hwlSeq_x_eq_cgnrSeq_x hS b x₀ j]
  exact cgnrSeq_x_eq_cgIterate hSu b x₀ j

end HWL

/-! ### 2. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete HWL = CGNR = CG witness: for `finTwoJ`, `b = ![1, 0]`, `x₀ = 0`, HWL and CGNR
coincide with the CG iterate on normal equations and hit `![0, -1]` in 1 step. -/
theorem witness_hwl_cgnr_finTwoJ :
    (hwlSeq finTwoJ finTwoE0 0 1).x = (cgnrSeq finTwoJ finTwoE0 0 1).x ∧
      (hwlSeq finTwoJ finTwoE0 0 1).x =
        (finTwoJᵀ * finTwoJ).cgIterate (finTwoJᵀ.toEuclideanLin finTwoE0) 0 1 ∧
      (hwlSeq finTwoJ finTwoE0 0 1).x = finTwoNegE1 := by
  have heq := hwlSeq_x_eq_cgnrSeq_x isSkewSymm_finTwoJ finTwoE0 0 1
  have hcg := hwlSeq_x_eq_cgIterate isSkewSymm_finTwoJ isUnit_finTwoJ finTwoE0 0 1
  have hp0 : (hwlSeq finTwoJ finTwoE0 0 0).p = finTwoE1 := by simp [hwlSeq_zero, finTwoJ_e0]
  have hSp0 : finTwoJ.toEuclideanLin (hwlSeq finTwoJ finTwoE0 0 0).p = -finTwoE0 := by
    rw [hp0]; ext i; fin_cases i <;>
      simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hr0 : (hwlSeq finTwoJ finTwoE0 0 0).r = finTwoE0 := by simp [hwlSeq_zero]
  have hα0 : hwlAlpha finTwoJ finTwoE0 0 0 = -1 := by
    change hwlAlphaFrom finTwoJ (hwlSeq finTwoJ finTwoE0 0 0) = -1
    rw [hwlAlphaFrom, hr0, hSp0]
    have hnorm : ⟪finTwoE0, finTwoE0⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    have hne : ⟪-finTwoE0, -finTwoE0⟫_ℝ ≠ 0 := by
      rw [inner_neg_left, inner_neg_right, neg_neg, hnorm]; norm_num
    split_ifs with h0
    · exact (hne h0).elim
    · rw [inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, hnorm]; norm_num
  have hx1 : (hwlSeq finTwoJ finTwoE0 0 1).x = finTwoNegE1 := by
    have hs : (hwlSeq finTwoJ finTwoE0 0 1).x =
        (hwlSeq finTwoJ finTwoE0 0 0).x +
          hwlAlpha finTwoJ finTwoE0 0 0 • (hwlSeq finTwoJ finTwoE0 0 0).p := rfl
    rw [hs, show (hwlSeq finTwoJ finTwoE0 0 0).x = 0 by simp [hwlSeq_zero],
      zero_add, hα0, hp0]
    ext i; fin_cases i <;> simp
  exact ⟨heq, hcg, hx1⟩

/-- Concrete singular `Fin 3` HWL = CGNR witness on `finThreeSingularSSSWitness`. -/
theorem witness_hwl_cgnr_singular_finThree (b x₀ : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    (hwlSeq finThreeSingularSSSWitness b x₀ k).x =
      (cgnrSeq finThreeSingularSSSWitness b x₀ k).x :=
  hwlSeq_x_eq_cgnrSeq_x isSkewSymm_finThreeSingularSSSWitness b x₀ k

end Witnesses

end Papers.arxiv_2304_04092
