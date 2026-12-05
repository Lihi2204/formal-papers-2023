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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Papers.arxiv_2304_04092.SSS

/-!
# Generalized Conjugate Gradient (GenCG) and Concus--Golub--Widlund (CGW)

This module formalizes the Generalized Conjugate Gradient (GenCG) method and the
Concus--Golub--Widlund (CGW) two-term method for linear systems with positive definite symmetric
part `Matrix.symPart A`, together with their sign-flip reduction for negative-shift SSS systems and
shifted skew-symmetric simplifications and Galerkin orthogonality.

## Main declarations

- `GenCGIterate`, `gencgStep`, `gencgSeq`, `symPart_toEuclideanLin_gencgSeq_v`,
  `gencgSeq_rho_nonneg`, `gencgSeq_omega_pos_le_one`, `isShiftedSkewSymm_neg_posDef_symPart`,
  `gencgSeq_v_sss`: GenCG iterates, `0 < ω_j ≤ 1` bounds, and `-A x = -b` sign-flip reduction.
- `CgwIterate`, `cgwAlphaFrom`, `cgwStep`, `cgwSeq`, `cgwAlpha`, `cgwBeta`: CGW algorithm.
- `cgwSeq_sss_z_eq`, `cgwAlpha_sss`, `cgwBeta_sss`, `cgwSeq_inner_r_z_eq_zero`,
  `cgwSeq_inner_toEuclideanLin_p_z_eq_zero`, `cgwSeq_alpha_inv_add`,
  `cgwSeq_inner_r_r_eq_zero_of_sss`, `cgwSeq_r_inner_krylovSubspace_eq_zero_of_sss`,
  `eq_cgwSeq_x_of_galerkin_of_sss`: CGW `H⁻¹`-biorthogonality, step-size identity, and shifted
  skew-symmetric Galerkin orthogonality and uniqueness.
- `witness_sss_cgw_gencg_and_advdiff`: concrete `Fin 2` non-vacuity witnesses.

## Source correspondence

Corresponds to `mrs3paper.tex` (`arXiv:2304.04092`):
- Section 2.3, Algorithm `\label{algo:gencg}` (including the `-A x = -b` remark for `\alpha < 0`).
- Section 2.4, Algorithm `\label{algo:cgw}` and SSS simplification.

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

/-! ### 1. Generalized Conjugate Gradient -/

section GenCG

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma posDef_inner_pos {H : Matrix I I ℝ} (hH : H.PosDef) {x : EuclideanSpace ℝ I}
    (hx : x ≠ 0) : 0 < ⟪H.toEuclideanLin x, x⟫_ℝ := by
  rw [real_inner_comm]
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx ((WithLp.equiv 2 (I → ℝ)).injective h)
  have hdot := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hx'
  have hinner : ⟪x, H.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ (H *ᵥ x.ofLp) := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simpa [hinner] using hdot

private lemma posDef_inner_nonneg {H : Matrix I I ℝ} (hH : H.PosDef) (x : EuclideanSpace ℝ I) :
    0 ≤ ⟪H.toEuclideanLin x, x⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (posDef_inner_pos hH hx).le

private lemma posDef_inner_eq_zero_iff {H : Matrix I I ℝ} (hH : H.PosDef)
    (x : EuclideanSpace ℝ I) : ⟪H.toEuclideanLin x, x⟫_ℝ = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (posDef_inner_pos hH hx).ne' h, fun hx ↦ by simp [hx]⟩

private lemma symPart_inv_of_isShiftedSkewSymm {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hα : α ≠ 0) :
    (Matrix.symPart A)⁻¹ = α⁻¹ • (1 : Matrix I I ℝ) := by
  rw [hA.symPart_eq]
  have hmul : (α • (1 : Matrix I I ℝ)) * (α⁻¹ • (1 : Matrix I I ℝ)) = 1 := by
    simp [smul_smul, inv_mul_cancel₀ hα]
  exact Matrix.inv_eq_right_inv hmul

/-- Iterate produced at step `j` of Generalized Conjugate Gradient. -/
@[ext]
structure GenCGIterate (I : Type*) where
  /-- Current approximate solution `x_j`. -/
  x : EuclideanSpace ℝ I
  /-- Next approximate solution `x_{j+1}`. -/
  xNext : EuclideanSpace ℝ I
  /-- Preconditioned residual `v_j = H⁻¹ (b - B x_j)`. -/
  v : EuclideanSpace ℝ I
  /-- Energy product `ρ_j = ⟪H v_j, v_j⟫`. -/
  ρ : ℝ
  /-- Acceleration parameter `ω_j`. -/
  ω : ℝ

/-- Single step of Generalized Conjugate Gradient. -/
def gencgStep (B : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (st : GenCGIterate I) :
    GenCGIterate I :=
  let H := Matrix.symPart B
  let vNext := H⁻¹.toEuclideanLin (b - B.toEuclideanLin st.xNext)
  let ρNext := ⟪H.toEuclideanLin vNext, vNext⟫_ℝ
  let ωNext := if st.ρ = 0 ∨ st.ω = 0 then 0 else (1 + (ρNext / st.ρ) / st.ω)⁻¹
  let xNext2 := st.x + ωNext • (vNext + st.xNext - st.x)
  ⟨st.xNext, xNext2, vNext, ρNext, ωNext⟩

/-- The `j`-th iterate of Generalized Conjugate Gradient, initialized with `x₀ = 0`, `v₀ = H⁻¹ b`,
`ρ₀ = ⟪H v₀, v₀⟫`, `ω₀ = 1`, and `x₁ = v₀`. -/
def gencgSeq (B : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → GenCGIterate I
  | 0 =>
      let H := Matrix.symPart B
      let v₀ := H⁻¹.toEuclideanLin b
      ⟨0, v₀, v₀, ⟪H.toEuclideanLin v₀, v₀⟫_ℝ, 1⟩
  | j + 1 => gencgStep B b (gencgSeq B b j)

/-- Definitional expansion of `gencgSeq`. -/
theorem gencgSeq_def (B : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    gencgSeq B b = fun j ↦ match j with
      | 0 =>
          let H := Matrix.symPart B
          let v₀ := H⁻¹.toEuclideanLin b
          ⟨0, v₀, v₀, ⟪H.toEuclideanLin v₀, v₀⟫_ℝ, 1⟩
      | j + 1 => gencgStep B b (gencgSeq B b j) := by
  funext j; cases j <;> rfl

/-- Initial iterate of Generalized Conjugate Gradient at step `0`. -/
@[simp, grind =]
theorem gencgSeq_zero (B : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    gencgSeq B b 0 =
      let H := Matrix.symPart B
      let v₀ := H⁻¹.toEuclideanLin b
      ⟨0, v₀, v₀, ⟪H.toEuclideanLin v₀, v₀⟫_ℝ, 1⟩ := by rfl

/-- Recursive step equation for `gencgSeq`. -/
@[simp, grind =]
theorem gencgSeq_succ (B : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) :
    gencgSeq B b (j + 1) = gencgStep B b (gencgSeq B b j) := by rfl

/-- When `(Matrix.symPart B).PosDef`, `Matrix.symPart B * v_j = b - B x_j` for all `j`. -/
theorem symPart_toEuclideanLin_gencgSeq_v {B : Matrix I I ℝ} (hB : (Matrix.symPart B).PosDef)
    (b : EuclideanSpace ℝ I) :
    ∀ j : ℕ, (Matrix.symPart B).toEuclideanLin (gencgSeq B b j).v =
      b - B.toEuclideanLin (gencgSeq B b j).x
  | 0 => by simpa [gencgSeq_zero] using (inv_toEuclideanLin_apply hB.isUnit b).2
  | j + 1 => by
      simp only [gencgSeq_succ, gencgStep]
      exact (inv_toEuclideanLin_apply hB.isUnit _).2

/-- When `(Matrix.symPart B).PosDef`, `ρ_j ≥ 0` and `ρ_j = 0 ↔ b - B x_j = 0`. -/
theorem gencgSeq_rho_nonneg {B : Matrix I I ℝ} (hB : (Matrix.symPart B).PosDef)
    (b : EuclideanSpace ℝ I) (j : ℕ) :
    0 ≤ (gencgSeq B b j).ρ ∧
      ((gencgSeq B b j).ρ = 0 ↔ b - B.toEuclideanLin (gencgSeq B b j).x = 0) := by
  have hρ : (gencgSeq B b j).ρ =
      ⟪(Matrix.symPart B).toEuclideanLin (gencgSeq B b j).v, (gencgSeq B b j).v⟫_ℝ := by
    cases j <;> rfl
  refine ⟨by rw [hρ]; exact posDef_inner_nonneg hB _, ?_⟩
  rw [hρ, posDef_inner_eq_zero_iff hB]
  refine ⟨fun hv ↦ ?_, fun hr ↦ ?_⟩
  · rw [← symPart_toEuclideanLin_gencgSeq_v hB b j, hv, map_zero]
  · calc
      (gencgSeq B b j).v = (Matrix.symPart B)⁻¹.toEuclideanLin
          ((Matrix.symPart B).toEuclideanLin (gencgSeq B b j).v) :=
        (inv_toEuclideanLin_apply hB.isUnit _).1.symm
      _ = 0 := by rw [symPart_toEuclideanLin_gencgSeq_v hB b j, hr, map_zero]

/-- When `(Matrix.symPart B).PosDef` and `ρ_k ≠ 0` for `k ≤ j`, `0 < ω_j ≤ 1`. -/
theorem gencgSeq_omega_pos_le_one {B : Matrix I I ℝ} (hB : (Matrix.symPart B).PosDef)
    (b : EuclideanSpace ℝ I) :
    ∀ j : ℕ, (∀ k ≤ j, (gencgSeq B b k).ρ ≠ 0) →
      0 < (gencgSeq B b j).ω ∧ (gencgSeq B b j).ω ≤ 1
  | 0, _ => by simp
  | j + 1, hρ => by
      obtain ⟨hωj_pos, _⟩ :=
        gencgSeq_omega_pos_le_one hB b j fun k hk ↦ hρ k (hk.trans (Nat.le_succ _))
      have hρj_pos : 0 < (gencgSeq B b j).ρ :=
        lt_of_le_of_ne (gencgSeq_rho_nonneg hB b j).1 (Ne.symm (hρ j (Nat.le_succ _)))
      have hρn_nonneg : 0 ≤ (gencgSeq B b (j + 1)).ρ := (gencgSeq_rho_nonneg hB b (j + 1)).1
      have hden_ge :
          1 ≤ 1 + ((gencgSeq B b (j + 1)).ρ / (gencgSeq B b j).ρ) / (gencgSeq B b j).ω :=
        le_add_of_nonneg_right (div_nonneg (div_nonneg hρn_nonneg hρj_pos.le) hωj_pos.le)
      have hω_eq : (gencgSeq B b (j + 1)).ω =
          (1 + ((gencgSeq B b (j + 1)).ρ / (gencgSeq B b j).ρ) / (gencgSeq B b j).ω)⁻¹ := by
        simp [gencgSeq_succ, gencgStep, hρj_pos.ne', hωj_pos.ne']
      rw [hω_eq]
      exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ hden_ge⟩

/-- Sign-flip reduction for `α < 0`: negating `A x = b` produces `-A x = -b`
with `IsShiftedSkewSymm (-A) (-α)`, `0 < -α`, and `(Matrix.symPart (-A)).PosDef`. -/
theorem isShiftedSkewSymm_neg_posDef_symPart {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hα : α < 0) :
    IsShiftedSkewSymm (-A) (-α) ∧ 0 < -α ∧ (Matrix.symPart (-A)).PosDef ∧
      ∀ x b : EuclideanSpace ℝ I, (-A).toEuclideanLin x = -b ↔ A.toEuclideanLin x = b :=
  ⟨hA.neg, neg_pos.mpr hα, hA.neg.posDef_symPart_of_pos (neg_pos.mpr hα), fun x b ↦ by
    simp only [map_neg, LinearMap.neg_apply, neg_inj]⟩

/-- For `IsShiftedSkewSymm A α` with `0 < α`, `v_j = α⁻¹ • (b - A x_j)` in GenCG. -/
theorem gencgSeq_v_sss {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α) (hα : 0 < α)
    (b : EuclideanSpace ℝ I) (j : ℕ) :
    (gencgSeq A b j).v = α⁻¹ • (b - A.toEuclideanLin (gencgSeq A b j).x) := by
  have h1 : (1 : Matrix I I ℝ).toEuclideanLin = LinearMap.id := by ext v k; simp [toEuclideanLin]
  have hinv := symPart_inv_of_isShiftedSkewSymm hA hα.ne'
  cases j with
  | zero => simp [gencgSeq_zero, hinv, map_smul, h1]
  | succ n => simp [gencgSeq_succ, gencgStep, hinv, map_smul, h1]

end GenCG

/-! ### 2. Concus--Golub--Widlund (CGW) -/

section CGW

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma inner_symPart_eq {A : Matrix I I ℝ} (u v : EuclideanSpace ℝ I) :
    ⟪(Matrix.symPart A).toEuclideanLin u, v⟫_ℝ =
      ⟪u, (Matrix.symPart A).toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_transpose]
  have hT : (Matrix.symPart A)ᵀ = Matrix.symPart A := Matrix.symPart_transpose A
  rw [hT]

private lemma inner_symPart_self_eq {A : Matrix I I ℝ} (u : EuclideanSpace ℝ I) :
    ⟪(Matrix.symPart A).toEuclideanLin u, u⟫_ℝ = ⟪A.toEuclideanLin u, u⟫_ℝ := by
  have hA : A = Matrix.symPart A + Matrix.skewPart A := (Matrix.symPart_add_skewPart A).symm
  conv_rhs => rw [hA, map_add, LinearMap.add_apply, inner_add_left]
  have hskew : ⟪(Matrix.skewPart A).toEuclideanLin u, u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (isSkewSymm_skewPart A).inner_toEuclideanLin_self_eq_zero u
  rw [hskew, add_zero]

private lemma transpose_toEuclideanLin_eq_symPart {A : Matrix I I ℝ} (u : EuclideanSpace ℝ I) :
    Aᵀ.toEuclideanLin u =
      (2 : ℝ) • (Matrix.symPart A).toEuclideanLin u - A.toEuclideanLin u := by
  have hT : Aᵀ = (2 : ℝ) • Matrix.symPart A - A := by
    rw [Matrix.symPart_def]; ext i j; simp
  rw [hT, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]

/-- Iterate produced at step `j` of the Concus--Golub--Widlund (CGW) method. -/
@[ext]
structure CgwIterate (I : Type*) where
  /-- Current approximate solution `x_j`. -/
  x : EuclideanSpace ℝ I
  /-- Current residual `r_j = b - A x_j`. -/
  r : EuclideanSpace ℝ I
  /-- Preconditioned residual `z_j = H⁻¹ r_j`. -/
  z : EuclideanSpace ℝ I
  /-- Search direction `p_j`. -/
  p : EuclideanSpace ℝ I

/-- Step-size `α_j` in CGW from iterate `st`. -/
def cgwAlphaFrom (A : Matrix I I ℝ) (st : CgwIterate I) : ℝ :=
  let d := ⟪A.toEuclideanLin st.p, st.z⟫_ℝ
  if d = 0 then 0 else ⟪st.r, st.z⟫_ℝ / d

/-- Single step of CGW. -/
def cgwStep (A : Matrix I I ℝ) (st : CgwIterate I) : CgwIterate I :=
  let α := cgwAlphaFrom A st
  let xNext := st.x + α • st.p
  let rNext := st.r - α • A.toEuclideanLin st.p
  let zNext := (Matrix.symPart A)⁻¹.toEuclideanLin rNext
  let d := ⟪st.z, st.r⟫_ℝ
  let β := if d = 0 then 0 else -⟪zNext, rNext⟫_ℝ / d
  ⟨xNext, rNext, zNext, zNext + β • st.p⟩

/-- The `j`-th iterate of CGW, with `r₀ = b - A x₀` and `p₀ = z₀ = H⁻¹ r₀`. -/
def cgwSeq (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) : ℕ → CgwIterate I
  | 0 =>
      let r₀ := b - A.toEuclideanLin x₀
      let z₀ := (Matrix.symPart A)⁻¹.toEuclideanLin r₀
      ⟨x₀, r₀, z₀, z₀⟩
  | j + 1 => cgwStep A (cgwSeq A b x₀ j)

/-- Step-size `α_j` at step `j` of CGW. -/
def cgwAlpha (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  cgwAlphaFrom A (cgwSeq A b x₀ j)

/-- Acceleration coefficient `β_j` at step `j` of CGW. -/
def cgwBeta (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  let st := cgwSeq A b x₀ j
  let st' := cgwSeq A b x₀ (j + 1)
  if ⟪st.z, st.r⟫_ℝ = 0 then 0 else -⟪st'.z, st'.r⟫_ℝ / ⟪st.z, st.r⟫_ℝ

/-- Definitional expansion of `cgwSeq`. -/
theorem cgwSeq_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    cgwSeq A b x₀ = fun j ↦ match j with
      | 0 =>
          let r₀ := b - A.toEuclideanLin x₀
          let z₀ := (Matrix.symPart A)⁻¹.toEuclideanLin r₀
          ⟨x₀, r₀, z₀, z₀⟩
      | j + 1 => cgwStep A (cgwSeq A b x₀ j) := by
  funext j; cases j <;> rfl

/-- Initial iterate of CGW at step `0`. -/
@[simp, grind =]
theorem cgwSeq_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    cgwSeq A b x₀ 0 =
      let r₀ := b - A.toEuclideanLin x₀
      let z₀ := (Matrix.symPart A)⁻¹.toEuclideanLin r₀
      ⟨x₀, r₀, z₀, z₀⟩ := by rfl

/-- Recursive step equation for `cgwSeq`. -/
@[simp, grind =]
theorem cgwSeq_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    cgwSeq A b x₀ (j + 1) = cgwStep A (cgwSeq A b x₀ j) := by rfl

/-- When `IsShiftedSkewSymm A α` with `0 < α`, `z_j = α⁻¹ • r_j` at every step of CGW. -/
theorem cgwSeq_sss_z_eq {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α) (hα : 0 < α)
    (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    (cgwSeq A b x₀ j).z = α⁻¹ • (cgwSeq A b x₀ j).r := by
  have h1 : (1 : Matrix I I ℝ).toEuclideanLin = LinearMap.id := by ext v k; simp [toEuclideanLin]
  have hinv := symPart_inv_of_isShiftedSkewSymm hA hα.ne'
  cases j <;> simp [cgwSeq_zero, cgwSeq_succ, cgwStep, hinv, map_smul, h1]

/-- In the shifted skew-symmetric case (`0 < α`), substituting `z_j = α⁻¹ • r_j` cancels `α⁻¹`
in `cgwAlpha`: `α_j = ⟪r_j, r_j⟫ / ⟪A p_j, r_j⟫` (zero when denominator is zero). -/
theorem cgwAlpha_sss {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α) (hα : 0 < α)
    (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    let st := cgwSeq A b x₀ j
    cgwAlpha A b x₀ j =
      if ⟪A.toEuclideanLin st.p, st.r⟫_ℝ = 0 then 0
      else ⟪st.r, st.r⟫_ℝ / ⟪A.toEuclideanLin st.p, st.r⟫_ℝ := by
  set st := cgwSeq A b x₀ j
  have hz : st.z = α⁻¹ • st.r := cgwSeq_sss_z_eq hA hα b x₀ j
  have hαi : α⁻¹ ≠ 0 := inv_ne_zero hα.ne'
  change cgwAlphaFrom A st = _
  rw [cgwAlphaFrom, hz, inner_smul_right, inner_smul_right]
  by_cases hden : ⟪A.toEuclideanLin st.p, st.r⟫_ℝ = 0
  · simp [hden]
  · simp [hden, hαi, mul_div_mul_left _ _ hαi]

/-- In the shifted skew-symmetric case (`0 < α`), substituting `z_j = α⁻¹ • r_j` cancels `α⁻¹`
in `cgwBeta`: `β_j = -⟪r_{j+1}, r_{j+1}⟫ / ⟪r_j, r_j⟫` (zero when `r_j = 0`). -/
theorem cgwBeta_sss {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α) (hα : 0 < α)
    (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    let st := cgwSeq A b x₀ j
    let st' := cgwSeq A b x₀ (j + 1)
    cgwBeta A b x₀ j =
      if ⟪st.r, st.r⟫_ℝ = 0 then 0 else -⟪st'.r, st'.r⟫_ℝ / ⟪st.r, st.r⟫_ℝ := by
  set st := cgwSeq A b x₀ j
  set st' := cgwSeq A b x₀ (j + 1)
  have hz : st.z = α⁻¹ • st.r := cgwSeq_sss_z_eq hA hα b x₀ j
  have hz' : st'.z = α⁻¹ • st'.r := cgwSeq_sss_z_eq hA hα b x₀ (j + 1)
  have hαi : α⁻¹ ≠ 0 := inv_ne_zero hα.ne'
  change (if ⟪st.z, st.r⟫_ℝ = 0 then 0 else -⟪st'.z, st'.r⟫_ℝ / ⟪st.z, st.r⟫_ℝ) = _
  rw [hz, hz', inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial]
  by_cases hr0 : st.r = 0
  · simp [hr0]
  · simp [hr0, hα.ne', neg_div, mul_div_mul_left _ _ hαi]

private def CgwInv (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (n : ℕ) : Prop :=
  (∀ k ≤ n, (cgwSeq A b x₀ k).r = b - A.toEuclideanLin (cgwSeq A b x₀ k).x) ∧
  (∀ k ≤ n, (Matrix.symPart A).toEuclideanLin (cgwSeq A b x₀ k).z = (cgwSeq A b x₀ k).r) ∧
  (∀ i j, i < j → j ≤ n → ⟪(cgwSeq A b x₀ j).r, (cgwSeq A b x₀ i).z⟫_ℝ = 0) ∧
  (∀ i j, i < j → j ≤ n → ⟪A.toEuclideanLin (cgwSeq A b x₀ j).p, (cgwSeq A b x₀ i).z⟫_ℝ = 0) ∧
  (∀ k ≤ n, ⟪(cgwSeq A b x₀ k).p, (cgwSeq A b x₀ k).r⟫_ℝ =
    ⟪(cgwSeq A b x₀ k).z, (cgwSeq A b x₀ k).r⟫_ℝ) ∧
  (∀ k < n, ⟪(cgwSeq A b x₀ (k + 1)).p, (cgwSeq A b x₀ k).r⟫_ℝ =
    -⟪(cgwSeq A b x₀ (k + 1)).z, (cgwSeq A b x₀ (k + 1)).r⟫_ℝ) ∧
  (∀ i j, i < j → j ≤ n → ⟪(cgwSeq A b x₀ i).p, (cgwSeq A b x₀ j).r⟫_ℝ = 0) ∧
  (∀ i j, i < j → j ≤ n → ⟪A.toEuclideanLin (cgwSeq A b x₀ j).p, (cgwSeq A b x₀ i).p⟫_ℝ = 0) ∧
  (∀ k ≤ n, ⟪A.toEuclideanLin (cgwSeq A b x₀ k).p, (cgwSeq A b x₀ k).z⟫_ℝ =
    ⟪(Matrix.symPart A).toEuclideanLin (cgwSeq A b x₀ k).p, (cgwSeq A b x₀ k).p⟫_ℝ) ∧
  (∀ k < n, (cgwSeq A b x₀ k).r = 0 →
    (cgwSeq A b x₀ (k + 1)).r = 0 ∧ (cgwSeq A b x₀ (k + 1)).p = 0) ∧
  (∀ k ≤ n, (cgwSeq A b x₀ k).r ≠ 0 →
    0 < ⟪A.toEuclideanLin (cgwSeq A b x₀ k).p, (cgwSeq A b x₀ k).z⟫_ℝ ∧ 0 < cgwAlpha A b x₀ k) ∧
  ((cgwSeq A b x₀ 0).r ≠ 0 → cgwAlpha A b x₀ 0 = 1) ∧
  (∀ k, 0 < k → k ≤ n → (cgwSeq A b x₀ k).r ≠ 0 →
    (cgwAlpha A b x₀ k)⁻¹ + cgwBeta A b x₀ (k - 1) * (cgwAlpha A b x₀ (k - 1))⁻¹ = 1)

private lemma cgwInv_succ_step {A : Matrix I I ℝ} {b x₀ : EuclideanSpace ℝ I} {n : ℕ}
    (ih : CgwInv A b x₀ n)
    (h1 : (cgwSeq A b x₀ (n + 1)).r = b - A.toEuclideanLin (cgwSeq A b x₀ (n + 1)).x)
    (h2 : (Matrix.symPart A).toEuclideanLin (cgwSeq A b x₀ (n + 1)).z =
      (cgwSeq A b x₀ (n + 1)).r)
    (h3 : ∀ i < n + 1, ⟪(cgwSeq A b x₀ (n + 1)).r, (cgwSeq A b x₀ i).z⟫_ℝ = 0)
    (h4 : ∀ i < n + 1, ⟪A.toEuclideanLin (cgwSeq A b x₀ (n + 1)).p, (cgwSeq A b x₀ i).z⟫_ℝ = 0)
    (h5 : ⟪(cgwSeq A b x₀ (n + 1)).p, (cgwSeq A b x₀ (n + 1)).r⟫_ℝ =
      ⟪(cgwSeq A b x₀ (n + 1)).z, (cgwSeq A b x₀ (n + 1)).r⟫_ℝ)
    (h6 : ⟪(cgwSeq A b x₀ (n + 1)).p, (cgwSeq A b x₀ n).r⟫_ℝ =
      -⟪(cgwSeq A b x₀ (n + 1)).z, (cgwSeq A b x₀ (n + 1)).r⟫_ℝ)
    (h7 : ∀ i < n + 1, ⟪(cgwSeq A b x₀ i).p, (cgwSeq A b x₀ (n + 1)).r⟫_ℝ = 0)
    (h8 : ∀ i < n + 1, ⟪A.toEuclideanLin (cgwSeq A b x₀ (n + 1)).p, (cgwSeq A b x₀ i).p⟫_ℝ = 0)
    (h9 : ⟪A.toEuclideanLin (cgwSeq A b x₀ (n + 1)).p, (cgwSeq A b x₀ (n + 1)).z⟫_ℝ =
      ⟪(Matrix.symPart A).toEuclideanLin (cgwSeq A b x₀ (n + 1)).p,
        (cgwSeq A b x₀ (n + 1)).p⟫_ℝ)
    (h10 : (cgwSeq A b x₀ n).r = 0 →
      (cgwSeq A b x₀ (n + 1)).r = 0 ∧ (cgwSeq A b x₀ (n + 1)).p = 0)
    (h11 : (cgwSeq A b x₀ (n + 1)).r ≠ 0 →
      0 < ⟪A.toEuclideanLin (cgwSeq A b x₀ (n + 1)).p, (cgwSeq A b x₀ (n + 1)).z⟫_ℝ ∧
        0 < cgwAlpha A b x₀ (n + 1))
    (h13 : (cgwSeq A b x₀ (n + 1)).r ≠ 0 →
      (cgwAlpha A b x₀ (n + 1))⁻¹ + cgwBeta A b x₀ n * (cgwAlpha A b x₀ n)⁻¹ = 1) :
    CgwInv A b x₀ (n + 1) := by
  have ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := ih
  refine ⟨fun k hk ↦ (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ h1) (fun h ↦ c1 k (by omega)),
    fun k hk ↦ (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ h2) (fun h ↦ c2 k (by omega)),
    fun i j hij hj ↦ (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ h3 i (h ▸ hij))
      (fun h ↦ c3 i j hij (by omega)),
    fun i j hij hj ↦ (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ h4 i (h ▸ hij))
      (fun h ↦ c4 i j hij (by omega)),
    fun k hk ↦ (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ h5) (fun h ↦ c5 k (by omega)),
    fun k hk ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hk)).elim (fun h ↦ h ▸ h6) (fun h ↦ c6 k h),
    fun i j hij hj ↦ (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ h7 i (h ▸ hij))
      (fun h ↦ c7 i j hij (by omega)),
    fun i j hij hj ↦ (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ h8 i (h ▸ hij))
      (fun h ↦ c8 i j hij (by omega)),
    fun k hk ↦ (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ h9) (fun h ↦ c9 k (by omega)),
    fun k hk hk0 ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hk)).elim
      (fun h ↦ h ▸ h10 (h ▸ hk0)) (fun h ↦ c10 k h hk0),
    fun k hk hk0 ↦ (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ h11 (h ▸ hk0))
      (fun h ↦ c11 k (by omega) hk0),
    c12, fun k hk1 hk hk0 ↦ (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ h13 (h ▸ hk0))
      (fun h ↦ c13 k hk1 (by omega) hk0)⟩

private theorem cgwSeq_invariants {A : Matrix I I ℝ} (hH : (Matrix.symPart A).PosDef)
    (b x₀ : EuclideanSpace ℝ I) : ∀ n : ℕ, CgwInv A b x₀ n
  | 0 => by
      have hz0 : (Matrix.symPart A).toEuclideanLin (cgwSeq A b x₀ 0).z = (cgwSeq A b x₀ 0).r := by
        simpa [cgwSeq_zero] using (inv_toEuclideanLin_apply hH.isUnit (b - A.toEuclideanLin x₀)).2
      have hpz0 : ⟪A.toEuclideanLin (cgwSeq A b x₀ 0).p, (cgwSeq A b x₀ 0).z⟫_ℝ =
          ⟪(Matrix.symPart A).toEuclideanLin (cgwSeq A b x₀ 0).p, (cgwSeq A b x₀ 0).p⟫_ℝ := by
        have hp_eq : (cgwSeq A b x₀ 0).p = (cgwSeq A b x₀ 0).z := rfl
        rw [hp_eq, real_inner_comm, real_inner_comm _ (cgwSeq A b x₀ 0).z, inner_symPart_self_eq]
      have hα0_pos : (cgwSeq A b x₀ 0).r ≠ 0 →
          0 < ⟪A.toEuclideanLin (cgwSeq A b x₀ 0).p, (cgwSeq A b x₀ 0).z⟫_ℝ ∧
            0 < cgwAlpha A b x₀ 0 := by
        intro hr0
        have hz0_ne : (cgwSeq A b x₀ 0).z ≠ 0 := fun h ↦ hr0 (by rw [← hz0, h, map_zero])
        have hnum : 0 < ⟪(cgwSeq A b x₀ 0).r, (cgwSeq A b x₀ 0).z⟫_ℝ := by
          rw [← hz0]; exact posDef_inner_pos hH hz0_ne
        have hden : 0 < ⟪A.toEuclideanLin (cgwSeq A b x₀ 0).p, (cgwSeq A b x₀ 0).z⟫_ℝ := by
          rw [hpz0]; exact posDef_inner_pos hH hz0_ne
        refine ⟨hden, ?_⟩
        simp only [cgwAlpha, cgwAlphaFrom, hden.ne', ↓reduceIte]
        exact div_pos hnum hden
      have hα0_one : (cgwSeq A b x₀ 0).r ≠ 0 → cgwAlpha A b x₀ 0 = 1 := fun hr0 ↦ by
        have hden := (hα0_pos hr0).1
        have hnum_eq : ⟪(cgwSeq A b x₀ 0).r, (cgwSeq A b x₀ 0).z⟫_ℝ =
            ⟪A.toEuclideanLin (cgwSeq A b x₀ 0).p, (cgwSeq A b x₀ 0).z⟫_ℝ := by
          rw [hpz0, show (cgwSeq A b x₀ 0).p = (cgwSeq A b x₀ 0).z from rfl, hz0, real_inner_comm]
        simp only [cgwAlpha, cgwAlphaFrom, hden.ne', ↓reduceIte, hnum_eq, div_self hden.ne']
      refine ⟨fun k hk ↦ by cases Nat.eq_zero_of_le_zero hk; rfl,
        fun k hk ↦ by cases Nat.eq_zero_of_le_zero hk; exact hz0,
        fun _ _ _ h' ↦ by omega, fun _ _ _ h' ↦ by omega,
        fun k hk ↦ by cases Nat.eq_zero_of_le_zero hk; rfl,
        fun _ h ↦ by omega, fun _ _ _ h' ↦ by omega, fun _ _ _ h' ↦ by omega,
        fun k hk ↦ by cases Nat.eq_zero_of_le_zero hk; exact hpz0,
        fun _ h ↦ by omega, fun k hk ↦ by cases Nat.eq_zero_of_le_zero hk; exact hα0_pos,
        hα0_one, fun _ _ _ ↦ by omega⟩
  | n + 1 => by
      have ih := cgwSeq_invariants hH b x₀ n
      have ⟨ihr, ihHz, ihrz, ihApz, ihpr, ihpr_prev, _, _, ihApz_self, ihzero,
        ihpos, ihα0, ihα_inv⟩ := ih
      set st := cgwSeq A b x₀ n
      set st1 := cgwSeq A b x₀ (n + 1)
      have hα_def : cgwAlpha A b x₀ n = cgwAlphaFrom A st := rfl
      have hβ_def : cgwBeta A b x₀ n =
          if ⟪st.z, st.r⟫_ℝ = 0 then 0 else -⟪st1.z, st1.r⟫_ℝ / ⟪st.z, st.r⟫_ℝ := rfl
      have hx1 : st1.x = st.x + cgwAlpha A b x₀ n • st.p := rfl
      have hr1 : st1.r = st.r - cgwAlpha A b x₀ n • A.toEuclideanLin st.p := rfl
      have hz1 : st1.z = (Matrix.symPart A)⁻¹.toEuclideanLin st1.r := rfl
      have hp1 : st1.p = st1.z + cgwBeta A b x₀ n • st.p := rfl
      have hr1_sub : st1.r = b - A.toEuclideanLin st1.x := by
        rw [hr1, hx1, map_add, map_smul, ihr n le_rfl]; abel
      have hHz1 : (Matrix.symPart A).toEuclideanLin st1.z = st1.r :=
        (inv_toEuclideanLin_apply hH.isUnit _).2
      have hzr_symm : ∀ a c, a ≤ n + 1 → c ≤ n + 1 →
          ⟪(cgwSeq A b x₀ a).z, (cgwSeq A b x₀ c).r⟫_ℝ =
            ⟪(cgwSeq A b x₀ a).r, (cgwSeq A b x₀ c).z⟫_ℝ := by
        intro a c ha hc
        have haH : (Matrix.symPart A).toEuclideanLin (cgwSeq A b x₀ a).z =
            (cgwSeq A b x₀ a).r :=
          (eq_or_lt_of_le ha).elim (fun h ↦ h ▸ hHz1) (fun h ↦ ihHz a (Nat.lt_succ_iff.mp h))
        have hcH : (Matrix.symPart A).toEuclideanLin (cgwSeq A b x₀ c).z =
            (cgwSeq A b x₀ c).r :=
          (eq_or_lt_of_le hc).elim (fun h ↦ h ▸ hHz1) (fun h ↦ ihHz c (Nat.lt_succ_iff.mp h))
        rw [← hcH, ← haH, inner_symPart_eq]
      by_cases hrn0 : st.r = 0
      · have hzn0 : st.z = 0 := by
          calc
            st.z = (Matrix.symPart A)⁻¹.toEuclideanLin ((Matrix.symPart A).toEuclideanLin st.z) :=
              (inv_toEuclideanLin_apply hH.isUnit _).1.symm
            _ = 0 := by rw [ihHz n le_rfl, hrn0, map_zero]
        have hα0 : cgwAlpha A b x₀ n = 0 := by simp [hα_def, cgwAlphaFrom, hzn0]
        have hr1_0 : (cgwSeq A b x₀ (n + 1)).r = 0 := by
          change st1.r = 0; rw [hr1, hrn0, hα0, zero_smul, sub_zero]
        have hz1_0 : (cgwSeq A b x₀ (n + 1)).z = 0 := by
          change st1.z = 0; rw [hz1, hr1_0, map_zero]
        have hβ0 : cgwBeta A b x₀ n = 0 := by simp [hβ_def, hzn0]
        have hp1_0 : (cgwSeq A b x₀ (n + 1)).p = 0 := by
          change st1.p = 0; rw [hp1, hz1_0, hβ0, zero_smul, add_zero]
        have hrn0' : (cgwSeq A b x₀ n).r = 0 := hrn0
        exact cgwInv_succ_step ih hr1_sub hHz1 (fun _ _ ↦ by rw [hr1_0, inner_zero_left])
          (fun _ _ ↦ by rw [hp1_0, map_zero, inner_zero_left])
          (by rw [hr1_0, inner_zero_right, inner_zero_right])
          (by rw [hrn0', hr1_0, inner_zero_right, inner_zero_right, neg_zero])
          (fun _ _ ↦ by rw [hr1_0, inner_zero_right])
          (fun _ _ ↦ by rw [hp1_0, map_zero, inner_zero_left])
          (by rw [hp1_0, map_zero, map_zero, inner_zero_left, inner_zero_left])
          (fun _ ↦ ⟨hr1_0, hp1_0⟩) (fun h ↦ (h hr1_0).elim) (fun h ↦ (h hr1_0).elim)
      · have hr_ne : ∀ k ≤ n, (cgwSeq A b x₀ k).r ≠ 0 := by
          intro k hk h0
          have hstep : ∀ m, k ≤ m → m ≤ n → (cgwSeq A b x₀ m).r = 0 := by
            intro m hm1 hm2
            induction m, hm1 using Nat.le_induction with
            | base => exact h0
            | succ t _ iht => exact (ihzero t (by omega) (iht (by omega))).1
          exact hrn0 (hstep n hk le_rfl)
        have hpos_all := fun k hk ↦ ihpos k hk (hr_ne k hk)
        have hz_ne : ∀ k ≤ n, (cgwSeq A b x₀ k).z ≠ 0 := fun k hk h0 ↦
          hr_ne k hk (by rw [← ihHz k hk, h0, map_zero])
        have hzr_pos : ∀ k ≤ n, 0 < ⟪(cgwSeq A b x₀ k).z, (cgwSeq A b x₀ k).r⟫_ℝ := fun k hk ↦ by
          rw [← ihHz k hk, real_inner_comm]; exact posDef_inner_pos hH (hz_ne k hk)
        have hrz_new : ∀ i, i < n + 1 → ⟪st1.r, (cgwSeq A b x₀ i).z⟫_ℝ = 0 := by
          intro i hi
          rw [hr1, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
          · have hden := (hpos_all n le_rfl).1
            have hα_eq : cgwAlpha A b x₀ n =
                ⟪st.r, st.z⟫_ℝ / ⟪A.toEuclideanLin st.p, st.z⟫_ℝ := by
              change (if ⟪A.toEuclideanLin st.p, st.z⟫_ℝ = 0 then 0 else
                ⟪st.r, st.z⟫_ℝ / ⟪A.toEuclideanLin st.p, st.z⟫_ℝ) = _
              split_ifs with h0
              · exact (hden.ne' h0).elim
              · rfl
            rw [heq, hα_eq, div_mul_cancel₀ _ hden.ne', sub_self]
          · rw [ihrz i n hlt le_rfl, ihApz i n hlt le_rfl, mul_zero, sub_zero]
        have hp_r_new : ∀ i, i < n + 1 → ⟪(cgwSeq A b x₀ i).p, st1.r⟫_ℝ = 0 := by
          intro i hi
          induction i with
          | zero =>
              change ⟪(cgwSeq A b x₀ 0).z, st1.r⟫_ℝ = 0
              rw [real_inner_comm]
              exact hrz_new 0 (Nat.succ_pos n)
          | succ m ihm =>
              have hp_m : (cgwSeq A b x₀ (m + 1)).p = (cgwSeq A b x₀ (m + 1)).z +
                  cgwBeta A b x₀ m • (cgwSeq A b x₀ m).p := rfl
              rw [hp_m, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
                ihm (Nat.lt_of_succ_lt hi), mul_zero, add_zero, real_inner_comm]
              exact hrz_new (m + 1) hi
        have hpr1 : ⟪st1.p, st1.r⟫_ℝ = ⟪st1.z, st1.r⟫_ℝ := by
          rw [hp1, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
            hp_r_new n (Nat.lt_succ_self n), mul_zero, add_zero]
        have hpr_prev_new : ⟪st1.p, st.r⟫_ℝ = -⟪st1.z, st1.r⟫_ℝ := by
          have hzrn := hzr_pos n le_rfl
          have hβ_eq : cgwBeta A b x₀ n = -⟪st1.z, st1.r⟫_ℝ / ⟪st.z, st.r⟫_ℝ := by
            change (if ⟪st.z, st.r⟫_ℝ = 0 then 0 else -⟪st1.z, st1.r⟫_ℝ / ⟪st.z, st.r⟫_ℝ) = _
            split_ifs with h0
            · exact (hzrn.ne' h0).elim
            · rfl
          have hz1_rn : ⟪st1.z, st.r⟫_ℝ = 0 := by
            rw [hzr_symm (n + 1) n le_rfl (Nat.le_succ _)]
            exact hrz_new n (Nat.lt_succ_self n)
          rw [hp1, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial, hz1_rn,
            zero_add, ihpr n le_rfl, hβ_eq, div_mul_cancel₀ _ hzrn.ne']
        have hz1_p_new : ∀ i, i < n + 1 → ⟪st1.z, (cgwSeq A b x₀ i).r⟫_ℝ = 0 := fun i hi ↦ by
          rw [hzr_symm (n + 1) i le_rfl hi.le]; exact hrz_new i hi
        have hAp_span_r : ∀ k < n + 1,
            A.toEuclideanLin (cgwSeq A b x₀ k).p =
              (cgwAlpha A b x₀ k)⁻¹ • ((cgwSeq A b x₀ k).r - (cgwSeq A b x₀ (k + 1)).r) := by
          intro k hk
          have hrk1 : (cgwSeq A b x₀ (k + 1)).r =
              (cgwSeq A b x₀ k).r - cgwAlpha A b x₀ k • A.toEuclideanLin (cgwSeq A b x₀ k).p := rfl
          have hαk := (hpos_all k (Nat.lt_succ_iff.mp hk)).2.ne'
          rw [hrk1, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hαk, one_smul]
        have hApz_lt : ∀ i, i < n → ⟪A.toEuclideanLin st1.p, (cgwSeq A b x₀ i).z⟫_ℝ = 0 := by
          intro i hi
          have hβ_zero : cgwBeta A b x₀ n * ⟪A.toEuclideanLin st.p, (cgwSeq A b x₀ i).z⟫_ℝ = 0 := by
            rw [ihApz i n hi le_rfl, mul_zero]
          have hAT : ⟪A.toEuclideanLin st1.z, (cgwSeq A b x₀ i).z⟫_ℝ =
              ⟪st1.z, Aᵀ.toEuclideanLin (cgwSeq A b x₀ i).z⟫_ℝ := by
            rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]
          have hAT_mem : ⟪st1.z, Aᵀ.toEuclideanLin (cgwSeq A b x₀ i).z⟫_ℝ = 0 := by
            rw [transpose_toEuclideanLin_eq_symPart, inner_sub_right, inner_smul_right,
              ihHz i (by omega), hz1_p_new i (by omega), mul_zero, zero_sub, neg_eq_zero]
            cases i with
            | zero =>
                change ⟪st1.z, A.toEuclideanLin (cgwSeq A b x₀ 0).p⟫_ℝ = 0
                rw [hAp_span_r 0 (Nat.succ_pos n), inner_smul_right, inner_sub_right,
                  hz1_p_new 0 (Nat.succ_pos n), hz1_p_new 1 (by omega), sub_self, mul_zero]
            | succ m =>
                have hz_diff : (cgwSeq A b x₀ (m + 1)).z = (cgwSeq A b x₀ (m + 1)).p -
                    cgwBeta A b x₀ m • (cgwSeq A b x₀ m).p := by
                  have hp_m : (cgwSeq A b x₀ (m + 1)).p = (cgwSeq A b x₀ (m + 1)).z +
                      cgwBeta A b x₀ m • (cgwSeq A b x₀ m).p := rfl
                  rw [hp_m]; abel
                rw [hz_diff, map_sub, map_smul, hAp_span_r (m + 1) (by omega),
                  hAp_span_r m (by omega)]
                simp only [inner_sub_right, inner_smul_right, hz1_p_new m (by omega),
                  hz1_p_new (m + 1) (by omega), hz1_p_new (m + 2) (by omega), sub_self, mul_zero]
          rw [hp1, map_add, map_smul, inner_add_left, inner_smul_left, starRingEnd_apply,
            star_trivial, hβ_zero, add_zero, hAT, hAT_mem]
        have hApz_top : ⟪A.toEuclideanLin st1.p, st.z⟫_ℝ = 0 := by
          rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm,
            transpose_toEuclideanLin_eq_symPart, ihHz n le_rfl]
          cases n with
          | zero =>
              have hα0 := ihα0 (hr_ne 0 le_rfl)
              have hAp0 : A.toEuclideanLin (cgwSeq A b x₀ 0).z =
                  (cgwSeq A b x₀ 0).r - st1.r := by
                change A.toEuclideanLin (cgwSeq A b x₀ 0).p = _
                rw [hAp_span_r 0 (Nat.succ_pos 0), hα0, inv_one, one_smul]
              rw [hAp0, show (2 : ℝ) • st.r - (st.r - st1.r) = st.r + st1.r by module,
                inner_add_right, hpr_prev_new, hpr1, neg_add_cancel]
          | succ m =>
              have hz_diff : st.z = st.p - cgwBeta A b x₀ m • (cgwSeq A b x₀ m).p := by
                have hp_m : st.p = st.z + cgwBeta A b x₀ m • (cgwSeq A b x₀ m).p := rfl
                rw [hp_m]; abel
              have hp1_rm : ⟪st1.p, (cgwSeq A b x₀ m).r⟫_ℝ = ⟪st1.z, st1.r⟫_ℝ := by
                have hz1_rm : ⟪st1.z, (cgwSeq A b x₀ m).r⟫_ℝ = 0 := hz1_p_new m (by omega)
                have hβ_eq : cgwBeta A b x₀ (m + 1) =
                    -⟪st1.z, st1.r⟫_ℝ / ⟪st.z, st.r⟫_ℝ := by
                  change (if ⟪st.z, st.r⟫_ℝ = 0 then 0 else -⟪st1.z, st1.r⟫_ℝ / ⟪st.z, st.r⟫_ℝ) = _
                  split_ifs with h0
                  · exact ((hzr_pos (m + 1) le_rfl).ne' h0).elim
                  · rfl
                rw [hp1, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
                  hz1_rm, zero_add, ihpr_prev m (Nat.lt_succ_self m), hβ_eq]
                change cgwBeta A b x₀ (m + 1) = -⟪st1.z, st1.r⟫_ℝ / ⟪st.z, st.r⟫_ℝ at hβ_eq
                have hne : ⟪st.z, st.r⟫_ℝ ≠ 0 := (hzr_pos (m + 1) le_rfl).ne'
                field_simp [hne]; ring
              have hpr_p' : ⟪st1.p, (cgwSeq A b x₀ (m + 1)).r⟫_ℝ = -⟪st1.z, st1.r⟫_ℝ := hpr_prev_new
              have hpr1' : ⟪st1.p, (cgwSeq A b x₀ (m + 1 + 1)).r⟫_ℝ = ⟪st1.z, st1.r⟫_ℝ := hpr1
              change ⟪st1.p, (2 : ℝ) • (cgwSeq A b x₀ (m + 1)).r -
                A.toEuclideanLin (cgwSeq A b x₀ (m + 1)).z⟫_ℝ = 0
              rw [hz_diff, map_sub, map_smul, hAp_span_r (m + 1) (by omega),
                hAp_span_r m (by omega)]
              simp only [inner_sub_right, inner_smul_right, hpr_p', hpr1', hp1_rm]
              have hinv_sum := ihα_inv (m + 1) (Nat.succ_pos m) le_rfl (hr_ne (m + 1) le_rfl)
              simp only [Nat.add_sub_cancel] at hinv_sum
              have hcomb : 2 * ((cgwAlpha A b x₀ (m + 1))⁻¹ +
                  cgwBeta A b x₀ m * (cgwAlpha A b x₀ m)⁻¹ - 1) = 0 := by rw [hinv_sum]; ring
              calc
                2 * -⟪st1.z, st1.r⟫_ℝ - ((cgwAlpha A b x₀ (m + 1))⁻¹ * (-⟪st1.z, st1.r⟫_ℝ -
                    ⟪st1.z, st1.r⟫_ℝ) - cgwBeta A b x₀ m * ((cgwAlpha A b x₀ m)⁻¹ *
                    (⟪st1.z, st1.r⟫_ℝ - -⟪st1.z, st1.r⟫_ℝ)))
                    = (2 * ((cgwAlpha A b x₀ (m + 1))⁻¹ +
                        cgwBeta A b x₀ m * (cgwAlpha A b x₀ m)⁻¹ - 1)) * ⟪st1.z, st1.r⟫_ℝ := by ring
                _ = 0 := by rw [hcomb, zero_mul]
        have hApz_new : ∀ i, i < n + 1 → ⟪A.toEuclideanLin st1.p, (cgwSeq A b x₀ i).z⟫_ℝ = 0 :=
          fun i hi ↦ by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
            · exact hApz_top
            · exact hApz_lt i hlt
        have hApp_new : ∀ i, i < n + 1 → ⟪A.toEuclideanLin st1.p, (cgwSeq A b x₀ i).p⟫_ℝ = 0 := by
          intro i hi
          induction i with
          | zero => exact hApz_new 0 (Nat.succ_pos n)
          | succ m ihm =>
              have hp_m : (cgwSeq A b x₀ (m + 1)).p = (cgwSeq A b x₀ (m + 1)).z +
                  cgwBeta A b x₀ m • (cgwSeq A b x₀ m).p := rfl
              rw [hp_m, inner_add_right, inner_smul_right, hApz_new (m + 1) hi,
                ihm (Nat.lt_of_succ_lt hi), mul_zero, add_zero]
        have hApz_self1 : ⟪A.toEuclideanLin st1.p, st1.z⟫_ℝ =
            ⟪(Matrix.symPart A).toEuclideanLin st1.p, st1.p⟫_ℝ := by
          have hz_eq : st1.z = st1.p - cgwBeta A b x₀ n • st.p := by rw [hp1]; abel
          rw [hz_eq, inner_sub_right, inner_smul_right, hApp_new n (Nat.lt_succ_self n),
            mul_zero, sub_zero, inner_symPart_self_eq]
        have hα_pos1 : st1.r ≠ 0 →
            0 < ⟪A.toEuclideanLin st1.p, st1.z⟫_ℝ ∧ 0 < cgwAlpha A b x₀ (n + 1) := by
          intro hr1_ne
          have hz1_ne : st1.z ≠ 0 := fun h ↦ hr1_ne (by rw [← hHz1, h, map_zero])
          have hz1r1_pos : 0 < ⟪st1.z, st1.r⟫_ℝ := by
            rw [← hHz1, real_inner_comm]; exact posDef_inner_pos hH hz1_ne
          have hp1_ne : st1.p ≠ 0 := fun h ↦ by
            have h0 : ⟪st1.p, st1.r⟫_ℝ = 0 := by rw [h, inner_zero_left]
            rw [hpr1] at h0; linarith
          have hden : 0 < ⟪A.toEuclideanLin st1.p, st1.z⟫_ℝ := by
            rw [hApz_self1]; exact posDef_inner_pos hH hp1_ne
          have hr1z1_pos : 0 < ⟪st1.r, st1.z⟫_ℝ := by rwa [real_inner_comm]
          refine ⟨hden, ?_⟩
          change 0 < cgwAlphaFrom A st1
          simp only [cgwAlphaFrom, hden.ne', ↓reduceIte]
          exact div_pos hr1z1_pos hden
        have hα_inv1 : st1.r ≠ 0 →
            (cgwAlpha A b x₀ (n + 1))⁻¹ + cgwBeta A b x₀ n * (cgwAlpha A b x₀ n)⁻¹ = 1 := by
          intro hr1_ne
          have hz1_ne : st1.z ≠ 0 := fun h ↦ hr1_ne (by rw [← hHz1, h, map_zero])
          have hz1r1_pos : 0 < ⟪st1.z, st1.r⟫_ℝ := by
            rw [← hHz1, real_inner_comm]; exact posDef_inner_pos hH hz1_ne
          have hden1 := (hα_pos1 hr1_ne).1
          have hα1_inv : (cgwAlpha A b x₀ (n + 1))⁻¹ =
              ⟪A.toEuclideanLin st1.p, st1.z⟫_ℝ / ⟪st1.r, st1.z⟫_ℝ := by
            change (cgwAlphaFrom A st1)⁻¹ = _
            simp only [cgwAlphaFrom, hden1.ne', ↓reduceIte, inv_div]
          have hden0 := (hpos_all n le_rfl).1
          have hα0_inv : (cgwAlpha A b x₀ n)⁻¹ =
              ⟪A.toEuclideanLin st.p, st.z⟫_ℝ / ⟪st.r, st.z⟫_ℝ := by
            change (if ⟪A.toEuclideanLin st.p, st.z⟫_ℝ = 0 then 0 else
              ⟪st.r, st.z⟫_ℝ / ⟪A.toEuclideanLin st.p, st.z⟫_ℝ)⁻¹ = _
            split_ifs with h0
            · exact (hden0.ne' h0).elim
            · rw [inv_div]
          have hβ_eq : cgwBeta A b x₀ n = -⟪st1.z, st1.r⟫_ℝ / ⟪st.z, st.r⟫_ℝ := by
            change (if ⟪st.z, st.r⟫_ℝ = 0 then 0 else -⟪st1.z, st1.r⟫_ℝ / ⟪st.z, st.r⟫_ℝ) = _
            split_ifs with h0
            · exact ((hzr_pos n le_rfl).ne' h0).elim
            · rfl
          have hHp1_expand : ⟪(Matrix.symPart A).toEuclideanLin st1.p, st1.p⟫_ℝ =
              ⟪st1.r, st1.z⟫_ℝ + (cgwBeta A b x₀ n) ^ 2 * ⟪A.toEuclideanLin st.p, st.z⟫_ℝ := by
            have hHpn : ⟪(Matrix.symPart A).toEuclideanLin st.p, st1.z⟫_ℝ = 0 := by
              rw [inner_symPart_eq, hHz1]
              change ⟪(cgwSeq A b x₀ n).p, st1.r⟫_ℝ = 0
              exact hp_r_new n (Nat.lt_succ_self n)
            have hrp0 : ⟪st1.r, st.p⟫_ℝ = 0 := by
              change ⟪st1.r, (cgwSeq A b x₀ n).p⟫_ℝ = 0
              rw [real_inner_comm]; exact hp_r_new n (Nat.lt_succ_self n)
            have hApz_n : ⟪(Matrix.symPart A).toEuclideanLin st.p, st.p⟫_ℝ =
                ⟪A.toEuclideanLin st.p, st.z⟫_ℝ := (ihApz_self n le_rfl).symm
            rw [hp1, map_add, map_smul]
            simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              starRingEnd_apply, star_trivial, hHz1, hrp0, hHpn, hApz_n]
            ring
          change (cgwAlpha A b x₀ (n + 1))⁻¹ + cgwBeta A b x₀ n * (cgwAlpha A b x₀ n)⁻¹ = 1
          rw [hα1_inv, show ⟪A.toEuclideanLin st1.p, st1.z⟫_ℝ =
            ⟪(Matrix.symPart A).toEuclideanLin st1.p, st1.p⟫_ℝ from hApz_self1,
            hHp1_expand, hα0_inv, hβ_eq]
          have hne1 : ⟪st1.r, st1.z⟫_ℝ ≠ 0 := by rw [real_inner_comm]; exact hz1r1_pos.ne'
          have hne0 : ⟪st.r, st.z⟫_ℝ ≠ 0 := by rw [real_inner_comm]; exact (hzr_pos n le_rfl).ne'
          have hcomm0 : ⟪st.z, st.r⟫_ℝ = ⟪st.r, st.z⟫_ℝ := real_inner_comm _ _
          have hcomm1 : ⟪st1.z, st1.r⟫_ℝ = ⟪st1.r, st1.z⟫_ℝ := real_inner_comm _ _
          rw [hcomm0, hcomm1]
          field_simp [hne1, hne0]; ring
        exact cgwInv_succ_step ih hr1_sub hHz1 hrz_new hApz_new hpr1 hpr_prev_new hp_r_new hApp_new
          hApz_self1 (fun h ↦ (hrn0 h).elim) hα_pos1 hα_inv1

/-- Residual invariant `r_j = b - A x_j` in CGW when `(Matrix.symPart A).PosDef`. -/
theorem cgwSeq_r_eq_sub {A : Matrix I I ℝ} (hH : (Matrix.symPart A).PosDef)
    (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    (cgwSeq A b x₀ j).r = b - A.toEuclideanLin (cgwSeq A b x₀ j).x :=
  (cgwSeq_invariants hH b x₀ j).1 j le_rfl

/-- Preconditioning invariant `Matrix.symPart A * z_j = r_j` in CGW. -/
theorem cgwSeq_symPart_z_eq {A : Matrix I I ℝ} (hH : (Matrix.symPart A).PosDef)
    (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    (Matrix.symPart A).toEuclideanLin (cgwSeq A b x₀ j).z = (cgwSeq A b x₀ j).r :=
  (cgwSeq_invariants hH b x₀ j).2.1 j le_rfl

/-- CGW `H⁻¹`-biorthogonality of residuals: `⟪r_j, z_i⟫_ℝ = 0` for all `i ≠ j`. -/
theorem cgwSeq_inner_r_z_eq_zero {A : Matrix I I ℝ} (hH : (Matrix.symPart A).PosDef)
    (b x₀ : EuclideanSpace ℝ I) {i j : ℕ} (hij : i ≠ j) :
    ⟪(cgwSeq A b x₀ j).r, (cgwSeq A b x₀ i).z⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (cgwSeq_invariants hH b x₀ j).2.2.1 i j hlt le_rfl
  · rw [← cgwSeq_symPart_z_eq hH b x₀ j, inner_symPart_eq,
      cgwSeq_symPart_z_eq hH b x₀ i, real_inner_comm]
    exact (cgwSeq_invariants hH b x₀ i).2.2.1 j i hgt le_rfl

/-- CGW direction orthogonality `⟪A p_j, z_i⟫_ℝ = 0` for `i < j`. -/
theorem cgwSeq_inner_toEuclideanLin_p_z_eq_zero {A : Matrix I I ℝ} (hH : (Matrix.symPart A).PosDef)
    (b x₀ : EuclideanSpace ℝ I) {i j : ℕ} (hij : i < j) :
    ⟪A.toEuclideanLin (cgwSeq A b x₀ j).p, (cgwSeq A b x₀ i).z⟫_ℝ = 0 :=
  (cgwSeq_invariants hH b x₀ j).2.2.2.1 i j hij le_rfl

/-- CGW step-size identity `α_n⁻¹ + β_{n-1} α_{n-1}⁻¹ = 1` for `0 < n` whenever `r_n ≠ 0`. -/
theorem cgwSeq_alpha_inv_add {A : Matrix I I ℝ} (hH : (Matrix.symPart A).PosDef)
    (b x₀ : EuclideanSpace ℝ I) {n : ℕ} (hn : 0 < n) (hr : (cgwSeq A b x₀ n).r ≠ 0) :
    (cgwAlpha A b x₀ n)⁻¹ + cgwBeta A b x₀ (n - 1) * (cgwAlpha A b x₀ (n - 1))⁻¹ = 1 :=
  (cgwSeq_invariants hH b x₀ n).2.2.2.2.2.2.2.2.2.2.2.2 n hn le_rfl hr

/-- For `IsShiftedSkewSymm A α` with `0 < α`, CGW residuals are mutually orthogonal:
`⟪r_j, r_i⟫_ℝ = 0` for all `i ≠ j`. -/
theorem cgwSeq_inner_r_r_eq_zero_of_sss {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α)
    (hα : 0 < α) (b x₀ : EuclideanSpace ℝ I) {i j : ℕ} (hij : i ≠ j) :
    ⟪(cgwSeq A b x₀ j).r, (cgwSeq A b x₀ i).r⟫_ℝ = 0 := by
  have hH := hA.posDef_symPart_of_pos hα
  have hz := cgwSeq_inner_r_z_eq_zero hH b x₀ hij
  rw [cgwSeq_sss_z_eq hA hα, inner_smul_right] at hz
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hα.ne')

private lemma cgwSeq_krylov_memberships {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α)
    (hα : 0 < α) (b x₀ : EuclideanSpace ℝ I) :
    ∀ j : ℕ,
      (cgwSeq A b x₀ j).x - x₀ ∈
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j ∧
      (cgwSeq A b x₀ j).r ∈
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (j + 1) ∧
      (cgwSeq A b x₀ j).p ∈
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (j + 1)
  | 0 => by
      have hz0 : (cgwSeq A b x₀ 0).z = α⁻¹ • (b - A.toEuclideanLin x₀) := by
        rw [cgwSeq_sss_z_eq hA hα]; rfl
      refine ⟨by simp, Module.End.mem_krylovSubspace_self (Nat.le_refl 1), ?_⟩
      change (cgwSeq A b x₀ 0).z ∈ _
      rw [hz0]
      exact Submodule.smul_mem _ _ (Module.End.mem_krylovSubspace_self (Nat.le_refl 1))
  | j + 1 => by
      obtain ⟨ihx, ihr, ihp⟩ := cgwSeq_krylov_memberships hA hα b x₀ j
      set r₀ := b - A.toEuclideanLin x₀
      set K := Module.End.krylovSubspace A.toEuclideanLin r₀
      have hx1 : (cgwSeq A b x₀ (j + 1)).x - x₀ =
          ((cgwSeq A b x₀ j).x - x₀) + cgwAlpha A b x₀ j • (cgwSeq A b x₀ j).p := by
        change ((cgwSeq A b x₀ j).x + cgwAlpha A b x₀ j • (cgwSeq A b x₀ j).p) - x₀ = _; abel
      have hx_mem : (cgwSeq A b x₀ (j + 1)).x - x₀ ∈ K (j + 1) := by
        rw [hx1]
        exact Submodule.add_mem _ (Module.End.krylovSubspace_mono _ _ (Nat.le_succ j) ihx)
          (Submodule.smul_mem _ _ ihp)
      have hr_mem : (cgwSeq A b x₀ (j + 1)).r ∈ K (j + 2) := by
        change (cgwSeq A b x₀ j).r - cgwAlpha A b x₀ j • A.toEuclideanLin (cgwSeq A b x₀ j).p ∈ _
        exact Submodule.sub_mem _ (Module.End.krylovSubspace_mono _ _ (Nat.le_succ _) ihr)
          (Submodule.smul_mem _ _ (map_krylovSubspace_le_succ _ _ _ (Submodule.mem_map_of_mem ihp)))
      have hp_mem : (cgwSeq A b x₀ (j + 1)).p ∈ K (j + 2) := by
        change (cgwSeq A b x₀ (j + 1)).z + cgwBeta A b x₀ j • (cgwSeq A b x₀ j).p ∈ _
        rw [cgwSeq_sss_z_eq hA hα]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hr_mem)
          (Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono _ _ (Nat.le_succ _) ihp))
      exact ⟨hx_mem, hr_mem, hp_mem⟩

theorem cgwSeq_x_sub_mem_krylovSubspace {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α)
    (hα : 0 < α) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    (cgwSeq A b x₀ j).x - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j :=
  (cgwSeq_krylov_memberships hA hα b x₀ j).1

private lemma krylovSubspace_le_span_cgwSeq_r {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hα : 0 < α) (b x₀ : EuclideanSpace ℝ I) :
    ∀ j : ℕ, (∀ m < j, (cgwSeq A b x₀ m).r ≠ 0) →
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j ≤
        Submodule.span ℝ ((fun k ↦ (cgwSeq A b x₀ k).r) '' Set.Iio j)
  | 0, _ => by simp
  | 1, _ => by
      rw [Module.End.krylovSubspace_one, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨0, Set.mem_Iio.mpr Nat.zero_lt_one, rfl⟩
  | n + 2, hr => by
      have hH := hA.posDef_symPart_of_pos hα
      have inv := cgwSeq_invariants hH b x₀ (n + 1)
      have ih := krylovSubspace_le_span_cgwSeq_r hA hα b x₀ (n + 1) fun m hm ↦ hr m (by omega)
      change Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (n + 1 + 1) ≤ _
      rw [krylovSubspace_succ_eq_sup_map]
      refine sup_le ?_ ((Submodule.map_mono ih).trans ?_)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨0, Set.mem_Iio.mpr (Nat.succ_pos _), rfl⟩
      · rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        dsimp only
        have hk_lt : k < n + 1 := hk
        have hAp : ∀ m ≤ k, A.toEuclideanLin (cgwSeq A b x₀ m).p ∈
            Submodule.span ℝ ((fun t ↦ (cgwSeq A b x₀ t).r) '' Set.Iio (n + 2)) := by
          intro m hm
          have hαm := (inv.2.2.2.2.2.2.2.2.2.2.1 m (hm.trans hk_lt.le)
            (hr m (by omega))).2.ne'
          have hr_step : (cgwSeq A b x₀ (m + 1)).r =
              (cgwSeq A b x₀ m).r - cgwAlpha A b x₀ m • A.toEuclideanLin (cgwSeq A b x₀ m).p := rfl
          have hAp_eq : A.toEuclideanLin (cgwSeq A b x₀ m).p =
              (cgwAlpha A b x₀ m)⁻¹ • ((cgwSeq A b x₀ m).r - (cgwSeq A b x₀ (m + 1)).r) := by
            rw [hr_step, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hαm, one_smul]
          rw [hAp_eq]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _
            (Submodule.subset_span ⟨m, Set.mem_Iio.mpr (by omega), rfl⟩)
            (Submodule.subset_span ⟨m + 1, Set.mem_Iio.mpr (by omega), rfl⟩))
        have hr_eq : (cgwSeq A b x₀ k).r = α • (cgwSeq A b x₀ k).z := by
          rw [cgwSeq_sss_z_eq hA hα, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
        rw [hr_eq, map_smul]
        refine Submodule.smul_mem _ _ ?_
        cases k with
        | zero => exact hAp 0 le_rfl
        | succ m =>
            have hz_eq : (cgwSeq A b x₀ (m + 1)).z =
                (cgwSeq A b x₀ (m + 1)).p - cgwBeta A b x₀ m • (cgwSeq A b x₀ m).p := by
              have hp : (cgwSeq A b x₀ (m + 1)).p =
                  (cgwSeq A b x₀ (m + 1)).z + cgwBeta A b x₀ m • (cgwSeq A b x₀ m).p := rfl
              rw [hp]; abel
            rw [hz_eq, map_sub, map_smul]
            exact Submodule.sub_mem _ (hAp (m + 1) le_rfl)
              (Submodule.smul_mem _ _ (hAp m (Nat.le_succ m)))

/-- **CGW Galerkin orthogonality on shifted skew-symmetric systems**: for `IsShiftedSkewSymm A α`
with `0 < α`, the `j`-th CGW residual satisfies `r_j ⊥ K_j(A, r₀)`. -/
theorem cgwSeq_r_inner_krylovSubspace_eq_zero_of_sss {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hα : 0 < α) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j,
      ⟪(cgwSeq A b x₀ j).r, w⟫_ℝ = 0 := by
  have hH := hA.posDef_symPart_of_pos hα
  by_cases hr_zero : ∃ m < j, (cgwSeq A b x₀ m).r = 0
  · rcases hr_zero with ⟨m, hm, hm0⟩
    have hrj0 : (cgwSeq A b x₀ j).r = 0 := by
      have inv := cgwSeq_invariants hH b x₀ j
      induction j with
      | zero => omega
      | succ k ih =>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
          · exact (inv.2.2.2.2.2.2.2.2.2.1 m (Nat.lt_succ_self m) hm0).1
          · exact (inv.2.2.2.2.2.2.2.2.2.1 k (Nat.lt_succ_self k)
              (ih hlt (cgwSeq_invariants hH b x₀ k))).1
    intro w _; simp [hrj0]
  · push Not at hr_zero
    intro w hw
    have hw_mem := krylovSubspace_le_span_cgwSeq_r hA hα b x₀ j hr_zero hw
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
        rw [inner_add_right, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw_mem
    rintro _ ⟨k, hk, rfl⟩
    exact cgwSeq_inner_r_r_eq_zero_of_sss hA hα b x₀ (ne_of_lt (Set.mem_Iio.mp hk))

/-- **Uniqueness of the CGW Galerkin iterate** on shifted skew-symmetric systems (`0 < α`): any
`y ∈ x₀ + K_j(A, r₀)` whose residual `b - A y` is orthogonal to `K_j(A, r₀)` equals
`(cgwSeq A b x₀ j).x`. -/
theorem eq_cgwSeq_x_of_galerkin_of_sss {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α)
    (hα : 0 < α) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) {y : EuclideanSpace ℝ I}
    (hy : y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j)
    (horth : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j,
      ⟪b - A.toEuclideanLin y, w⟫_ℝ = 0) :
    y = (cgwSeq A b x₀ j).x := by
  have hH := hA.posDef_symPart_of_pos hα
  set u := y - (cgwSeq A b x₀ j).x
  have hu_mem : u ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j := by
    have hdiff : u = (y - x₀) - ((cgwSeq A b x₀ j).x - x₀) := by simp [u]
    rw [hdiff]
    exact Submodule.sub_mem _ hy (cgwSeq_x_sub_mem_krylovSubspace hA hα b x₀ j)
  have hAu : A.toEuclideanLin u = (cgwSeq A b x₀ j).r - (b - A.toEuclideanLin y) := by
    rw [cgwSeq_r_eq_sub hH b x₀ j]; simp only [u, map_sub]; abel
  have h1 : ⟪u, (cgwSeq A b x₀ j).r⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact cgwSeq_r_inner_krylovSubspace_eq_zero_of_sss hA hα b x₀ j u hu_mem
  have h2 : ⟪u, b - A.toEuclideanLin y⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact horth u hu_mem
  have hinner0 : α * ‖u‖ ^ 2 = 0 := by
    rw [← hA.inner_toEuclideanLin_self_eq u, hAu, inner_sub_right, h1, h2, sub_zero]
  have hu0 : u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hinner0).resolve_left hα.ne'))
  exact sub_eq_zero.mp hu0

end CGW

/-! ### 3. Non-Vacuity Witnesses -/

section Witnesses

/-- Benchmark right-hand side `![2, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def finTwoB21 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 1]

/-- Concrete CGW and GenCG witnesses on `finTwoShiftedWitness` (`α = 2 > 0`), negative-shift
`-finTwoShiftedWitness`, and general non-SSS `finTwoAdvDiffWitness`. -/
theorem witness_sss_cgw_gencg_and_advdiff (b x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ((∀ i j, i ≠ j →
        ⟪(cgwSeq finTwoShiftedWitness b x₀ j).r,
          (cgwSeq finTwoShiftedWitness b x₀ i).r⟫_ℝ = 0) ∧
      ∀ w ∈ Module.End.krylovSubspace finTwoShiftedWitness.toEuclideanLin
          (b - finTwoShiftedWitness.toEuclideanLin x₀) k,
        ⟪(cgwSeq finTwoShiftedWitness b x₀ k).r, w⟫_ℝ = 0) ∧
      (∀ i j, i ≠ j →
        ⟪(cgwSeq finTwoAdvDiffWitness b x₀ j).r,
          (cgwSeq finTwoAdvDiffWitness b x₀ i).z⟫_ℝ = 0) ∧
      (0 < (gencgSeq finTwoShiftedWitness finTwoB21 0).ρ ∧
        0 < (gencgSeq finTwoShiftedWitness finTwoB21 0).ω ∧
        (gencgSeq finTwoShiftedWitness finTwoB21 0).ω ≤ 1) ∧
      (Matrix.symPart (-(-finTwoShiftedWitness))).PosDef := by
  have hb_ne : finTwoB21 ≠ 0 := fun h0 ↦ by
    have h2 : finTwoB21 0 = 2 := rfl
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [h2, PiLp.zero_apply] at h0'
    norm_num at h0'
  have hρ_nonneg := gencgSeq_rho_nonneg posDef_symPart_finTwoShiftedWitness finTwoB21 0
  have hρ0 : 0 < (gencgSeq finTwoShiftedWitness finTwoB21 0).ρ := by
    refine lt_of_le_of_ne hρ_nonneg.1 (Ne.symm fun h0 ↦ hb_ne ?_)
    have hx0 : (gencgSeq finTwoShiftedWitness finTwoB21 0).x = 0 := by simp [gencgSeq_zero]
    have hres0 := hρ_nonneg.2.mp h0
    simpa [hx0] using hres0
  have hω0 := gencgSeq_omega_pos_le_one posDef_symPart_finTwoShiftedWitness finTwoB21 0
    (fun m hm ↦ by cases Nat.eq_zero_of_le_zero hm; exact hρ0.ne')
  have hneg := isShiftedSkewSymm_neg_posDef_symPart
    isShiftedSkewSymm_finTwoShiftedWitness.neg (α := -2) (by norm_num)
  exact ⟨⟨fun _ _ hij ↦ cgwSeq_inner_r_r_eq_zero_of_sss isShiftedSkewSymm_finTwoShiftedWitness
      (by norm_num) b x₀ hij,
    cgwSeq_r_inner_krylovSubspace_eq_zero_of_sss isShiftedSkewSymm_finTwoShiftedWitness
      (by norm_num) b x₀ k⟩,
    fun _ _ hij ↦ cgwSeq_inner_r_z_eq_zero posDef_symPart_finTwoAdvDiffWitness b x₀ hij,
    ⟨hρ0, hω0⟩,
    hneg.2.2.1⟩

end Witnesses

end Papers.arxiv_2304_04092
