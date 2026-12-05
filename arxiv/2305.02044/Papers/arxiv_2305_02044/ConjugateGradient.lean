module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Papež, Petr Tichý, "Estimating the
   error in CG-like algorithms for least-squares and least-norm problems", arXiv:2305.02044,
   https://arxiv.org/abs/2305.02044. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Mathlib.Data.Finset.Interval

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Hestenes–Stiefel Error Identity and Adaptive Delay in Conjugate Gradients

Formalization of Section 1 (`\label{sec:recallestimate}`) and the relative-accuracy upper bound
from Section 6 of Papež and Tichý (`arXiv:2305.02044v1`): CG iteration (`\label{alg:cg}`),
Hestenes–Stiefel energy-norm identity (`\label{eq:errkkd}`), Section 6 upper bound
`err \le est / (1 - \tau)`, adaptive delay selection (`\label{alg:adaptive}`), and a `Fin 2`
non-vacuity witness under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_02044

open scoped InnerProductSpace

/-! ### Conjugate Gradient Iteration (`\label{alg:cg}`) -/

/-- State `(x, r, p)` of one Hestenes–Stiefel Conjugate Gradient step in `ℝⁿ`. -/
@[ext]
structure CGState (n : ℕ) where
  /-- Current iterate `x_k ∈ ℝⁿ`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current residual `r_k = b - A x_k ∈ ℝⁿ`. -/
  r : EuclideanSpace ℝ (Fin n)
  /-- Current `A`-conjugate search direction `p_k ∈ ℝⁿ`. -/
  p : EuclideanSpace ℝ (Fin n)

/-- Line-search step size `γ_k = ‖r_k‖^2 / ⟪p_k, A p_k⟫` (totalized to `0` on breakdown). -/
def cgStepAlpha {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (st : CGState n) : ℝ :=
  ‖st.r‖ ^ 2 / ⟪st.p, A.toEuclideanLin st.p⟫_ℝ

theorem cgStepAlpha_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (st : CGState n) :
    cgStepAlpha A st = ‖st.r‖ ^ 2 / ⟪st.p, A.toEuclideanLin st.p⟫_ℝ := by rw [cgStepAlpha]
@[simp, grind =] theorem cgStepAlpha_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (st : CGState n) : cgStepAlpha A st = ‖st.r‖ ^ 2 / ⟪st.p, A.toEuclideanLin st.p⟫_ℝ :=
  cgStepAlpha_def A st
theorem cgStepAlpha_eq_zero_of_r_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {st : CGState n} (hr : st.r = 0) : cgStepAlpha A st = 0 := by simp [hr]

/-- Direction-update scalar `δ_{k+1} = ‖r_{k+1}‖^2 / ‖r_k‖^2` (totalized to `0` when `r_k = 0`). -/
def cgStepBeta {n : ℕ} (r rNext : EuclideanSpace ℝ (Fin n)) : ℝ := ‖rNext‖ ^ 2 / ‖r‖ ^ 2

theorem cgStepBeta_def {n : ℕ} (r rNext : EuclideanSpace ℝ (Fin n)) :
    cgStepBeta r rNext = ‖rNext‖ ^ 2 / ‖r‖ ^ 2 := by rw [cgStepBeta]
@[simp, grind =] theorem cgStepBeta_apply {n : ℕ} (r rNext : EuclideanSpace ℝ (Fin n)) :
    cgStepBeta r rNext = ‖rNext‖ ^ 2 / ‖r‖ ^ 2 := cgStepBeta_def r rNext
theorem cgStepBeta_nonneg {n : ℕ} (r rNext : EuclideanSpace ℝ (Fin n)) :
    0 ≤ cgStepBeta r rNext := div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Initial Conjugate Gradient state `r_0 = b - A x_0`, `p_0 = r_0`. -/
def cgInit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : CGState n :=
  let r₀ := b - A.toEuclideanLin x₀; ⟨x₀, r₀, r₀⟩

theorem cgInit_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    cgInit A b x₀ = ⟨x₀, b - A.toEuclideanLin x₀, b - A.toEuclideanLin x₀⟩ := by rw [cgInit]
@[simp, grind =] theorem cgInit_x {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : (cgInit A b x₀).x = x₀ := by rw [cgInit_def]
@[simp, grind =] theorem cgInit_r {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : (cgInit A b x₀).r = b - A.toEuclideanLin x₀ := by
  rw [cgInit_def]
@[simp, grind =] theorem cgInit_p {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : (cgInit A b x₀).p = b - A.toEuclideanLin x₀ := by
  rw [cgInit_def]

/-- One Hestenes–Stiefel Conjugate Gradient step (`\label{alg:cg}`), fixed once `st.r = 0`. -/
def cgStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (st : CGState n) : CGState n := by
  classical
  exact if st.r = 0 then st else
    let γ := cgStepAlpha A st; let x' := st.x + γ • st.p
    let r' := st.r - γ • A.toEuclideanLin st.p; let δ := cgStepBeta st.r r'
    ⟨x', r', r' + δ • st.p⟩

@[simp, grind =] theorem cgStep_eq_self_of_r_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {st : CGState n} (hr : st.r = 0) : cgStep A st = st := by
  classical simp [cgStep, hr]
theorem cgStep_of_r_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {st : CGState n} (hr : st.r ≠ 0) :
    cgStep A st =
      let γ := cgStepAlpha A st; let x' := st.x + γ • st.p
      let r' := st.r - γ • A.toEuclideanLin st.p; let δ := cgStepBeta st.r r'
      ⟨x', r', r' + δ • st.p⟩ := by
  classical simp [cgStep, hr]
theorem cgStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (st : CGState n) :
    (st.r = 0 → cgStep A st = st) ∧
    (st.r ≠ 0 → cgStep A st =
      let γ := cgStepAlpha A st; let x' := st.x + γ • st.p
      let r' := st.r - γ • A.toEuclideanLin st.p; let δ := cgStepBeta st.r r'
      ⟨x', r', r' + δ • st.p⟩) := ⟨cgStep_eq_self_of_r_eq_zero A, cgStep_of_r_ne_zero A⟩
@[simp, grind =] theorem cgStep_x {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (st : CGState n) :
    (cgStep A st).x = st.x + cgStepAlpha A st • st.p := by
  by_cases hr : st.r = 0 <;> [simp [hr]; rw [cgStep_of_r_ne_zero A hr]]
@[simp, grind =] theorem cgStep_r {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (st : CGState n) :
    (cgStep A st).r = st.r - cgStepAlpha A st • A.toEuclideanLin st.p := by
  by_cases hr : st.r = 0 <;> [simp [hr]; rw [cgStep_of_r_ne_zero A hr]]
theorem cgStep_p_of_r_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {st : CGState n} (hr : st.r ≠ 0) :
    (cgStep A st).p = (cgStep A st).r + cgStepBeta st.r (cgStep A st).r • st.p := by
  rw [cgStep_of_r_ne_zero A hr]

/-- The `k`-th Conjugate Gradient state starting from `x₀` for `A x = b`. -/
def cgIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → CGState n
  | 0 => cgInit A b x₀
  | k + 1 => cgStep A (cgIter A b x₀ k)

theorem cgIter_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    cgIter A b x₀ 0 = cgInit A b x₀ ∧
    ∀ k, cgIter A b x₀ (k + 1) = cgStep A (cgIter A b x₀ k) := by
  simp only [cgIter, implies_true, and_self]
@[simp, grind =] theorem cgIter_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : cgIter A b x₀ 0 = cgInit A b x₀ := (cgIter_def A b x₀).1
@[simp, grind =] theorem cgIter_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    cgIter A b x₀ (k + 1) = cgStep A (cgIter A b x₀ k) := (cgIter_def A b x₀).2 k

theorem cgIter_eq_of_r_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) {k m : ℕ}
    (hr : (cgIter A b x₀ k).r = 0) (hkm : k ≤ m) : cgIter A b x₀ m = cgIter A b x₀ k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => rw [cgIter_succ, ih, cgStep_eq_self_of_r_eq_zero A hr]
theorem cgIter_r_eq_zero_of_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) {k m : ℕ}
    (hr : (cgIter A b x₀ k).r = 0) (hkm : k ≤ m) : (cgIter A b x₀ m).r = 0 := by
  rw [cgIter_eq_of_r_eq_zero A b x₀ hr hkm, hr]
theorem cgIter_r_ne_zero_of_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) {k m : ℕ}
    (hm : (cgIter A b x₀ m).r ≠ 0) (hkm : k ≤ m) : (cgIter A b x₀ k).r ≠ 0 :=
  fun hr ↦ hm (cgIter_r_eq_zero_of_le A b x₀ hr hkm)

/-- Single-step energy-error increment `Δ_j = γ_j ‖r_j‖^2` (`\label{eq:errkkd}`). -/
def cgDelta {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (st : CGState n) : ℝ :=
  cgStepAlpha A st * ‖st.r‖ ^ 2

theorem cgDelta_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (st : CGState n) :
    cgDelta A st = cgStepAlpha A st * ‖st.r‖ ^ 2 := by rw [cgDelta]
@[simp, grind =] theorem cgDelta_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (st : CGState n) :
    cgDelta A st = cgStepAlpha A st * ‖st.r‖ ^ 2 := cgDelta_def A st
theorem cgDelta_eq_zero_of_r_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {st : CGState n} (hr : st.r = 0) : cgDelta A st = 0 := by simp [hr]

/-- Windowed Hestenes–Stiefel error estimate `Δ_{ℓ:k} = ∑_{j=ℓ}^k Δ_j` (`\label{eq:errkkd}`). -/
def cgEstimate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ℓ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc ℓ k, cgDelta A (cgIter A b x₀ j)

theorem cgEstimate_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ℓ k : ℕ) :
    cgEstimate A b x₀ ℓ k = ∑ j ∈ Finset.Icc ℓ k, cgDelta A (cgIter A b x₀ j) := by
  rw [cgEstimate]
@[simp, grind =] theorem cgEstimate_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ℓ k : ℕ) :
    cgEstimate A b x₀ ℓ k = ∑ j ∈ Finset.Icc ℓ k, cgDelta A (cgIter A b x₀ j) :=
  cgEstimate_def A b x₀ ℓ k

/-! ### Orthogonality, Conjugacy, and Hestenes–Stiefel Identity (`\label{eq:errkkd}`) -/

/-- Residual invariant `r_k = b - A x_k` along `cgIter`. -/
theorem cgIter_r_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (cgIter A b x₀ k).r = b - A.toEuclideanLin (cgIter A b x₀ k).x := by
  induction k with
  | zero => simp
  | succ _ ih => rw [cgIter_succ, cgStep_r, cgStep_x, ih, map_add, map_smul]; abel

/-- Whenever `r_k = 0`, the search direction `p_k` vanishes as well. -/
theorem cgIter_p_eq_zero_of_r_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hr : (cgIter A b x₀ k).r = 0) : (cgIter A b x₀ k).p = 0 := by
  induction k with
  | zero => simpa using hr
  | succ k ih =>
    rw [cgIter_succ] at hr ⊢
    by_cases hrk : (cgIter A b x₀ k).r = 0
    · rw [cgStep_eq_self_of_r_eq_zero A hrk]; exact ih hrk
    · rw [cgStep_p_of_r_ne_zero A hrk, hr, zero_add, cgStepBeta_apply, norm_zero, sq,
        zero_mul, zero_div, zero_smul]

/-- Unconditional direction recurrence `p_{k+1} = r_{k+1} + δ_{k+1} p_k`. -/
theorem cgIter_succ_p {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (cgIter A b x₀ (k + 1)).p =
      (cgIter A b x₀ (k + 1)).r +
        cgStepBeta (cgIter A b x₀ k).r (cgIter A b x₀ (k + 1)).r • (cgIter A b x₀ k).p := by
  by_cases hr : (cgIter A b x₀ k).r = 0
  · rw [cgIter_eq_of_r_eq_zero A b x₀ hr k.le_succ, hr, cgStepBeta_apply, norm_zero,
      sq, zero_mul, zero_div, zero_smul, zero_add, cgIter_p_eq_zero_of_r_eq_zero A b x₀ k hr]
  · rw [cgIter_succ, cgStep_p_of_r_ne_zero A hr]

private lemma toEuclideanLin_inner_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

private lemma cgIter_r_eq_zero_of_align {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (halign : ⟪(cgIter A b x₀ k).r, (cgIter A b x₀ k).p⟫_ℝ = ‖(cgIter A b x₀ k).r‖ ^ 2)
    (hp0 : ⟪(cgIter A b x₀ k).p, A.toEuclideanLin (cgIter A b x₀ k).p⟫_ℝ ≤ 0) :
    (cgIter A b x₀ k).r = 0 := by
  have hp : (cgIter A b x₀ k).p = 0 := by
    by_contra hne
    have hpos := hA.dotProduct_mulVec_pos fun h ↦ hne (WithLp.ofLp_injective 2 h)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hp0
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp] at hp0; linarith
  rw [hp, inner_zero_right] at halign
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp halign.symm)

/-- Unconditional Hestenes–Stiefel residual orthogonality, `A`-conjugacy, alignment, and
non-breakdown for symmetric positive definite `A`. -/
theorem cgIter_orthog_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (∀ j < k, ⟪(cgIter A b x₀ j).r, (cgIter A b x₀ k).r⟫_ℝ = 0) ∧
    (∀ j < k, ⟪(cgIter A b x₀ j).p, A.toEuclideanLin (cgIter A b x₀ k).p⟫_ℝ = 0) ∧
    (∀ j < k, ⟪(cgIter A b x₀ k).r, (cgIter A b x₀ j).p⟫_ℝ = 0) ∧
    ⟪(cgIter A b x₀ k).r, (cgIter A b x₀ k).p⟫_ℝ = ‖(cgIter A b x₀ k).r‖ ^ 2 ∧
    ((cgIter A b x₀ k).r ≠ 0 →
      0 < ⟪(cgIter A b x₀ k).p, A.toEuclideanLin (cgIter A b x₀ k).p⟫_ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      refine ⟨fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
        fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, by simp, fun hr ↦ by
          by_contra hle; push Not at hle
          exact hr (cgIter_r_eq_zero_of_align hA b x₀ (by simp) hle)⟩
    | succ k =>
      have ih_k := ih k k.lt_succ_self
      by_cases hrk : (cgIter A b x₀ k).r = 0
      · have hpk := cgIter_p_eq_zero_of_r_eq_zero A b x₀ k hrk
        refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, ?_, fun h ↦ (h ?_).elim⟩ <;>
          simp [hrk, hpk]
      · have hrk_ne : ‖(cgIter A b x₀ k).r‖ ≠ 0 := norm_ne_zero_iff.mpr hrk
        have hpAp_pos : 0 < ⟪(cgIter A b x₀ k).p, A.toEuclideanLin (cgIter A b x₀ k).p⟫_ℝ :=
          ih_k.2.2.2.2 hrk
        have hinner_succ_r (u : EuclideanSpace ℝ (Fin n)) :
            ⟪(cgIter A b x₀ (k + 1)).r, u⟫_ℝ =
              ⟪(cgIter A b x₀ k).r, u⟫_ℝ -
                cgStepAlpha A (cgIter A b x₀ k) * ⟪(cgIter A b x₀ k).p, A.toEuclideanLin u⟫_ℝ := by
          rw [cgIter_succ, cgStep_r, inner_sub_left, real_inner_smul_left,
            toEuclideanLin_inner_symm hA.isHermitian]
        have hc1 : ∀ j < k + 1,
            ⟪(cgIter A b x₀ (k + 1)).r, (cgIter A b x₀ j).p⟫_ℝ = 0 := fun j hj ↦ by
          rw [hinner_succ_r]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
          · rw [ih_k.2.2.1 j hjk, ← toEuclideanLin_inner_symm hA.isHermitian, real_inner_comm,
              ih_k.2.1 j hjk, mul_zero, sub_zero]
          · rw [ih_k.2.2.2.1, cgStepAlpha_apply, div_mul_cancel₀ _ hpAp_pos.ne', sub_self]
        have ha : ∀ j < k + 1,
            ⟪(cgIter A b x₀ j).r, (cgIter A b x₀ (k + 1)).r⟫_ℝ = 0 := fun j hj ↦ by
          rw [real_inner_comm]
          cases j with
          | zero => simpa using hc1 0 hj
          | succ r =>
            rw [show (cgIter A b x₀ (r + 1)).r = (cgIter A b x₀ (r + 1)).p -
                cgStepBeta (cgIter A b x₀ r).r (cgIter A b x₀ (r + 1)).r •
                  (cgIter A b x₀ r).p by rw [cgIter_succ_p, add_sub_cancel_right],
              inner_sub_right, real_inner_smul_right, hc1 (r + 1) hj,
              hc1 r (Nat.lt_trans r.lt_succ_self hj), mul_zero, sub_zero]
        have hc2 : ⟪(cgIter A b x₀ (k + 1)).r, (cgIter A b x₀ (k + 1)).p⟫_ℝ =
            ‖(cgIter A b x₀ (k + 1)).r‖ ^ 2 := by
          rw [cgIter_succ_p, inner_add_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, hc1 k k.lt_succ_self, mul_zero, add_zero]
        have hb : ∀ j < k + 1,
            ⟪(cgIter A b x₀ j).p, A.toEuclideanLin (cgIter A b x₀ (k + 1)).p⟫_ℝ = 0 := fun j hj ↦ by
          have hj_le := Nat.lt_succ_iff.mp hj
          have hrj_ne := cgIter_r_ne_zero_of_le A b x₀ hrk hj_le
          have hαj_pos : 0 < cgStepAlpha A (cgIter A b x₀ j) :=
            div_pos (sq_pos_of_pos (norm_pos_iff.mpr hrj_ne)) ((ih j hj).2.2.2.2 hrj_ne)
          refine mul_left_cancel₀ hαj_pos.ne' ?_
          have hinner_r : cgStepAlpha A (cgIter A b x₀ j) *
              ⟪(cgIter A b x₀ j).p, A.toEuclideanLin (cgIter A b x₀ (k + 1)).r⟫_ℝ =
              ⟪(cgIter A b x₀ j).r, (cgIter A b x₀ (k + 1)).r⟫_ℝ -
                ⟪(cgIter A b x₀ (j + 1)).r, (cgIter A b x₀ (k + 1)).r⟫_ℝ := by
            rw [← toEuclideanLin_inner_symm hA.isHermitian, ← real_inner_smul_left,
              show cgStepAlpha A (cgIter A b x₀ j) • A.toEuclideanLin (cgIter A b x₀ j).p =
                (cgIter A b x₀ j).r - (cgIter A b x₀ (j + 1)).r by
                rw [cgIter_succ, cgStep_r, sub_sub_cancel], inner_sub_left]
          rw [mul_zero, cgIter_succ_p, map_add, map_smul, inner_add_right,
            real_inner_smul_right, mul_add, hinner_r]
          rcases Nat.lt_or_eq_of_le hj_le with hjk | hjk
          · rw [ha j hj, ha (j + 1) (Nat.succ_lt_succ hjk), sub_self, zero_add,
              ih_k.2.1 j hjk, mul_zero, mul_zero]
          · subst hjk
            rw [ha j j.lt_succ_self, real_inner_self_eq_norm_sq, zero_sub,
              mul_left_comm, cgStepAlpha_apply, div_mul_cancel₀ _ hpAp_pos.ne',
              cgStepBeta_apply, div_mul_cancel₀ _ (pow_ne_zero 2 hrk_ne), neg_add_cancel]
        exact ⟨ha, hb, hc1, hc2, fun hr ↦ by
          by_contra hle; push Not at hle
          exact hr (cgIter_r_eq_zero_of_align hA b x₀ hc2 hle)⟩

/-- General single-step symmetric bilinear identity: for Hermitian `A`,
`x_{j+1} - x_j = γ_j • p_j`, and `A (x - x_{j+1}) = r_{j+1}`,
`⟪x - x_j, A (x - x_j)⟫ - ⟪x - x_{j+1}, A (x - x_{j+1})⟫`
equals `γ_j^2 ⟪p_j, A p_j⟫ + 2 γ_j ⟪p_j, r_{j+1}⟫`. -/
theorem inner_sub_sq_step_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x x_j x_next p_j r_next : EuclideanSpace ℝ (Fin n)) (γ_j : ℝ)
    (hx : x_next - x_j = γ_j • p_j) (hr : A.toEuclideanLin (x - x_next) = r_next) :
    ⟪x - x_j, A.toEuclideanLin (x - x_j)⟫_ℝ - ⟪x - x_next, A.toEuclideanLin (x - x_next)⟫_ℝ =
      γ_j ^ 2 * ⟪p_j, A.toEuclideanLin p_j⟫_ℝ + 2 * γ_j * ⟪p_j, r_next⟫_ℝ := by
  have he : x - x_j = (x - x_next) + γ_j • p_j := by
    calc x - x_j = (x - x_next) + (x_next - x_j) := by abel
      _ = (x - x_next) + γ_j • p_j := by rw [hx]
  have hsymm : ⟪x - x_next, A.toEuclideanLin p_j⟫_ℝ = ⟪p_j, r_next⟫_ℝ := by
    rw [← toEuclideanLin_inner_symm hA, hr, real_inner_comm]
  rw [he, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hr, hsymm]; ring

private lemma energyNorm_sq_eq_inner {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ (Fin n)) : A.energyNorm v ^ 2 = ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rw [Matrix.energyNorm_def, RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  exact Real.sq_sqrt (hA.dotProduct_mulVec_nonneg v.ofLp)

/-- Single-step $A$-energy norm drop identity for positive semidefinite `A`. -/
theorem energyNorm_sq_sub_step {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (x x_j x_next p_j r_next : EuclideanSpace ℝ (Fin n)) (γ_j : ℝ)
    (hx : x_next - x_j = γ_j • p_j) (hr : A.toEuclideanLin (x - x_next) = r_next) :
    A.energyNorm (x - x_j) ^ 2 - A.energyNorm (x - x_next) ^ 2 =
      γ_j ^ 2 * ⟪p_j, A.toEuclideanLin p_j⟫_ℝ + 2 * γ_j * ⟪p_j, r_next⟫_ℝ := by
  rw [energyNorm_sq_eq_inner hA, energyNorm_sq_eq_inner hA]
  exact inner_sub_sq_step_of_isHermitian hA.isHermitian x x_j x_next p_j r_next γ_j hx hr

/-- Single-step Hestenes–Stiefel drop `‖x - x_j‖_A^2 - ‖x - x_{j+1}‖_A^2 = Δ_j`. -/
theorem energyNorm_sq_sub_cgIter_succ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {b x : EuclideanSpace ℝ (Fin n)} (hb : A.toEuclideanLin x = b)
    (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ)
    (horth : ⟪(cgIter A b x₀ j).p, (cgIter A b x₀ (j + 1)).r⟫_ℝ = 0)
    (hnondeg : (cgIter A b x₀ j).r ≠ 0 →
      ⟪(cgIter A b x₀ j).p, A.toEuclideanLin (cgIter A b x₀ j).p⟫_ℝ ≠ 0) :
    A.energyNorm (x - (cgIter A b x₀ j).x) ^ 2 -
        A.energyNorm (x - (cgIter A b x₀ (j + 1)).x) ^ 2 =
      cgDelta A (cgIter A b x₀ j) := by
  have hx : (cgIter A b x₀ (j + 1)).x - (cgIter A b x₀ j).x =
      cgStepAlpha A (cgIter A b x₀ j) • (cgIter A b x₀ j).p := by
    rw [cgIter_succ, cgStep_x, add_sub_cancel_left]
  have hr : A.toEuclideanLin (x - (cgIter A b x₀ (j + 1)).x) = (cgIter A b x₀ (j + 1)).r := by
    rw [map_sub, hb, cgIter_r_eq]
  rw [energyNorm_sq_sub_step hA x (cgIter A b x₀ j).x (cgIter A b x₀ (j + 1)).x
    (cgIter A b x₀ j).p (cgIter A b x₀ (j + 1)).r (cgStepAlpha A (cgIter A b x₀ j)) hx hr,
    horth, mul_zero, add_zero]
  by_cases hrj : (cgIter A b x₀ j).r = 0
  · simp [hrj]
  · rw [cgDelta_apply, cgStepAlpha_apply, sq, mul_assoc,
      div_mul_cancel₀ _ (hnondeg hrj), mul_comm]

/-- Telescoping Hestenes–Stiefel energy-norm identity (`\label{eq:errkkd}`):
`‖x - x_ℓ‖_A^2 = Δ_{ℓ:k} + ‖x - x_{k+1}‖_A^2` for all `ℓ ≤ k`. -/
theorem hestenesStiefel_energyNorm_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {b x : EuclideanSpace ℝ (Fin n)} (hb : A.toEuclideanLin x = b)
    (x₀ : EuclideanSpace ℝ (Fin n)) {ℓ k : ℕ} (hℓk : ℓ ≤ k)
    (horth : ∀ j ∈ Finset.Icc ℓ k, ⟪(cgIter A b x₀ j).p, (cgIter A b x₀ (j + 1)).r⟫_ℝ = 0)
    (hnondeg : ∀ j ∈ Finset.Icc ℓ k, (cgIter A b x₀ j).r ≠ 0 →
      ⟪(cgIter A b x₀ j).p, A.toEuclideanLin (cgIter A b x₀ j).p⟫_ℝ ≠ 0) :
    A.energyNorm (x - (cgIter A b x₀ ℓ).x) ^ 2 =
      cgEstimate A b x₀ ℓ k + A.energyNorm (x - (cgIter A b x₀ (k + 1)).x) ^ 2 := by
  induction k, hℓk using Nat.le_induction with
  | base =>
    have hstep := energyNorm_sq_sub_cgIter_succ hA hb x₀ ℓ
      (horth ℓ (Finset.left_mem_Icc.mpr le_rfl))
      (hnondeg ℓ (Finset.left_mem_Icc.mpr le_rfl))
    rw [cgEstimate_apply, Finset.Icc_self, Finset.sum_singleton]; linarith
  | succ m hm ih =>
    have hsub : Finset.Icc ℓ m ⊆ Finset.Icc ℓ (m + 1) :=
      Finset.Icc_subset_Icc_right (Nat.le_succ m)
    have hstep := energyNorm_sq_sub_cgIter_succ hA hb x₀ (m + 1)
      (horth (m + 1) (Finset.right_mem_Icc.mpr (Nat.le_succ_of_le hm)))
      (hnondeg (m + 1) (Finset.right_mem_Icc.mpr (Nat.le_succ_of_le hm)))
    rw [cgEstimate_apply, Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), ← cgEstimate_apply]
    linarith [ih (fun j hj ↦ horth j (hsub hj)) (fun j hj ↦ hnondeg j (hsub hj))]

/-- Unconditional Hestenes–Stiefel energy-norm identity (`\label{eq:errkkd}`) for `A.PosDef`. -/
theorem hestenesStiefel_energyNorm_sq_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {b x : EuclideanSpace ℝ (Fin n)} (hb : A.toEuclideanLin x = b)
    (x₀ : EuclideanSpace ℝ (Fin n)) {ℓ k : ℕ} (hℓk : ℓ ≤ k) :
    A.energyNorm (x - (cgIter A b x₀ ℓ).x) ^ 2 =
      cgEstimate A b x₀ ℓ k + A.energyNorm (x - (cgIter A b x₀ (k + 1)).x) ^ 2 :=
  hestenesStiefel_energyNorm_sq hA.posSemidef hb x₀ hℓk
    (fun j _ ↦ by
      rw [real_inner_comm]
      exact (cgIter_orthog_of_posDef hA b x₀ (j + 1)).2.2.1 j j.lt_succ_self)
    (fun j _ hrj ↦ ((cgIter_orthog_of_posDef hA b x₀ j).2.2.2.2 hrj).ne')

/-- Lower bound `Δ_{ℓ:k} ≤ ‖x - x_ℓ‖_A^2` implied by `\label{eq:errkkd}`
(`\label{sec:recallestimate}`). -/
theorem cgEstimate_le_energyNorm_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {b x : EuclideanSpace ℝ (Fin n)} (hb : A.toEuclideanLin x = b)
    (x₀ : EuclideanSpace ℝ (Fin n)) {ℓ k : ℕ} (hℓk : ℓ ≤ k)
    (horth : ∀ j ∈ Finset.Icc ℓ k, ⟪(cgIter A b x₀ j).p, (cgIter A b x₀ (j + 1)).r⟫_ℝ = 0)
    (hnondeg : ∀ j ∈ Finset.Icc ℓ k, (cgIter A b x₀ j).r ≠ 0 →
      ⟪(cgIter A b x₀ j).p, A.toEuclideanLin (cgIter A b x₀ j).p⟫_ℝ ≠ 0) :
    cgEstimate A b x₀ ℓ k ≤ A.energyNorm (x - (cgIter A b x₀ ℓ).x) ^ 2 := by
  linarith [hestenesStiefel_energyNorm_sq hA hb x₀ hℓk horth hnondeg,
    sq_nonneg (A.energyNorm (x - (cgIter A b x₀ (k + 1)).x))]

/-- Section 6 relative-accuracy upper bound (`line 1584`): when `0 < err`, `τ < 1`,
and `(err - est) / err ≤ τ`, we have `err ≤ est / (1 - τ)`. -/
theorem error_le_div_one_sub_of_relError_le {est err τ : ℝ}
    (hτ1 : τ < 1) (herr : 0 < err) (hrel : (err - est) / err ≤ τ) :
    err ≤ est / (1 - τ) := by
  have h1 : err - est ≤ τ * err := (div_le_iff₀ herr).mp hrel
  rw [le_div_iff₀ (sub_pos.mpr hτ1)]; linarith

/-! ### Adaptive Delay Selection (`\label{alg:adaptive}`) -/

/-- Partial window sum `Δ_{i:k} = ∑_{j=i}^k Δ_j`. -/
def windowSum (Δ : ℕ → ℝ) (i k : ℕ) : ℝ := ∑ j ∈ Finset.Icc i k, Δ j

theorem windowSum_def (Δ : ℕ → ℝ) (i k : ℕ) :
    windowSum Δ i k = ∑ j ∈ Finset.Icc i k, Δ j := by rw [windowSum]
@[simp, grind =] theorem windowSum_apply (Δ : ℕ → ℝ) (i k : ℕ) :
    windowSum Δ i k = ∑ j ∈ Finset.Icc i k, Δ j := windowSum_def Δ i k

/-- Largest index `j ∈ [0, k)` with `Δ_{ℓ:k} / Δ_{j:k} ≤ tol`, or `0` if none exists
(`\label{alg:adaptive}`, line 4). -/
def adaptiveCutoffIndex (Δ : ℕ → ℝ) (ℓ k : ℕ) (tol : ℝ := 1e-4) : ℕ := by
  classical
  let s := (Finset.Ico 0 k).filter (fun j ↦ windowSum Δ ℓ k / windowSum Δ j k ≤ tol)
  exact if h : s.Nonempty then s.max' h else 0

theorem adaptiveCutoffIndex_def (Δ : ℕ → ℝ) (ℓ k : ℕ) (tol : ℝ := 1e-4) :
    adaptiveCutoffIndex Δ ℓ k tol =
      by classical exact
        let s := (Finset.Ico 0 k).filter (fun j ↦ windowSum Δ ℓ k / windowSum Δ j k ≤ tol)
        if h : s.Nonempty then s.max' h else 0 := by rw [adaptiveCutoffIndex]
@[simp, grind =] theorem adaptiveCutoffIndex_apply (Δ : ℕ → ℝ) (ℓ k : ℕ) (tol : ℝ := 1e-4) :
    adaptiveCutoffIndex Δ ℓ k tol =
      by classical exact
        let s := (Finset.Ico 0 k).filter (fun j ↦ windowSum Δ ℓ k / windowSum Δ j k ≤ tol)
        if h : s.Nonempty then s.max' h else 0 := adaptiveCutoffIndex_def Δ ℓ k tol

/-- Whenever `0 < k`, `adaptiveCutoffIndex Δ ℓ k tol < k`. -/
theorem adaptiveCutoffIndex_lt (Δ : ℕ → ℝ) (ℓ : ℕ) {k : ℕ} (hk : 0 < k) (tol : ℝ := 1e-4) :
    adaptiveCutoffIndex Δ ℓ k tol < k := by
  rw [adaptiveCutoffIndex_apply Δ ℓ k tol]; dsimp only
  split_ifs with h
  · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1).2
  · exact hk

/-- Maximum ratio `S = max_{m ≤ j < k} Δ_{j:k} / Δ_j` (`\label{alg:adaptive}`, line 5),
guarded by `0` when `k ≤ m`. -/
def adaptiveMaxRatio (Δ : ℕ → ℝ) (m k : ℕ) : ℝ :=
  if h : m < k then
    (Finset.Ico m k).sup' (Finset.nonempty_Ico.mpr h) (fun j ↦ windowSum Δ j k / Δ j)
  else 0

theorem adaptiveMaxRatio_def (Δ : ℕ → ℝ) (m k : ℕ) :
    adaptiveMaxRatio Δ m k =
      if h : m < k then
        (Finset.Ico m k).sup' (Finset.nonempty_Ico.mpr h) (fun j ↦ windowSum Δ j k / Δ j)
      else 0 := by rw [adaptiveMaxRatio]
@[simp, grind =] theorem adaptiveMaxRatio_apply (Δ : ℕ → ℝ) (m k : ℕ) :
    adaptiveMaxRatio Δ m k =
      if h : m < k then
        (Finset.Ico m k).sup' (Finset.nonempty_Ico.mpr h) (fun j ↦ windowSum Δ j k / Δ j)
      else 0 := adaptiveMaxRatio_def Δ m k

/-- Each window ratio `Δ_{j:k} / Δ_j` for `m ≤ j < k` is bounded by `adaptiveMaxRatio Δ m k`. -/
theorem ratio_le_adaptiveMaxRatio (Δ : ℕ → ℝ) {m j k : ℕ} (hmj : m ≤ j) (hjk : j < k) :
    windowSum Δ j k / Δ j ≤ adaptiveMaxRatio Δ m k := by
  have hmk : m < k := Nat.lt_of_le_of_lt hmj hjk
  rw [adaptiveMaxRatio_apply, dite_eq_left hmk]
  exact Finset.le_sup' (fun i ↦ windowSum Δ i k / Δ i) (Finset.mem_Ico.mpr ⟨hmj, hjk⟩)

/-- Adaptive delay index output by `\label{alg:adaptive}` starting from `ℓ₀` at step `k`. -/
def adaptiveDelay (Δ : ℕ → ℝ) (ℓ₀ k : ℕ) (τ : ℝ) (tol : ℝ := 1e-4) : ℕ := by
  classical
  let s := adaptiveMaxRatio Δ (adaptiveCutoffIndex Δ ℓ₀ k tol) k
  exact Nat.iterate (fun ℓ ↦ if s * Δ k / windowSum Δ ℓ (k - 1) ≤ τ ∧ ℓ < k then ℓ + 1 else ℓ)
    (k - ℓ₀) ℓ₀

theorem adaptiveDelay_def (Δ : ℕ → ℝ) (ℓ₀ k : ℕ) (τ : ℝ) (tol : ℝ := 1e-4) :
    adaptiveDelay Δ ℓ₀ k τ tol =
      by classical exact
        let s := adaptiveMaxRatio Δ (adaptiveCutoffIndex Δ ℓ₀ k tol) k
        let step := fun ℓ ↦ if s * Δ k / windowSum Δ ℓ (k - 1) ≤ τ ∧ ℓ < k then ℓ + 1 else ℓ
        Nat.iterate step (k - ℓ₀) ℓ₀ := by rw [adaptiveDelay]
@[simp, grind =] theorem adaptiveDelay_apply (Δ : ℕ → ℝ) (ℓ₀ k : ℕ) (τ : ℝ) (tol : ℝ := 1e-4) :
    adaptiveDelay Δ ℓ₀ k τ tol =
      by classical exact
        let s := adaptiveMaxRatio Δ (adaptiveCutoffIndex Δ ℓ₀ k tol) k
        let step := fun ℓ ↦ if s * Δ k / windowSum Δ ℓ (k - 1) ≤ τ ∧ ℓ < k then ℓ + 1 else ℓ
        Nat.iterate step (k - ℓ₀) ℓ₀ := adaptiveDelay_def Δ ℓ₀ k τ tol

private lemma iterate_inc_ge (p : ℕ → Prop) [DecidablePred p] (r ℓ₀ : ℕ) :
    ℓ₀ ≤ Nat.iterate (fun ℓ ↦ if p ℓ then ℓ + 1 else ℓ) r ℓ₀ := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => rw [Function.iterate_succ_apply']; split_ifs <;> omega

private lemma iterate_inc_le (p : ℕ → Prop) [DecidablePred p] {k ℓ₀ : ℕ} (hℓk : ℓ₀ ≤ k)
    (hp : ∀ ℓ, p ℓ → ℓ < k) (r : ℕ) :
    Nat.iterate (fun ℓ ↦ if p ℓ then ℓ + 1 else ℓ) r ℓ₀ ≤ k := by
  induction r with
  | zero => exact hℓk
  | succ r ih =>
    rw [Function.iterate_succ_apply']; split_ifs with h
    · exact Nat.succ_le_of_lt (hp _ h)
    · exact ih

private lemma iterate_inc_spec (p : ℕ → Prop) [DecidablePred p] (r ℓ₀ ℓ : ℕ)
    (hlo : ℓ₀ ≤ ℓ) (hhi : ℓ < Nat.iterate (fun ℓ ↦ if p ℓ then ℓ + 1 else ℓ) r ℓ₀) :
    p ℓ := by
  induction r generalizing ℓ₀ ℓ with
  | zero => simp at hhi; omega
  | succ r ih =>
    rw [Function.iterate_succ_apply] at hhi
    by_cases hp0 : p ℓ₀
    · rw [ite_eq_left hp0] at hhi
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact hp0
      · exact ih (ℓ₀ + 1) ℓ (Nat.succ_le_of_lt hgt) hhi
    · rw [ite_eq_right hp0] at hhi; exact ih ℓ₀ ℓ hlo hhi

/-- Monotonicity lower bound `ℓ₀ ≤ adaptiveDelay Δ ℓ₀ k τ tol`. -/
theorem adaptiveDelay_ge (Δ : ℕ → ℝ) (ℓ₀ k : ℕ) (τ : ℝ) (tol : ℝ := 1e-4) :
    ℓ₀ ≤ adaptiveDelay Δ ℓ₀ k τ tol := by
  rw [adaptiveDelay_apply Δ ℓ₀ k τ tol]; dsimp only; exact iterate_inc_ge _ (k - ℓ₀) ℓ₀

/-- Upper bound `adaptiveDelay Δ ℓ₀ k τ tol ≤ k` whenever `ℓ₀ ≤ k`. -/
theorem adaptiveDelay_le (Δ : ℕ → ℝ) {ℓ₀ k : ℕ} (hℓk : ℓ₀ ≤ k) (τ : ℝ) (tol : ℝ := 1e-4) :
    adaptiveDelay Δ ℓ₀ k τ tol ≤ k := by
  rw [adaptiveDelay_apply Δ ℓ₀ k τ tol]; dsimp only
  exact iterate_inc_le _ hℓk (fun _ h ↦ h.2) (k - ℓ₀)

/-- Every index `ℓ ∈ [ℓ₀, adaptiveDelay Δ ℓ₀ k τ tol)` satisfies the `while`-loop guard of
`\label{alg:adaptive}`: `S * Δ_k / Δ_{ℓ:k-1} ≤ τ` and `ℓ < k`. -/
theorem adaptiveDelay_spec (Δ : ℕ → ℝ) (ℓ₀ k : ℕ) (τ : ℝ) (tol : ℝ := 1e-4)
    {ℓ : ℕ} (hlo : ℓ₀ ≤ ℓ) (hhi : ℓ < adaptiveDelay Δ ℓ₀ k τ tol) :
    adaptiveMaxRatio Δ (adaptiveCutoffIndex Δ ℓ₀ k tol) k * Δ k / windowSum Δ ℓ (k - 1) ≤ τ ∧
      ℓ < k := by
  rw [adaptiveDelay_apply Δ ℓ₀ k τ tol] at hhi; dsimp only at hhi
  exact iterate_inc_spec _ (k - ℓ₀) ℓ₀ ℓ hlo hhi

/-! ### Concrete Non-Vacuity Witness on `Fin 2` -/

/-- Non-vacuity witness on `Fin 2`: for `A = diag(4, 1)`, `b = (4, 1)`, `x₀ = 0`, `x_star = (1, 1)`,
`cgIter` reaches `x_star` at `k = 2`, `cgEstimate A b 0 0 1 = 5 = ‖x_star - 0‖_A^2`, and
`adaptiveDelay` advances `ℓ` from `0` to `1` for `τ = 1 / 4`. -/
theorem exists_cgEstimate_adaptiveDelay_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x_star : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ A.toEuclideanLin x_star = b ∧
        (cgIter A b 0 2).x = x_star ∧
        cgEstimate A b 0 0 1 = 5 ∧
        A.energyNorm (x_star - (cgIter A b 0 0).x) ^ 2 = 5 ∧
        adaptiveDelay (fun j ↦ cgDelta A (cgIter A b 0 j)) 0 1 (1 / 4) = 1 := by
  let d : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 4 else 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 d
  let x_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp [d]
  have hAx : A.toEuclideanLin x_star = b := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [A, d, b, x_star, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hr0_sq : ‖(cgIter A b 0 0).r‖ ^ 2 = 17 := by
    rw [cgIter_zero, cgInit_r, map_zero, sub_zero, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [b, d, dotProduct, Fin.sum_univ_two]; norm_num
  have hp0Ap0 : ⟪(cgIter A b 0 0).p, A.toEuclideanLin (cgIter A b 0 0).p⟫_ℝ = 65 := by
    rw [cgIter_zero, cgInit_p, map_zero, sub_zero, EuclideanSpace.inner_eq_star_dotProduct]
    simp [A, b, d, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hα0 : cgStepAlpha A (cgIter A b 0 0) = 17 / 65 := by
    rw [cgStepAlpha_apply, hr0_sq, hp0Ap0]
  have hΔ0 : cgDelta A (cgIter A b 0 0) = 289 / 65 := by
    rw [cgDelta_apply, hα0, hr0_sq]; norm_num
  have h1_x : (cgIter A b 0 1).x =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i.val = 0 then (68 / 65 : ℝ) else 17 / 65) := by
    apply WithLp.ofLp_injective 2; ext i; rw [cgIter_succ, cgStep_x, hα0]
    fin_cases i <;> simp [b, d]; norm_num
  have h1_r : (cgIter A b 0 1).r =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i.val = 0 then (-12 / 65 : ℝ) else 48 / 65) := by
    apply WithLp.ofLp_injective 2; ext i; rw [cgIter_succ, cgStep_r, hα0]
    fin_cases i <;>
      (simp [A, b, d, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
  have hr1_sq : ‖(cgIter A b 0 1).r‖ ^ 2 = 2448 / 4225 := by
    rw [h1_r, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hβ1 : cgStepBeta (cgIter A b 0 0).r (cgIter A b 0 1).r = 144 / 4225 := by
    rw [cgStepBeta_apply, hr1_sq, hr0_sq]; norm_num
  have h1_p : (cgIter A b 0 1).p =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i.val = 0 then (-204 / 4225 : ℝ) else 3264 / 4225) := by
    apply WithLp.ofLp_injective 2; ext i; rw [cgIter_succ_p, hβ1, h1_r]
    fin_cases i <;> simp [b, d] <;> norm_num
  have hp1Ap1 : ⟪(cgIter A b 0 1).p, A.toEuclideanLin (cgIter A b 0 1).p⟫_ℝ = 166464 / 274625 := by
    rw [h1_p, EuclideanSpace.inner_eq_star_dotProduct]
    simp [A, d, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hα1 : cgStepAlpha A (cgIter A b 0 1) = 65 / 68 := by
    rw [cgStepAlpha_apply, hr1_sq, hp1Ap1]; norm_num
  have hΔ1 : cgDelta A (cgIter A b 0 1) = 36 / 65 := by
    rw [cgDelta_apply, hα1, hr1_sq]; norm_num
  have h2_x : (cgIter A b 0 2).x = x_star := by
    apply WithLp.ofLp_injective 2; ext i; rw [cgIter_succ, cgStep_x, hα1, h1_x, h1_p]
    fin_cases i <;> simp [x_star] <;> norm_num
  have hest : cgEstimate A b 0 0 1 = 5 := by
    rw [cgEstimate_apply, show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide,
      Finset.sum_pair zero_ne_one, hΔ0, hΔ1]; norm_num
  have herr0 : A.energyNorm (x_star - (cgIter A b 0 0).x) ^ 2 = 5 := by
    have hhs := hestenesStiefel_energyNorm_sq_of_posDef hA hAx 0 (Nat.zero_le 1)
    rw [hest, h2_x, sub_self, Matrix.energyNorm_zero_right] at hhs; linarith
  have hadapt : adaptiveDelay (fun j ↦ cgDelta A (cgIter A b 0 j)) 0 1 (1 / 4) = 1 := by
    rw [adaptiveDelay_apply]
    have hcut : adaptiveCutoffIndex (fun j ↦ cgDelta A (cgIter A b 0 j)) 0 1 = 0 := by
      rw [adaptiveCutoffIndex_apply]
      have hico : Finset.Ico 0 1 = ({0} : Finset ℕ) := by decide
      have hnot : ¬ (windowSum (fun j ↦ cgDelta A (cgIter A b 0 j)) 0 1 /
          windowSum (fun j ↦ cgDelta A (cgIter A b 0 j)) 0 1 ≤ 1e-4) := by
        rw [show windowSum (fun j ↦ cgDelta A (cgIter A b 0 j)) 0 1 = 5 from hest]; norm_num
      dsimp only; rw [hico, Finset.filter_singleton, ite_eq_right hnot,
        dite_eq_right (Finset.not_nonempty_empty)]
    rw [hcut]; dsimp only
    have hmax : adaptiveMaxRatio (fun j ↦ cgDelta A (cgIter A b 0 j)) 0 1 = 325 / 289 := by
      rw [adaptiveMaxRatio_apply, dite_eq_left zero_lt_one]
      simp only [show Finset.Ico 0 1 = ({0} : Finset ℕ) by decide, Finset.sup'_singleton,
        show windowSum (fun j ↦ cgDelta A (cgIter A b 0 j)) 0 1 = 5 from hest, hΔ0]; norm_num
    rw [hmax]
    simp only [Nat.sub_zero, Function.iterate_one, Nat.sub_self, hΔ1]
    rw [show windowSum (fun j ↦ cgDelta A (cgIter A b 0 j)) 0 0 = 289 / 65 by
      rw [windowSum_apply, Finset.Icc_self, Finset.sum_singleton, hΔ0]]
    exact ite_eq_left ⟨by norm_num, zero_lt_one⟩
  exact ⟨A, b, x_star, hA, hAx, h2_x, hest, herr0, hadapt⟩

end Papers.arxiv_2305_02044
