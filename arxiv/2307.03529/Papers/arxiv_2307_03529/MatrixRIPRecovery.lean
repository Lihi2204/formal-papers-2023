module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Algorithms.Ellipsoid.Basic
public import Papers.arxiv_2307_03529.MatrixNuclearRecovery

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Ellipsoid-Method Nuclear-Norm Recovery for Integer Matrices

Constructs a strong separation oracle (`ripSepOracle`, `isStrongSeparationOracle_ripSepOracle`)
for `{X | ‖𝒜(X) - b‖₂ ≤ 1/200 ∧ ‖X‖_* ≤ t}` and applies `Cslib.Algorithms.Ellipsoid` with
entrywise rounding (`ripEllipsoidRecover`) to prove exact recovery of rank-`≤ k` integer matrices
in `[-β, β]^{n × n}` under Matrix RIP (`ripEllipsoidRecover_eq_of_isMatRIP`).
-/

open Matrix.OrderedSVD
open scoped NNReal ENNReal BigOperators Matrix InnerProductSpace
open Cslib Cslib.Algorithms.Ellipsoid

namespace Papers.arxiv_2307_03529

public section

/-! ### Part 3: Ellipsoid Method Recovery for Integer Matrices -/

section EllipsoidRecovery

open scoped Matrix.Norms.Frobenius

/-- Convert a flat real vector on `Fin n × Fin n` to an `n × n` real matrix. -/
@[expose] def flatToMat {n : ℕ} (v : (Fin n × Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v (i, j)

/-- Convert an `n × n` real matrix to a flat real vector on `Fin n × Fin n`. -/
@[expose] def matToFlat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : (Fin n × Fin n) → ℝ :=
  fun p ↦ M p.1 p.2

private theorem dotProduct_matToFlat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matToFlat A ⬝ᵥ matToFlat B = ⟪A, B⟫_ℝ := by
  rw [dotProduct, Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]; rfl

private theorem dotProduct_matToFlat_right {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (v : (Fin n × Fin n) → ℝ) :
    matToFlat A ⬝ᵥ v = ⟪A, flatToMat v⟫_ℝ :=
  dotProduct_matToFlat A (flatToMat v)

private theorem dotProduct_self_flatToMat {n : ℕ} (v : (Fin n × Fin n) → ℝ) :
    v ⬝ᵥ v = ‖flatToMat v‖ ^ 2 := by
  have h1 : v ⬝ᵥ v = ⟪flatToMat v, flatToMat v⟫_ℝ :=
    dotProduct_matToFlat (flatToMat v) (flatToMat v)
  rw [h1, real_inner_self_eq_norm_sq]

/-- Feasible convex set `P(A, b, t) = {X | ‖𝒜(X) - b‖₂ ≤ 1/200 ∧ ‖X‖_* ≤ t}` on
`(Fin n × Fin n) → ℝ`. -/
@[expose] def ripFeasibleSet {α n : ℕ} (A : Fin α → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin α → ℝ) (t : ℝ) : Set ((Fin n × Fin n) → ℝ) :=
  {v | ‖WithLp.toLp 2 (matSensingOp A (flatToMat v) - b)‖ ≤ (1 / 200 : ℝ) ∧
    nuclearNorm (flatToMat v) ≤ t}

/-- Strong separation oracle for `ripFeasibleSet A b t` using the residual gradient
`𝒜^*(𝒜(X) - b)` and an SVD subgradient `U Vᵀ` of the nuclear norm. -/
noncomputable def ripSepOracle {α n : ℕ} (hn : 0 < n)
    (A : Fin α → Matrix (Fin n) (Fin n) ℝ) (b : Fin α → ℝ) (t : ℝ)
    (v : (Fin n × Fin n) → ℝ) : Option ((Fin n × Fin n) → ℝ) :=
  let _ := Classical.dec
  let rVec : Fin α → ℝ := matSensingOp A (flatToMat v) - b
  if ‖WithLp.toLp 2 rVec‖ > (1 / 200 : ℝ) then
    let g := matToFlat (matSensingAdjoint A rVec)
    if g ≠ 0 then some g
    else some (fun p ↦ if p = (⟨0, hn⟩, ⟨0, hn⟩) then 1 else 0)
  else if nuclearNorm (flatToMat v) > t then
    let U := (exists_svd_factorization (flatToMat v)).choose
    let V := (exists_svd_factorization (flatToMat v)).choose_spec.choose
    some (matToFlat ((U : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ))
  else
    none

private theorem unitary_mul_transpose_ne_zero {n : ℕ} (hn : 0 < n)
    (U V : Matrix.unitaryGroup (Fin n) ℝ) :
    matToFlat ((U : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) ≠ 0 := by
  intro h0
  have hM0 : (U : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ = 0 := by
    ext i j; simpa [matToFlat] using congrFun h0 (i, j)
  have h1 : ((U : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
      ((U : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)ᵀ = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (U : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ *
          ((V : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ)
        = (U : Matrix (Fin n) (Fin n) ℝ) *
            (((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ)) *
              (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            rw [matrix_transpose_mul_unitary V, Matrix.one_mul]
      _ = 1 := matrix_unitary_mul_transpose U
  rw [hM0, Matrix.zero_mul] at h1
  have h01 := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
  simp at h01

/-- `ripSepOracle hn A b t` is a valid `IsStrongSeparationOracle` for `ripFeasibleSet A b t`. -/
theorem isStrongSeparationOracle_ripSepOracle {α n : ℕ} (hn : 0 < n)
    (A : Fin α → Matrix (Fin n) (Fin n) ℝ) (b : Fin α → ℝ) (t : ℝ) :
    IsStrongSeparationOracle (ripFeasibleSet A b t) (ripSepOracle hn A b t) where
  mem_of_eq_none {v} h := by
    classical
    simp only [ripSepOracle] at h
    by_cases h1 : ‖WithLp.toLp 2 (matSensingOp A (flatToMat v) - b)‖ > (1 / 200 : ℝ)
    · simp only [h1, ↓reduceIte] at h
      split_ifs at h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : nuclearNorm (flatToMat v) > t
      · simp only [h2, ↓reduceIte] at h; cases h
      · exact ⟨not_lt.mp h1, not_lt.mp h2⟩
  ne_zero_of_eq_some {v g} h := by
    classical
    simp only [ripSepOracle] at h
    by_cases h1 : ‖WithLp.toLp 2 (matSensingOp A (flatToMat v) - b)‖ > (1 / 200 : ℝ)
    · simp only [h1, ↓reduceIte] at h
      by_cases hg : matToFlat (matSensingAdjoint A (matSensingOp A (flatToMat v) - b)) ≠ 0
      · rw [ite_eq_left hg] at h; cases h; exact hg
      · rw [ite_eq_right hg] at h; cases h
        intro h0; have h00 := congrFun h0 (⟨0, hn⟩, ⟨0, hn⟩); simp at h00
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : nuclearNorm (flatToMat v) > t
      · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h
        exact unitary_mul_transpose_ne_zero hn _ _
      · simp only [h2, ↓reduceIte] at h; cases h
  separates {v g} h x hx := by
    classical
    simp only [ripSepOracle] at h
    let rVec : Fin α → ℝ := matSensingOp A (flatToMat v) - b
    have hrx_le : ‖WithLp.toLp 2 (matSensingOp A (flatToMat x) - b)‖ ≤ 1 / 200 := hx.1
    by_cases h1 : ‖WithLp.toLp 2 rVec‖ > (1 / 200 : ℝ)
    · simp only [show ‖WithLp.toLp 2 (matSensingOp A (flatToMat v) - b)‖ > (1 / 200 : ℝ) from h1,
        ↓reduceIte] at h
      by_cases hg : matToFlat (matSensingAdjoint A rVec) ≠ 0
      · rw [ite_eq_left (show matToFlat (matSensingAdjoint A (matSensingOp A (flatToMat v) - b)) ≠ 0
          from hg)] at h
        cases h
        have hdiff_dot :
            matToFlat (matSensingAdjoint A rVec) ⬝ᵥ v -
              matToFlat (matSensingAdjoint A rVec) ⬝ᵥ x =
            rVec ⬝ᵥ (matSensingOp A (flatToMat v) - matSensingOp A (flatToMat x)) := by
          rw [dotProduct_matToFlat_right, dotProduct_matToFlat_right, ← inner_sub_right,
            ← inner_matSensingOp_eq_frobenius_inner, matSensingOp_sub]
        have hrx_eq :
            matSensingOp A (flatToMat v) - matSensingOp A (flatToMat x) =
              rVec - (matSensingOp A (flatToMat x) - b) := by dsimp only [rVec]; abel
        have hinner_eq :
            rVec ⬝ᵥ (matSensingOp A (flatToMat v) - matSensingOp A (flatToMat x)) =
              ‖WithLp.toLp 2 rVec‖ ^ 2 -
                ⟪WithLp.toLp 2 rVec, WithLp.toLp 2 (matSensingOp A (flatToMat x) - b)⟫_ℝ := by
          rw [hrx_eq, dotProduct_sub]
          have hself : rVec ⬝ᵥ rVec = ‖WithLp.toLp 2 rVec‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct]
          have hcross : rVec ⬝ᵥ (matSensingOp A (flatToMat x) - b) =
              ⟪WithLp.toLp 2 rVec, WithLp.toLp 2 (matSensingOp A (flatToMat x) - b)⟫_ℝ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
          rw [hself, hcross]
        have hcs := real_inner_le_norm (WithLp.toLp 2 rVec)
          (WithLp.toLp 2 (matSensingOp A (flatToMat x) - b))
        have hpos : 0 < ‖WithLp.toLp 2 rVec‖ := by linarith
        nlinarith
      · exfalso
        push Not at hg
        have horth : rVec ⬝ᵥ (matSensingOp A (flatToMat v) - matSensingOp A (flatToMat x)) = 0 := by
          rw [← matSensingOp_sub, inner_matSensingOp_eq_frobenius_inner,
            ← show flatToMat (v - x) = flatToMat v - flatToMat x by ext i j; rfl,
            ← dotProduct_matToFlat_right, hg, zero_dotProduct]
        have hrx_eq : matSensingOp A (flatToMat x) - b =
            rVec - (matSensingOp A (flatToMat v) - matSensingOp A (flatToMat x)) := by
          dsimp only [rVec]; abel
        have hsq :
            ‖WithLp.toLp 2 (matSensingOp A (flatToMat x) - b)‖ ^ 2 =
              ‖WithLp.toLp 2 rVec‖ ^ 2 +
                ‖WithLp.toLp 2
                  (matSensingOp A (flatToMat v) - matSensingOp A (flatToMat x))‖ ^ 2 := by
          have hvec : WithLp.toLp 2 (matSensingOp A (flatToMat x) - b) =
              WithLp.toLp 2 rVec -
                WithLp.toLp 2 (matSensingOp A (flatToMat v) - matSensingOp A (flatToMat x)) := by
            ext i; exact congrFun hrx_eq i
          rw [hvec, norm_sub_sq_real]
          have hinner0 :
              ⟪WithLp.toLp 2 rVec,
                WithLp.toLp 2
                  (matSensingOp A (flatToMat v) - matSensingOp A (flatToMat x))⟫_ℝ = 0 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]; simpa [dotProduct, mul_comm] using horth
          rw [hinner0]; ring
        nlinarith [norm_nonneg (WithLp.toLp 2 (matSensingOp A (flatToMat x) - b)),
          sq_nonneg ‖WithLp.toLp 2 (matSensingOp A (flatToMat v) - matSensingOp A (flatToMat x))‖]
    · simp only [show ¬ ‖WithLp.toLp 2 (matSensingOp A (flatToMat v) - b)‖ > (1 / 200 : ℝ) from h1,
        ↓reduceIte] at h
      by_cases h2 : nuclearNorm (flatToMat v) > t
      · simp only [h2, ↓reduceIte, Option.some.injEq] at h
        subst h
        let U := (exists_svd_factorization (flatToMat v)).choose
        let V := (exists_svd_factorization (flatToMat v)).choose_spec.choose
        have hSVD := (exists_svd_factorization (flatToMat v)).choose_spec.choose_spec
        let W : Matrix.unitaryGroup (Fin n) ℝ := U * star V
        have hW_coe : (W : Matrix (Fin n) (Fin n) ℝ) =
            (U : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          simp [W, Submonoid.coe_mul, Unitary.coe_star, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial]
        have hinner_v : ⟪(W : Matrix (Fin n) (Fin n) ℝ), flatToMat v⟫_ℝ =
            nuclearNorm (flatToMat v) := by
          have hSVD' : flatToMat v = (U : Matrix (Fin n) (Fin n) ℝ) *
              rectDiag n n (singVal (flatToMat v)) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            have h1 := hSVD
            simp only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] at h1
            exact h1
          conv_lhs => rw [hW_coe, hSVD', Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
          simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
            Matrix.transpose_transpose]
          calc ((V : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ *
                ((U : Matrix (Fin n) (Fin n) ℝ) * rectDiag n n (singVal (flatToMat v)) *
                  (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)).trace
              = ((V : Matrix (Fin n) (Fin n) ℝ) *
                  (((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ)) *
                    rectDiag n n (singVal (flatToMat v))) *
                  (V : Matrix (Fin n) (Fin n) ℝ)ᵀ).trace := by simp only [Matrix.mul_assoc]
            _ = ((V : Matrix (Fin n) (Fin n) ℝ) * rectDiag n n (singVal (flatToMat v)) *
                  (V : Matrix (Fin n) (Fin n) ℝ)ᵀ).trace := by
                  rw [matrix_transpose_mul_unitary U, Matrix.one_mul]
            _ = (rectDiag n n (singVal (flatToMat v)) *
                  ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ))).trace := by
                  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
            _ = (rectDiag n n (singVal (flatToMat v))).trace := by
                  rw [matrix_transpose_mul_unitary V, Matrix.mul_one]
            _ = nuclearNorm (flatToMat v) := by
                  simp only [Matrix.trace, Matrix.diag_apply, nuclearNorm_def]
                  refine Fintype.sum_equiv (finCongr (Nat.min_self n).symm) _ _ fun i ↦ ?_
                  simp [rectDiag_apply]; rfl
        have hinner_x : ⟪(W : Matrix (Fin n) (Fin n) ℝ), flatToMat x⟫_ℝ ≤ t := by
          have h1 := frobenius_inner_le_spectralOpNorm_mul_nuclearNorm
            (W : Matrix (Fin n) (Fin n) ℝ) (flatToMat x)
          have h2 := spectralOpNorm_unitary_le_one W
          have h3 : spectralOpNorm (W : Matrix (Fin n) (Fin n) ℝ) * nuclearNorm (flatToMat x) ≤
              1 * nuclearNorm (flatToMat x) :=
            mul_le_mul_of_nonneg_right h2 (nuclearNorm_nonneg _)
          linarith [hx.2]
        rw [← hW_coe, dotProduct_matToFlat_right, dotProduct_matToFlat_right]
        linarith
      · simp only [h2, ↓reduceIte] at h; cases h

/-- Outer bounding radius `R(n, β) = n² β + 2` for the ellipsoid method. -/
@[expose] def ripOuterRadius (n β : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (β : ℝ) + 2

/-- Polynomial iteration count `N(n, β) = ⌈2 n² (n² + 1) log(200 (n + 1) R(n, β))⌉ + 1`
for the ellipsoid method on `Fin n × Fin n`. -/
noncomputable def ripEllipsoidSteps (n β : ℕ) : ℕ :=
  Nat.ceil (2 * ((n * n : ℕ) : ℝ) * (((n * n : ℕ) : ℝ) + 1) *
    Real.log (ripOuterRadius n β / ((1 / 200 : ℝ) / ((n : ℝ) + 1)))) + 1

/-- Ellipsoid center produced by `Cslib.Algorithms.Ellipsoid.run` for nuclear-norm level
`m / 400`. -/
private noncomputable def ripEllipsoidCenter {α n : ℕ} (hn : 0 < n) (β : ℕ)
    (A : Fin α → Matrix (Fin n) (Fin n) ℝ) (b : Fin α → ℝ) (m : ℕ) : (Fin n × Fin n) → ℝ :=
  (Cslib.Algorithms.Ellipsoid.run
    (ripSepOracle hn A b ((m : ℝ) / 400)) ((ripOuterRadius n β ^ 2) • 1) 0
    (ripEllipsoidSteps n β)).center

/-- Ellipsoid-method nuclear-norm recovery for integer matrices in `[-β, β]^{n × n}`:
scans nuclear-norm levels `t_m = m / 400` via `Cslib.Algorithms.Ellipsoid.run` and rounds the
first feasible center entrywise to `ℤ`. -/
noncomputable def ripEllipsoidRecover {α n : ℕ} (hn : 0 < n) (β : ℕ)
    (A : Fin α → Matrix (Fin n) (Fin n) ℝ) (b : Fin α → ℝ) : Matrix (Fin n) (Fin n) ℤ :=
  match (List.range (400 * (n ^ 2 * β + 1) + 1)).find? fun (m : ℕ) ↦
      (ripSepOracle hn A b ((m : ℝ) / 400) (ripEllipsoidCenter hn β A b m)).isNone with
  | some m => Matrix.of fun i j ↦ round (flatToMat (ripEllipsoidCenter hn β A b m) i j)
  | none => 0

private theorem round_eq_of_abs_sub_lt_half {x : ℝ} {z : ℤ} (h : |x - (z : ℝ)| < 1 / 2) :
    round x = z := by
  rw [round_eq]; rw [abs_lt] at h
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- **Exact ellipsoid recovery under Matrix RIP**: if `A` satisfies
`IsMatRIP A (min (5 * k) n) (1 / 11)` and `∑ t, ‖A t‖² ≤ n²` (e.g., `bernoulliSensingOp α n ω`),
then for every integer matrix `X_int ∈ [-β, β]^{n × n}` of real rank at most `k`,
`ripEllipsoidRecover hn β A (matSensingOp A (X_int.map Int.cast)) = X_int`. -/
theorem ripEllipsoidRecover_eq_of_isMatRIP {α n k : ℕ} (hn : 0 < n) (β : ℕ)
    {A : Fin α → Matrix (Fin n) (Fin n) ℝ}
    (hRIP : IsMatRIP A (min (5 * k) n) (1 / 11))
    (hAnorm : ∑ t : Fin α, ‖A t‖ ^ 2 ≤ (n : ℝ) ^ 2)
    {X_int : Matrix (Fin n) (Fin n) ℤ}
    (hXb : MatInEntryBound β X_int)
    (hXrank : (X_int.map (Int.cast : ℤ → ℝ)).rank ≤ k) :
    ripEllipsoidRecover hn β A (matSensingOp A (X_int.map (Int.cast : ℤ → ℝ))) = X_int := by
  classical
  let X₀ : Matrix (Fin n) (Fin n) ℝ := X_int.map (Int.cast : ℤ → ℝ)
  let b : Fin α → ℝ := matSensingOp A X₀
  let R : ℝ := ripOuterRadius n β
  let N : ℕ := ripEllipsoidSteps n β
  let M_grid : ℕ := 400 * (n ^ 2 * β + 1)
  let cOf : ℕ → (Fin n × Fin n) → ℝ := ripEllipsoidCenter hn β A b
  have hR_pos : 0 < R := by dsimp only [R, ripOuterRadius]; positivity
  have hX₀_frob : ‖X₀‖ ≤ (n : ℝ) * (β : ℝ) := by
    have hsq : ‖X₀‖ ^ 2 ≤ ((n : ℝ) * (β : ℝ)) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum]
      calc ∑ i : Fin n, ∑ j : Fin n, X₀ i j ^ 2
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (β : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hij : |X₀ i j| ≤ (β : ℝ) := by
              have h2 : |(X_int i j : ℝ)| ≤ (β : ℝ) := by exact_mod_cast hXb i j
              simpa [X₀] using h2
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hij 2
        _ = ((n : ℝ) * (β : ℝ)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    nlinarith [norm_nonneg X₀,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) β)]
  have hX₀_nuc : nuclearNorm X₀ ≤ (n : ℝ) ^ 2 * (β : ℝ) := by
    have hrn : X₀.rank ≤ n := by
      rw [Matrix.rank]
      simpa using Submodule.finrank_le (LinearMap.range X₀.mulVecLin)
    have h1 := nuclearNorm_le_sqrt_rank_mul_frobenius hrn
    have hsqn : Real.sqrt n ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg n]
    calc nuclearNorm X₀ ≤ Real.sqrt n * ‖X₀‖ := h1
      _ ≤ (n : ℝ) * ((n : ℝ) * (β : ℝ)) :=
          mul_le_mul hsqn hX₀_frob (norm_nonneg _) (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ 2 * (β : ℝ) := by ring
  let m₀ : ℕ := Nat.ceil (400 * (nuclearNorm X₀ + 1 / 200))
  have hm₀_ge : nuclearNorm X₀ + 1 / 200 ≤ (m₀ : ℝ) / 400 := by
    have h1 : 400 * (nuclearNorm X₀ + 1 / 200) ≤ (m₀ : ℝ) := Nat.le_ceil _; linarith
  have hm₀_lt : (m₀ : ℝ) / 400 < nuclearNorm X₀ + 1 / 200 + 1 / 400 := by
    have hnn : 0 ≤ 400 * (nuclearNorm X₀ + 1 / 200) := by linarith [nuclearNorm_nonneg X₀]
    have h1 : (m₀ : ℝ) < 400 * (nuclearNorm X₀ + 1 / 200) + 1 := Nat.ceil_lt_add_one hnn
    linarith
  have hm₀_le_grid : m₀ ≤ M_grid := by
    have h1 : 400 * (nuclearNorm X₀ + 1 / 200) ≤ (M_grid : ℝ) := by
      dsimp only [M_grid]; push_cast; linarith
    exact Nat.ceil_le.mpr h1
  have hm₀_mem : cOf m₀ ∈ ripFeasibleSet A b ((m₀ : ℝ) / 400) := by
    let r_ball : ℝ := (1 / 200 : ℝ) / ((n : ℝ) + 1)
    have hr_pos : 0 < r_ball := by dsimp only [r_ball]; positivity
    have hsub_inner : {v | (v - matToFlat X₀) ⬝ᵥ (v - matToFlat X₀) ≤ r_ball ^ 2} ⊆
        ripFeasibleSet A b ((m₀ : ℝ) / 400) := by
      intro v hv
      have hdiff_norm : ‖flatToMat v - X₀‖ ≤ r_ball := by
        have hv' : (v - matToFlat X₀) ⬝ᵥ (v - matToFlat X₀) ≤ r_ball ^ 2 := hv
        have h1 : (v - matToFlat X₀) ⬝ᵥ (v - matToFlat X₀) = ‖flatToMat v - X₀‖ ^ 2 := by
          have : flatToMat (v - matToFlat X₀) = flatToMat v - X₀ := by ext i j; rfl
          rw [dotProduct_self_flatToMat, this]
        rw [h1] at hv'; nlinarith [norm_nonneg (flatToMat v - X₀)]
      constructor
      · have hsq : ‖WithLp.toLp 2 (matSensingOp A (flatToMat v) - b)‖ ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ t : Fin α,
              ‖(WithLp.toLp 2 (matSensingOp A (flatToMat v) - b)) t‖ ^ 2 ≤
                ‖A t‖ ^ 2 * ‖flatToMat v - X₀‖ ^ 2 := fun t ↦ by
            have hteq : (WithLp.toLp 2 (matSensingOp A (flatToMat v) - b)) t =
                ⟪A t, flatToMat v - X₀⟫_ℝ := by simp [b, matSensingOp_apply, inner_sub_right]
            rw [hteq, Real.norm_eq_abs, sq_abs]
            simpa [sq_abs, mul_pow] using
              pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (A t) (flatToMat v - X₀)) 2
          calc ∑ t : Fin α, ‖(WithLp.toLp 2 (matSensingOp A (flatToMat v) - b)) t‖ ^ 2
              ≤ ∑ t : Fin α, ‖A t‖ ^ 2 * ‖flatToMat v - X₀‖ ^ 2 :=
                Finset.sum_le_sum fun t _ ↦ hterm t
            _ = (∑ t : Fin α, ‖A t‖ ^ 2) * ‖flatToMat v - X₀‖ ^ 2 := by rw [← Finset.sum_mul]
            _ ≤ (n : ℝ) ^ 2 * r_ball ^ 2 :=
                mul_le_mul hAnorm (pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2)
                  (sq_nonneg _) (by positivity)
            _ ≤ ((n : ℝ) + 1) ^ 2 * r_ball ^ 2 := by
                have : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
                exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
            _ = (1 / 200 : ℝ) ^ 2 := by
                dsimp only [r_ball]
                have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                field_simp [hpos.ne']
        nlinarith [norm_nonneg (WithLp.toLp 2 (matSensingOp A (flatToMat v) - b))]
      · have hrn : (flatToMat v - X₀).rank ≤ n := by
          rw [Matrix.rank]
          simpa using Submodule.finrank_le (LinearMap.range (flatToMat v - X₀).mulVecLin)
        have hsqn : Real.sqrt n ≤ (n : ℝ) + 1 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg n]
        have hdiff_nuc : nuclearNorm (flatToMat v - X₀) ≤ 1 / 200 := by
          calc nuclearNorm (flatToMat v - X₀)
              ≤ Real.sqrt n * ‖flatToMat v - X₀‖ := nuclearNorm_le_sqrt_rank_mul_frobenius hrn
            _ ≤ ((n : ℝ) + 1) * r_ball :=
                mul_le_mul hsqn hdiff_norm (norm_nonneg _) (by positivity)
            _ = 1 / 200 := by
                dsimp only [r_ball]
                have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                field_simp [hpos.ne']
        have htri :
            nuclearNorm (flatToMat v) ≤ nuclearNorm X₀ + nuclearNorm (flatToMat v - X₀) := by
          have : flatToMat v = X₀ + (flatToMat v - X₀) := (add_sub_cancel X₀ _).symm
          conv_lhs => rw [this]
          exact nuclearNorm_add_le _ _
        linarith
    have hsub_outer : ripFeasibleSet A b ((m₀ : ℝ) / 400) ⊆
        {v | (v - 0) ⬝ᵥ (v - 0) ≤ R ^ 2} := by
      intro v hv
      have h1 : ‖flatToMat v‖ ≤ (m₀ : ℝ) / 400 :=
        (frobenius_norm_le_nuclearNorm (flatToMat v)).trans hv.2
      have h2 : (m₀ : ℝ) / 400 ≤ R := by dsimp only [R, ripOuterRadius]; linarith
      change (v - 0) ⬝ᵥ (v - 0) ≤ R ^ 2
      simpa only [sub_zero, dotProduct_self_flatToMat] using
        pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    have hN : 2 * (Fintype.card (Fin n × Fin n) : ℝ) *
        ((Fintype.card (Fin n × Fin n) : ℝ) + 1) * Real.log (R / r_ball) < (N : ℝ) := by
      have hcard : Fintype.card (Fin n × Fin n) = n * n := by simp
      rw [hcard]
      dsimp only [N, ripEllipsoidSteps, R, r_ball]
      have hceil := Nat.le_ceil (2 * ((n * n : ℕ) : ℝ) * (((n * n : ℕ) : ℝ) + 1) *
        Real.log (ripOuterRadius n β / ((1 / 200 : ℝ) / ((n : ℝ) + 1))))
      have hNcast : ((Nat.ceil (2 * ((n * n : ℕ) : ℝ) * (((n * n : ℕ) : ℝ) + 1) *
            Real.log (ripOuterRadius n β / ((1 / 200 : ℝ) / ((n : ℝ) + 1)))) + 1 : ℕ) : ℝ) =
          (Nat.ceil (2 * ((n * n : ℕ) : ℝ) * (((n * n : ℕ) : ℝ) + 1) *
            Real.log (ripOuterRadius n β / ((1 / 200 : ℝ) / ((n : ℝ) + 1)))) : ℝ) + 1 := by
        push_cast; rfl
      rw [hNcast]; linarith
    exact Cslib.Algorithms.Ellipsoid.center_mem_of_ball_subset
      (isStrongSeparationOracle_ripSepOracle hn A b _) hr_pos hR_pos hsub_inner hsub_outer hN
  have hnone_m₀ : (ripSepOracle hn A b ((m₀ : ℝ) / 400) (cOf m₀)).isNone = true := by
    rw [Option.isNone_iff_eq_none, (isStrongSeparationOracle_ripSepOracle hn A b _).eq_none_iff]
    exact hm₀_mem
  have hex_find : ∃ m ∈ List.range (M_grid + 1),
      (ripSepOracle hn A b ((m : ℝ) / 400) (cOf m)).isNone = true :=
    ⟨m₀, List.mem_range.mpr (by omega), hnone_m₀⟩
  cases hfind : (List.range (M_grid + 1)).find?
      (fun (m : ℕ) ↦ (ripSepOracle hn A b ((m : ℝ) / 400) (cOf m)).isNone) with
  | none =>
    exfalso; rcases hex_find with ⟨m, hm, hok⟩
    exact absurd ((List.find?_eq_none.mp hfind) m hm) (by simp [hok])
  | some mStar =>
    have hspec := List.find?_eq_some_iff_getElem.mp hfind
    have hmStar_mem : cOf mStar ∈ ripFeasibleSet A b ((mStar : ℝ) / 400) := by
      rw [Option.isNone_iff_eq_none, (isStrongSeparationOracle_ripSepOracle hn A b _).eq_none_iff]
        at hspec
      exact hspec.1
    have hmStar_le : mStar ≤ m₀ := by
      rcases hspec.2 with ⟨idx, _, hget, hfirst⟩
      have hidx_eq : idx = mStar := by simpa using hget
      subst hidx_eq
      by_contra hgt; push Not at hgt
      have hnot := hfirst m₀ hgt
      simp only [List.getElem_range] at hnot
      simp [hnone_m₀] at hnot
    have hdist_lt : ‖flatToMat (cOf mStar) - X₀‖ < 1 / 2 := by
      have hres : ‖WithLp.toLp 2 (matSensingOp A (flatToMat (cOf mStar) - X₀))‖ ≤ 1 / 200 := by
        simpa only [matSensingOp_sub, b] using hmStar_mem.1
      have hnuc_le : nuclearNorm (flatToMat (cOf mStar)) ≤ nuclearNorm X₀ + 3 / 400 := by
        have h1 : (mStar : ℝ) / 400 ≤ (m₀ : ℝ) / 400 := by
          have : (mStar : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hmStar_le
          linarith
        linarith [hmStar_mem.2]
      by_cases hk0 : k = 0
      · subst hk0
        have hX₀0 : X₀ = 0 := by
          have h0 : X₀.rank = 0 := Nat.eq_zero_of_le_zero hXrank
          rw [← nuclearNorm_eq_zero_iff, nuclearNorm_def]
          exact Finset.sum_eq_zero fun j _ ↦ (singVal_eq_zero_iff_rank_le X₀ j).mpr (by omega)
        rw [hX₀0, sub_zero]
        rw [hX₀0, nuclearNorm_zero, zero_add] at hnuc_le
        linarith [frobenius_norm_le_nuclearNorm (flatToMat (cOf mStar))]
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hstab := nuclearNorm_stability_of_isMatRIP hk1 hRIP hXrank (X := flatToMat (cOf mStar))
        have hmax : max (0 : ℝ) (nuclearNorm (flatToMat (cOf mStar)) - nuclearNorm X₀) ≤ 3 / 400 :=
          max_le (by norm_num) (by linarith)
        linarith
    have hrec_eq : ripEllipsoidRecover hn β A b =
        Matrix.of fun i j ↦ round (flatToMat (cOf mStar) i j) := by
      unfold ripEllipsoidRecover
      dsimp only [M_grid, cOf] at hfind ⊢
      rw [hfind]
    rw [hrec_eq]
    ext i j; simp only [Matrix.of_apply]
    refine round_eq_of_abs_sub_lt_half ?_
    have hentry : |flatToMat (cOf mStar) i j - (X_int i j : ℝ)| ≤ ‖flatToMat (cOf mStar) - X₀‖ := by
      have hsq : |flatToMat (cOf mStar) i j - (X_int i j : ℝ)| ^ 2 ≤
          ‖flatToMat (cOf mStar) - X₀‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_sum]
        have hinner : |flatToMat (cOf mStar) i j - (X_int i j : ℝ)| ^ 2 =
            (flatToMat (cOf mStar) - X₀) i j ^ 2 := by simp [X₀, sq_abs]
        rw [hinner]
        refine le_trans ?_ (Finset.single_le_sum
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _) (Finset.mem_univ i))
        exact Finset.single_le_sum (fun b _ ↦ sq_nonneg _) (Finset.mem_univ j)
      nlinarith [abs_nonneg (flatToMat (cOf mStar) i j - (X_int i j : ℝ)),
        norm_nonneg (flatToMat (cOf mStar) - X₀)]
    linarith

/-- Helper: the scaled symmetric Bernoulli sensing family satisfies `∑ t, ‖A t‖² = n²` whenever
`0 < α`. -/
theorem bernoulliSensingOp_sum_norm_sq {α n : ℕ} (hα : 0 < α)
    (ω : Fin α → (Fin n × Fin n) → Bool) :
    ∑ t : Fin α, ‖bernoulliSensingOp α n ω t‖ ^ 2 = (n : ℝ) ^ 2 := by
  have hterm : ∀ t : Fin α, ‖bernoulliSensingOp α n ω t‖ ^ 2 = (α : ℝ)⁻¹ * (n : ℝ) ^ 2 := fun t ↦ by
    rw [bernoulliSensingOp_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg α), frobenius_norm_sq_eq_sum]
    congr 1
    have h1 : ∀ i j : Fin n, bernoulliUnscaledMat (ω t) i j ^ 2 = 1 := fun i j ↦ by
      rw [bernoulliUnscaledMat_apply, bernoulliEntry_sq]
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hα.ne' : (α : ℝ) ≠ 0), one_mul]

/-- Concrete non-vacuity witness for `thm_iso` (`n = 2`, `k = 1`, `r = 1`, `ζ = 1 / 2`) and
for `ripEllipsoidRecover_eq_of_isMatRIP` on a nonzero `2 × 2` rank-`1` integer matrix. -/
theorem matrixRIPRecovery_hypotheses_nonvacuous :
    ∃ (α n k : ℕ) (ζ : ℝ) (X_int : Matrix (Fin n) (Fin n) ℤ),
      1 ≤ k ∧ 1 ≤ n ∧ 0 < ζ ∧ ζ < 1 ∧
      (bernoulliRIPConst : ℝ) *
        max ((min (5 * k) n : ℝ) * (2 * n + 1)) (Real.log ζ⁻¹) ≤ (α : ℝ) ∧
      MatInEntryBound 1 X_int ∧ X_int ≠ 0 ∧
      (X_int.map (Int.cast : ℤ → ℝ)).rank ≤ k := by
  refine ⟨bernoulliRIPConst * 10, 2, 1, 1 / 2, !![(1 : ℤ), 0; 0, 0],
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · have hlog : Real.log ((1 / 2 : ℝ)⁻¹) ≤ 10 := by
      have h1 : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hinv : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
      rw [hinv]; linarith
    have hmax : max ((min (5 * 1) 2 : ℝ) * (2 * 2 + 1)) (Real.log ((1 / 2 : ℝ)⁻¹)) ≤ 10 :=
      max_le (by norm_num) hlog
    have hc : (0 : ℝ) ≤ (bernoulliRIPConst : ℝ) := by positivity
    push_cast; nlinarith
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp at h00
  · refine (rank_le_card_nonzero_rows _ ({0} : Finset (Fin 2)) fun i hi j ↦ ?_).trans (by simp)
    fin_cases i
    · exact absurd (Finset.mem_singleton_self 0) hi
    · fin_cases j <;> simp

end EllipsoidRecovery

end

end Papers.arxiv_2307_03529
