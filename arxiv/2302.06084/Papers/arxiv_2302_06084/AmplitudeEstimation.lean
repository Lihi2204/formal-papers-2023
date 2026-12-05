module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lvzhou Li, Jingquan Luo, "Concise and
   Efficient Quantum Algorithms for Distribution Closeness Testing", arXiv:2302.06084,
   https://arxiv.org/abs/2302.06084. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Register
public import Mathlib.Algebra.Star.StarProjection
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Papers.arxiv_2302_06084.DirichletBounds

/-!
# Quantum Amplitude Estimation (Brassard–Høyer–Mosca–Tapp)

This module gives an unconditional Lean 4 formalization (under standard Lean axioms) of Quantum
Amplitude Estimation (Theorem , `main.tex:196-204`, citing
Brassard, Høyer, Mosca, and Tapp, 2002).

Given a unitary `U` on a finite-dimensional Hilbert space `EuclideanSpace ℂ ι`, an orthogonal
projector `Π` (`IsStarProjection Π`), and a precision parameter `t ≥ 1`, we construct the explicit
quantum phase-estimation program `aeProgram t x₀` on `ZMod t × ι` using the Grover iterate
`Q = U (2|x₀⟩⟨x₀| - I) U⁻¹ (I - 2Π)` and `Cslib.Quantum.qft t`. The program makes structurally `t`
calls to `U`, `t - 1` calls to `U⁻¹`, and `t - 1` calls to controlled `(I - 2Π)`. Measuring the
precision register `y : ZMod t` and outputting `p̃ = sin²(π y / t)` yields

  `|p̃ - p| ≤ 2π √(p(1 - p)) / t + π² / t²`

with probability at least `8 / π²`, where `p = ‖Π (U |x₀⟩)‖²`.

## Main definitions

- `Papers.arxiv_2302_06084.projReflect`, `Papers.arxiv_2302_06084.zeroReflect`:
  the reflection unitaries `I - 2Π` and `I - 2|x₀⟩⟨x₀|`.
- `Papers.arxiv_2302_06084.groverOp`: the amplitude amplification iterate `Q`.
- `Papers.arxiv_2302_06084.AEStep`, `Papers.arxiv_2302_06084.AEProgram`,
  `Papers.arxiv_2302_06084.aeProgram`: structural oracle program for amplitude estimation.
- `Papers.arxiv_2302_06084.aeEstimate`: classical estimate `sin²(π y / t)`.
- `Papers.arxiv_2302_06084.aeOutputPMF`: Born-rule distribution of the precision register `y`.

## Main results

- `Papers.arxiv_2302_06084.aeProgram_uCalls`, `Papers.arxiv_2302_06084.aeProgram_uInvCalls`,
  `Papers.arxiv_2302_06084.aeProgram_reflectCalls`: exact structural oracle-call counts (`≤ t`).
- `Papers.arxiv_2302_06084.amplitudeEstimation_correct`: unconditional accuracy and `8 / π²`
  success-probability bound for any unitary `U` and orthogonal projector `Π`.
- `Papers.arxiv_2302_06084.amplitudeEstimation_theorem`: exact statement of Theorem
   (`main.tex:196-204`).
-/

public section

namespace Papers.arxiv_2302_06084

open Finset Matrix Cslib.Quantum

/-! ### Reflections, Controlled Operators, and Grover Iterate -/

section GroverOperators

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- Reflection unitary `I - 2Π` associated with an orthogonal projector `proj`
(`IsStarProjection proj`). -/
noncomputable def projReflect (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj) :
    Matrix.unitaryGroup ι ℂ := by
  refine ⟨1 - (2 : ℂ) • proj, ?_⟩
  have hHerm : (1 - (2 : ℂ) • proj).IsHermitian := by
    change star (1 - (2 : ℂ) • proj) = 1 - (2 : ℂ) • proj
    rw [star_sub, star_one, star_smul, hP.isSelfAdjoint.star_eq]
    simp
  have hsq : (1 - (2 : ℂ) • proj) * (1 - (2 : ℂ) • proj) = 1 := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_smul, hP.isIdempotentElem.eq]
    have h4 : ((2 : ℂ) * 2) • proj = (2 : ℂ) • proj + (2 : ℂ) • proj := by
      rw [← add_smul]; norm_num
    rw [h4]
    abel
  exact hHerm.mem_unitaryGroup_of_mul_self hsq

/-- Matrix value of `projReflect Π hΠ`. -/
theorem coe_projReflect (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj) :
    (projReflect proj hP : Matrix ι ι ℂ) = 1 - (2 : ℂ) • proj := by
  rfl

/-- Action of `projReflect Π hΠ` on any state `v`: `v - 2 (Π v)`. -/
theorem unitaryEquiv_projReflect (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj)
    (v : EuclideanSpace ℂ ι) :
    unitaryEquiv (projReflect proj hP) v =
      v - (2 : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj v := by
  ext x
  simp [unitaryEquiv_apply, coe_projReflect, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.ofLp_toEuclideanCLM]

/-- The rank-one orthogonal projector `|x₀⟩⟨x₀|` as a matrix. -/
noncomputable def ketZeroProj (x₀ : ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun x ↦ if x = x₀ then 1 else 0

/-- `ketZeroProj x₀` is an orthogonal projector (`IsStarProjection`). -/
theorem isStarProjection_ketZeroProj (x₀ : ι) : IsStarProjection (ketZeroProj x₀) := by
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [ketZeroProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp
  · ext x y
    simp only [ketZeroProj, Matrix.star_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; split_ifs <;> simp
    · simp [hxy, Ne.symm hxy]

/-- The reflection unitary `I - 2|x₀⟩⟨x₀|`. -/
noncomputable def zeroReflect (x₀ : ι) : Matrix.unitaryGroup ι ℂ :=
  projReflect (ketZeroProj x₀) (isStarProjection_ketZeroProj x₀)

/-- The negated reflection unitary `2|x₀⟩⟨x₀| - I = -(I - 2|x₀⟩⟨x₀|)`. -/
noncomputable def negZeroReflect (x₀ : ι) : Matrix.unitaryGroup ι ℂ :=
  ⟨-(zeroReflect x₀ : Matrix ι ι ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, star_neg, neg_mul_neg]
    exact Matrix.mem_unitaryGroup_iff.mp (zeroReflect x₀).2⟩

/-- The Grover / amplitude-amplification iterate `Q = U (2|x₀⟩⟨x₀| - I) U⁻¹ (I - 2Π)`. -/
noncomputable def groverOp (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ)
    (hP : IsStarProjection proj) (x₀ : ι) : Matrix.unitaryGroup ι ℂ :=
  U * negZeroReflect x₀ * U⁻¹ * projReflect proj hP

/-- Action of `U (2|x₀⟩⟨x₀| - I) U⁻¹` on any vector `v`: reflection `2 ⟨U x₀, v⟩ (U x₀) - v`. -/
private theorem unitaryEquiv_reflect_psi (U : Matrix.unitaryGroup ι ℂ) (x₀ : ι)
    (v : EuclideanSpace ℂ ι) :
    unitaryEquiv (U * negZeroReflect x₀ * U⁻¹) v =
      (2 * inner ℂ (unitaryEquiv U (ket x₀)) v) • unitaryEquiv U (ket x₀) - v := by
  have hneg : ∀ w : EuclideanSpace ℂ ι,
      unitaryEquiv (negZeroReflect x₀) w = (2 * inner ℂ (ket x₀) w) • ket x₀ - w := fun w ↦ by
    ext x
    have hinner : inner ℂ (ket x₀) w = w.ofLp x₀ := by
      simp [PiLp.inner_apply, ket_apply]
    have hcoe : (negZeroReflect x₀ : Matrix ι ι ℂ) = -(1 - (2 : ℂ) • ketZeroProj x₀) := by
      simp [negZeroReflect, zeroReflect, coe_projReflect]
    rw [hinner, unitaryEquiv_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, hcoe]
    simp only [Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ketZeroProj, Matrix.mulVec_diagonal, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hx : x = x₀
    · subst hx; simp
    · simp [hx]
  rw [unitaryEquiv_mul, unitaryEquiv_mul, hneg, map_sub, map_smul]
  have hinv : unitaryEquiv U (unitaryEquiv U⁻¹ v) = v := by
    rw [← unitaryEquiv_mul, mul_inv_cancel, unitaryEquiv_one]
  have hadj : inner ℂ (ket x₀) (unitaryEquiv U⁻¹ v) = inner ℂ (unitaryEquiv U (ket x₀)) v := by
    calc
      inner ℂ (ket x₀) (unitaryEquiv U⁻¹ v)
          = inner ℂ (unitaryEquiv U (ket x₀)) (unitaryEquiv U (unitaryEquiv U⁻¹ v)) :=
            ((unitaryEquiv U).inner_map_map _ _).symm
      _ = inner ℂ (unitaryEquiv U (ket x₀)) v := by rw [hinv]
  rw [hinv, hadj]

/-- Controlled unitary on `κ × ι` that applies `V` to register `ι` when `P k = true` and the
identity when `P k = false`. -/
noncomputable def ctrlOnFirst (P : κ → Bool) (V : Matrix.unitaryGroup ι ℂ) :
    Matrix.unitaryGroup (κ × ι) ℂ := by
  let M : Matrix (κ × ι) (κ × ι) ℂ :=
    fun x y ↦ if x.1 = y.1 then
      (if P x.1 then (V : Matrix ι ι ℂ) x.2 y.2 else if x.2 = y.2 then 1 else 0)
    else 0
  refine ⟨M, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨k₁, x₁⟩ ⟨k₂, x₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [Matrix.star_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [sum_eq_single k₁ (fun k₃ _ hk₃ ↦ sum_eq_zero fun x₃ _ ↦ by
      simp [M, Ne.symm hk₃]) (by simp)]
    by_cases hp : P k₁
    · have hV := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp V.2) x₁) x₂
      simpa [M, hp, Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using hV
    · simp only [M, hp, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, true_and]
      rw [sum_eq_single x₁ (fun x₃ _ hx₃ ↦ by simp [Ne.symm hx₃]) (by simp)]
      simp [eq_comm]
  · simp only [hk, Prod.mk.injEq, false_and, ↓reduceIte]
    refine sum_eq_zero fun k₃ _ ↦ sum_eq_zero fun x₃ _ ↦ ?_
    by_cases h13 : k₁ = k₃
    · subst h13; simp [M, Ne.symm hk]
    · simp [M, h13]

/-- Matrix entries of `ctrlOnFirst`. -/
theorem ctrlOnFirst_apply (P : κ → Bool) (V : Matrix.unitaryGroup ι ℂ) (x y : κ × ι) :
    (ctrlOnFirst P V : Matrix (κ × ι) (κ × ι) ℂ) x y =
      if x.1 = y.1 then
        (if P x.1 then (V : Matrix ι ι ℂ) x.2 y.2 else if x.2 = y.2 then 1 else 0)
      else 0 := by
  rfl

/-- Conjugating `ctrlOnFirst P V` by `onSecond U` conjugates the controlled block. -/
theorem onSecond_mul_ctrlOnFirst_mul_onSecond_inv (P : κ → Bool)
    (U V : Matrix.unitaryGroup ι ℂ) :
    onSecond (ι := κ) U * ctrlOnFirst P V * onSecond (ι := κ) U⁻¹ =
      ctrlOnFirst P (U * V * U⁻¹) := by
  apply Subtype.ext
  ext ⟨k₁, x₁⟩ ⟨k₂, x₂⟩
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type, onSecond_apply,
    ctrlOnFirst_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [sum_eq_single k₁ (fun k₃ _ hk₃ ↦ sum_eq_zero fun x₃ _ ↦ by
      simp [Ne.symm hk₃]) (by simp)]
    have hinner : ∀ x₃ : ι,
        (∑ k₄ : κ, ∑ x₄ : ι,
          ((if k₁ = k₄ then (1 : ℂ) else 0) * (U : Matrix ι ι ℂ) x₁ x₄) *
          (if k₄ = k₁ then (if P k₄ then (V : Matrix ι ι ℂ) x₄ x₃ else if x₄ = x₃ then 1 else 0)
            else 0)) =
        ∑ x₄ : ι, (U : Matrix ι ι ℂ) x₁ x₄ *
          (if P k₁ then (V : Matrix ι ι ℂ) x₄ x₃ else if x₄ = x₃ then 1 else 0) := fun x₃ ↦ by
      rw [sum_eq_single k₁ (fun k₄ _ hk₄ ↦ sum_eq_zero fun x₄ _ ↦ by
        simp [Ne.symm hk₄]) (by simp)]
      simp
    simp only [hinner, ↓reduceIte, one_mul]
    by_cases hp : P k₁
    · simp only [hp, ↓reduceIte]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hmul : ∀ x₃ : ι,
          (∑ x₄ : ι, (U : Matrix ι ι ℂ) x₁ x₄ * (if x₄ = x₃ then 1 else 0)) =
            (U : Matrix ι ι ℂ) x₁ x₃ := fun x₃ ↦ by
        rw [sum_eq_single x₃ (fun x₄ _ hx₄ ↦ by simp [hx₄]) (by simp)]
        simp
      simp only [hmul]
      have hU := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) x₁) x₂
      simpa [Matrix.mul_apply, Matrix.one_apply] using hU
  · simp only [hk, ↓reduceIte]
    refine sum_eq_zero fun k₃ _ ↦ sum_eq_zero fun x₃ _ ↦ ?_
    by_cases h32 : k₃ = k₂
    · subst h32; simp [hk]
    · simp [h32]

/-- Multiplying two controlled unitaries with the same predicate multiplies the blocks. -/
theorem ctrlOnFirst_mul (P : κ → Bool) (V W : Matrix.unitaryGroup ι ℂ) :
    ctrlOnFirst P V * ctrlOnFirst P W = ctrlOnFirst P (V * W) := by
  apply Subtype.ext
  ext ⟨k₁, x₁⟩ ⟨k₂, x₂⟩
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type, ctrlOnFirst_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [sum_eq_single k₁ (fun k₃ _ hk₃ ↦ sum_eq_zero fun x₃ _ ↦ by
      simp [Ne.symm hk₃]) (by simp)]
    simp only [↓reduceIte]
    by_cases hp : P k₁
    · simp [hp]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [sum_eq_single x₁ (fun x₃ _ hx₃ ↦ by simp [Ne.symm hx₃]) (by simp)]
      simp
  · simp only [hk, ↓reduceIte]
    refine sum_eq_zero fun k₃ _ ↦ sum_eq_zero fun x₃ _ ↦ ?_
    by_cases h13 : k₁ = k₃
    · subst h13; simp [hk]
    · simp [h13]

/-- Block-diagonal unitary applying `V ^ j.val` on block `j : ZMod t`. -/
noncomputable def ctrlPow {t : ℕ} [NeZero t] (V : Matrix.unitaryGroup ι ℂ) :
    Matrix.unitaryGroup (ZMod t × ι) ℂ := by
  let M : Matrix (ZMod t × ι) (ZMod t × ι) ℂ :=
    fun x y ↦ if x.1 = y.1 then ((V ^ x.1.val : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) x.2 y.2
      else 0
  refine ⟨M, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨j₁, x₁⟩ ⟨j₂, x₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [Matrix.star_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    rw [sum_eq_single j₁ (fun j₃ _ hj₃ ↦ sum_eq_zero fun x₃ _ ↦ by
      simp [M, Ne.symm hj₃]) (by simp)]
    have hV := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (V ^ j₁.val).2) x₁) x₂
    rw [Matrix.mul_apply, Matrix.one_apply] at hV
    simp only [Matrix.star_apply] at hV
    simpa [M] using hV
  · simp only [hj, Prod.mk.injEq, false_and, ↓reduceIte]
    refine sum_eq_zero fun j₃ _ ↦ sum_eq_zero fun x₃ _ ↦ ?_
    by_cases h13 : j₁ = j₃
    · subst h13; simp [M, Ne.symm hj]
    · simp [M, h13]

/-- Matrix entries of `ctrlPow`. -/
theorem ctrlPow_apply {t : ℕ} [NeZero t] (V : Matrix.unitaryGroup ι ℂ) (x y : ZMod t × ι) :
    (ctrlPow (t := t) V : Matrix (ZMod t × ι) (ZMod t × ι) ℂ) x y =
      if x.1 = y.1 then ((V ^ x.1.val : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) x.2 y.2
      else 0 := by
  rfl

/-- Action of `ctrlPow V` on a state `ψ` slice-by-slice. -/
theorem ctrlPow_apply_vec {t : ℕ} [NeZero t] (V : Matrix.unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ (ZMod t × ι)) (j : ZMod t) (x : ι) :
    (unitaryEquiv (ctrlPow V) ψ).ofLp (j, x) =
      (unitaryEquiv (V ^ j.val) (WithLp.toLp 2 fun y ↦ ψ.ofLp (j, y))).ofLp x := by
  rw [unitaryEquiv_apply, unitaryEquiv_apply, Matrix.mulVec, Matrix.mulVec, dotProduct,
    dotProduct, Fintype.sum_prod_type]
  rw [sum_eq_single j (fun j' _ hj' ↦ sum_eq_zero fun y _ ↦ by
    simp [ctrlPow_apply, Ne.symm hj']) (by simp)]
  simp [ctrlPow_apply]

end GroverOperators

/-! ### Structural Oracle Program for Amplitude Estimation -/

section AEProgram

/-- A single step of a structural quantum amplitude-estimation program on `κ × ι`, explicitly
distinguishing oracle-independent unitaries from calls to `U`, `U⁻¹`, and controlled `I - 2Π`. -/
inductive AEStep (κ ι : Type*) [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  /-- An oracle-independent unitary on `κ × ι` (0 oracle calls). -/
  | fixed (V : Matrix.unitaryGroup (κ × ι) ℂ)
  /-- One application of `I_κ ⊗ U` (1 call to `U`). -/
  | oracleU
  /-- One application of `I_κ ⊗ U⁻¹` (1 call to `U⁻¹`). -/
  | oracleUInv
  /-- One application of controlled `(I - 2Π)` controlled on predicate `P` on `κ`. -/
  | ctrlReflect (P : κ → Bool)

namespace AEStep

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- Unitary semantics of a single amplitude-estimation step. -/
noncomputable def eval (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ)
    (hP : IsStarProjection proj) :
    AEStep κ ι → Matrix.unitaryGroup (κ × ι) ℂ
  | .fixed V => V
  | .oracleU => onSecond U
  | .oracleUInv => onSecond U⁻¹
  | .ctrlReflect P => ctrlOnFirst P (projReflect proj hP)

@[simp]
theorem eval_fixed (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj)
    (V : Matrix.unitaryGroup (κ × ι) ℂ) :
    (AEStep.fixed V).eval U proj hP = V := by rfl

@[simp]
theorem eval_oracleU (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ)
    (hP : IsStarProjection proj) :
    (AEStep.oracleU (κ := κ) (ι := ι)).eval U proj hP = onSecond U := by rfl

@[simp]
theorem eval_oracleUInv (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ)
    (hP : IsStarProjection proj) :
    (AEStep.oracleUInv (κ := κ) (ι := ι)).eval U proj hP = onSecond U⁻¹ := by rfl

@[simp]
theorem eval_ctrlReflect (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ)
    (hP : IsStarProjection proj) (P : κ → Bool) :
    (AEStep.ctrlReflect (ι := ι) P).eval U proj hP = ctrlOnFirst P (projReflect proj hP) := by rfl

end AEStep

/-- A structural amplitude-estimation program (first step in the list applied first). -/
abbrev AEProgram (κ ι : Type*) [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] :=
  List (AEStep κ ι)

namespace AEProgram

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- Number of structural calls to `U`. -/
def uCalls : AEProgram κ ι → ℕ
  | [] => 0
  | .oracleU :: rest => 1 + uCalls rest
  | _ :: rest => uCalls rest

@[simp]
theorem uCalls_nil : uCalls ([] : AEProgram κ ι) = 0 := by rfl

@[simp]
theorem uCalls_cons_fixed (V : Matrix.unitaryGroup (κ × ι) ℂ) (rest : AEProgram κ ι) :
    uCalls (.fixed V :: rest) = uCalls rest := by rfl

@[simp]
theorem uCalls_cons_oracleU (rest : AEProgram κ ι) :
    uCalls (.oracleU :: rest) = 1 + uCalls rest := by rfl

@[simp]
theorem uCalls_cons_oracleUInv (rest : AEProgram κ ι) :
    uCalls (.oracleUInv :: rest) = uCalls rest := by rfl

@[simp]
theorem uCalls_cons_ctrlReflect (P : κ → Bool) (rest : AEProgram κ ι) :
    uCalls (.ctrlReflect P :: rest) = uCalls rest := by rfl

/-- Number of structural calls to `U⁻¹`. -/
def uInvCalls : AEProgram κ ι → ℕ
  | [] => 0
  | .oracleUInv :: rest => 1 + uInvCalls rest
  | _ :: rest => uInvCalls rest

@[simp]
theorem uInvCalls_nil : uInvCalls ([] : AEProgram κ ι) = 0 := by rfl

@[simp]
theorem uInvCalls_cons_fixed (V : Matrix.unitaryGroup (κ × ι) ℂ) (rest : AEProgram κ ι) :
    uInvCalls (.fixed V :: rest) = uInvCalls rest := by rfl

@[simp]
theorem uInvCalls_cons_oracleU (rest : AEProgram κ ι) :
    uInvCalls (.oracleU :: rest) = uInvCalls rest := by rfl

@[simp]
theorem uInvCalls_cons_oracleUInv (rest : AEProgram κ ι) :
    uInvCalls (.oracleUInv :: rest) = 1 + uInvCalls rest := by rfl

@[simp]
theorem uInvCalls_cons_ctrlReflect (P : κ → Bool) (rest : AEProgram κ ι) :
    uInvCalls (.ctrlReflect P :: rest) = uInvCalls rest := by rfl

/-- Number of structural calls to controlled `(I - 2Π)`. -/
def reflectCalls : AEProgram κ ι → ℕ
  | [] => 0
  | .ctrlReflect _ :: rest => 1 + reflectCalls rest
  | _ :: rest => reflectCalls rest

/-- Unitary semantics of an amplitude-estimation program (first step applied first). -/
noncomputable def eval (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ)
    (hP : IsStarProjection proj) :
    AEProgram κ ι → Matrix.unitaryGroup (κ × ι) ℂ
  | [] => 1
  | s :: rest => eval U proj hP rest * s.eval U proj hP

@[simp]
theorem eval_nil (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj) :
    eval U proj hP ([] : AEProgram κ ι) = 1 := by
  rfl

@[simp]
theorem eval_cons (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj)
    (s : AEStep κ ι) (rest : AEProgram κ ι) :
    eval U proj hP (s :: rest) = eval U proj hP rest * s.eval U proj hP := by
  rfl

@[simp]
theorem eval_append (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj)
    (P₁ P₂ : AEProgram κ ι) :
    eval U proj hP (P₁ ++ P₂) = eval U proj hP P₂ * eval U proj hP P₁ := by
  induction P₁ with
  | nil => simp
  | cons s rest ih => simp [ih, mul_assoc]

@[simp]
theorem uCalls_append (P₁ P₂ : AEProgram κ ι) : uCalls (P₁ ++ P₂) = uCalls P₁ + uCalls P₂ := by
  induction P₁ with
  | nil => simp
  | cons s rest ih => cases s <;> simp [ih, Nat.add_assoc]

@[simp]
theorem uInvCalls_append (P₁ P₂ : AEProgram κ ι) :
    uInvCalls (P₁ ++ P₂) = uInvCalls P₁ + uInvCalls P₂ := by
  induction P₁ with
  | nil => simp
  | cons s rest ih => cases s <;> simp [ih, Nat.add_assoc]

@[simp]
theorem reflectCalls_append (P₁ P₂ : AEProgram κ ι) :
    reflectCalls (P₁ ++ P₂) = reflectCalls P₁ + reflectCalls P₂ := by
  induction P₁ with
  | nil => simp [reflectCalls]
  | cons s rest ih => cases s <;> simp [reflectCalls, ih, Nat.add_assoc]

end AEProgram

/-- Controlled Grover step for index `r`: applies `Q` on block `j` iff `r < j.val`. -/
noncomputable def aeGroverStep {t : ℕ} [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : ι) (r : ℕ) : AEProgram (ZMod t) ι :=
  let P : ZMod t → Bool := fun j ↦ decide (r < j.val)
  [.ctrlReflect P, .oracleUInv, .fixed (ctrlOnFirst P (negZeroReflect x₀)), .oracleU]

/-- Controlled power loop applying `aeGroverStep x₀ r` for `r = 0, 1, ..., m - 1`. -/
noncomputable def aeGroverLoop {t : ℕ} [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : ι) : ℕ → AEProgram (ZMod t) ι
  | 0 => []
  | m + 1 => aeGroverLoop x₀ m ++ aeGroverStep x₀ m

/-- The full Brassard–Høyer–Mosca–Tapp amplitude estimation program with precision parameter `t`
on `ZMod t × ι`. -/
noncomputable def aeProgram (t : ℕ) [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : ι) : AEProgram (ZMod t) ι :=
  [.fixed (onFirst (qft t)), .oracleU] ++ aeGroverLoop x₀ (t - 1) ++ [.fixed (onFirst (qft t)⁻¹)]

/-- `aeProgram t x₀` makes structurally exactly `t` calls to `U`. -/
theorem aeProgram_uCalls (t : ℕ) [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι] (x₀ : ι) :
    (aeProgram t x₀).uCalls = t := by
  have hloop : ∀ m : ℕ, (aeGroverLoop (t := t) x₀ m).uCalls = m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [aeGroverLoop, AEProgram.uCalls_append, ih, aeGroverStep,
        AEProgram.uCalls_cons_ctrlReflect, AEProgram.uCalls_cons_oracleUInv,
        AEProgram.uCalls_cons_fixed, AEProgram.uCalls_cons_oracleU, AEProgram.uCalls_nil]
  have ht : 0 < t := NeZero.pos t
  simp only [aeProgram, AEProgram.uCalls_append, AEProgram.uCalls_cons_fixed,
    AEProgram.uCalls_cons_oracleU, AEProgram.uCalls_nil, hloop]
  omega

/-- `aeProgram t x₀` makes structurally exactly `t - 1` calls to `U⁻¹`. -/
theorem aeProgram_uInvCalls (t : ℕ) [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι] (x₀ : ι) :
    (aeProgram t x₀).uInvCalls = t - 1 := by
  have hloop : ∀ m : ℕ, (aeGroverLoop (t := t) x₀ m).uInvCalls = m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [aeGroverLoop, AEProgram.uInvCalls_append, ih, aeGroverStep,
        AEProgram.uInvCalls_cons_ctrlReflect, AEProgram.uInvCalls_cons_oracleUInv,
        AEProgram.uInvCalls_cons_fixed, AEProgram.uInvCalls_cons_oracleU, AEProgram.uInvCalls_nil]
  simp only [aeProgram, AEProgram.uInvCalls_append, AEProgram.uInvCalls_cons_fixed,
    AEProgram.uInvCalls_cons_oracleU, AEProgram.uInvCalls_nil, hloop]
  omega

/-- `aeProgram t x₀` makes structurally exactly `t - 1` calls to controlled `(I - 2Π)`. -/
theorem aeProgram_reflectCalls (t : ℕ) [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : ι) : (aeProgram t x₀).reflectCalls = t - 1 := by
  have hloop : ∀ m : ℕ, (aeGroverLoop (t := t) x₀ m).reflectCalls = m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [aeGroverLoop, AEProgram.reflectCalls_append, ih, aeGroverStep,
        AEProgram.reflectCalls]
  simp only [aeProgram, AEProgram.reflectCalls_append, AEProgram.reflectCalls, hloop]
  omega

private theorem aeGroverStep_eval {t : ℕ} [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj)
    (x₀ : ι) (r : ℕ) :
    (aeGroverStep (t := t) x₀ r).eval U proj hP =
      ctrlOnFirst (fun j : ZMod t ↦ decide (r < j.val)) (groverOp U proj hP x₀) := by
  simp only [aeGroverStep, AEProgram.eval, AEStep.eval, one_mul]
  rw [onSecond_mul_ctrlOnFirst_mul_onSecond_inv, ctrlOnFirst_mul, groverOp]

private theorem aeGroverLoop_eval_apply {t : ℕ} [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj)
    (x₀ : ι) (m : ℕ) (x y : ZMod t × ι) :
    ((aeGroverLoop (t := t) x₀ m).eval U proj hP : Matrix (ZMod t × ι) (ZMod t × ι) ℂ) x y =
      if x.1 = y.1 then
        ((groverOp U proj hP x₀ ^ min x.1.val m : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) x.2 y.2
      else 0 := by
  induction m generalizing x y with
  | zero =>
    simp only [aeGroverLoop, AEProgram.eval_nil, Submonoid.coe_one, Matrix.one_apply, Nat.min_zero,
      pow_zero]
    rcases x with ⟨j₁, x₁⟩
    rcases y with ⟨j₂, x₂⟩
    by_cases hj : j₁ = j₂ <;> by_cases hx : x₁ = x₂ <;> simp [hj, hx]
  | succ m ih =>
    simp only [aeGroverLoop, AEProgram.eval_append, aeGroverStep_eval, Submonoid.coe_mul,
      Matrix.mul_apply]
    rcases x with ⟨j₁, x₁⟩
    rcases y with ⟨j₂, x₂⟩
    rw [Fintype.sum_prod_type]
    by_cases hj : j₁ = j₂
    · subst hj
      rw [sum_eq_single j₁ (fun j₃ _ hj₃ ↦ sum_eq_zero fun x₃ _ ↦ by
        simp [ctrlOnFirst_apply, Ne.symm hj₃]) (by simp)]
      simp only [ctrlOnFirst_apply, ↓reduceIte]
      have hterm : ∀ x₃ : ι,
          (if decide (m < j₁.val) = true then
            (groverOp U proj hP x₀ : Matrix ι ι ℂ) x₁ x₃ else if x₁ = x₃ then 1 else 0) *
            ((aeGroverLoop (t := t) x₀ m).eval U proj hP : Matrix _ _ ℂ) (j₁, x₃) (j₁, x₂) =
          (if m < j₁.val then
            (groverOp U proj hP x₀ : Matrix ι ι ℂ) x₁ x₃ else if x₁ = x₃ then 1 else 0) *
            ((groverOp U proj hP x₀ ^ min j₁.val m : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)
              x₃ x₂ := fun x₃ ↦ by
        rw [ih (j₁, x₃) (j₁, x₂)]
        simp
      simp only [hterm]
      by_cases hm : m < j₁.val
      · simp only [hm, ↓reduceIte]
        have hmin1 : min j₁.val m = m := Nat.min_eq_right (le_of_lt hm)
        have hmin2 : min j₁.val (m + 1) = m + 1 := Nat.min_eq_right hm
        rw [hmin1, hmin2, pow_succ']
        rfl
      · simp only [hm, ↓reduceIte]
        have hle : j₁.val ≤ m := Nat.le_of_not_lt hm
        have hmin1 : min j₁.val m = j₁.val := Nat.min_eq_left hle
        have hmin2 : min j₁.val (m + 1) = j₁.val := Nat.min_eq_left (Nat.le_succ_of_le hle)
        rw [hmin1, hmin2, sum_eq_single x₁ (fun x₃ _ hx₃ ↦ by simp [Ne.symm hx₃]) (by simp)]
        simp
    · simp only [hj, ↓reduceIte]
      refine sum_eq_zero fun j₃ _ ↦ sum_eq_zero fun x₃ _ ↦ ?_
      rw [ih (j₃, x₃) (j₂, x₂)]
      by_cases h13 : j₁ = j₃
      · subst h13; simp [hj]
      · simp [ctrlOnFirst_apply, h13]

/-- Exact unitary semantics of `aeProgram t x₀`: `(F_t⁻¹ ⊗ I) · Λ_t(Q) · (I ⊗ U) · (F_t ⊗ I)`. -/
theorem aeProgram_eval (t : ℕ) [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj) (x₀ : ι) :
    (aeProgram t x₀).eval U proj hP =
      onFirst (qft t)⁻¹ * ctrlPow (groverOp U proj hP x₀) * onSecond U * onFirst (qft t) := by
  have hloop : (aeGroverLoop (t := t) x₀ (t - 1)).eval U proj hP =
      ctrlPow (groverOp U proj hP x₀) := by
    apply Subtype.ext
    ext ⟨j₁, x₁⟩ ⟨j₂, x₂⟩
    rw [aeGroverLoop_eval_apply, ctrlPow_apply]
    have hj : j₁.val ≤ t - 1 := Nat.le_pred_of_lt (ZMod.val_lt j₁)
    simp [Nat.min_eq_left hj]
  simp only [aeProgram, AEProgram.eval_append, AEProgram.eval_cons, AEProgram.eval_nil,
    AEStep.eval, one_mul, hloop, mul_assoc]

/-- The final quantum state produced by `aeProgram t x₀` started in `|0⟩ |x₀⟩`. -/
noncomputable def aeFinalState (t : ℕ) [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj)
    (x₀ : ι) : EuclideanSpace ℂ (ZMod t × ι) :=
  unitaryEquiv ((aeProgram t x₀).eval U proj hP) (ket ((0 : ZMod t), x₀))

/-- Characterization of `aeFinalState`. -/
theorem aeFinalState_eq (t : ℕ) [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj) (x₀ : ι) :
    aeFinalState t U proj hP x₀ =
      unitaryEquiv ((aeProgram t x₀).eval U proj hP) (ket ((0 : ZMod t), x₀)) := by
  rfl

/-- The final state of amplitude estimation is a unit vector. -/
theorem norm_aeFinalState (t : ℕ) [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj) (x₀ : ι) :
    ‖aeFinalState t U proj hP x₀‖ = 1 := by
  rw [aeFinalState, LinearIsometryEquiv.norm_map, norm_ket]

/-- Classical amplitude estimate `p̃(y) = sin²(π · y.val / t)` decoded from outcome `y : ZMod t`. -/
noncomputable def aeEstimate (t : ℕ) (y : ZMod t) : ℝ :=
  Real.sin (Real.pi * y.val / t) ^ 2

/-- Outcome distribution on `ZMod t` obtained by measuring the precision register of
`aeFinalState`. -/
noncomputable def aeOutputPMF (t : ℕ) [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj)
    (x₀ : ι) : PMF (ZMod t) :=
  (Cslib.Quantum.measure (aeFinalState t U proj hP x₀)
    (norm_aeFinalState t U proj hP x₀)).map Prod.fst

/-- Born-rule marginal probability of measuring outcome `y : ZMod t` in `aeOutputPMF`. -/
theorem aeOutputPMF_apply_toReal_eq_sum (t : ℕ) [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj)
    (x₀ : ι) (y : ZMod t) :
    (aeOutputPMF t U proj hP x₀ y).toReal =
      ∑ x : ι, ‖(aeFinalState t U proj hP x₀).ofLp (y, x)‖ ^ 2 := by
  rw [aeOutputPMF, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  rw [sum_eq_single y (fun j _ hj ↦ sum_eq_zero fun x _ ↦ by simp [Ne.symm hj]) (by simp)]
  simp only [↓reduceIte, Cslib.Quantum.measure_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
    ENNReal.toReal_ofReal (sum_nonneg fun _ _ ↦ by positivity)]

end AEProgram

/-! ### Exact Phase-Estimation Outcome Formula & Proof of Theorem 2 -/

section AEProof

private theorem qft_inv_apply_eq_exp {t : ℕ} [NeZero t] (y j : ZMod t) :
    (((qft t)⁻¹ : Matrix.unitaryGroup (ZMod t) ℂ) : Matrix (ZMod t) (ZMod t) ℂ) y j =
      Complex.exp (-(2 * Real.pi * Complex.I * j.val * y.val / t)) / Real.sqrt t := by
  change (star (qft t : Matrix (ZMod t) (ZMod t) ℂ)) y j = _
  rw [Matrix.star_apply, qft_apply_eq_exp, Complex.star_def, map_div₀, Complex.conj_ofReal,
    ← Complex.exp_conj]
  congr 1
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

private theorem aeFinalState_apply {t : ℕ} [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ)
    (hP : IsStarProjection proj) (x₀ : ι) (y : ZMod t) (x : ι) :
    (aeFinalState t U proj hP x₀).ofLp (y, x) =
      ((t : ℂ)⁻¹) * ∑ j : ZMod t,
        Complex.exp (-(2 * Real.pi * Complex.I * j.val * y.val / t)) *
          (unitaryEquiv (groverOp U proj hP x₀ ^ j.val) (unitaryEquiv U (ket x₀))).ofLp x := by
  rw [aeFinalState, aeProgram_eval, unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_mul]
  have h1 : unitaryEquiv (onFirst (qft t)) (ket ((0 : ZMod t), x₀)) =
      WithLp.toLp 2 fun p : ZMod t × ι ↦
        if p.2 = x₀ then (((Real.sqrt t)⁻¹ : ℝ) : ℂ) else 0 := by
    ext ⟨j, z⟩
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [sum_eq_single (0 : ZMod t) (fun k _ hk ↦ sum_eq_zero fun w _ ↦ by
      simp [ket_apply, hk]) (by simp)]
    rw [sum_eq_single x₀ (fun w _ hw ↦ by simp [ket_apply, hw]) (by simp)]
    simp [onFirst_apply, qft_apply, ket_apply]
  have h2 : ∀ p : ZMod t × ι,
      (unitaryEquiv (onSecond U) (unitaryEquiv (onFirst (qft t)) (ket ((0 : ZMod t), x₀)))).ofLp p =
        (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (unitaryEquiv U (ket x₀)).ofLp p.2 := fun ⟨j, z⟩ ↦ by
    rw [h1, unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [sum_eq_single j (fun k _ hk ↦ sum_eq_zero fun w _ ↦ by
      simp [onSecond_apply, Ne.symm hk]) (by simp)]
    rw [sum_eq_single x₀ (fun w _ hw ↦ by simp [hw]) (by simp)]
    simp only [onSecond_apply, ↓reduceIte, one_mul, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ]
    ring
  have h3 : ∀ j : ZMod t, ∀ z : ι,
      (unitaryEquiv (ctrlPow (groverOp U proj hP x₀))
        (unitaryEquiv (onSecond U) (unitaryEquiv (onFirst (qft t))
          (ket ((0 : ZMod t), x₀))))).ofLp (j, z) =
      (((Real.sqrt t)⁻¹ : ℝ) : ℂ) *
        (unitaryEquiv (groverOp U proj hP x₀ ^ j.val) (unitaryEquiv U (ket x₀))).ofLp z := by
    intro j z
    rw [ctrlPow_apply_vec]
    have hslice : (WithLp.toLp 2 fun w : ι ↦
        (unitaryEquiv (onSecond U) (unitaryEquiv (onFirst (qft t))
          (ket ((0 : ZMod t), x₀)))).ofLp (j, w)) =
        (((Real.sqrt t)⁻¹ : ℝ) : ℂ) • unitaryEquiv U (ket x₀) := by
      ext w
      simp [h2]
    rw [hslice, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner : ∀ j : ZMod t,
      (∑ z : ι, ((onFirst (qft t)⁻¹ : Matrix.unitaryGroup (ZMod t × ι) ℂ) :
          Matrix (ZMod t × ι) (ZMod t × ι) ℂ) (y, x) (j, z) *
        (unitaryEquiv (ctrlPow (groverOp U proj hP x₀))
          (unitaryEquiv (onSecond U) (unitaryEquiv (onFirst (qft t))
            (ket ((0 : ZMod t), x₀))))).ofLp (j, z)) =
      ((t : ℂ)⁻¹) * (Complex.exp (-(2 * Real.pi * Complex.I * j.val * y.val / t)) *
        (unitaryEquiv (groverOp U proj hP x₀ ^ j.val) (unitaryEquiv U (ket x₀))).ofLp x) := by
    intro j
    rw [sum_eq_single x (fun z _ hz ↦ by simp [onFirst_apply, Ne.symm hz]) (by simp)]
    simp only [onFirst_apply, ↓reduceIte, mul_one, h3, qft_inv_apply_eq_exp]
    rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    have hsq := sqrt_inv_mul_sqrt_inv t
    linear_combination
      (Complex.exp (-(2 * Real.pi * Complex.I * j.val * y.val / t)) *
        (unitaryEquiv (groverOp U proj hP x₀ ^ j.val) (unitaryEquiv U (ket x₀))).ofLp x) * hsq
  simp only [hinner, ← mul_sum]

private theorem norm_add_sq_of_inner_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (h : inner ℂ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h1 := norm_add_sq (𝕜 := ℂ) x y
  rw [h, map_zero, mul_zero, add_zero] at h1
  exact h1

private theorem projector_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj) (ψ : EuclideanSpace ℂ ι) :
    let v₁ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj ψ
    let v₀ := ψ - v₁
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj v₁ = v₁ ∧
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj v₀ = 0 ∧
    inner ℂ v₁ v₀ = 0 ∧
    ‖v₁‖ ^ 2 + ‖v₀‖ ^ 2 = ‖ψ‖ ^ 2 := by
  intro v₁ v₀
  have hPv₁ : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj v₁ = v₁ := by
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj) ψ = v₁
    rw [← map_mul, hP.isIdempotentElem.eq]
  have hPv₀ : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj v₀ = 0 := by
    rw [map_sub, hPv₁, sub_self]
  have horth : inner ℂ v₁ v₀ = 0 := by
    have hadj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, hP.isSelfAdjoint.star_eq]
    calc
      inner ℂ v₁ v₀ = inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj ψ) v₀ := by rfl
      _ = inner ℂ ψ
            (ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj) v₀) :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj v₀) := by rw [hadj]
      _ = 0 := by rw [hPv₀, inner_zero_right]
  refine ⟨hPv₁, hPv₀, horth, ?_⟩
  have hsum : v₁ + v₀ = ψ := by simp [v₀]
  rw [← hsum, norm_add_sq_of_inner_zero horth]

private theorem aeOutputPMF_apply_toReal {t : ℕ} [NeZero t] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ)
    (hP : IsStarProjection proj) (x₀ : ι) (y : ZMod t) :
    let ψ := unitaryEquiv U (ket x₀)
    let p := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj ψ‖ ^ 2
    let ω := Real.arcsin (Real.sqrt p) / Real.pi
    (aeOutputPMF t U proj hP x₀ y).toReal =
      (dirichletKernel t (ω - (y.val : ℝ) / t) +
        dirichletKernel t (-ω - (y.val : ℝ) / t)) / 2 := by
  intro ψ p ω
  set Q := groverOp U proj hP x₀
  rw [aeOutputPMF_apply_toReal_eq_sum]
  set v₁ : EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj ψ
  set v₀ : EuclideanSpace ℂ ι := ψ - v₁
  have hψ_norm : ‖ψ‖ = 1 := by simp [ψ]
  obtain ⟨hPv₁, hPv₀, horth, hpyth0⟩ := projector_decomp proj hP ψ
  have hpyth : ‖v₁‖ ^ 2 + ‖v₀‖ ^ 2 = 1 := by simpa [hψ_norm] using hpyth0
  have hp_nonneg : 0 ≤ p := sq_nonneg _
  have hp_le_one : p ≤ 1 := by linarith [sq_nonneg ‖v₀‖]
  by_cases hp0 : p = 0
  · have hv₁_zero : v₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hp0)
    have hPψ : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj ψ = 0 := hv₁_zero
    have hQψ : unitaryEquiv Q ψ = ψ := by
      simp only [Q, groverOp, unitaryEquiv_mul, unitaryEquiv_projReflect, hPψ, smul_zero, sub_zero]
      rw [← unitaryEquiv_mul, ← unitaryEquiv_mul, unitaryEquiv_reflect_psi]
      change (2 * inner ℂ ψ ψ) • ψ - ψ = ψ
      rw [inner_self_eq_norm_sq_to_K, hψ_norm]
      simp [two_smul]
    have hQpow : ∀ k : ℕ, unitaryEquiv (Q ^ k) ψ = ψ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', unitaryEquiv_mul, ih, hQψ]
    have hslice : ∀ x : ι,
        (aeFinalState t U proj hP x₀).ofLp (y, x) =
          (((t : ℂ)⁻¹) * ∑ j : ZMod t,
            Complex.exp (-(2 * Real.pi * Complex.I * j.val * y.val / t))) * ψ.ofLp x := fun x ↦ by
      rw [aeFinalState_apply]
      trans ((t : ℂ)⁻¹) * ∑ j : ZMod t,
        (Complex.exp (-(2 * Real.pi * Complex.I * j.val * y.val / t)) * ψ.ofLp x)
      · exact congrArg _ (sum_congr rfl fun j _ ↦ by
          change _ * (unitaryEquiv (Q ^ j.val) ψ).ofLp x = _
          rw [hQpow])
      · rw [← sum_mul, ← mul_assoc]
    simp only [hslice, norm_mul, mul_pow, ← mul_sum, ← EuclideanSpace.norm_sq_eq, hψ_norm, one_pow,
      mul_one]
    have hω0 : ω = 0 := by simp [ω, hp0]
    rw [hω0, neg_zero, zero_sub, add_self_div_two, dirichletKernel_eq_zmod, ← mul_pow, ← norm_mul]
    refine congrArg (fun s : ℂ ↦ ‖((t : ℂ)⁻¹) * s‖ ^ 2) (sum_congr rfl fun j _ ↦ ?_)
    congr 1; push_cast; ring
  · by_cases hp1 : p = 1
    · have hv₀_zero : v₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      have hPψ : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj ψ = ψ := by
        have : ψ - v₁ = 0 := hv₀_zero
        exact (sub_eq_zero.mp this).symm
      have hQψ : unitaryEquiv Q ψ = -ψ := by
        simp only [Q, groverOp, unitaryEquiv_mul, unitaryEquiv_projReflect, hPψ]
        have hsub : ψ - (2 : ℂ) • ψ = -ψ := by rw [two_smul]; abel
        rw [hsub, ← unitaryEquiv_mul, ← unitaryEquiv_mul, unitaryEquiv_reflect_psi]
        change (2 * inner ℂ ψ (-ψ)) • ψ - (-ψ) = -ψ
        rw [inner_neg_right, inner_self_eq_norm_sq_to_K, hψ_norm]
        norm_num
        rw [two_smul]
        abel
      have hQpow : ∀ k : ℕ, unitaryEquiv (Q ^ k) ψ = ((-1 : ℂ) ^ k) • ψ := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', unitaryEquiv_mul, ih, map_smul, hQψ, smul_neg, ← neg_smul, pow_succ']
          simp
      have hneg1 : ∀ k : ℕ, ((-1 : ℂ) ^ k) = Complex.exp (Real.pi * Complex.I * k) := fun k ↦ by
        rw [show (Real.pi : ℂ) * Complex.I * (k : ℕ) = (k : ℕ) * (Real.pi * Complex.I) by ring,
          Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      have hslice : ∀ x : ι,
          (aeFinalState t U proj hP x₀).ofLp (y, x) =
            (((t : ℂ)⁻¹) * ∑ j : ZMod t,
              Complex.exp (2 * Real.pi * Complex.I * j.val * (1 / 2 - (y.val : ℝ) / t))) *
                ψ.ofLp x := fun x ↦ by
        rw [aeFinalState_apply]
        have hterm : ∀ j : ZMod t,
            Complex.exp (-(2 * Real.pi * Complex.I * j.val * y.val / t)) *
              (unitaryEquiv (Q ^ j.val) ψ).ofLp x =
            Complex.exp (2 * Real.pi * Complex.I * j.val * (1 / 2 - (y.val : ℝ) / t)) *
              ψ.ofLp x := fun j ↦ by
          rw [hQpow, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hneg1, ← mul_assoc,
            ← Complex.exp_add]
          congr 2
          push_cast; ring
        trans ((t : ℂ)⁻¹) * ∑ j : ZMod t,
          (Complex.exp (2 * Real.pi * Complex.I * j.val * (1 / 2 - (y.val : ℝ) / t)) *
            ψ.ofLp x)
        · exact congrArg _ (sum_congr rfl fun j _ ↦ hterm j)
        · rw [← sum_mul, ← mul_assoc]
      simp only [hslice, norm_mul, mul_pow, ← mul_sum, ← EuclideanSpace.norm_sq_eq, hψ_norm,
        one_pow, mul_one]
      have hω1 : ω = 1 / 2 := by
        simp only [ω, hp1, Real.sqrt_one, Real.arcsin_one]
        field_simp [Real.pi_pos.ne']
      rw [hω1]
      have hshift : dirichletKernel t (-((1 : ℝ) / 2) - (y.val : ℝ) / t) =
          dirichletKernel t (1 / 2 - (y.val : ℝ) / t) := by
        have heq : (1 : ℝ) / 2 - (y.val : ℝ) / t =
            (-((1 : ℝ) / 2) - (y.val : ℝ) / t) + (1 : ℤ) := by
          push_cast; ring
        rw [heq, dirichletKernel_add_int]
      rw [hshift, add_self_div_two, dirichletKernel_eq_zmod, ← mul_pow, ← norm_mul]
      refine congrArg (fun s : ℂ ↦ ‖((t : ℂ)⁻¹) * s‖ ^ 2) (sum_congr rfl fun j _ ↦ ?_)
      congr 1; push_cast; ring
    · have hp_pos : 0 < p := lt_of_le_of_ne hp_nonneg (Ne.symm hp0)
      have h1mp_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp_le_one hp1)
      have hv₁_pos : 0 < ‖v₁‖ := by
        have : 0 < ‖v₁‖ ^ 2 := hp_pos
        nlinarith [norm_nonneg v₁]
      have hv₀_pos : 0 < ‖v₀‖ := by
        have : 0 < ‖v₀‖ ^ 2 := by linarith
        nlinarith [norm_nonneg v₀]
      set θ : ℝ := Real.arcsin (Real.sqrt p) with hθ_def
      have hsinθ : Real.sin θ = ‖v₁‖ := by
        rw [hθ_def, Real.sin_arcsin (by linarith [Real.sqrt_nonneg p])
          (Real.sqrt_le_one.mpr hp_le_one), Real.sqrt_sq (norm_nonneg v₁)]
      have hcosθ : Real.cos θ = ‖v₀‖ := by
        rw [hθ_def, Real.cos_arcsin, Real.sq_sqrt hp_nonneg]
        have : 1 - p = ‖v₀‖ ^ 2 := by linarith
        rw [this, Real.sqrt_sq (norm_nonneg v₀)]
      set φ : EuclideanSpace ℂ ι := (((‖v₁‖⁻¹ : ℝ) : ℂ)) • v₁
      set φp : EuclideanSpace ℂ ι := (((‖v₀‖⁻¹ : ℝ) : ℂ)) • v₀
      have hφ_norm : ‖φ‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₁_pos),
          inv_mul_cancel₀ hv₁_pos.ne']
      have hφp_norm : ‖φp‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₀_pos),
          inv_mul_cancel₀ hv₀_pos.ne']
      have hφ_orth : inner ℂ φ φp = 0 := by
        change inner ℂ ((((‖v₁‖⁻¹ : ℝ) : ℂ)) • v₁) ((((‖v₀‖⁻¹ : ℝ) : ℂ)) • v₀) = 0
        rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
      have hφp_orth : inner ℂ φp φ = 0 := by
        rw [← inner_conj_symm, hφ_orth, map_zero]
      have hψ_decomp : ψ = (Real.sin θ : ℂ) • φ + (Real.cos θ : ℂ) • φp := by
        simp only [φ, φp, smul_smul, hsinθ, hcosθ, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hv₁_pos.ne', mul_inv_cancel₀ hv₀_pos.ne', Complex.ofReal_one, one_smul]
        simp [v₀]
      have hPφ : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj φ = φ := by
        change Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj ((((‖v₁‖⁻¹ : ℝ) : ℂ)) • v₁) = _
        rw [map_smul, show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj v₁ = v₁ from hPv₁]
      have hPφp : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj φp = 0 := by
        change Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj ((((‖v₀‖⁻¹ : ℝ) : ℂ)) • v₀) = 0
        rw [map_smul, show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj v₀ = 0 from hPv₀,
          smul_zero]
      have hinner_ψ_φ : inner ℂ ψ φ = (Real.sin θ : ℂ) := by
        rw [hψ_decomp, inner_add_left, inner_smul_left (x := φ), inner_smul_left (x := φp),
          hφp_orth, mul_zero, add_zero, inner_self_eq_norm_sq_to_K, hφ_norm, Complex.conj_ofReal]
        norm_num
      have hinner_ψ_φp : inner ℂ ψ φp = (Real.cos θ : ℂ) := by
        rw [hψ_decomp, inner_add_left, inner_smul_left (x := φ), inner_smul_left (x := φp),
          hφ_orth, mul_zero, zero_add, inner_self_eq_norm_sq_to_K, hφp_norm, Complex.conj_ofReal]
        norm_num
      have hQφ : unitaryEquiv Q φ =
          (Real.cos (2 * θ) : ℂ) • φ - (Real.sin (2 * θ) : ℂ) • φp := by
        simp only [Q, groverOp, unitaryEquiv_mul, unitaryEquiv_projReflect, hPφ]
        have hsub : φ - (2 : ℂ) • φ = -φ := by rw [two_smul]; abel
        rw [hsub, ← unitaryEquiv_mul, ← unitaryEquiv_mul, unitaryEquiv_reflect_psi]
        change (2 * inner ℂ ψ (-φ)) • ψ - (-φ) = _
        rw [inner_neg_right, hinner_ψ_φ, hψ_decomp]
        have hc : (Real.cos (2 * θ) : ℂ) = 1 - 2 * (Real.sin θ : ℂ) * (Real.sin θ : ℂ) := by
          rw [Real.cos_two_mul', Real.cos_sq']; push_cast; ring
        have hs : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
          rw [Real.sin_two_mul]; push_cast; ring
        ext x
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
          hc, hs]
        ring
      have hQφp : unitaryEquiv Q φp =
          (Real.sin (2 * θ) : ℂ) • φ + (Real.cos (2 * θ) : ℂ) • φp := by
        simp only [Q, groverOp, unitaryEquiv_mul, unitaryEquiv_projReflect, hPφp, smul_zero,
          sub_zero]
        rw [← unitaryEquiv_mul, ← unitaryEquiv_mul, unitaryEquiv_reflect_psi]
        change (2 * inner ℂ ψ φp) • ψ - φp = _
        rw [hinner_ψ_φp, hψ_decomp]
        have hc : (Real.cos (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) * (Real.cos θ : ℂ) - 1 := by
          rw [Real.cos_two_mul]; push_cast; ring
        have hs : (Real.sin (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by
          rw [Real.sin_two_mul]; push_cast; ring
        ext x
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc, hs]
        ring
      set invRt2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      have hinvRt2_sq : invRt2 * invRt2 = (2 : ℂ)⁻¹ := sqrt_inv_mul_sqrt_inv 2
      set ePlus : EuclideanSpace ℂ ι := invRt2 • (φp + Complex.I • φ)
      set eMinus : EuclideanSpace ℂ ι := invRt2 • (φp - Complex.I • φ)
      have hePlus_norm : ‖ePlus‖ ^ 2 = 1 := by
        rw [norm_smul, mul_pow]
        have h1 : ‖invRt2‖ ^ 2 = 1 / 2 := by
          simp only [invRt2, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), one_div]
        have h2 : ‖φp + Complex.I • φ‖ ^ 2 = 2 := by
          have ho : inner ℂ φp (Complex.I • φ) = 0 := by
            rw [inner_smul_right, hφp_orth, mul_zero]
          rw [norm_add_sq_of_inner_zero ho, hφp_norm, norm_smul Complex.I φ, Complex.norm_I,
            one_mul, hφ_norm]
          norm_num
        rw [h1, h2]; norm_num
      have heMinus_norm : ‖eMinus‖ ^ 2 = 1 := by
        rw [norm_smul, mul_pow]
        have h1 : ‖invRt2‖ ^ 2 = 1 / 2 := by
          simp only [invRt2, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), one_div]
        have h2 : ‖φp - Complex.I • φ‖ ^ 2 = 2 := by
          rw [sub_eq_add_neg]
          have ho : inner ℂ φp (-(Complex.I • φ)) = 0 := by
            rw [inner_neg_right, inner_smul_right, hφp_orth, mul_zero, neg_zero]
          rw [norm_add_sq_of_inner_zero ho, norm_neg, norm_smul Complex.I φ, Complex.norm_I,
            one_mul, hφp_norm, hφ_norm]
          norm_num
        rw [h1, h2]; norm_num
      have he_orth : inner ℂ ePlus eMinus = 0 := by
        simp only [ePlus, eMinus, inner_smul_left, inner_smul_right, inner_add_left,
          inner_sub_right, hφ_orth, hφp_orth, mul_zero, add_zero,
          inner_self_eq_norm_sq_to_K, hφ_norm, hφp_norm, Complex.conj_I, neg_mul]
        norm_num
        right
        linear_combination (starRingEnd ℂ) invRt2 * Complex.I_mul_I
      have hQePlus : unitaryEquiv Q ePlus = Complex.exp (-(2 * Complex.I * θ)) • ePlus := by
        have hexp : Complex.exp (-(2 * Complex.I * θ)) =
            (Real.cos (2 * θ) : ℂ) - Complex.I * (Real.sin (2 * θ) : ℂ) := by
          rw [show -(2 * Complex.I * (θ : ℂ)) = (-(2 * θ) : ℝ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg]
          push_cast; ring
        change unitaryEquiv Q (invRt2 • (φp + Complex.I • φ)) =
          Complex.exp (-(2 * Complex.I * θ)) • (invRt2 • (φp + Complex.I • φ))
        rw [map_smul, map_add, map_smul (unitaryEquiv Q) Complex.I φ, hQφp, hQφ, hexp]
        ext x
        simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination invRt2 * (Real.sin (2 * θ) : ℂ) * φ.ofLp x * Complex.I_mul_I
      have hQeMinus : unitaryEquiv Q eMinus = Complex.exp (2 * Complex.I * θ) • eMinus := by
        have hexp : Complex.exp (2 * Complex.I * θ) =
            (Real.cos (2 * θ) : ℂ) + Complex.I * (Real.sin (2 * θ) : ℂ) := by
          rw [show 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          ring
        change unitaryEquiv Q (invRt2 • (φp - Complex.I • φ)) =
          Complex.exp (2 * Complex.I * θ) • (invRt2 • (φp - Complex.I • φ))
        rw [map_smul, map_sub, map_smul (unitaryEquiv Q) Complex.I φ, hQφp, hQφ, hexp]
        ext x
        simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination invRt2 * (Real.sin (2 * θ) : ℂ) * φ.ofLp x * Complex.I_mul_I
      have hψ_eigen : ψ =
          (Complex.exp (-(Complex.I * θ)) * invRt2) • ePlus +
            (Complex.exp (Complex.I * θ) * invRt2) • eMinus := by
        have hexp_neg : Complex.exp (-(Complex.I * θ)) =
            (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
          rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg]
          push_cast; ring
        have hexp_pos : Complex.exp (Complex.I * θ) =
            (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
          rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          ring
        ext x
        rw [hψ_decomp]
        simp only [ePlus, eMinus, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          hexp_neg, hexp_pos]
        linear_combination
          (-2 * (Real.cos θ : ℂ) * φp.ofLp x + 2 * Complex.I * Complex.I * (Real.sin θ : ℂ) *
            φ.ofLp x) * hinvRt2_sq + (Real.sin θ : ℂ) * φ.ofLp x * Complex.I_mul_I
      have hQpow_plus : ∀ k : ℕ, unitaryEquiv (Q ^ k) ePlus =
          Complex.exp (-(2 * Complex.I * θ * k)) • ePlus := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', unitaryEquiv_mul, ih, map_smul, hQePlus, smul_smul, ← Complex.exp_add]
          congr 2; push_cast; ring
      have hQpow_minus : ∀ k : ℕ, unitaryEquiv (Q ^ k) eMinus =
          Complex.exp (2 * Complex.I * θ * k) • eMinus := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', unitaryEquiv_mul, ih, map_smul, hQeMinus, smul_smul, ← Complex.exp_add]
          congr 2; push_cast; ring
      set cPlus : ℂ :=
        (Complex.exp (-(Complex.I * θ)) * invRt2) *
          (((t : ℂ)⁻¹) * ∑ j : ZMod t,
            Complex.exp (2 * Real.pi * Complex.I * j.val * (-ω - (y.val : ℝ) / t)))
      set cMinus : ℂ :=
        (Complex.exp (Complex.I * θ) * invRt2) *
          (((t : ℂ)⁻¹) * ∑ j : ZMod t,
            Complex.exp (2 * Real.pi * Complex.I * j.val * (ω - (y.val : ℝ) / t)))
      have hslice_eq : (WithLp.toLp 2 fun x : ι ↦ (aeFinalState t U proj hP x₀).ofLp (y, x)) =
          cPlus • ePlus + cMinus • eMinus := by
        ext x
        rw [PiLp.toLp_apply, aeFinalState_apply]
        change ((t : ℂ)⁻¹) * ∑ j : ZMod t,
            Complex.exp (-(2 * Real.pi * Complex.I * j.val * y.val / t)) *
              (unitaryEquiv (Q ^ j.val) ψ).ofLp x =
          cPlus * ePlus.ofLp x + cMinus * eMinus.ofLp x
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have hterm : ∀ j : ZMod t,
            Complex.exp (-(2 * Real.pi * Complex.I * j.val * y.val / t)) *
              (unitaryEquiv (Q ^ j.val) ψ).ofLp x =
            (Complex.exp (-(Complex.I * θ)) * invRt2) *
              Complex.exp (2 * Real.pi * Complex.I * j.val * (-ω - (y.val : ℝ) / t)) *
                ePlus.ofLp x +
            (Complex.exp (Complex.I * θ) * invRt2) *
              Complex.exp (2 * Real.pi * Complex.I * j.val * (ω - (y.val : ℝ) / t)) *
                eMinus.ofLp x := fun j ↦ by
          rw [hψ_eigen, map_add, map_smul (unitaryEquiv (Q ^ j.val)) _ ePlus,
            map_smul (unitaryEquiv (Q ^ j.val)) _ eMinus, hQpow_plus, hQpow_minus, PiLp.add_apply,
            PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_add]
          congr 1
          · have he1 :
                -(2 * (Real.pi : ℂ) * Complex.I * j.val * y.val / t) +
                  -(2 * Complex.I * θ * j.val) =
                2 * (Real.pi : ℂ) * Complex.I * j.val * (-(ω : ℂ) - ((y.val : ℝ) : ℂ) / t) := by
              simp only [ω, hθ_def]
              push_cast
              field_simp [hpi_ne]
              ring
            calc
              Complex.exp (-(2 * Real.pi * Complex.I * j.val * y.val / t)) *
                  (Complex.exp (-(Complex.I * θ)) * invRt2 *
                    (Complex.exp (-(2 * Complex.I * θ * j.val)) * ePlus.ofLp x))
                  = (Complex.exp (-(Complex.I * θ)) * invRt2) *
                      (Complex.exp (-(2 * Real.pi * Complex.I * j.val * y.val / t)) *
                        Complex.exp (-(2 * Complex.I * θ * j.val))) * ePlus.ofLp x := by ring
              _ = (Complex.exp (-(Complex.I * θ)) * invRt2) *
                    Complex.exp (2 * Real.pi * Complex.I * j.val * (-ω - (y.val : ℝ) / t)) *
                      ePlus.ofLp x := by rw [← Complex.exp_add, he1]
          · have he2 :
                -(2 * (Real.pi : ℂ) * Complex.I * j.val * y.val / t) +
                  2 * Complex.I * θ * j.val =
                2 * (Real.pi : ℂ) * Complex.I * j.val * ((ω : ℂ) - ((y.val : ℝ) : ℂ) / t) := by
              simp only [ω, hθ_def]
              push_cast
              field_simp [hpi_ne]
              ring
            calc
              Complex.exp (-(2 * Real.pi * Complex.I * j.val * y.val / t)) *
                  (Complex.exp (Complex.I * θ) * invRt2 *
                    (Complex.exp (2 * Complex.I * θ * j.val) * eMinus.ofLp x))
                  = (Complex.exp (Complex.I * θ) * invRt2) *
                      (Complex.exp (-(2 * Real.pi * Complex.I * j.val * y.val / t)) *
                        Complex.exp (2 * Complex.I * θ * j.val)) * eMinus.ofLp x := by ring
              _ = (Complex.exp (Complex.I * θ) * invRt2) *
                    Complex.exp (2 * Real.pi * Complex.I * j.val * (ω - (y.val : ℝ) / t)) *
                      eMinus.ofLp x := by rw [← Complex.exp_add, he2]
        trans ((t : ℂ)⁻¹) * ∑ j : ZMod t,
          ((Complex.exp (-(Complex.I * θ)) * invRt2) *
              Complex.exp (2 * Real.pi * Complex.I * j.val * (-ω - (y.val : ℝ) / t)) *
                ePlus.ofLp x +
            (Complex.exp (Complex.I * θ) * invRt2) *
              Complex.exp (2 * Real.pi * Complex.I * j.val * (ω - (y.val : ℝ) / t)) *
                eMinus.ofLp x)
        · exact congrArg _ (sum_congr rfl fun j _ ↦ hterm j)
        · rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum, mul_add]
          dsimp only [cPlus, cMinus]
          ring
      have hsum_norm :
          ∑ x : ι, ‖(aeFinalState t U proj hP x₀).ofLp (y, x)‖ ^ 2 =
            ‖cPlus • ePlus + cMinus • eMinus‖ ^ 2 := by
        rw [← hslice_eq, EuclideanSpace.norm_sq_eq]
      rw [hsum_norm]
      have horth_c : inner ℂ (cPlus • ePlus) (cMinus • eMinus) = 0 := by
        simp [inner_smul_left, inner_smul_right, he_orth]
      rw [norm_add_sq_of_inner_zero horth_c, norm_smul cPlus ePlus, norm_smul cMinus eMinus,
        mul_pow, mul_pow, hePlus_norm, heMinus_norm, mul_one, mul_one]
      have hnorm_pref_plus : ‖Complex.exp (-(Complex.I * θ)) * invRt2‖ ^ 2 = 1 / 2 := by
        rw [norm_mul, mul_pow]
        have h1 : ‖Complex.exp (-(Complex.I * θ))‖ = 1 := by
          rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have h2 : ‖invRt2‖ ^ 2 = 1 / 2 := by
          simp only [invRt2, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), one_div]
        rw [h1, one_pow, one_mul, h2]
      have hnorm_pref_minus : ‖Complex.exp (Complex.I * θ) * invRt2‖ ^ 2 = 1 / 2 := by
        rw [norm_mul, mul_pow]
        have h1 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        have h2 : ‖invRt2‖ ^ 2 = 1 / 2 := by
          simp only [invRt2, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), one_div]
        rw [h1, one_pow, one_mul, h2]
      have hcPlus_norm : ‖cPlus‖ ^ 2 = (1 / 2) * dirichletKernel t (-ω - (y.val : ℝ) / t) := by
        have hc : cPlus = (Complex.exp (-(Complex.I * θ)) * invRt2) *
            (((t : ℂ)⁻¹) * ∑ j : ZMod t,
              Complex.exp
                (2 * Real.pi * Complex.I * j.val * ((-ω - (y.val : ℝ) / t : ℝ) : ℂ))) := by
          dsimp only [cPlus]
          congr 2
          refine sum_congr rfl fun j _ ↦ ?_
          congr 1; push_cast; ring
        rw [hc, norm_mul, mul_pow, hnorm_pref_plus, dirichletKernel_eq_zmod]
      have hcMinus_norm : ‖cMinus‖ ^ 2 = (1 / 2) * dirichletKernel t (ω - (y.val : ℝ) / t) := by
        have hc : cMinus = (Complex.exp (Complex.I * θ) * invRt2) *
            (((t : ℂ)⁻¹) * ∑ j : ZMod t,
              Complex.exp (2 * Real.pi * Complex.I * j.val * ((ω - (y.val : ℝ) / t : ℝ) : ℂ))) := by
          dsimp only [cMinus]
          congr 2
          refine sum_congr rfl fun j _ ↦ ?_
          congr 1; push_cast; ring
        rw [hc, norm_mul, mul_pow, hnorm_pref_minus, dirichletKernel_eq_zmod]
      rw [hcPlus_norm, hcMinus_norm]
      ring

/-- Unconditional correctness of Quantum Amplitude Estimation (Brassard–Høyer–Mosca–Tapp, 2002):
for any unitary `U`, orthogonal projector `Π`, initial basis state `x₀`, and precision parameter
`t ≥ 1`, letting `p = ‖Π (U |x₀⟩)‖²`, the outcome `y ~ aeOutputPMF t U Π hΠ x₀` satisfies
`|aeEstimate t y - p| ≤ 2π √(p(1 - p)) / t + π² / t²` with probability at least `8 / π²`. -/
theorem amplitudeEstimation_correct (t : ℕ) [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj) (x₀ : ι) :
    let p := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj (unitaryEquiv U (ket x₀))‖ ^ 2
    8 / Real.pi ^ 2 ≤
      ∑ y ∈ univ.filter (fun y : ZMod t ↦
          |aeEstimate t y - p| ≤
            2 * Real.pi * Real.sqrt (p * (1 - p)) / t + Real.pi ^ 2 / (t : ℝ) ^ 2),
        (aeOutputPMF t U proj hP x₀ y).toReal := by
  intro p
  set S : Finset (ZMod t) := univ.filter fun y : ZMod t ↦
    |aeEstimate t y - p| ≤
      2 * Real.pi * Real.sqrt (p * (1 - p)) / t + Real.pi ^ 2 / (t : ℝ) ^ 2
  have ht_pos : 0 < t := NeZero.pos t
  have ht_rpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
  set ψ := unitaryEquiv U (ket x₀)
  have hp_nonneg : 0 ≤ p := sq_nonneg _
  have hp_le_one : p ≤ 1 := by
    obtain ⟨_, _, _, hpyth0⟩ := projector_decomp proj hP ψ
    have hψ1 : ‖ψ‖ = 1 := by simp [ψ]
    rw [hψ1, one_pow] at hpyth0
    nlinarith [sq_nonneg ‖ψ - Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj ψ‖]
  by_cases ht1 : t = 1
  · subst ht1
    have h0_mem : (0 : ZMod 1) ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and, aeEstimate, ZMod.val_zero, Nat.cast_zero,
        mul_zero, Real.sin_zero, zero_pow two_ne_zero, zero_sub, abs_neg,
        abs_of_nonneg hp_nonneg, Nat.cast_one, div_one, one_pow]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hterm : 0 ≤ 2 * Real.pi * Real.sqrt (p * (1 - p)) := by positivity
      nlinarith
    have hsum_all : ∑ y ∈ S, (aeOutputPMF 1 U proj hP x₀ y).toReal = 1 := by
      have hSuniv : S = univ := by
        ext y
        simp only [mem_univ, iff_true]
        have hy : y = 0 := Subsingleton.elim y 0
        exact hy ▸ h0_mem
      rw [hSuniv, ← ENNReal.toReal_one, ← (aeOutputPMF 1 U proj hP x₀).tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun a _ ↦ (aeOutputPMF 1 U proj hP x₀).apply_ne_top a]
    rw [hsum_all]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
    nlinarith
  have ht2 : 2 ≤ t := by omega
  set θ : ℝ := Real.arcsin (Real.sqrt p) with hθ_def
  set ω : ℝ := θ / Real.pi with hω_def
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  have hθ1 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsinθ_sq : Real.sin θ ^ 2 = p := by
    rw [hθ_def, Real.sin_arcsin (by linarith [Real.sqrt_nonneg p])
      (Real.sqrt_le_one.mpr hp_le_one), Real.sq_sqrt hp_nonneg]
  have hω0 : 0 ≤ ω := div_nonneg hθ0 Real.pi_pos.le
  have hω1 : ω ≤ 1 / 2 := by
    rw [hω_def, div_le_div_iff₀ Real.pi_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hmem_of_near : ∀ y : ZMod t,
      |((y.val : ℝ) - t * ω)| ≤ 1 ∨ |((t : ℝ) - y.val - t * ω)| ≤ 1 → y ∈ S := fun y hnear ↦ by
    simp only [S, mem_filter, mem_univ, true_and, aeEstimate, ← hsinθ_sq]
    rcases hnear with h1 | h2
    · refine sin_sq_error_bound hθ0 hθ1 ht_pos ?_
      have hEq : Real.pi * y.val / t - θ = (Real.pi / t) * ((y.val : ℝ) - t * ω) := by
        rw [hω_def]; field_simp [Real.pi_pos.ne', ht_rpos.ne']
      rw [hEq, abs_mul, abs_of_pos (div_pos Real.pi_pos ht_rpos)]
      calc
        Real.pi / t * |(y.val : ℝ) - t * ω| ≤ Real.pi / t * 1 := by gcongr
        _ = Real.pi / t := mul_one _
    · have hsin_refl : Real.sin (Real.pi * y.val / t) =
          Real.sin (Real.pi * ((t : ℝ) - y.val) / t) := by
        rw [show Real.pi * ((t : ℝ) - y.val) / t = Real.pi - Real.pi * y.val / t by
          field_simp [ht_rpos.ne'], Real.sin_pi_sub]
      rw [hsin_refl]
      refine sin_sq_error_bound hθ0 hθ1 ht_pos ?_
      have hEq : Real.pi * ((t : ℝ) - y.val) / t - θ =
          (Real.pi / t) * ((t : ℝ) - y.val - t * ω) := by
        rw [hω_def]; field_simp [Real.pi_pos.ne', ht_rpos.ne']
      rw [hEq, abs_mul, abs_of_pos (div_pos Real.pi_pos ht_rpos)]
      calc
        Real.pi / t * |(t : ℝ) - y.val - t * ω| ≤ Real.pi / t * 1 := by gcongr
        _ = Real.pi / t := mul_one _
  have hS_sum :
      ∑ y ∈ S, (aeOutputPMF t U proj hP x₀ y).toReal =
        (∑ y ∈ S, dirichletKernel t (ω - (y.val : ℝ) / t) +
          ∑ y ∈ S, dirichletKernel t (-ω - (y.val : ℝ) / t)) / 2 := by
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun y _ ↦ aeOutputPMF_apply_toReal U proj hP x₀ y
  rw [hS_sum]
  set a : ℕ := ⌊(t : ℝ) * ω⌋₊ with ha_def
  have ha_le : (a : ℝ) ≤ (t : ℝ) * ω := Nat.floor_le (mul_nonneg ht_rpos.le hω0)
  have hlt_b : (t : ℝ) * ω < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha_lt_t : a < t := by
    have : (a : ℝ) < t := by nlinarith
    exact_mod_cast this
  have ha_val : ((a : ZMod t).val : ℝ) = a := by
    rw [ZMod.val_natCast_of_lt ha_lt_t]
  have ha_mem : (a : ZMod t) ∈ S := by
    apply hmem_of_near
    left
    rw [ha_val, abs_le]
    constructor <;> linarith
  have hna_mem : (-(a : ZMod t)) ∈ S := by
    apply hmem_of_near
    by_cases ha0 : a = 0
    · left
      have hlt1 : (t : ℝ) * ω < 1 := by simpa [ha0] using hlt_b
      rw [ha0]
      simp only [Nat.cast_zero, neg_zero, ZMod.val_zero, abs_le]
      constructor <;> linarith
    · right
      have hneg_val : (-(a : ZMod t)).val = t - a := by
        rw [ZMod.neg_val]
        have hane : (a : ZMod t) ≠ 0 := by
          intro h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt ha_lt_t, ZMod.val_zero] at hv
          exact ha0 hv
        simp only [hane, ↓reduceIte, ZMod.val_natCast_of_lt ha_lt_t]
      rw [hneg_val, Nat.cast_sub ha_lt_t.le]
      rw [show (t : ℝ) - ((t : ℝ) - (a : ℝ)) - t * ω = (a : ℝ) - t * ω by ring, abs_le]
      constructor <;> linarith
  by_cases hexact : (t : ℝ) * ω = a
  · have hDK1 : dirichletKernel t (ω - ((a : ZMod t).val : ℝ) / t) = 1 := by
      rw [ha_val, show ω - (a : ℝ) / t = 0 by
        rw [← hexact]; field_simp [ht_rpos.ne']; ring]
      exact dirichletKernel_zero ht_pos
    have hDK2 : dirichletKernel t (-ω - ((-(a : ZMod t)).val : ℝ) / t) = 1 := by
      by_cases ha0 : a = 0
      · rw [ha0]
        simp only [Nat.cast_zero, neg_zero, ZMod.val_zero, zero_div, sub_zero]
        have hωz : ω = 0 := by
          have : (t : ℝ) * ω = 0 := by simpa [ha0] using hexact
          exact (mul_eq_zero.mp this).resolve_left ht_rpos.ne'
        rw [hωz, neg_zero]
        exact dirichletKernel_zero ht_pos
      · have hneg_val : (-(a : ZMod t)).val = t - a := by
          rw [ZMod.neg_val]
          have hane : (a : ZMod t) ≠ 0 := by
            intro h
            have hv := congrArg ZMod.val h
            rw [ZMod.val_natCast_of_lt ha_lt_t, ZMod.val_zero] at hv
            exact ha0 hv
          simp only [hane, ↓reduceIte, ZMod.val_natCast_of_lt ha_lt_t]
        rw [hneg_val, Nat.cast_sub ha_lt_t.le]
        have harg : -ω - ((t : ℝ) - a) / t = 0 + (-1 : ℤ) := by
          rw [← hexact]; push_cast; field_simp [ht_rpos.ne']; ring
        rw [harg, dirichletKernel_add_int]
        exact dirichletKernel_zero ht_pos
    have hsum1 : 1 ≤ ∑ y ∈ S, dirichletKernel t (ω - (y.val : ℝ) / t) := by
      rw [← hDK1]
      exact Finset.single_le_sum
        (f := fun y : ZMod t ↦ dirichletKernel t (ω - (y.val : ℝ) / t))
        (fun y _ ↦ dirichletKernel_nonneg t _) ha_mem
    have hsum2 : 1 ≤ ∑ y ∈ S, dirichletKernel t (-ω - (y.val : ℝ) / t) := by
      rw [← hDK2]
      exact Finset.single_le_sum
        (f := fun y : ZMod t ↦ dirichletKernel t (-ω - (y.val : ℝ) / t))
        (fun y _ ↦ dirichletKernel_nonneg t _) hna_mem
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h8 : 8 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith
    linarith
  set x : ℝ := (t : ℝ) * ω - a with hx_def
  have hx0 : 0 < x := sub_pos.mpr (lt_of_le_of_ne ha_le (Ne.symm hexact))
  have hx1 : x < 1 := by linarith
  have ha1_lt_t : a + 1 < t := by
    have h1 : (a : ℝ) < (t : ℝ) / 2 := by
      have : (a : ℝ) < (t : ℝ) * ω := lt_of_le_of_ne ha_le (Ne.symm hexact)
      nlinarith
    have h2 : 2 * a < t := by
      have : ((2 * a : ℕ) : ℝ) < (t : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  set ya : ZMod t := (a : ZMod t)
  set yb : ZMod t := ((a + 1 : ℕ) : ZMod t)
  have hyb_val : (yb.val : ℝ) = (a : ℝ) + 1 := by
    rw [show yb.val = a + 1 from ZMod.val_natCast_of_lt ha1_lt_t]
    push_cast; rfl
  have hyb_mem : yb ∈ S := by
    apply hmem_of_near
    left
    rw [hyb_val, abs_le]
    constructor <;> linarith
  have hnyb_mem : (-yb) ∈ S := by
    apply hmem_of_near
    right
    have hneg_val : (-yb).val = t - (a + 1) := by
      rw [ZMod.neg_val]
      have hbne : yb ≠ 0 := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt ha1_lt_t, ZMod.val_zero] at hv
        omega
      simp only [hbne, ↓reduceIte]
      dsimp only [yb]
      rw [ZMod.val_natCast_of_lt ha1_lt_t]
    rw [hneg_val, Nat.cast_sub ha1_lt_t.le, Nat.cast_add, Nat.cast_one]
    rw [show (t : ℝ) - ((t : ℝ) - ((a : ℝ) + 1)) - t * ω = (a : ℝ) + 1 - t * ω by ring, abs_le]
    constructor <;> linarith
  have hyab_ne : ya ≠ yb := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha_lt_t, ZMod.val_natCast_of_lt ha1_lt_t] at hv
    omega
  have hnyab_ne : (-ya) ≠ (-yb) := fun h ↦ hyab_ne (neg_inj.mp h)
  have hDK_ya : dirichletKernel t (ω - (ya.val : ℝ) / t) = dirichletKernel t (x / t) := by
    rw [ha_val]
    congr 1
    rw [hx_def]; field_simp [ht_rpos.ne']
  have hDK_yb : dirichletKernel t (ω - (yb.val : ℝ) / t) = dirichletKernel t ((1 - x) / t) := by
    rw [hyb_val, ← dirichletKernel_neg]
    congr 1
    rw [hx_def]; field_simp [ht_rpos.ne']; ring
  have hsum1 : 8 / Real.pi ^ 2 ≤ ∑ y ∈ S, dirichletKernel t (ω - (y.val : ℝ) / t) := by
    calc
      8 / Real.pi ^ 2 ≤ dirichletKernel t (x / t) + dirichletKernel t ((1 - x) / t) :=
        eight_div_pi_sq_le_dirichletKernel_pair ht_pos hx0 hx1
      _ = dirichletKernel t (ω - (ya.val : ℝ) / t) +
            dirichletKernel t (ω - (yb.val : ℝ) / t) := by rw [hDK_ya, hDK_yb]
      _ = ∑ y ∈ ({ya, yb} : Finset (ZMod t)), dirichletKernel t (ω - (y.val : ℝ) / t) := by
        rw [Finset.sum_pair hyab_ne]
      _ ≤ ∑ y ∈ S, dirichletKernel t (ω - (y.val : ℝ) / t) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (by intro y hy; simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl <;> assumption)
          (fun _ _ _ ↦ dirichletKernel_nonneg t _)
  have hDK_nya : dirichletKernel t (-ω - ((-ya).val : ℝ) / t) = dirichletKernel t (x / t) := by
    by_cases ha0 : a = 0
    · have hya0 : ya = 0 := by simp [ya, ha0]
      rw [hya0, neg_zero, ZMod.val_zero, Nat.cast_zero, zero_div, sub_zero, dirichletKernel_neg]
      congr 1
      rw [hx_def, ha0, Nat.cast_zero, sub_zero]
      field_simp [ht_rpos.ne']
    · have hneg_val : (-ya).val = t - a := by
        rw [ZMod.neg_val]
        have hane : ya ≠ 0 := by
          intro h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt ha_lt_t, ZMod.val_zero] at hv
          exact ha0 hv
        simp only [hane, ↓reduceIte]
        dsimp only [ya]
        rw [ZMod.val_natCast_of_lt ha_lt_t]
      rw [hneg_val, Nat.cast_sub ha_lt_t.le]
      have harg : -ω - ((t : ℝ) - a) / t = -(x / t) + (-1 : ℤ) := by
        rw [hx_def]; push_cast; field_simp [ht_rpos.ne']; ring
      rw [harg, dirichletKernel_add_int, dirichletKernel_neg]
  have hDK_nyb : dirichletKernel t (-ω - ((-yb).val : ℝ) / t) =
      dirichletKernel t ((1 - x) / t) := by
    have hneg_val : (-yb).val = t - (a + 1) := by
      rw [ZMod.neg_val]
      have hbne : yb ≠ 0 := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt ha1_lt_t, ZMod.val_zero] at hv
        omega
      simp only [hbne, ↓reduceIte]
      dsimp only [yb]
      rw [ZMod.val_natCast_of_lt ha1_lt_t]
    rw [hneg_val, Nat.cast_sub ha1_lt_t.le, Nat.cast_add, Nat.cast_one]
    have harg : -ω - ((t : ℝ) - ((a : ℝ) + 1)) / t = (1 - x) / t + (-1 : ℤ) := by
      rw [hx_def]; push_cast; field_simp [ht_rpos.ne']; ring
    rw [harg, dirichletKernel_add_int]
  have hsum2 : 8 / Real.pi ^ 2 ≤ ∑ y ∈ S, dirichletKernel t (-ω - (y.val : ℝ) / t) := by
    calc
      8 / Real.pi ^ 2 ≤ dirichletKernel t (x / t) + dirichletKernel t ((1 - x) / t) :=
        eight_div_pi_sq_le_dirichletKernel_pair ht_pos hx0 hx1
      _ = dirichletKernel t (-ω - ((-ya).val : ℝ) / t) +
            dirichletKernel t (-ω - ((-yb).val : ℝ) / t) := by rw [hDK_nya, hDK_nyb]
      _ = ∑ y ∈ ({-ya, -yb} : Finset (ZMod t)), dirichletKernel t (-ω - (y.val : ℝ) / t) := by
        rw [Finset.sum_pair hnyab_ne]
      _ ≤ ∑ y ∈ S, dirichletKernel t (-ω - (y.val : ℝ) / t) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (by intro y hy; simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl <;> assumption)
          (fun _ _ _ ↦ dirichletKernel_nonneg t _)
  linarith

/-- **Theorem (Amplitude estimation, Brassard–Høyer–Mosca–Tapp 2002)**
(, `main.tex:196-204`):
Given a unitary `U` and an orthogonal projector `Π` such that
`U |x₀⟩ = √p |φ⟩ + √(1 - p) |φ⊥⟩` with `0 ≤ p`, `‖φ‖ = 1`, `Π |φ⟩ = |φ⟩`, and `Π |φ⊥⟩ = 0`
(which automatically forces `p ≤ 1`), the amplitude estimation program `aeProgram t x₀` makes `t`
calls to `U`, `t - 1 ≤ t` calls to `U⁻¹`, and `t - 1 ≤ t` calls to controlled `(I - 2Π)`, and
outputs an estimate `p̃` satisfying `|p̃ - p| ≤ 2π √(p(1 - p)) / t + π² / t²` with probability at
least `8 / π²`. -/
theorem amplitudeEstimation_theorem (t : ℕ) [NeZero t] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (proj : Matrix ι ι ℂ) (hP : IsStarProjection proj) (x₀ : ι)
    {p : ℝ} (hp0 : 0 ≤ p) (φ φPerp : EuclideanSpace ℂ ι)
    (hφ_norm : ‖φ‖ = 1) (hPφ : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj φ = φ)
    (hPφPerp : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj φPerp = 0)
    (hU : unitaryEquiv U (ket x₀) =
      ((Real.sqrt p : ℝ) : ℂ) • φ + ((Real.sqrt (1 - p) : ℝ) : ℂ) • φPerp) :
    (aeProgram t x₀).uCalls = t ∧
    (aeProgram t x₀).uInvCalls ≤ t ∧
    (aeProgram t x₀).reflectCalls ≤ t ∧
    8 / Real.pi ^ 2 ≤
      ∑ y ∈ univ.filter (fun y : ZMod t ↦
          |aeEstimate t y - p| ≤
            2 * Real.pi * Real.sqrt (p * (1 - p)) / t + Real.pi ^ 2 / (t : ℝ) ^ 2),
        (aeOutputPMF t U proj hP x₀ y).toReal := by
  have hp_eq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) proj (unitaryEquiv U (ket x₀))‖ ^ 2 = p := by
    rw [hU, map_add, map_smul, map_smul, hPφ, hPφPerp, smul_zero, add_zero, norm_smul,
      hφ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hp0]
  refine ⟨aeProgram_uCalls t x₀, ?_, ?_, ?_⟩
  · rw [aeProgram_uInvCalls]; exact Nat.sub_le t 1
  · rw [aeProgram_reflectCalls]; exact Nat.sub_le t 1
  · simpa only [hp_eq] using amplitudeEstimation_correct t U proj hP x₀

end AEProof

end Papers.arxiv_2302_06084
