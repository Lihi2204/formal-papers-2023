module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Jian Chen, Tony Q. S. Quek, "Dynamic MIMO Architecture Design for Near-Field Communications",
   arXiv:2312.15757 (v1), https://arxiv.org/abs/2312.15757. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Dynamic Hybrid Beamforming Signal Model and Optimization Problem `(P1)`

This module formalizes the dynamic hybrid beamforming system model, phase-shifter constraint sets,
interference-plus-noise covariance matrices, achievable user rates, hardware power consumption
(HPC), and mixed-integer nonlinear optimization problem `(P1)` from Sections 2.B–2.C of
Zhang–Liu–Wang–Chen–Quek, *"Dynamic MIMO Architecture Design for Near-Field Communications"*
(`arXiv:2312.15757v1`).

## Main declarations

- **Phase-shifter alphabets**: `continuousPhaseSet` (`Φ_1`), `discretePhaseSet` (`Φ_2`),
  `doubleDiscretePhaseSet` (`Φ_3`), `IsContinuousDoublePhase`, `IsDiscreteDoublePhase`,
  `isContinuousDoublePhase_iff_entry_norm_le_two`, membership lemmas for `Φ_1`, `Φ_2`, `Φ_3`.
- **Data selection matrices & RF chain count**: `binaryDiagMatrix`, `activeStreamCount` (`T_s`),
  `binaryDiagMatrix_mul_conjTranspose`, `activeStreamCount_le`.
- **Covariance, rate & hardware power**: `userGram`, `interferenceNoiseCov` (`Q_k`),
  `interferenceNoiseCov_posDef`, `achievableRate` (`R_k`), `achievableRate_nonneg`,
  `achievableRate_eq_logb_det_div`, `hardwarePower` (`P_h`), `hybridObjective`,
  `totalTransmitPower`.
- **Problem `(P1)` feasibility & boundedness**: `HybridFeasible`,
  `achievableRate_le_of_frobenius`, `hybridObjective_le_of_power`, `hybridFeasible_witness`.

## Source correspondence

- `NF_MIIMO.tex` (`arXiv:2312.15757v1`, Section 2):
  - Transmitted signal and binary diagonal selection `T_k`, `T_s` (Eqs. `(8)`–`(10)`, L159–174):
    `binaryDiagMatrix`, `activeStreamCount`.
  - Continuous and discrete phase-shifter sets `Φ_1`, `Φ_2` (Eqs. `(11)`–`(12)`, L179–185) and
    quantized double-shifter sum set `Φ_3` (L531): `continuousPhaseSet`, `discretePhaseSet`,
    `doubleDiscretePhaseSet`, `IsContinuousDoublePhase`, `IsDiscreteDoublePhase`.
  - Interference-plus-noise covariance `Q_k`, achievable rate `R_k`, and hardware power `P_h`
    (Eqs. `(13)`–`(15)`, L194–203): `interferenceNoiseCov`, `achievableRate`, `hardwarePower`.
  - Dynamic hybrid beamforming optimization problem `(P1)` (Eqs. `(16a)`–`(16d)`, L210–215):
    `HybridFeasible`, `hybridObjective`, `totalTransmitPower`, `hybridObjective_le_of_power`.

Here `doubleDiscretePhaseSet` (`Φ_3`) consists of sums `p_1 + p_2` with `(p_1, p_2) ∈ Φ_2 × Φ_2`,
and positive noise variance `0 < σ^2` ensures `Q_k.PosDef` and `0 ≤ R_k`
(`interferenceNoiseCov_posDef` and `achievableRate_nonneg`).
-/

public section

noncomputable section

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_15757

/-! ### 1. Continuous and Discrete Phase-Shifter Alphabets -/

section PhaseShifters

/-- Continuous unit-modulus phase-shifter set `Φ_1 = { exp(j θ) | θ ∈ [0, 2π) }`, Eq. `(11)`. -/
@[nolint defsWithUnderscore]
def continuousPhaseSet : Set ℂ :=
  {z : ℂ | ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), z = Complex.exp ((θ : ℂ) * Complex.I)}

theorem continuousPhaseSet_def :
    continuousPhaseSet =
      {z : ℂ | ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), z = Complex.exp ((θ : ℂ) * Complex.I)} := by rfl

@[simp]
theorem mem_continuousPhaseSet_iff {z : ℂ} : z ∈ continuousPhaseSet ↔ ‖z‖ = 1 := by
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact Complex.norm_exp_ofReal_mul_I θ
  · intro hz
    have hz_eq : z = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [hz] at h
      simpa using h.symm
    by_cases harg : 0 ≤ Complex.arg z
    · refine ⟨Complex.arg z, ⟨harg, ?_⟩, hz_eq⟩
      linarith [Complex.arg_le_pi z, Real.pi_pos]
    · push Not at harg
      refine ⟨Complex.arg z + 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
      · linarith [Complex.neg_pi_lt_arg z]
      · linarith
      · have harg_add : ((Complex.arg z + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
            (Complex.arg z : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
          push_cast; ring
        calc z = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := hz_eq
          _ = Complex.exp ((Complex.arg z : ℂ) * Complex.I + 2 * Real.pi * Complex.I) := by
              rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          _ = Complex.exp (((Complex.arg z + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
              rw [harg_add]

/-- `D`-bit discrete phase-shifter set `Φ_2(D) = { exp(j 2π m / 2^D) | 0 ≤ m < 2^D }`,
Eq. `(12)`. -/
@[expose, nolint defsWithUnderscore] def discretePhaseSet (D : ℕ) : Set ℂ :=
  {z : ℂ | ∃ m : Fin (2 ^ D),
    z = Complex.exp ((((2 * Real.pi * (m : ℝ) / (2 ^ D : ℝ) : ℝ)) : ℂ) * Complex.I)}

theorem discretePhaseSet_def (D : ℕ) :
    discretePhaseSet D = {z : ℂ | ∃ m : Fin (2 ^ D),
      z = Complex.exp ((((2 * Real.pi * (m : ℝ) / (2 ^ D : ℝ) : ℝ)) : ℂ) * Complex.I)} := by rfl

/-- Every element of `discretePhaseSet D` has unit modulus and lies in `continuousPhaseSet`. -/
theorem discretePhaseSet_subset_continuousPhaseSet (D : ℕ) :
    discretePhaseSet D ⊆ continuousPhaseSet := by
  rintro z ⟨m, rfl⟩
  rw [mem_continuousPhaseSet_iff]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The sum of two `D`-bit discrete phase shifters:
`Φ_3(D) = { p_1 + p_2 | p_1, p_2 ∈ Φ_2(D) }`, matching `Φ_3` in Section 4 (`L531`). -/
@[expose, nolint defsWithUnderscore] def doubleDiscretePhaseSet (D : ℕ) : Set ℂ :=
  {z : ℂ | ∃ p₁ ∈ discretePhaseSet D, ∃ p₂ ∈ discretePhaseSet D, z = p₁ + p₂}

theorem doubleDiscretePhaseSet_def (D : ℕ) :
    doubleDiscretePhaseSet D =
      {z : ℂ | ∃ p₁ ∈ discretePhaseSet D, ∃ p₂ ∈ discretePhaseSet D, z = p₁ + p₂} := by rfl

/-- `doubleDiscretePhaseSet D` is nonempty (contains `2 = 1 + 1`) and finite. -/
theorem two_mem_doubleDiscretePhaseSet (D : ℕ) : (2 : ℂ) ∈ doubleDiscretePhaseSet D := by
  have h1 : (1 : ℂ) ∈ discretePhaseSet D := ⟨⟨0, pow_pos (by decide) D⟩, by simp⟩
  exact ⟨1, h1, 1, h1, by ring⟩

theorem finite_doubleDiscretePhaseSet (D : ℕ) : (doubleDiscretePhaseSet D).Finite := by
  have hfin2 : (discretePhaseSet D).Finite := by
    refine (Set.finite_range fun m : Fin (2 ^ D) ↦
      Complex.exp ((((2 * Real.pi * (m : ℝ) / (2 ^ D : ℝ) : ℝ)) : ℂ) * Complex.I)).subset ?_
    rintro z ⟨m, rfl⟩
    exact ⟨m, rfl⟩
  exact (hfin2.prod hfin2).image (fun p : ℂ × ℂ ↦ p.1 + p.2) |>.subset fun z ⟨a, ha, b, hb, hz⟩ ↦
    ⟨(a, b), ⟨ha, hb⟩, hz.symm⟩

/-- Predicate stating that an analog matrix `P` is realized as `P_1 + P_2` with unit-modulus
entries `P_1, P_2 ∈ Φ_1`. -/
@[expose, nolint defsWithUnderscore]
def IsContinuousDoublePhase {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∃ P₁ P₂ : Matrix (Fin m) (Fin n) ℂ,
    (∀ i j, P₁ i j ∈ continuousPhaseSet) ∧
    (∀ i j, P₂ i j ∈ continuousPhaseSet) ∧
    P = P₁ + P₂

theorem isContinuousDoublePhase_def {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℂ) :
    IsContinuousDoublePhase P ↔
      ∃ P₁ P₂ : Matrix (Fin m) (Fin n) ℂ,
        (∀ i j, P₁ i j ∈ continuousPhaseSet) ∧
        (∀ i j, P₂ i j ∈ continuousPhaseSet) ∧
        P = P₁ + P₂ := Iff.rfl

/-- Predicate stating that an analog matrix `P` is realized using `D`-bit discrete double phase
shifters (`P_1, P_2 ∈ Φ_2(D)`). -/
@[expose, nolint defsWithUnderscore]
def IsDiscreteDoublePhase (D : ℕ) {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∃ P₁ P₂ : Matrix (Fin m) (Fin n) ℂ,
    (∀ i j, P₁ i j ∈ discretePhaseSet D) ∧
    (∀ i j, P₂ i j ∈ discretePhaseSet D) ∧
    P = P₁ + P₂

theorem isDiscreteDoublePhase_def (D : ℕ) {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℂ) :
    IsDiscreteDoublePhase D P ↔
      ∃ P₁ P₂ : Matrix (Fin m) (Fin n) ℂ,
        (∀ i j, P₁ i j ∈ discretePhaseSet D) ∧
        (∀ i j, P₂ i j ∈ discretePhaseSet D) ∧
        P = P₁ + P₂ := Iff.rfl

/-- Discrete double-phase feasibility implies continuous double-phase feasibility. -/
theorem IsDiscreteDoublePhase.isContinuousDoublePhase {D m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℂ} (hP : IsDiscreteDoublePhase D P) :
    IsContinuousDoublePhase P := by
  rcases hP with ⟨P₁, P₂, h₁, h₂, rfl⟩
  exact ⟨P₁, P₂, fun i j ↦ discretePhaseSet_subset_continuousPhaseSet D (h₁ i j),
    fun i j ↦ discretePhaseSet_subset_continuousPhaseSet D (h₂ i j), rfl⟩

/-- Real amplitude `-2 ≤ a ≤ 2` splits as `exp(j arccos(a/2)) + exp(-j arccos(a/2))`,
matching Eq. `(A-4)`. -/
theorem ofReal_eq_exp_arccos_add_exp_neg_arccos {a : ℝ} (ha0 : -2 ≤ a) (ha2 : a ≤ 2) :
    (a : ℂ) =
      Complex.exp ((Real.arccos (a / 2) : ℂ) * Complex.I) +
        Complex.exp (((-Real.arccos (a / 2) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_ofReal_mul_I (Real.arccos (a / 2)),
    Complex.exp_ofReal_mul_I (-Real.arccos (a / 2))]
  have hcos : Real.cos (Real.arccos (a / 2)) = a / 2 :=
    Real.cos_arccos (by linarith) (by linarith)
  apply Complex.ext
  · simp [hcos]
  · simp

/-- Explicit Proposition 1 Eq. `(18)` double-phase splitting of `z : ℂ` with `‖z‖ ≤ 2`:
`p₁ = exp(j(arccos(‖z‖/2) + arg z))`, `p₂ = exp(-j(arccos(‖z‖/2) - arg z))`. -/
theorem eq_exp_arccos_add_exp_of_norm_le_two {z : ℂ} (hz : ‖z‖ ≤ 2) :
    let α := Real.arccos (‖z‖ / 2)
    let θ := Complex.arg z
    z = Complex.exp (((α + θ : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((-(α - θ) : ℝ) : ℂ) * Complex.I) := by
  dsimp only
  set α := Real.arccos (‖z‖ / 2)
  set θ := Complex.arg z
  have hsplit : ((‖z‖ : ℝ) : ℂ) =
      Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (((-α : ℝ) : ℂ) * Complex.I) :=
    ofReal_eq_exp_arccos_add_exp_neg_arccos (by linarith [norm_nonneg z]) hz
  have h1 : (((α + θ : ℝ) : ℂ) * Complex.I) = (α : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (((-(α - θ) : ℝ) : ℂ) * Complex.I) =
      ((-α : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, ← add_mul, ← hsplit, Complex.norm_mul_exp_arg_mul_I]

/-- Entrywise norm bound `‖z‖ ≤ 2` is necessary and sufficient for `z = p_1 + p_2` with
`p_1, p_2 ∈ Φ_1` (`‖p_1‖ = ‖p_2‖ = 1`). -/
theorem norm_le_two_iff_exists_continuousPhaseSet_add {z : ℂ} :
    ‖z‖ ≤ 2 ↔ ∃ p₁ ∈ continuousPhaseSet, ∃ p₂ ∈ continuousPhaseSet, z = p₁ + p₂ := by
  constructor
  · intro hz
    refine ⟨Complex.exp (((Real.arccos (‖z‖ / 2) + Complex.arg z : ℝ) : ℂ) * Complex.I),
      mem_continuousPhaseSet_iff.mpr (Complex.norm_exp_ofReal_mul_I _),
      Complex.exp (((-(Real.arccos (‖z‖ / 2) - Complex.arg z) : ℝ) : ℂ) * Complex.I),
      mem_continuousPhaseSet_iff.mpr (Complex.norm_exp_ofReal_mul_I _),
      eq_exp_arccos_add_exp_of_norm_le_two hz⟩
  · rintro ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    calc ‖p₁ + p₂‖ ≤ ‖p₁‖ + ‖p₂‖ := norm_add_le p₁ p₂
      _ = 1 + 1 := by
          rw [mem_continuousPhaseSet_iff.mp hp₁, mem_continuousPhaseSet_iff.mp hp₂]
      _ = 2 := by norm_num

theorem isContinuousDoublePhase_iff_entry_norm_le_two {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℂ) :
    IsContinuousDoublePhase P ↔ ∀ i j, ‖P i j‖ ≤ 2 := by
  classical
  constructor
  · rintro ⟨P₁, P₂, h₁, h₂, rfl⟩ i j
    calc ‖(P₁ + P₂) i j‖ = ‖P₁ i j + P₂ i j‖ := by rfl
      _ ≤ ‖P₁ i j‖ + ‖P₂ i j‖ := norm_add_le _ _
      _ = 1 + 1 := by
          rw [mem_continuousPhaseSet_iff.mp (h₁ i j), mem_continuousPhaseSet_iff.mp (h₂ i j)]
      _ = 2 := by norm_num
  · intro h
    choose p₁ hp₁ p₂ hp₂ hp using fun i j ↦
      norm_le_two_iff_exists_continuousPhaseSet_add.mp (h i j)
    exact ⟨Matrix.of p₁, Matrix.of p₂, hp₁, hp₂, by ext i j; exact hp i j⟩

end PhaseShifters

/-! ### 2. Data-Selection Matrices and Activated RF Chains -/

section DataSelection

/-- Diagonal binary data-selection matrix `T_k = diag(t_{k,1}, ..., t_{k,M_r})` with entries in
`{0, 1}`, matching Eq. `(9)` and `(16c)`. -/
@[nolint defsWithUnderscore]
def binaryDiagMatrix {mr : ℕ} (sel : Fin mr → Fin 2) : Matrix (Fin mr) (Fin mr) ℂ :=
  Matrix.diagonal fun j ↦ ((sel j : ℕ) : ℂ)

theorem binaryDiagMatrix_def {mr : ℕ} (sel : Fin mr → Fin 2) :
    binaryDiagMatrix sel = Matrix.diagonal fun j ↦ ((sel j : ℕ) : ℂ) := by rfl

@[simp]
theorem binaryDiagMatrix_apply_same {mr : ℕ} (sel : Fin mr → Fin 2) (j : Fin mr) :
    binaryDiagMatrix sel j j = ((sel j : ℕ) : ℂ) := by
  simp [binaryDiagMatrix_def]

@[simp]
theorem binaryDiagMatrix_apply_ne {mr : ℕ} (sel : Fin mr → Fin 2) {i j : Fin mr} (hij : i ≠ j) :
    binaryDiagMatrix sel i j = 0 := by
  simp [binaryDiagMatrix_def, hij]

/-- Binary diagonal matrix entries take values `0` or `1`. -/
theorem binaryDiagMatrix_diag_eq_zero_or_one {mr : ℕ} (sel : Fin mr → Fin 2) (j : Fin mr) :
    binaryDiagMatrix sel j j = 0 ∨ binaryDiagMatrix sel j j = 1 := by
  generalize hx : sel j = x
  fin_cases x <;> simp [hx]

@[simp]
theorem binaryDiagMatrix_conjTranspose {mr : ℕ} (sel : Fin mr → Fin 2) :
    (binaryDiagMatrix sel)ᴴ = binaryDiagMatrix sel := by
  rw [binaryDiagMatrix_def, Matrix.diagonal_conjTranspose]
  congr 1; ext j; simp

@[simp]
theorem binaryDiagMatrix_mul_self {mr : ℕ} (sel : Fin mr → Fin 2) :
    binaryDiagMatrix sel * binaryDiagMatrix sel = binaryDiagMatrix sel := by
  rw [binaryDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext j
  generalize hx : sel j = x
  fin_cases x <;> simp

theorem binaryDiagMatrix_mul_conjTranspose {mr : ℕ} (sel : Fin mr → Fin 2) :
    binaryDiagMatrix sel * (binaryDiagMatrix sel)ᴴ = binaryDiagMatrix sel := by
  rw [binaryDiagMatrix_conjTranspose, binaryDiagMatrix_mul_self]

/-- Number of activated data streams / RF chains `T_s = ∑_{k=1}^K Tr(T_k)` in `(10)` as a `ℕ`. -/
@[expose, nolint defsWithUnderscore]
def activeStreamCount {K mr : ℕ} (sel : Fin K → Fin mr → Fin 2) : ℕ :=
  ∑ k : Fin K, ∑ j : Fin mr, (sel k j : ℕ)

theorem activeStreamCount_def {K mr : ℕ} (sel : Fin K → Fin mr → Fin 2) :
    activeStreamCount sel = ∑ k : Fin K, ∑ j : Fin mr, (sel k j : ℕ) := by rfl

theorem activeStreamCount_le {K mr : ℕ} (sel : Fin K → Fin mr → Fin 2) :
    activeStreamCount sel ≤ K * mr := by
  rw [activeStreamCount_def]
  calc ∑ k : Fin K, ∑ j : Fin mr, (sel k j : ℕ)
      ≤ ∑ _k : Fin K, ∑ _j : Fin mr, 1 := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have h : (sel k j : ℕ) < 2 := (sel k j).isLt
          omega
    _ = K * mr := by simp

theorem trace_binaryDiagMatrix {mr : ℕ} (sel : Fin mr → Fin 2) :
    (binaryDiagMatrix sel).trace = ((∑ j : Fin mr, (sel j : ℕ) : ℕ) : ℂ) := by
  rw [binaryDiagMatrix_def, Matrix.trace_diagonal]
  push_cast
  rfl

theorem sum_trace_binaryDiagMatrix {K mr : ℕ} (sel : Fin K → Fin mr → Fin 2) :
    ∑ k : Fin K, (binaryDiagMatrix (sel k)).trace = ((activeStreamCount sel : ℕ) : ℂ) := by
  simp_rw [trace_binaryDiagMatrix, activeStreamCount_def]
  push_cast
  rfl

end DataSelection

/-! ### 3. Covariance Matrices, Achievable Rate, Hardware Power, and `(P1)` -/

section SignalAndProblemP1

/-- Effective user gram matrix `H_k F_k (H_k F_k)^H` in `ℂ^{M_r × M_r}`. -/
@[nolint defsWithUnderscore]
def userGram {mr mt : ℕ} (H : Matrix (Fin mr) (Fin mt) ℂ) (F : Matrix (Fin mt) (Fin mr) ℂ) :
    Matrix (Fin mr) (Fin mr) ℂ :=
  (H * F) * (H * F)ᴴ

theorem userGram_def {mr mt : ℕ} (H : Matrix (Fin mr) (Fin mt) ℂ)
    (F : Matrix (Fin mt) (Fin mr) ℂ) :
    userGram H F = (H * F) * (H * F)ᴴ := by rfl

theorem userGram_posSemidef {mr mt : ℕ} (H : Matrix (Fin mr) (Fin mt) ℂ)
    (F : Matrix (Fin mt) (Fin mr) ℂ) : (userGram H F).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (H * F)

/-- Interference-plus-noise covariance matrix `Q_k` at user `k` in Eq. `(14)`:
`Q_k = ∑_{j ≠ k} (H_k F_j) (H_k F_j)^H + σ^2 I_{M_r}`. -/
@[nolint defsWithUnderscore]
def interferenceNoiseCov {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (σSq : ℝ) (k : Fin K) :
    Matrix (Fin mr) (Fin mr) ℂ :=
  (∑ j ∈ Finset.univ.erase k, userGram (H k) (F j)) +
    (σSq : ℂ) • (1 : Matrix (Fin mr) (Fin mr) ℂ)

theorem interferenceNoiseCov_def {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (σSq : ℝ) (k : Fin K) :
    interferenceNoiseCov H F σSq k =
      (∑ j ∈ Finset.univ.erase k, userGram (H k) (F j)) +
        (σSq : ℂ) • (1 : Matrix (Fin mr) (Fin mr) ℂ) := by rfl

private lemma posSemidef_sum_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- When `0 < σ^2`, `Q_k` is Hermitian positive definite for every beamformer profile. -/
theorem interferenceNoiseCov_posDef {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    (interferenceNoiseCov H F σSq k).PosDef := by
  rw [interferenceNoiseCov_def]
  have hsum : (∑ j ∈ Finset.univ.erase k, userGram (H k) (F j)).PosSemidef :=
    posSemidef_sum_finset (Finset.univ.erase k) _ fun j _ ↦ userGram_posSemidef (H k) (F j)
  have hnoise : ((σSq : ℂ) • (1 : Matrix (Fin mr) (Fin mr) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hσ)
  exact Matrix.PosDef.posSemidef_add hsum hnoise

/-- Achievable rate of user `k` in Eq. `(14)`:
`R_k = log_2 (Re det(I + Q_k⁻¹ H_k F_k (H_k F_k)ᴴ))` (where `det` of `I + Q_k⁻¹ S_k` is real and
`≥ 1`). -/
@[nolint defsWithUnderscore]
def achievableRate {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (σSq : ℝ) (k : Fin K) : ℝ :=
  Real.logb 2
    ((1 + (interferenceNoiseCov H F σSq k)⁻¹ * userGram (H k) (F k)).det).re

theorem achievableRate_def {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (σSq : ℝ) (k : Fin K) :
    achievableRate H F σSq k =
      Real.logb 2
        ((1 + (interferenceNoiseCov H F σSq k)⁻¹ * userGram (H k) (F k)).det).re := by rfl

/-- Hardware power consumption `P_h = (P_{RF} + 2 M_t P_A) T_s`, Eq. `(15)`. -/
@[nolint defsWithUnderscore]
def hardwarePower (mt : ℕ) (pRF pA : ℝ) (Ts : ℕ) : ℝ :=
  (pRF + 2 * (mt : ℝ) * pA) * (Ts : ℝ)

theorem hardwarePower_def (mt : ℕ) (pRF pA : ℝ) (Ts : ℕ) :
    hardwarePower mt pRF pA Ts = (pRF + 2 * (mt : ℝ) * pA) * (Ts : ℝ) := by rfl

/-- Tradeoff objective of `(P1)` in Eq. `(16a)`: `β ∑_{k=1}^K R_k - (1 - β) P_h`. -/
@[nolint defsWithUnderscore]
def hybridObjective {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (σSq β pRF pA : ℝ) (Ts : ℕ) : ℝ :=
  β * (∑ k : Fin K, achievableRate H F σSq k) - (1 - β) * hardwarePower mt pRF pA Ts

theorem hybridObjective_def {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (σSq β pRF pA : ℝ) (Ts : ℕ) :
    hybridObjective H F σSq β pRF pA Ts =
      β * (∑ k : Fin K, achievableRate H F σSq k) - (1 - β) * hardwarePower mt pRF pA Ts := by rfl

/-- Total transmit power `∑_{k=1}^K ‖F_k‖_F^2`, LHS of Eq. `(16b)` / `(19b)`. -/
@[nolint defsWithUnderscore]
def totalTransmitPower {K mt mr : ℕ} (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) : ℝ :=
  ∑ k : Fin K, ‖F k‖ ^ 2

theorem totalTransmitPower_def {K mt mr : ℕ} (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) :
    totalTransmitPower F = ∑ k : Fin K, ‖F k‖ ^ 2 := by rfl

theorem totalTransmitPower_nonneg {K mt mr : ℕ} (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) :
    0 ≤ totalTransmitPower F :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Feasibility of a dynamic hybrid beamforming tuple `(sel, P, W)` for `(P1)` with either
continuous (`useDiscrete = false`) or `D`-bit discrete (`useDiscrete = true`) phase shifters,
subject to RF-chain activation budget `T_s = activeStreamCount sel ≤ M_t^{RF}` and power
budget `∑_k ‖P W_k T_k‖_F^2 ≤ P_max`, Eqs. `(16b)`–`(16d)`. -/
@[expose, nolint defsWithUnderscore]
def HybridFeasible {K mt mr : ℕ} (mtRF : ℕ) (pMax : ℝ) (useDiscrete : Bool) (D : ℕ)
    (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ)
    (W : Fin K → Matrix (Fin (activeStreamCount sel)) (Fin mr) ℂ) : Prop :=
  activeStreamCount sel ≤ mtRF ∧
    totalTransmitPower (fun k ↦ P * W k * binaryDiagMatrix (sel k)) ≤ pMax ∧
    (if useDiscrete then IsDiscreteDoublePhase D P else IsContinuousDoublePhase P)

theorem hybridFeasible_def {K mt mr : ℕ} (mtRF : ℕ) (pMax : ℝ) (useDiscrete : Bool) (D : ℕ)
    (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ)
    (W : Fin K → Matrix (Fin (activeStreamCount sel)) (Fin mr) ℂ) :
    HybridFeasible mtRF pMax useDiscrete D sel P W ↔
      activeStreamCount sel ≤ mtRF ∧
        totalTransmitPower (fun k ↦ P * W k * binaryDiagMatrix (sel k)) ≤ pMax ∧
        (if useDiscrete then IsDiscreteDoublePhase D P else IsContinuousDoublePhase P) :=
  Iff.rfl

private lemma posDef_det_eq_ofReal_re {mr : ℕ} {M : Matrix (Fin mr) (Fin mr) ℂ}
    (hM : M.PosDef) : M.det = (M.det.re : ℂ) := by
  have hprod : M.det = ((∏ i, hM.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    push_cast; rfl
  rw [hprod, Complex.ofReal_re]

private lemma posDef_re_det_pos {mr : ℕ} {M : Matrix (Fin mr) (Fin mr) ℂ}
    (hM : M.PosDef) : 0 < M.det.re := by
  have hprod : M.det = ((∏ i, hM.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    push_cast; rfl
  rw [hprod, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hM.eigenvalues_pos i

/-- Similarity identity `det(1 + Q⁻¹ (A Aᴴ)) = det(Q + A Aᴴ) / det Q` for positive-definite `Q`,
proving that the determinant inside `achievableRate` is real and `≥ 1`. -/
theorem det_one_add_inv_mul_userGram_eq {mr mt : ℕ} {Q : Matrix (Fin mr) (Fin mr) ℂ}
    (hQ : Q.PosDef) (H : Matrix (Fin mr) (Fin mt) ℂ) (F : Matrix (Fin mt) (Fin mr) ℂ) :
    (1 + Q⁻¹ * userGram H F).det = (Q + userGram H F).det / Q.det ∧
      1 ≤ ((1 + Q⁻¹ * userGram H F).det).re ∧
      ((1 + Q⁻¹ * userGram H F).det) = (((1 + Q⁻¹ * userGram H F).det).re : ℂ) := by
  have hQdet_unit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hQdet_pos : 0 < Q.det.re := posDef_re_det_pos hQ
  have hQdet_real : Q.det = (Q.det.re : ℂ) := posDef_det_eq_ofReal_re hQ
  have hQadd_pd : (Q + userGram H F).PosDef := hQ.add_posSemidef (userGram_posSemidef H F)
  have hQadd_real : (Q + userGram H F).det = ((Q + userGram H F).det.re : ℂ) :=
    posDef_det_eq_ofReal_re hQadd_pd
  have hmul : Q * (1 + Q⁻¹ * userGram H F) = Q + userGram H F := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Q hQdet_unit, Matrix.one_mul]
  have hdet_div : (1 + Q⁻¹ * userGram H F).det = (Q + userGram H F).det / Q.det := by
    apply eq_div_of_mul_eq hQdet_unit.ne_zero
    rw [mul_comm, ← Matrix.det_mul, hmul]
  have hdet_real : (1 + Q⁻¹ * userGram H F).det = (((1 + Q⁻¹ * userGram H F).det).re : ℂ) := by
    rw [hdet_div, hQadd_real, hQdet_real, ← Complex.ofReal_div]
    simp only [Complex.ofReal_re]
  have hQle : Q.det.re ≤ (Q + userGram H F).det.re := by
    have hle : Q.det ≤ (Q + userGram H F).det :=
      Matrix.PosSemidef.det_le_det_add hQ.posSemidef (userGram_posSemidef H F)
    rw [hQdet_real, hQadd_real, Complex.real_le_real] at hle
    exact hle
  have hre_div : ((1 + Q⁻¹ * userGram H F).det).re = (Q + userGram H F).det.re / Q.det.re := by
    rw [hdet_div, hQadd_real, hQdet_real, ← Complex.ofReal_div]
    simp only [Complex.ofReal_re]
  refine ⟨hdet_div, ?_, hdet_real⟩
  rw [hre_div]
  exact (one_le_div hQdet_pos).mpr hQle

/-- Nonnegativity of achievable user rate `0 ≤ R_k` whenever `0 < σ^2`. -/
theorem achievableRate_nonneg {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    0 ≤ achievableRate H F σSq k := by
  have hQ := interferenceNoiseCov_posDef H F hσ k
  have ⟨_, hge1, _⟩ := det_one_add_inv_mul_userGram_eq hQ (H k) (F k)
  rw [achievableRate_def]
  exact Real.logb_nonneg one_lt_two hge1

/-- Alternative signal-plus-interference-plus-noise form `R_k = log_2(det(Q_k + S_k) / det Q_k)`. -/
theorem achievableRate_eq_logb_det_div {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    achievableRate H F σSq k =
      Real.logb 2
        ((interferenceNoiseCov H F σSq k + userGram (H k) (F k)).det.re /
          (interferenceNoiseCov H F σSq k).det.re) := by
  have hQ := interferenceNoiseCov_posDef H F hσ k
  have ⟨hdiv, _, _⟩ := det_one_add_inv_mul_userGram_eq hQ (H k) (F k)
  have hQr := posDef_det_eq_ofReal_re hQ
  have hQadd_r := posDef_det_eq_ofReal_re (hQ.add_posSemidef (userGram_posSemidef (H k) (F k)))
  rw [achievableRate_def, hdiv, hQr, hQadd_r, ← Complex.ofReal_div]
  simp only [Complex.ofReal_re]

private lemma norm_frobenius_mul_le {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin p) ℂ) : ‖A * B‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
    Matrix.frobenius_norm_sq_eq_sum_normSq]
  calc ∑ i : Fin m, ∑ j : Fin p, Complex.normSq ((A * B) i j)
      ≤ ∑ i : Fin m, ∑ j : Fin p,
          (∑ k : Fin n, Complex.normSq (A i k)) * (∑ k : Fin n, Complex.normSq (B k j)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
            (fun k ↦ ‖A i k‖) (fun k ↦ ‖B k j‖)
          have h1 : ‖∑ k : Fin n, A i k * B k j‖ ≤ ∑ k : Fin n, ‖A i k‖ * ‖B k j‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])
          calc Complex.normSq ((A * B) i j)
              = ‖∑ k : Fin n, A i k * B k j‖ ^ 2 := Complex.normSq_eq_norm_sq _
            _ ≤ (∑ k : Fin n, ‖A i k‖ * ‖B k j‖) ^ 2 :=
                sq_le_sq' (by linarith [norm_nonneg (∑ k : Fin n, A i k * B k j)]) h1
            _ ≤ (∑ k : Fin n, ‖A i k‖ ^ 2) * (∑ k : Fin n, ‖B k j‖ ^ 2) := hcs
            _ = (∑ k : Fin n, Complex.normSq (A i k)) * (∑ k : Fin n, Complex.normSq (B k j)) := by
                simp only [Complex.normSq_eq_norm_sq]
    _ = (∑ i : Fin m, ∑ k : Fin n, Complex.normSq (A i k)) *
          (∑ k : Fin n, ∑ j : Fin p, Complex.normSq (B k j)) := by
          have h1 : (∑ i : Fin m, ∑ j : Fin p,
              (∑ k : Fin n, Complex.normSq (A i k)) * (∑ k : Fin n, Complex.normSq (B k j))) =
              (∑ i : Fin m, ∑ k : Fin n, Complex.normSq (A i k)) *
                (∑ j : Fin p, ∑ k : Fin n, Complex.normSq (B k j)) := by
            rw [← Finset.sum_mul_sum]
          rw [h1]
          congr 1
          exact Finset.sum_comm

private lemma star_dot_smul_one {n : ℕ} (c : ℝ) (v : Fin n → ℂ) :
    star v ⬝ᵥ ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v =
      ((c * ∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  have hc : ∀ i : Fin n, star (v i) * ((c : ℂ) • v i) = ((c * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have hconj : star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.conj_mul']
      norm_cast
    calc star (v i) * ((c : ℂ) • v i)
        = (c : ℂ) * (star (v i) * v i) := by rw [smul_eq_mul, mul_left_comm]
      _ = ((c * ‖v i‖ ^ 2 : ℝ) : ℂ) := by rw [hconj, Complex.ofReal_mul]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.star_apply, Pi.smul_apply, hc]
  push_cast
  rw [← Finset.mul_sum]

private lemma re_star_dot_smul_one {n : ℕ} (c : ℝ) (v : Fin n → ℂ) :
    (star v ⬝ᵥ ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v).re = c * ∑ i, ‖v i‖ ^ 2 := by
  rw [star_dot_smul_one, Complex.ofReal_re]

private lemma posSemidef_inv_le_smul_one_of_smul_one_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    {σSq : ℝ} (hσ : 0 < σSq) (hQ : Q.PosDef)
    (hle : ((σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ≤ Q) :
    Q⁻¹ ≤ ((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · exact (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity))).isHermitian.sub
      hQ.inv.isHermitian
  · set w : Fin n → ℂ := Q⁻¹ *ᵥ v
    have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
    have hQw : Q *ᵥ w = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hQdet, Matrix.one_mulVec]
    have hle_w := Matrix.PosSemidef.dotProduct_mulVec_nonneg (Matrix.le_iff.mp hle) w
    have h_inner : (star w ⬝ᵥ ((σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ w).re ≤
        (star w ⬝ᵥ Q *ᵥ w).re := by
      have hre : 0 ≤
          (star w ⬝ᵥ (Q *ᵥ w - ((σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ w)).re := by
        simpa [Matrix.sub_mulVec] using (Complex.nonneg_iff.mp hle_w).1
      rw [dotProduct_sub, Complex.sub_re, sub_nonneg] at hre
      exact hre
    have h_norm_w : σSq * ∑ i, ‖w i‖ ^ 2 ≤ (star w ⬝ᵥ v).re := by
      have h1 := re_star_dot_smul_one σSq w
      rw [hQw] at h_inner
      linarith
    have hcs : (star w ⬝ᵥ v).re ≤ Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
      have hre : (star w ⬝ᵥ v).re ≤ ∑ i, ‖w i‖ * ‖v i‖ := by
        calc (star w ⬝ᵥ v).re = ∑ i, (star (w i) * v i).re := by simp [dotProduct]
          _ ≤ ∑ i, ‖star (w i) * v i‖ := Finset.sum_le_sum fun i _ ↦ Complex.re_le_norm _
          _ = ∑ i, ‖w i‖ * ‖v i‖ := by simp
      have hfin := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun i ↦ ‖w i‖) (fun i ↦ ‖v i‖)
      have hsqrt := Real.sqrt_le_sqrt hfin
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsqrt
      exact hre.trans hsqrt
    have hquad : (star v ⬝ᵥ Q⁻¹ *ᵥ v).re ≤ σSq⁻¹ * ∑ i, ‖v i‖ ^ 2 := by
      have hsym : (star v ⬝ᵥ w).re = (star w ⬝ᵥ v).re := by
        have : star v ⬝ᵥ w = star (star w ⬝ᵥ v) := by simp [dotProduct, mul_comm]
        rw [this]
        exact Complex.conj_re _
      rw [show Q⁻¹ *ᵥ v = w from rfl, hsym]
      by_cases hw0 : ∑ i, ‖w i‖ ^ 2 = 0
      · calc (star w ⬝ᵥ v).re ≤ Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := hcs
          _ = 0 := by rw [hw0, Real.sqrt_zero, zero_mul]
          _ ≤ σSq⁻¹ * ∑ i, ‖v i‖ ^ 2 := by positivity
      · have hw_pos : 0 < ∑ i, ‖w i‖ ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hw0)
        have hsqrt_pos : 0 < Real.sqrt (∑ i, ‖w i‖ ^ 2) := Real.sqrt_pos.mpr hw_pos
        have hwv : σSq * Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
          refine le_of_mul_le_mul_left ?_ hsqrt_pos
          calc Real.sqrt (∑ i, ‖w i‖ ^ 2) * (σSq * Real.sqrt (∑ i, ‖w i‖ ^ 2))
              = σSq * Real.sqrt (∑ i, ‖w i‖ ^ 2) ^ 2 := by ring
            _ = σSq * ∑ i, ‖w i‖ ^ 2 := by rw [Real.sq_sqrt hw_pos.le]
            _ ≤ Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := h_norm_w.trans hcs
        have hwv_div : Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) / σSq :=
          (le_div_iff₀ hσ).mpr (by linarith)
        calc (star w ⬝ᵥ v).re
            ≤ Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := hcs
          _ ≤ (Real.sqrt (∑ i, ‖v i‖ ^ 2) / σSq) * Real.sqrt (∑ i, ‖v i‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hwv_div (Real.sqrt_nonneg _)
          _ = σSq⁻¹ * ∑ i, ‖v i‖ ^ 2 := by
              rw [div_eq_inv_mul, mul_assoc,
                Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have h2_v : star v ⬝ᵥ Q⁻¹ *ᵥ v = (((star v ⬝ᵥ Q⁻¹ *ᵥ v).re : ℝ) : ℂ) := by
      have hstar : star (star v ⬝ᵥ Q⁻¹ *ᵥ v) = star v ⬝ᵥ Q⁻¹ *ᵥ v :=
        hQ.inv.isHermitian.star_dotProduct_mulVec_comm v v
      exact (Complex.conj_eq_iff_re.mp hstar).symm
    have hdiag : star v ⬝ᵥ (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Q⁻¹) *ᵥ v =
        (((σSq⁻¹ * ∑ i, ‖v i‖ ^ 2 - (star v ⬝ᵥ Q⁻¹ *ᵥ v).re : ℝ)) : ℂ) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, star_dot_smul_one, h2_v, Complex.ofReal_sub]
      simp only [Complex.ofReal_re]
    rw [hdiag, Complex.zero_le_real]
    linarith

/-- Finite-power upper bound on achievable rate `R_k ≤ M_r log_2(1 + ‖H_k‖_F^2 ‖F_k‖_F^2 / σ^2)`,
showing `(P1)`'s objective is uniformly bounded above under `totalTransmitPower F ≤ P_max`
(used in Sec. 3.C `L392` for WMMSE-TS convergence). -/
theorem achievableRate_le_of_frobenius {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    achievableRate H F σSq k ≤
      (mr : ℝ) * Real.logb 2 (1 + ‖H k‖ ^ 2 * ‖F k‖ ^ 2 / σSq) := by
  have hQ := interferenceNoiseCov_posDef H F hσ k
  let S := userGram (H k) (F k)
  let A := H k * F k
  have hQ_ge : ((σSq : ℂ) • (1 : Matrix (Fin mr) (Fin mr) ℂ)) ≤ interferenceNoiseCov H F σSq k := by
    rw [Matrix.le_iff, interferenceNoiseCov_def, add_sub_cancel_right]
    exact posSemidef_sum_finset (Finset.univ.erase k) _ fun j _ ↦ userGram_posSemidef (H k) (F j)
  have hQinv_le : (interferenceNoiseCov H F σSq k)⁻¹ ≤
      ((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin mr) (Fin mr) ℂ) :=
    posSemidef_inv_le_smul_one_of_smul_one_le hσ hQ hQ_ge
  have hconj_le : Aᴴ * (interferenceNoiseCov H F σSq k)⁻¹ * A ≤
      Aᴴ * (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin mr) (Fin mr) ℂ)) * A := by
    rw [Matrix.le_iff]
    have hdiff := (Matrix.le_iff.mp hQinv_le).conjTranspose_mul_mul_same A
    simpa only [Matrix.mul_sub, Matrix.sub_mul] using hdiff
  have hB_le : (1 : Matrix (Fin mr) (Fin mr) ℂ) + Aᴴ * (interferenceNoiseCov H F σSq k)⁻¹ * A ≤
      (1 : Matrix (Fin mr) (Fin mr) ℂ) + ((σSq⁻¹ : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [Matrix.le_iff]
    have hsimp : Aᴴ * (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin mr) (Fin mr) ℂ)) * A =
        ((σSq⁻¹ : ℝ) : ℂ) • (Aᴴ * A) := by simp
    rw [← hsimp]
    simpa only [add_sub_add_left_eq_sub] using Matrix.le_iff.mp hconj_le
  have hB1_psd : ((1 : Matrix (Fin mr) (Fin mr) ℂ) +
      Aᴴ * (interferenceNoiseCov H F σSq k)⁻¹ * A).PosSemidef :=
    Matrix.PosSemidef.one.add (hQ.inv.posSemidef.conjTranspose_mul_mul_same A)
  have hdet_le1 := hB1_psd.det_le_det hB_le
  have hdet_eq : (1 + (interferenceNoiseCov H F σSq k)⁻¹ * S).det =
      ((1 : Matrix (Fin mr) (Fin mr) ℂ) + Aᴴ * (interferenceNoiseCov H F σSq k)⁻¹ * A).det := by
    have hS : S = A * Aᴴ := by rfl
    rw [hS, ← Matrix.mul_assoc, Matrix.det_one_add_mul_comm]
    simp only [Matrix.mul_assoc]
  have hdet1_pos : 0 < ((1 + (interferenceNoiseCov H F σSq k)⁻¹ * S).det).re := by
    linarith [(det_one_add_inv_mul_userGram_eq hQ (H k) (F k)).2.1]
  have hdet1_real := (det_one_add_inv_mul_userGram_eq hQ (H k) (F k)).2.2
  have hRHS_det_real : (1 + ((σSq⁻¹ : ℝ) : ℂ) • (Aᴴ * A)).det =
      ((1 + ((σSq⁻¹ : ℝ) : ℂ) • (Aᴴ * A)).det.re : ℂ) :=
    posDef_det_eq_ofReal_re (Matrix.PosDef.one.add_posSemidef
      ((Matrix.posSemidef_conjTranspose_mul_self A).smul
        (Complex.zero_le_real.mpr (by positivity))))
  have hre_det_le : ((1 + (interferenceNoiseCov H F σSq k)⁻¹ * S).det).re ≤
      (1 + ((σSq⁻¹ : ℝ) : ℂ) • (Aᴴ * A)).det.re := by
    rw [← hdet_eq, hdet1_real, hRHS_det_real, Complex.real_le_real] at hdet_le1
    exact hdet_le1
  have htrace_AA : (((σSq⁻¹ : ℝ) : ℂ) • (Aᴴ * A)).trace.re ≤ ‖H k‖ ^ 2 * ‖F k‖ ^ 2 / σSq := by
    have htr : ((‖A‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace := by
      rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [Matrix.trace_smul, smul_eq_mul, ← htr, ← Complex.ofReal_mul, Complex.ofReal_re,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_frobenius_mul_le (H k) (F k)) (by positivity)
  have hdet_prod : (1 + ((σSq⁻¹ : ℝ) : ℂ) • (Aᴴ * A)).det.re ≤
      (1 + ‖H k‖ ^ 2 * ‖F k‖ ^ 2 / σSq) ^ mr := by
    let M : Matrix (Fin mr) (Fin mr) ℂ := ((σSq⁻¹ : ℝ) : ℂ) • (Aᴴ * A)
    have hM_psd : M.PosSemidef :=
      (Matrix.posSemidef_conjTranspose_mul_self A).smul (Complex.zero_le_real.mpr (by positivity))
    have hM_herm := hM_psd.isHermitian
    let U : Matrix (Fin mr) (Fin mr) ℂ := hM_herm.eigenvectorUnitary
    have hUUh : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
    have hspec_add : (1 : Matrix (Fin mr) (Fin mr) ℂ) + M =
        U * Matrix.diagonal (fun i ↦ ((1 + hM_herm.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      have hU : M = U * Matrix.diagonal (RCLike.ofReal ∘ hM_herm.eigenvalues) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
          hM_herm.spectral_theorem
      have h1diag : (1 : Matrix (Fin mr) (Fin mr) ℂ) +
          Matrix.diagonal (RCLike.ofReal ∘ hM_herm.eigenvalues) =
          Matrix.diagonal (fun i ↦ ((1 + hM_herm.eigenvalues i : ℝ) : ℂ)) := by
        rw [← Matrix.diagonal_one, Matrix.diagonal_add]
        congr 1; ext i; simp
      calc (1 : Matrix (Fin mr) (Fin mr) ℂ) + M
          = U * 1 * Uᴴ + M := by rw [Matrix.mul_one, hUUh]
        _ = U * 1 * Uᴴ + U * Matrix.diagonal (RCLike.ofReal ∘ hM_herm.eigenvalues) * Uᴴ :=
              congrArg (fun X ↦ U * 1 * Uᴴ + X) hU
        _ = U * (1 + Matrix.diagonal (RCLike.ofReal ∘ hM_herm.eigenvalues)) * Uᴴ := by
              rw [Matrix.mul_add, Matrix.add_mul]
        _ = U * Matrix.diagonal (fun i ↦ ((1 + hM_herm.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
              rw [h1diag]
    have hdet_eig : ((1 : Matrix (Fin mr) (Fin mr) ℂ) + M).det.re =
        ∏ i : Fin mr, (1 + hM_herm.eigenvalues i) := by
      have hdetU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hUUh, Matrix.det_one]
      rw [hspec_add, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul,
        Matrix.det_diagonal]
      have hprod : (∏ i : Fin mr, ((1 + hM_herm.eigenvalues i : ℝ) : ℂ)) =
          ((∏ i : Fin mr, (1 + hM_herm.eigenvalues i) : ℝ) : ℂ) := by push_cast; rfl
      rw [hprod, Complex.ofReal_re]
    have htr_eq : M.trace.re = ∑ i : Fin mr, hM_herm.eigenvalues i := by
      have := congrArg Complex.re hM_herm.trace_eq_sum_eigenvalues
      simpa using this
    have heig_le : ∀ i : Fin mr, 1 + hM_herm.eigenvalues i ≤ 1 + ‖H k‖ ^ 2 * ‖F k‖ ^ 2 / σSq := by
      intro i
      have hi_le := Finset.single_le_sum (fun j _ ↦ hM_psd.eigenvalues_nonneg j) (Finset.mem_univ i)
      linarith [htr_eq, htrace_AA]
    rw [hdet_eig]
    have hprod_le : (∏ i ∈ (Finset.univ : Finset (Fin mr)), (1 + hM_herm.eigenvalues i)) ≤
        ∏ _i ∈ (Finset.univ : Finset (Fin mr)), (1 + ‖H k‖ ^ 2 * ‖F k‖ ^ 2 / σSq) := by
      refine Finset.induction_on (Finset.univ : Finset (Fin mr)) (by simp) fun a s ha ih ↦ ?_
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (heig_le a) ih
        (Finset.prod_nonneg fun i _ ↦ by linarith [hM_psd.eigenvalues_nonneg i])
        (by linarith [hM_psd.eigenvalues_nonneg a, heig_le a])
    simpa using hprod_le
  calc achievableRate H F σSq k
      = Real.logb 2 ((1 + (interferenceNoiseCov H F σSq k)⁻¹ * S).det).re := by rfl
    _ ≤ Real.logb 2 ((1 + ‖H k‖ ^ 2 * ‖F k‖ ^ 2 / σSq) ^ mr) :=
        Real.logb_le_logb_of_le one_lt_two hdet1_pos (hre_det_le.trans hdet_prod)
    _ = (mr : ℝ) * Real.logb 2 (1 + ‖H k‖ ^ 2 * ‖F k‖ ^ 2 / σSq) := by
        rw [Real.logb_pow]

/-- Uniform upper bound on the `(P1)` tradeoff objective under bounded total transmit power
`∑_k ‖F_k‖_F^2 ≤ P_max` and `0 ≤ β ≤ 1` (needed for WMMSE-TS boundedness, Sec. 3.C `L392`). -/
theorem hybridObjective_le_of_power {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) {σSq β pRF pA pMax : ℝ}
    (hσ : 0 < σSq) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hpRF : 0 ≤ pRF) (hpA : 0 ≤ pA)
    (hpow : totalTransmitPower F ≤ pMax) (Ts : ℕ) :
    hybridObjective H F σSq β pRF pA Ts ≤
      β * ∑ k : Fin K, (mr : ℝ) * Real.logb 2 (1 + ‖H k‖ ^ 2 * pMax / σSq) := by
  rw [hybridObjective_def]
  have hrate : ∑ k : Fin K, achievableRate H F σSq k ≤
      ∑ k : Fin K, (mr : ℝ) * Real.logb 2 (1 + ‖H k‖ ^ 2 * pMax / σSq) := by
    refine Finset.sum_le_sum fun k _ ↦ (achievableRate_le_of_frobenius H F hσ k).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg mr)
    have hFk_le : ‖F k‖ ^ 2 ≤ pMax :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖F j‖)) (Finset.mem_univ k)).trans hpow
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    gcongr
  have hhpc : 0 ≤ (1 - β) * hardwarePower mt pRF pA Ts := by
    rw [hardwarePower_def]
    have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
    positivity
  linarith [mul_le_mul_of_nonneg_left hrate hβ0]

end SignalAndProblemP1

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Joint intended-domain feasibility witness for `(P1)`: `K = 2` users, `M_t = 4`, `M_r = 2`,
`M_t^{RF} = 2` active streams (`T_s = 2`), continuous and discrete (`D = 1`) double-phase `P` with
bounded entries, and total transmit power `2 ≤ 2`. -/
theorem hybridFeasible_witness :
    let sel : Fin 2 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then 1 else 0
    let P : Matrix (Fin 4) (Fin (activeStreamCount sel)) ℂ := Matrix.of fun _ _ ↦ 2
    let W : Fin 2 → Matrix (Fin (activeStreamCount sel)) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of fun r j ↦ if r.1 = j.1 then (1 / 4 : ℂ) else 0
    activeStreamCount sel = 2 ∧
      HybridFeasible 2 2 false 1 sel P W ∧
      HybridFeasible 2 2 true 1 sel P W := by
  let sel : Fin 2 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then 1 else 0
  let P : Matrix (Fin 4) (Fin (activeStreamCount sel)) ℂ := Matrix.of fun _ _ ↦ 2
  let W : Fin 2 → Matrix (Fin (activeStreamCount sel)) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of fun r j ↦ if r.1 = j.1 then (1 / 4 : ℂ) else 0
  have hTs : activeStreamCount sel = 2 := by simp [sel, activeStreamCount_def]
  have hP_disc : IsDiscreteDoublePhase 1 P := by
    refine ⟨Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1, fun _ _ ↦ ?_, fun _ _ ↦ ?_, ?_⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · ext i j; simp [P]; norm_num
  have hpow : totalTransmitPower (fun k ↦ P * W k * binaryDiagMatrix (sel k)) ≤ 2 := by
    have hnorm : ∀ k, ‖P * W k * binaryDiagMatrix (sel k)‖ ^ 2 = 1 := by
      intro k
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      have hentry : ∀ (i : Fin 4) (j : Fin 2),
          Complex.normSq ((P * W k * binaryDiagMatrix (sel k)) i j) =
            if j = 0 then 1 / 4 else 0 := by
        intro i j
        fin_cases j
        · change Complex.normSq ((P * W k * binaryDiagMatrix (sel k)) i 0) = 1 / 4
          have hmul : (P * W k * binaryDiagMatrix (sel k)) i 0 =
              (P * W k) i 0 * binaryDiagMatrix (sel k) 0 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_single (0 : Fin 2)
              (fun c _ hc ↦ by rw [binaryDiagMatrix_apply_ne _ hc, mul_zero])
              (fun h ↦ False.elim (h (Finset.mem_univ _)))
          have hPW : (P * W k) i 0 = (1 / 2 : ℂ) := by
            rw [Matrix.mul_apply]
            let r0 : Fin (activeStreamCount sel) := ⟨0, by simp [hTs]⟩
            rw [Finset.sum_eq_single r0]
            · simp [r0, P, W]; norm_num
            · intro r _ hr
              have hne : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
              simp [W, hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          have hT0 : binaryDiagMatrix (sel k) 0 0 = 1 := by simp [sel]
          rw [hmul, hPW, hT0, mul_one]
          simp [Complex.normSq]; norm_num
        · change Complex.normSq ((P * W k * binaryDiagMatrix (sel k)) i 1) = 0
          have hmul : (P * W k * binaryDiagMatrix (sel k)) i 1 = 0 := by
            simp [Matrix.mul_apply, binaryDiagMatrix_def, sel]
          rw [hmul, Complex.normSq_zero]
      simp_rw [hentry]
      norm_num
    rw [totalTransmitPower_def]
    simp_rw [hnorm]
    norm_num
  exact ⟨hTs, ⟨hTs.le, hpow, hP_disc.isContinuousDoublePhase⟩, ⟨hTs.le, hpow, hP_disc⟩⟩

end Witness

end Papers.arxiv_2312_15757

