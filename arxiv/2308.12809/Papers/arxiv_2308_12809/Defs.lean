module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crampé, Julien Gaboriaud, Loïc
   Poulain d’Andecy, Luc Vinet, "Matrix elements of SO(3) in sl3 representations as bispectral
   multivariate functions", arXiv:2308.12809, https://arxiv.org/abs/2308.12809, DOI:
   https://doi.org/10.1063/5.0173787. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.Analysis.SpecialFunctions.Racah
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basic

/-!
# Definitions for Matrix Elements of `SO(3)` in `sl₃` Representations (`arXiv:2308.12809v2`)

This module defines the shared mathematical objects from Crampé–Gaboriaud–Poulain d'Andecy–Vinet
(`rotation-su3_v2.tex`, Sections 2–8):

* Dominant highest weights `Sl3Weight` and Gelfand–Tsetlin patterns `Sl3GTPattern` (Section 2),
* Generators and Casimir/Cartan elements of `sl₃` and `U(sl₃)` on the canonical carriers
  `LieAlgebra.SpecialLinear.sl (Fin 3) K` and `UniversalEnvelopingAlgebra`,
* Explicit Gelfand–Tsetlin action matrices `gtMat` and normalization weights `gtNormSq` (eqs.
  `eq:actGT`, `eq:zeta`),
* `SO(3)` rotations `rotZ`, `rotY`, `rotT`, `eulerRot` on `Matrix.specialOrthogonalGroup (Fin 3) ℝ`
  and inner automorphisms `psiGtMat` (Section 3),
* Univariate Krawtchouk and Racah evaluations `krawtchouk` and `racahTilde` built on
  `Hypergeometric.terminatingGeneralized` and `Hypergeometric.racahPolynomial`,
* Elementary change-of-basis matrices `rhoMat`, `tauMat`, `tauInvMat`, and general `sigmaMat`.
-/

namespace Papers.arxiv_2308_12809

open scoped Matrix BigOperators
open Matrix Finset

public section
noncomputable section

/-! ### Highest Weights and Gelfand–Tsetlin Patterns (Section 2) -/

/-- A dominant integral highest weight `λ = (λ₃₁, λ₃₂, λ₃₃)` of `sl₃`, parametrized by the
nonnegative integers `a = λ₃₁ - λ₃₂` and `b = λ₃₂ - λ₃₃` (with `λ₃₁ + λ₃₂ + λ₃₃ = 0`). -/
@[ext]
structure Sl3Weight where
  /-- First Dynkin label `a = λ₃₁ - λ₃₂ ∈ ℕ`. -/
  a : ℕ
  /-- Second Dynkin label `b = λ₃₂ - λ₃₃ ∈ ℕ`. -/
  b : ℕ
  deriving DecidableEq

/-- The coordinate `λ₃₁ = (2a + b) / 3`. -/
def Sl3Weight.l31 (w : Sl3Weight) : ℝ := ((2 * w.a + w.b : ℕ) : ℝ) / 3

/-- The coordinate `λ₃₂ = (b - a) / 3`. -/
def Sl3Weight.l32 (w : Sl3Weight) : ℝ := ((w.b : ℝ) - (w.a : ℝ)) / 3

/-- The coordinate `λ₃₃ = -(a + 2b) / 3`. -/
def Sl3Weight.l33 (w : Sl3Weight) : ℝ := -(((w.a + 2 * w.b : ℕ) : ℝ) / 3)

/-- Symmetric (one-row) representation condition `λ₃₂ = λ₃₃`, i.e., `b = 0`. -/
def Sl3Weight.IsSymmetric (w : Sl3Weight) : Prop := w.b = 0

/-- Dual-symmetric (two-row) representation condition `λ₃₁ = λ₃₂`, i.e., `a = 0`. -/
def Sl3Weight.IsDualSymmetric (w : Sl3Weight) : Prop := w.a = 0

@[simp] theorem Sl3Weight.l31_def (w : Sl3Weight) :
    w.l31 = ((2 * w.a + w.b : ℕ) : ℝ) / 3 := by rfl

@[simp] theorem Sl3Weight.l32_def (w : Sl3Weight) :
    w.l32 = ((w.b : ℝ) - (w.a : ℝ)) / 3 := by rfl

@[simp] theorem Sl3Weight.l33_def (w : Sl3Weight) :
    w.l33 = -(((w.a + 2 * w.b : ℕ) : ℝ) / 3) := by rfl

@[simp] theorem Sl3Weight.isSymmetric_iff (w : Sl3Weight) : w.IsSymmetric ↔ w.b = 0 := by rfl

@[simp] theorem Sl3Weight.isDualSymmetric_iff (w : Sl3Weight) :
    w.IsDualSymmetric ↔ w.a = 0 := by rfl

/-- A Gelfand–Tsetlin pattern `Λ = (λ₁₁, λ₂₁, λ₂₂; λ₃₁, λ₃₂, λ₃₃)` for `sl₃` with highest weight
`w`, parametrized by the nonnegative integer offsets `k21 = λ₂₁ - λ₃₂`, `k22 = λ₂₂ - λ₃₃`, and
`k11 = λ₁₁ - λ₂₂`. -/
@[ext]
structure Sl3GTPattern (w : Sl3Weight) where
  /-- Offset `k21 = λ₂₁ - λ₃₂ ∈ {0, ..., a}`. -/
  k21 : ℕ
  /-- Offset `k22 = λ₂₂ - λ₃₃ ∈ {0, ..., b}`. -/
  k22 : ℕ
  /-- Offset `k11 = λ₁₁ - λ₂₂ ∈ {0, ..., λ₂₁ - λ₂₂}`. -/
  k11 : ℕ
  /-- Interlacing bound `λ₂₁ ≤ λ₃₁`. -/
  hk21 : k21 ≤ w.a
  /-- Interlacing bound `λ₂₂ ≤ λ₃₂`. -/
  hk22 : k22 ≤ w.b
  /-- Interlacing bound `λ₁₁ ≤ λ₂₁`. -/
  hk11 : k11 ≤ k21 + (w.b - k22)
  deriving DecidableEq

/-- Integer difference `λ₂₁ - λ₂₂ = k21 + (b - k22)`. -/
@[expose] def Sl3GTPattern.d21_22 {w : Sl3Weight} (Λ : Sl3GTPattern w) : ℕ :=
  Λ.k21 + (w.b - Λ.k22)

/-- Integer difference `λ₂₁ - λ₁₁`. -/
@[expose] def Sl3GTPattern.d21_11 {w : Sl3Weight} (Λ : Sl3GTPattern w) : ℕ :=
  Λ.d21_22 - Λ.k11

/-- Integer difference `λ₃₁ - λ₂₁`. -/
@[expose] def Sl3GTPattern.d31_21 {w : Sl3Weight} (Λ : Sl3GTPattern w) : ℕ :=
  w.a - Λ.k21

/-- Integer difference `λ₃₂ - λ₂₂`. -/
@[expose] def Sl3GTPattern.d32_22 {w : Sl3Weight} (Λ : Sl3GTPattern w) : ℕ :=
  w.b - Λ.k22

/-- The coordinate `λ₂₁ = λ₃₂ + k21`. -/
def Sl3GTPattern.l21 {w : Sl3Weight} (Λ : Sl3GTPattern w) : ℝ := w.l32 + (Λ.k21 : ℝ)

/-- The coordinate `λ₂₂ = λ₃₃ + k22`. -/
def Sl3GTPattern.l22 {w : Sl3Weight} (Λ : Sl3GTPattern w) : ℝ := w.l33 + (Λ.k22 : ℝ)

/-- The coordinate `λ₁₁ = λ₂₂ + k11`. -/
def Sl3GTPattern.l11 {w : Sl3Weight} (Λ : Sl3GTPattern w) : ℝ := Λ.l22 + (Λ.k11 : ℝ)

@[simp] theorem Sl3GTPattern.l21_def {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.l21 = w.l32 + (Λ.k21 : ℝ) := by rfl

@[simp] theorem Sl3GTPattern.l22_def {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.l22 = w.l33 + (Λ.k22 : ℝ) := by rfl

@[simp] theorem Sl3GTPattern.l11_def {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.l11 = Λ.l22 + (Λ.k11 : ℝ) := by rfl

/-- The highest-weight GT pattern `(λ₃₁, λ₃₁, λ₃₂)`. -/
def Sl3GTPattern.highest (w : Sl3Weight) : Sl3GTPattern w :=
  ⟨w.a, w.b, w.a, le_rfl, le_rfl, by omega⟩

/-- The GT pattern `(λ₃₂, λ₃₂, λ₃₂)` with `λ₂₁ = λ₂₂`. -/
def Sl3GTPattern.triv (w : Sl3Weight) : Sl3GTPattern w :=
  ⟨0, w.b, 0, Nat.zero_le _, le_rfl, by omega⟩

/-- The GT pattern `(λ₃₁, λ₃₁, λ₃₃)` paired with `highest` under `τ`. -/
def Sl3GTPattern.highestT (w : Sl3Weight) : Sl3GTPattern w :=
  ⟨w.a, 0, w.a + w.b, le_rfl, Nat.zero_le _, by omega⟩

@[simp] theorem Sl3GTPattern.highest_k21 (w : Sl3Weight) : (highest w).k21 = w.a := by rfl
@[simp] theorem Sl3GTPattern.highest_k22 (w : Sl3Weight) : (highest w).k22 = w.b := by rfl
@[simp] theorem Sl3GTPattern.highest_k11 (w : Sl3Weight) : (highest w).k11 = w.a := by rfl

@[simp] theorem Sl3GTPattern.triv_k21 (w : Sl3Weight) : (triv w).k21 = 0 := by rfl
@[simp] theorem Sl3GTPattern.triv_k22 (w : Sl3Weight) : (triv w).k22 = w.b := by rfl
@[simp] theorem Sl3GTPattern.triv_k11 (w : Sl3Weight) : (triv w).k11 = 0 := by rfl

@[simp] theorem Sl3GTPattern.highestT_k21 (w : Sl3Weight) : (highestT w).k21 = w.a := by rfl
@[simp] theorem Sl3GTPattern.highestT_k22 (w : Sl3Weight) : (highestT w).k22 = 0 := by rfl
@[simp] theorem Sl3GTPattern.highestT_k11 (w : Sl3Weight) :
    (highestT w).k11 = w.a + w.b := by rfl

instance Sl3GTPattern.instFintype (w : Sl3Weight) : Fintype (Sl3GTPattern w) :=
  Fintype.ofEquiv
    { p : Fin (w.a + 1) × Fin (w.b + 1) × Fin (w.a + w.b + 1) //
        p.2.2.1 ≤ p.1.1 + (w.b - p.2.1.1) }
    { toFun := fun ⟨⟨i, j, k⟩, hk⟩ =>
        ⟨i.1, j.1, k.1, Nat.lt_succ_iff.mp i.2, Nat.lt_succ_iff.mp j.2, hk⟩
      invFun := fun Λ =>
        ⟨(⟨Λ.k21, Nat.lt_succ_of_le Λ.hk21⟩,
          ⟨Λ.k22, Nat.lt_succ_of_le Λ.hk22⟩,
          ⟨Λ.k11, Nat.lt_succ_of_le (by have := Λ.hk21; have := Λ.hk11; omega)⟩),
         Λ.hk11⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

/-! ### `sl₃` and `U(sl₃)` on Canonical Carriers (Sections 2 & 8) -/

/-- Canonical carrier for the Lie algebra `sl₃(K)`. -/
abbrev Sl3 (K : Type*) [CommRing K] := LieAlgebra.SpecialLinear.sl (Fin 3) K

/-- Canonical carrier for the universal enveloping algebra `U(sl₃(K))`. -/
abbrev Usl3 (K : Type*) [CommRing K] := UniversalEnvelopingAlgebra K (Sl3 K)

/-- The traceless generator `e_{ij} ∈ sl₃(K)` (with `e_{ii} = E_{ii} - (1/3) I₃`, so
`e₁₁ + e₂₂ + e₃₃ = 0` and `[e_{ij}, e_{kl}] = δ_{jk} e_{il} - δ_{il} e_{jk}`). -/
def sl3E (K : Type*) [Field K] [CharZero K] (i j : Fin 3) : Sl3 K :=
  if h : i = j then
    ⟨Matrix.single i i 1 - (3 : K)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) K), by
      change Matrix.trace (Matrix.single i i (1 : K) -
        (3 : K)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) K)) = 0
      rw [Matrix.trace_sub, Matrix.trace_single_eq_same, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul]
      norm_num⟩
  else
    LieAlgebra.SpecialLinear.single i j h 1

theorem sl3E_val (K : Type*) [Field K] [CharZero K] (i j : Fin 3) :
    (sl3E K i j).1 = if i = j then
      Matrix.single i i 1 - (3 : K)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) K)
    else Matrix.single i j 1 := by
  unfold sl3E
  split_ifs with h <;> simp [h]

/-- Image of `e_{ij}` in `U(sl₃(K))`. -/
def uE (K : Type*) [Field K] [CharZero K] (i j : Fin 3) : Usl3 K :=
  UniversalEnvelopingAlgebra.ι K (sl3E K i j)

theorem uE_def (K : Type*) [Field K] [CharZero K] (i j : Fin 3) :
    uE K i j = UniversalEnvelopingAlgebra.ι K (sl3E K i j) := by rfl

/-- Cartan element `H = e₁₁ - e₂₂` in `U(sl₃(K))`. -/
def uH (K : Type*) [Field K] [CharZero K] : Usl3 K := uE K 0 0 - uE K 1 1

/-- Hypercharge `Y = (1/3)(e₁₁ + e₂₂ - 2e₃₃)` in `U(sl₃(K))`. -/
def uY (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  (3 : K)⁻¹ • (uE K 0 0 + uE K 1 1 - (2 : K) • uE K 2 2)

/-- Cartan generator `H₁ = (1/2)(e₁₁ - e₂₂)` (Section 8). -/
def uH1 (K : Type*) [Field K] [CharZero K] : Usl3 K := (2 : K)⁻¹ • (uE K 0 0 - uE K 1 1)

/-- Cartan generator `H₂ = (1/2)(e₂₂ - e₃₃)` (Section 8). -/
def uH2 (K : Type*) [Field K] [CharZero K] : Usl3 K := (2 : K)⁻¹ • (uE K 1 1 - uE K 2 2)

/-- Element `h = (1/2)(e₂₂ - e₃₃)` (Section 8, line 1264). -/
def uh (K : Type*) [Field K] [CharZero K] : Usl3 K := uH2 K

/-- Element `y = (1/6)(2e₁₁ - e₂₂ - e₃₃)` (Section 8, line 1264). -/
def uy (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  (6 : K)⁻¹ • ((2 : K) • uE K 0 0 - uE K 1 1 - uE K 2 2)

/-- Quadratic Casimir `C₂ = ∑_{i,j} e_{ij} e_{ji}` (eq. `CEsl3`). -/
def uC2 (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  ∑ i : Fin 3, ∑ j : Fin 3, uE K i j * uE K j i

/-- Cubic Casimir `C₃ = ∑_{i,j,k} e_{ij} e_{jk} e_{ki}` (eq. `CEsl3`). -/
def uC3 (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, uE K i j * uE K j k * uE K k i

/-- The `sl₂` Casimir `J = ((e₁₁ - e₂₂)² + 2(e₁₁ - e₂₂))/4 + e₂₁ e₁₂` (eq. `eq:J`). -/
def uJ (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  (4 : K)⁻¹ • (uH K ^ 2 + (2 : K) • uH K) + uE K 1 0 * uE K 0 1

/-- The rotated `sl₂` Casimir `J̄ = Ψ_T(J)` (eq. `eq:TJ`). -/
def uJbar (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  (4 : K)⁻¹ • ((uE K 0 0 - uE K 2 2) ^ 2 + (2 : K) • (uE K 0 0 - uE K 2 2)) +
    uE K 2 0 * uE K 0 2

/-- Commutator `K = [J, J̄]` (eq. `Racah-sl3`, line 1248). -/
def uK (K : Type*) [Field K] [CharZero K] : Usl3 K := uJ K * uJbar K - uJbar K * uJ K

theorem uH_def (K : Type*) [Field K] [CharZero K] : uH K = uE K 0 0 - uE K 1 1 := by rfl
theorem uY_def (K : Type*) [Field K] [CharZero K] :
    uY K = (3 : K)⁻¹ • (uE K 0 0 + uE K 1 1 - (2 : K) • uE K 2 2) := by rfl
theorem uH1_def (K : Type*) [Field K] [CharZero K] :
    uH1 K = (2 : K)⁻¹ • (uE K 0 0 - uE K 1 1) := by rfl
theorem uH2_def (K : Type*) [Field K] [CharZero K] :
    uH2 K = (2 : K)⁻¹ • (uE K 1 1 - uE K 2 2) := by rfl
theorem uh_def (K : Type*) [Field K] [CharZero K] : uh K = uH2 K := by rfl
theorem uy_def (K : Type*) [Field K] [CharZero K] :
    uy K = (6 : K)⁻¹ • ((2 : K) • uE K 0 0 - uE K 1 1 - uE K 2 2) := by rfl
theorem uC2_def (K : Type*) [Field K] [CharZero K] :
    uC2 K = ∑ i : Fin 3, ∑ j : Fin 3, uE K i j * uE K j i := by rfl
theorem uC3_def (K : Type*) [Field K] [CharZero K] :
    uC3 K = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, uE K i j * uE K j k * uE K k i := by rfl
theorem uJ_def (K : Type*) [Field K] [CharZero K] :
    uJ K = (4 : K)⁻¹ • (uH K ^ 2 + (2 : K) • uH K) + uE K 1 0 * uE K 0 1 := by rfl
theorem uJbar_def (K : Type*) [Field K] [CharZero K] :
    uJbar K = (4 : K)⁻¹ • ((uE K 0 0 - uE K 2 2) ^ 2 + (2 : K) • (uE K 0 0 - uE K 2 2)) +
      uE K 2 0 * uE K 0 2 := by rfl
theorem uK_def (K : Type*) [Field K] [CharZero K] :
    uK K = uJ K * uJbar K - uJbar K * uJ K := by rfl

/-! ### Explicit Gelfand–Tsetlin Representation Matrices (Section 2, eq. `eq:actGT`) -/

/-- Matrix of `e_{ij}` in the Gelfand–Tsetlin basis `{ξ_Λ}`, with entry `(Λ', Λ)` equal to the
coefficient of `ξ_{Λ'}` in `e_{ij} ξ_Λ` (eq. `eq:actGT`, lines 400–425). -/
def gtMat (w : Sl3Weight) (i j : Fin 3) :
    Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ :=
  Matrix.of fun Λ' Λ =>
    match i, j with
    | 0, 0 => if Λ' = Λ then Λ.l11 else 0
    | 1, 1 => if Λ' = Λ then Λ.l21 + Λ.l22 - Λ.l11 else 0
    | 2, 2 => if Λ' = Λ then -(Λ.l21 + Λ.l22) else 0
    | 0, 1 =>
        if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1 then
          (Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1)
        else 0
    | 1, 0 =>
        if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 + 1 = Λ.k11 then 1 else 0
    | 1, 2 =>
        if Λ'.k21 = Λ.k21 + 1 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 then
          (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)
        else if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 + 1 ∧ Λ'.k11 + 1 = Λ.k11 then
          (w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)
        else 0
    | 2, 1 =>
        if Λ'.k21 + 1 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 then
          (Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) * (Λ.l21 - Λ.l11) / (Λ.l21 - Λ.l22 + 1)
        else if Λ'.k21 = Λ.k21 ∧ Λ'.k22 + 1 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1 then
          (Λ.l11 - Λ.l22 + 1) * (w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33) / (Λ.l21 - Λ.l22 + 1)
        else 0
    | 0, 2 =>
        if Λ'.k21 = Λ.k21 + 1 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1 then
          (Λ.l11 - Λ.l22 + 1) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)
        else if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 + 1 ∧ Λ'.k11 = Λ.k11 then
          -((Λ.l21 - Λ.l11) * (w.l31 - Λ.l22 + 1)) / (Λ.l21 - Λ.l22 + 1)
        else 0
    | 2, 0 =>
        if Λ'.k21 + 1 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 + 1 = Λ.k11 then
          (Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) / (Λ.l21 - Λ.l22 + 1)
        else if Λ'.k21 = Λ.k21 ∧ Λ'.k22 + 1 = Λ.k22 ∧ Λ'.k11 = Λ.k11 then
          -((w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33)) / (Λ.l21 - Λ.l22 + 1)
        else 0

theorem gtMat_def (w : Sl3Weight) (i j : Fin 3) (Λ' Λ : Sl3GTPattern w) :
    gtMat w i j Λ' Λ =
      match i, j with
      | 0, 0 => if Λ' = Λ then Λ.l11 else 0
      | 1, 1 => if Λ' = Λ then Λ.l21 + Λ.l22 - Λ.l11 else 0
      | 2, 2 => if Λ' = Λ then -(Λ.l21 + Λ.l22) else 0
      | 0, 1 =>
          if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1 then
            (Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1)
          else 0
      | 1, 0 =>
          if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 + 1 = Λ.k11 then 1 else 0
      | 1, 2 =>
          if Λ'.k21 = Λ.k21 + 1 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 then
            (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)
          else if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 + 1 ∧ Λ'.k11 + 1 = Λ.k11 then
            (w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)
          else 0
      | 2, 1 =>
          if Λ'.k21 + 1 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 then
            (Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) * (Λ.l21 - Λ.l11) / (Λ.l21 - Λ.l22 + 1)
          else if Λ'.k21 = Λ.k21 ∧ Λ'.k22 + 1 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1 then
            (Λ.l11 - Λ.l22 + 1) * (w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33) / (Λ.l21 - Λ.l22 + 1)
          else 0
      | 0, 2 =>
          if Λ'.k21 = Λ.k21 + 1 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1 then
            (Λ.l11 - Λ.l22 + 1) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)
          else if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 + 1 ∧ Λ'.k11 = Λ.k11 then
            -((Λ.l21 - Λ.l11) * (w.l31 - Λ.l22 + 1)) / (Λ.l21 - Λ.l22 + 1)
          else 0
      | 2, 0 =>
          if Λ'.k21 + 1 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 + 1 = Λ.k11 then
            (Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) / (Λ.l21 - Λ.l22 + 1)
          else if Λ'.k21 = Λ.k21 ∧ Λ'.k22 + 1 = Λ.k22 ∧ Λ'.k11 = Λ.k11 then
            -((w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33)) / (Λ.l21 - Λ.l22 + 1)
          else 0 := by rfl

/-- Squared normalization factor `(N_Λ)²` relating `ξ_Λ` and `ζ_Λ = ξ_Λ / N_Λ` (eq. `eq:zeta`,
lines 457–459). -/
def gtNormSq (w : Sl3Weight) (Λ : Sl3GTPattern w) : ℝ :=
  (((Λ.d21_11.factorial : ℝ) * (Λ.d31_21.factorial : ℝ) *
    ((w.a + Λ.d32_22 + 1).factorial : ℝ) * (w.a.factorial : ℝ) * (w.b.factorial : ℝ) *
    (Λ.k22.factorial : ℝ) * ((w.a + w.b + 1).factorial : ℝ) *
    (Λ.k21.factorial : ℝ) * ((Λ.k21 + w.b + 1).factorial : ℝ)) /
    (((Λ.d21_22 + 1 : ℕ) : ℝ) * (Λ.k11.factorial : ℝ) * (Λ.d32_22.factorial : ℝ)))

theorem gtNormSq_def (w : Sl3Weight) (Λ : Sl3GTPattern w) :
    gtNormSq w Λ =
      (((Λ.d21_11.factorial : ℝ) * (Λ.d31_21.factorial : ℝ) *
        ((w.a + Λ.d32_22 + 1).factorial : ℝ) * (w.a.factorial : ℝ) * (w.b.factorial : ℝ) *
        (Λ.k22.factorial : ℝ) * ((w.a + w.b + 1).factorial : ℝ) *
        (Λ.k21.factorial : ℝ) * ((Λ.k21 + w.b + 1).factorial : ℝ)) /
        (((Λ.d21_22 + 1 : ℕ) : ℝ) * (Λ.k11.factorial : ℝ) * (Λ.d32_22.factorial : ℝ))) := by rfl

/-! ### `SO(3)` Rotations and Inner Automorphisms (Section 3) -/

/-- Canonical carrier for the rotation group `SO(3)`. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Underlying `3 × 3` matrix of the `z`-axis rotation `R^z_φ` (line 526). -/
def rotZMat (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos φ, Real.sin φ, 0;
     -Real.sin φ, Real.cos φ, 0;
     0, 0, 1]

/-- Underlying `3 × 3` matrix of the `y`-axis rotation `R^y_θ` (line 531). -/
def rotYMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, 0, -Real.sin θ;
     0, 1, 0;
     Real.sin θ, 0, Real.cos θ]

/-- Underlying `3 × 3` matrix of the rotation `T` (line 546). -/
def rotTMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, 0, 1;
     0, -1, 0]

theorem rotZMat_def (φ : ℝ) :
    rotZMat φ = !![Real.cos φ, Real.sin φ, 0; -Real.sin φ, Real.cos φ, 0; 0, 0, 1] := by rfl

theorem rotYMat_def (θ : ℝ) :
    rotYMat θ = !![Real.cos θ, 0, -Real.sin θ; 0, 1, 0; Real.sin θ, 0, Real.cos θ] := by rfl

theorem rotTMat_def :
    rotTMat = !![1, 0, 0; 0, 0, 1; 0, -1, 0] := by rfl

theorem rotZMat_mem_SO3 (φ : ℝ) : rotZMat φ ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq φ]
  · simp [rotZMat, Matrix.det_fin_three]
    linarith [Real.sin_sq_add_cos_sq φ]

theorem rotYMat_mem_SO3 (θ : ℝ) : rotYMat θ ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotYMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]
  · simp [rotYMat, Matrix.det_fin_three]
    linarith [Real.sin_sq_add_cos_sq θ]

theorem rotTMat_mem_SO3 : rotTMat ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rotTMat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [rotTMat, Matrix.det_fin_three]

/-- Rotation `R^z_φ ∈ SO(3)`. -/
def rotZ (φ : ℝ) : SO3 := ⟨rotZMat φ, rotZMat_mem_SO3 φ⟩

/-- Rotation `R^y_θ ∈ SO(3)`. -/
def rotY (θ : ℝ) : SO3 := ⟨rotYMat θ, rotYMat_mem_SO3 θ⟩

/-- Rotation `T ∈ SO(3)`. -/
def rotT : SO3 := ⟨rotTMat, rotTMat_mem_SO3⟩

/-- Euler-angle decomposition `S = R^z_χ R^y_θ R^z_φ` (eq. `eq:S`). -/
def eulerRot (χ θ φ : ℝ) : SO3 := rotZ χ * rotY θ * rotZ φ

@[simp] theorem rotZ_val (φ : ℝ) : (rotZ φ).1 = rotZMat φ := by rfl
@[simp] theorem rotY_val (θ : ℝ) : (rotY θ).1 = rotYMat θ := by rfl
@[simp] theorem rotT_val : rotT.1 = rotTMat := by rfl
theorem eulerRot_def (χ θ φ : ℝ) : eulerRot χ θ φ = rotZ χ * rotY θ * rotZ φ := by rfl

/-- The action of `Ψ_R` on `gtMat w i j` via `Ψ_R(e_{ij}) = ∑_{k,l} R_{ki} R_{lj} e_{kl}`
(eq. 482). -/
def psiGtMat (w : Sl3Weight) (R : SO3) (i j : Fin 3) :
    Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ :=
  ∑ k : Fin 3, ∑ l : Fin 3, (R.1 k i * R.1 l j) • gtMat w k l

theorem psiGtMat_def (w : Sl3Weight) (R : SO3) (i j : Fin 3) :
    psiGtMat w R i j = ∑ k : Fin 3, ∑ l : Fin 3, (R.1 k i * R.1 l j) • gtMat w k l := by rfl

/-- Intertwining property `M · Ψ_R(e_{ij}) = e_{ij} · M` (eq. `eq:fond1`, line 489). -/
def IsChangeOfBasis (w : Sl3Weight) (R : SO3)
    (M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) : Prop :=
  ∀ i j : Fin 3, M * psiGtMat w R i j = gtMat w i j * M

/-- Weighted orthogonality `∑_{Λ'} N_{Λ'}² M_{Λ',Λ} M_{Λ',Λ''} = N_Λ² δ_{Λ,Λ''}` (eq. `eq:ortho`,
line 505). -/
def IsWeightedOrthogonal (w : Sl3Weight)
    (M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) : Prop :=
  ∀ Λ Λ'' : Sl3GTPattern w,
    ∑ Λ' : Sl3GTPattern w, gtNormSq w Λ' * M Λ' Λ * M Λ' Λ'' =
      if Λ = Λ'' then gtNormSq w Λ else 0

theorem isChangeOfBasis_iff (w : Sl3Weight) (R : SO3)
    (M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) :
    IsChangeOfBasis w R M ↔ ∀ i j : Fin 3, M * psiGtMat w R i j = gtMat w i j * M := by rfl

theorem isWeightedOrthogonal_iff (w : Sl3Weight)
    (M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) :
    IsWeightedOrthogonal w M ↔
      ∀ Λ Λ'' : Sl3GTPattern w,
        ∑ Λ' : Sl3GTPattern w, gtNormSq w Λ' * M Λ' Λ * M Λ' Λ'' =
          if Λ = Λ'' then gtNormSq w Λ else 0 := by rfl

/-! ### Krawtchouk and Racah Polynomials & Elementary Change-of-Basis Matrices -/

/-- Univariate Krawtchouk polynomial `K_n(x; p, N) = ₂F₁(-n, -x; -N; 1/p)` with the convention
`K_n(x; p, N) = 0` outside `0 ≤ n, x ≤ N` (lines 606–610). -/
def krawtchouk (n x : ℤ) (p : ℝ) (N : ℕ) : ℝ :=
  if 0 ≤ n ∧ n ≤ N ∧ 0 ≤ x ∧ x ≤ N then
    Hypergeometric.terminatingGeneralized n.toNat ![-(n : ℝ), -(x : ℝ)] ![-(N : ℝ)] (1 / p)
  else 0

theorem krawtchouk_def (n x : ℤ) (p : ℝ) (N : ℕ) :
    krawtchouk n x p N =
      if 0 ≤ n ∧ n ≤ N ∧ 0 ≤ x ∧ x ≤ N then
        Hypergeometric.terminatingGeneralized n.toNat ![-(n : ℝ), -(x : ℝ)] ![-(N : ℝ)] (1 / p)
      else 0 := by rfl

/-- Univariate Racah polynomial `R̃_n(x; α, β, γ, δ) = R_n(x(x + γ + δ + 1); α, β, γ, δ)` built
from `Hypergeometric.racahPolynomial`, with the truncation convention `0` outside
`0 ≤ n, x ≤ min(-α - 1, -β - δ - 1, -γ - 1)` (lines 710–716). -/
def racahTilde (n x : ℤ) (α β γ δ : ℝ) : ℝ :=
  if 0 ≤ n ∧ 0 ≤ x ∧
      (n : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1) ∧
      (x : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1) then
    (Hypergeometric.racahPolynomial n.toNat α β γ δ).eval
      ((x : ℝ) * ((x : ℝ) + γ + δ + 1))
  else 0

theorem racahTilde_def (n x : ℤ) (α β γ δ : ℝ) :
    racahTilde n x α β γ δ =
      if 0 ≤ n ∧ 0 ≤ x ∧
          (n : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1) ∧
          (x : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1) then
        (Hypergeometric.racahPolynomial n.toNat α β γ δ).eval
          ((x : ℝ) * ((x : ℝ) + γ + δ + 1))
      else 0 := by rfl

/-- Pole-free trigonometric-binomial matrix `ρ_φ` associated to `R^z_φ` (coinciding with the
Krawtchouk formula `eq:rho` whenever `sin φ ≠ 0` and `cos φ ≠ 0`, and with `1` at `φ = 0`). -/
def rhoMat (w : Sl3Weight) (φ : ℝ) : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ :=
  Matrix.of fun Λ' Λ =>
    if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 then
      let N := Λ.d21_22
      let n := Λ.k11
      let x := Λ'.k11
      ((x.factorial : ℝ) / (n.factorial : ℝ)) *
        ∑ j ∈ Finset.Icc (x + n - N) (min n x),
          ((n.choose j : ℝ) * ((N - n).choose (x - j) : ℝ) * (-1 : ℝ) ^ (x - j) *
            Real.cos φ ^ (N + 2 * j - n - x) * Real.sin φ ^ (n + x - 2 * j))
    else 0

theorem rhoMat_def (w : Sl3Weight) (φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    rhoMat w φ Λ' Λ =
      if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 then
        let N := Λ.d21_22
        let n := Λ.k11
        let x := Λ'.k11
        ((x.factorial : ℝ) / (n.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (x + n - N) (min n x),
            ((n.choose j : ℝ) * ((N - n).choose (x - j) : ℝ) * (-1 : ℝ) ^ (x - j) *
              Real.cos φ ^ (N + 2 * j - n - x) * Real.sin φ ^ (n + x - 2 * j))
      else 0 := by rfl

/-- The normalization factor `t(x, y, z)` in `eq:tbis` (lines 758–762), evaluated on integer
offsets `kx = x - λ₃₂`, `kz = z - λ₃₃`, `ky = y - z` of a GT pattern `(y, x, z)`. -/
def tFactor (w : Sl3Weight) (kx kz ky : ℕ) : ℝ :=
  (((kx + (w.b - kz) + 1 : ℕ) : ℝ) *
    (w.a.factorial : ℝ) * ((w.a + w.b + 1).factorial : ℝ) *
    ((w.a + w.b - (kz + ky)).factorial : ℝ) * ((w.b - kz).factorial : ℝ) * (ky.factorial : ℝ)) /
    ((kx.factorial : ℝ) * ((kx + w.b + 1).factorial : ℝ) *
      ((kx + (w.b - kz) - ky).factorial : ℝ) * ((w.a + (w.b - kz) + 1).factorial : ℝ) *
      ((w.a - kx).factorial : ℝ) * (kz.factorial : ℝ))

theorem tFactor_def (w : Sl3Weight) (kx kz ky : ℕ) :
    tFactor w kx kz ky =
      (((kx + (w.b - kz) + 1 : ℕ) : ℝ) *
        (w.a.factorial : ℝ) * ((w.a + w.b + 1).factorial : ℝ) *
        ((w.a + w.b - (kz + ky)).factorial : ℝ) * ((w.b - kz).factorial : ℝ) * (ky.factorial : ℝ)) /
        ((kx.factorial : ℝ) * ((kx + w.b + 1).factorial : ℝ) *
          ((kx + (w.b - kz) - ky).factorial : ℝ) * ((w.a + (w.b - kz) + 1).factorial : ℝ) *
          ((w.a - kx).factorial : ℝ) * (kz.factorial : ℝ)) := by rfl

/-- Explicit matrix `τ` associated to the rotation `T` (Proposition `eq:tau`, lines 750–762). -/
def tauMat (w : Sl3Weight) : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ :=
  Matrix.of fun Λ' Λ =>
    if Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 ∧
        Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a then
      tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
        (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) *
        racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ)
          (w.l32 - w.l31 - 1) (Λ.l21 + Λ.l22 + w.l33 - 1)
          (Λ.l11 - w.l31 - 1) (-(Λ.l21 + Λ.l22) - w.l31 - 1)
    else 0

theorem tauMat_def (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) :
    tauMat w Λ' Λ =
      if Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 ∧
          Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a then
        tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
          (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) *
          racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ)
            (w.l32 - w.l31 - 1) (Λ.l21 + Λ.l22 + w.l33 - 1)
            (Λ.l11 - w.l31 - 1) (-(Λ.l21 + Λ.l22) - w.l31 - 1)
      else 0 := by rfl

/-- Explicit weighted-transpose inverse `τ⁻¹` of `τ` (eq. 1000). -/
def tauInvMat (w : Sl3Weight) : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ :=
  Matrix.of fun Λ Λ' => (gtNormSq w Λ' / gtNormSq w Λ) * tauMat w Λ' Λ

theorem tauInvMat_def (w : Sl3Weight) (Λ Λ' : Sl3GTPattern w) :
    tauInvMat w Λ Λ' = (gtNormSq w Λ' / gtNormSq w Λ) * tauMat w Λ' Λ := by rfl

/-- General `SO(3)` change-of-basis matrix `σ = ρ_φ τ⁻¹ ρ_θ τ ρ_χ` for
`S = R^z_χ R^y_θ R^z_φ` (line 556, eq. `eq:int1`). -/
def sigmaMat (w : Sl3Weight) (χ θ φ : ℝ) : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ :=
  rhoMat w φ * tauInvMat w * rhoMat w θ * tauMat w * rhoMat w χ

theorem sigmaMat_def (w : Sl3Weight) (χ θ φ : ℝ) :
    sigmaMat w χ θ φ = rhoMat w φ * tauInvMat w * rhoMat w θ * tauMat w * rhoMat w χ := by rfl

end
end

end Papers.arxiv_2308_12809
