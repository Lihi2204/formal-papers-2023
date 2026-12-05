module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarmo Hietarinta, Paul Martin, Eric C.
   Rowell, "Solutions to the constant Yang-Baxter equation: additive charge conservation in
   three dimensions", arXiv:2310.03816, https://arxiv.org/abs/2310.03816, DOI:
   https://doi.org/10.1098/rspa.2023.0810. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03816.Basic
public import Papers.arxiv_2310_03816.Equations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Case 5 Classification (`x₂ x₃ ≠ 0`, `x₁ = x₄ = 0`)

Complete formalization of Section 3.5 (`maincleanYB3.tex`, lines 1112–1351) and the Case 5 rows
of Table 1 (`maincleanYB3.tex`, lines 1455–1485) of Hietarinta–Martin–Rowell (*Solutions to the
constant Yang-Baxter equation: additive charge conservation in three dimensions*,
`arXiv:2310.03816`) over an arbitrary field `K`:

1. **`2 × 2` Charge-Block Classification & `<LR, 02>` Orbit Reduction**:
   `Block2Class` (`alpha`, `beta`, `gamma`, `delta`), structural equations for `block12` and
   `block23` on invertible ACC Yang–Baxter solutions (`block12_class_spec`, `block23_class_spec`),
   and reduction under `{1, accSymL, accSymZ, accSymL * accSymZ}` to the seven canonical block
   pairs (`case5_block_orbit_reduction`).
2. **Subcases 5.1–5.7 (Soundness, Invertibility, Characteristic Polynomials, Completeness)**:
   - `5.1 (α, α')`: `no_sol_case51`.
   - `5.2 (α, β')`: `case521Params` / `case521Matrix` (`eq:V.2.1`) and
     `case522Params` / `case522Matrix` (`(5.2.2)`), with `case52_complete`.
   - `5.3 (α, δ')`: `case53Params` / `case53Matrix`, general `(α, δ')` parameterization
     `case53GenParams` / `case53GenMatrix`, `case53_complete`, and explicit subsumption
     (`case53_subsumed`, `case53Matrix_one_eq_case521Matrix`,
     `case53Matrix_neg_one_eq_case522Matrix`).
   - `5.4 (β, β')`: `case54aParams` / `case54aMatrix` (`(5.4.a)`) and
     `case54bParams` / `case54bMatrix` (`(5.4.b)`), with `case54_complete`.
   - `5.5 (β, γ')`: `case5511Params` / `case5511Matrix` (`(5.5.1.1)`, with repaired characteristic
     polynomial `(X - 1)^6 * (X + C ω)^3`, correcting the eigenvalue sign `-ω` vs `ω` at
     `maincleanYB3.tex:1302, 1465`), `case5512Params` / `case5512Matrix` (`eq:V.5.1.2`),
     `case55_a13_d13_dichotomy`, `case551_complete`, and `02`-symmetry reduction
     `case552_rev02_reduces_to_551`.
   - `5.6 (β, δ')`: `no_sol_case56`.
   - `5.7 (δ, δ')`: `case57Params` / `case57Matrix` (`(Case5.7)`) and `case57_complete`.
3. **Full Case 5 Classification**: `case5_complete` on canonical `9 × 9` matrices.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_03816

open Polynomial

section BlockAndGaugeHelpers
variable {K : Type*}

/-- Determinant of `block13 p` when `x₁ = x₄ = 0`. -/
theorem det_block13_of_x1_x4_zero [CommRing K] {p : AccParams K}
    (hx1 : p.x1 = 0) (hx4 : p.x4 = 0) :
    (block13 p).det = p.a2 * (p.a13 * p.d13 - p.b13 * p.c13) := by
  rw [block13_def, hx1, hx4, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Characteristic polynomial of the `2 × 2` block `block12 p`. -/
theorem charpoly_block12 [CommRing K] (p : AccParams K) :
    (block12 p).charpoly = (X - C p.a12) * (X - C p.d12) - C (p.b12 * p.c12) := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.scalar_apply, block12_def, Matrix.det_fin_two]
  simp [Matrix.diagonal]

/-- Characteristic polynomial of the `2 × 2` block `block23 p`. -/
theorem charpoly_block23 [CommRing K] (p : AccParams K) :
    (block23 p).charpoly = (X - C p.a23) * (X - C p.d23) - C (p.b23 * p.c23) := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.scalar_apply, block23_def, Matrix.det_fin_two]
  simp [Matrix.diagonal]

/-- Characteristic polynomial of `block13 p` when `x₁ = x₄ = 0`. -/
theorem charpoly_block13_of_x1_x4_zero [CommRing K] {p : AccParams K}
    (hx1 : p.x1 = 0) (hx4 : p.x4 = 0) :
    (block13 p).charpoly =
      (X - C p.a2) * ((X - C p.a13) * (X - C p.d13) - C (p.b13 * p.c13)) := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.scalar_apply, block13_def, hx1, hx4,
    Matrix.det_fin_three]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [Matrix.diagonal, h01, h02, h10, h12, h20, h21]; ring

private def gaugeDiag2 [CommRing K] (u : Kˣ) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  Matrix.diagonal fun a ↦ (↑(u ^ (a.1 : ℕ)) : K)
private def gaugeDiag3 [CommRing K] (u : Kˣ) :
    Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K :=
  Matrix.diagonal fun x ↦ (↑(u ^ (2 * (x.1 : ℕ) + (x.2.1 : ℕ))) : K)
private lemma gaugeDiag2_mul_inv [CommRing K] (u : Kˣ) :
    gaugeDiag2 u * gaugeDiag2 u⁻¹ = 1 := by
  rw [gaugeDiag2, gaugeDiag2, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin 3 × Fin 3) (α := K) using 2
  ext a; rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
private lemma gaugeDiag3_mul_inv [CommRing K] (u : Kˣ) :
    gaugeDiag3 u * gaugeDiag3 u⁻¹ = 1 := by
  rw [gaugeDiag3, gaugeDiag3, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin 3 × Fin 3 × Fin 3) (α := K) using 2
  ext x; rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]

private def gaugeConj [CommRing K] (u : Kˣ)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  gaugeDiag2 u * M * gaugeDiag2 u⁻¹
private lemma gaugeConj_apply [CommRing K] (u : Kˣ)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (i j k l : Fin 3) :
    gaugeConj u M (i, j) (k, l) =
      (↑(u ^ (i : ℕ)) : K) * M (i, j) (k, l) * (↑(u⁻¹ ^ (k : ℕ)) : K) := by
  simp [gaugeConj, gaugeDiag2, Matrix.diagonal_mul, Matrix.mul_diagonal]
private lemma isACC_gaugeConj [CommRing K] (u : Kˣ)
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K} (hM : IsACC M) :
    IsACC (gaugeConj u M) := by
  rw [isACC_iff] at hM ⊢
  intro i j k l hne; rw [gaugeConj_apply, hM i j k l hne, mul_zero, zero_mul]
private lemma gaugeConj_charpoly [CommRing K] (u : Kˣ)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    (gaugeConj u M).charpoly = M.charpoly := by
  rw [gaugeConj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    show gaugeDiag2 u⁻¹ * gaugeDiag2 u = 1 from by simpa using gaugeDiag2_mul_inv u⁻¹,
    Matrix.one_mul]
private lemma gaugeConj_isUnit_iff [CommRing K] (u : Kˣ)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsUnit (gaugeConj u M) ↔ IsUnit M := by
  have hu : IsUnit (gaugeDiag2 u) :=
    ⟨⟨gaugeDiag2 u, gaugeDiag2 u⁻¹, gaugeDiag2_mul_inv u, by simpa using gaugeDiag2_mul_inv u⁻¹⟩,
      rfl⟩
  have hui : IsUnit (gaugeDiag2 u⁻¹) :=
    ⟨⟨gaugeDiag2 u⁻¹, gaugeDiag2 u, by simpa using gaugeDiag2_mul_inv u⁻¹, gaugeDiag2_mul_inv u⟩,
      rfl⟩
  simp only [gaugeConj, IsUnit.mul_iff, hu, hui, true_and, and_true]

private lemma unit_pow_mul_inv_pow {G : Type*} [CommGroup G] (u : G) {a b c d : ℕ}
    (h : a + d = c + b) : u ^ a * u⁻¹ ^ b = u ^ c * u⁻¹ ^ d := by
  have hb : u ^ b * u⁻¹ ^ b = 1 := by rw [← mul_pow, mul_inv_cancel, one_pow]
  have hd : u ^ d * u⁻¹ ^ d = 1 := by rw [← mul_pow, mul_inv_cancel, one_pow]
  have hpow : u ^ a * u ^ d = u ^ c * u ^ b := by rw [← pow_add, ← pow_add, h]
  calc u ^ a * u⁻¹ ^ b
      = u ^ a * u ^ d * u⁻¹ ^ d * u⁻¹ ^ b := by rw [mul_assoc (u ^ a), hd, mul_one]
    _ = u ^ c * u ^ b * u⁻¹ ^ d * u⁻¹ ^ b := by rw [hpow]
    _ = u ^ c * u⁻¹ ^ d * (u ^ b * u⁻¹ ^ b) := by
        rw [mul_right_comm (u ^ c) (u ^ b) (u⁻¹ ^ d), mul_assoc (u ^ c * u⁻¹ ^ d) (u ^ b) (u⁻¹ ^ b)]
    _ = u ^ c * u⁻¹ ^ d := by rw [hb, mul_one]

private lemma R1_gaugeConj [CommRing K] (u : Kˣ)
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K} (hM : IsACC M) :
    R1 (gaugeConj u M) = gaugeDiag3 u * R1 M * gaugeDiag3 u⁻¹ := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  simp only [gaugeDiag3, Matrix.diagonal_mul, Matrix.mul_diagonal, R1_apply, gaugeConj_apply]
  by_cases h3 : i₃ = j₃
  · subst h3; simp only [ite_true]
    by_cases hc : (i₁ : ℕ) + i₂ = j₁ + j₂
    · have hp :
        (↑(u ^ (i₁ : ℕ)) : K) * (↑(u⁻¹ ^ (j₁ : ℕ)) : K) =
          (↑(u ^ (2 * (i₁ : ℕ) + (i₂ : ℕ))) : K) * (↑(u⁻¹ ^ (2 * (j₁ : ℕ) + (j₂ : ℕ))) : K) := by
        rw [← Units.val_mul, ← Units.val_mul]
        exact congrArg Units.val (unit_pow_mul_inv_pow u (by omega))
      linear_combination M (i₁, i₂) (j₁, j₂) * hp
    · rw [(isACC_iff M).mp hM i₁ i₂ j₁ j₂ hc]; ring
  · simp [h3]

private lemma R2_gaugeConj [CommRing K] (u : Kˣ)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    R2 (gaugeConj u M) = gaugeDiag3 u * R2 M * gaugeDiag3 u⁻¹ := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  simp only [gaugeDiag3, Matrix.diagonal_mul, Matrix.mul_diagonal, R2_apply, gaugeConj_apply]
  by_cases h1 : i₁ = j₁
  · subst h1; simp only [ite_true]
    have hp :
        (↑(u ^ (i₂ : ℕ)) : K) * (↑(u⁻¹ ^ (j₂ : ℕ)) : K) =
          (↑(u ^ (2 * (i₁ : ℕ) + (i₂ : ℕ))) : K) * (↑(u⁻¹ ^ (2 * (i₁ : ℕ) + (j₂ : ℕ))) : K) := by
      rw [← Units.val_mul, ← Units.val_mul]
      exact congrArg Units.val (unit_pow_mul_inv_pow u (by omega))
    linear_combination M (i₂, i₃) (j₂, j₃) * hp
  · simp [h1]

private lemma gaugeDiag3_conj_mul [CommRing K] (u : Kˣ)
    (A B : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K) :
    (gaugeDiag3 u * A * gaugeDiag3 u⁻¹) * (gaugeDiag3 u * B * gaugeDiag3 u⁻¹) =
      gaugeDiag3 u * (A * B) * gaugeDiag3 u⁻¹ := by
  have hinv : gaugeDiag3 u⁻¹ * gaugeDiag3 u = 1 := by simpa using gaugeDiag3_mul_inv u⁻¹
  calc (gaugeDiag3 u * A * gaugeDiag3 u⁻¹) * (gaugeDiag3 u * B * gaugeDiag3 u⁻¹)
      = gaugeDiag3 u * (A * ((gaugeDiag3 u⁻¹ * gaugeDiag3 u) * (B * gaugeDiag3 u⁻¹))) := by
        simp only [Matrix.mul_assoc]
    _ = gaugeDiag3 u * (A * B) * gaugeDiag3 u⁻¹ := by
        rw [hinv, Matrix.one_mul]; simp only [Matrix.mul_assoc]

private lemma braidAnomaly_gaugeConj_eq_zero_iff [CommRing K] (u : Kˣ)
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K} (hM : IsACC M) :
    braidAnomaly (gaugeConj u M) = 0 ↔ braidAnomaly M = 0 := by
  have hinv : gaugeDiag3 u⁻¹ * gaugeDiag3 u = 1 := by simpa using gaugeDiag3_mul_inv u⁻¹
  have hba : braidAnomaly (gaugeConj u M) = gaugeDiag3 u * braidAnomaly M * gaugeDiag3 u⁻¹ := by
    rw [braidAnomaly_def, R1_gaugeConj u hM, R2_gaugeConj u M, gaugeDiag3_conj_mul,
      gaugeDiag3_conj_mul, gaugeDiag3_conj_mul, gaugeDiag3_conj_mul, braidAnomaly_def]
    simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hba]; constructor
  · intro h
    have h0 := congrArg (fun Y ↦ gaugeDiag3 u⁻¹ * Y * gaugeDiag3 u) h
    simp only [Matrix.zero_mul, Matrix.mul_zero] at h0
    calc braidAnomaly M
        = (gaugeDiag3 u⁻¹ * gaugeDiag3 u) * braidAnomaly M *
            (gaugeDiag3 u⁻¹ * gaugeDiag3 u) := by rw [hinv, Matrix.one_mul, Matrix.mul_one]
      _ = gaugeDiag3 u⁻¹ * (gaugeDiag3 u * braidAnomaly M * gaugeDiag3 u⁻¹) * gaugeDiag3 u := by
          simp only [Matrix.mul_assoc]
      _ = 0 := h0
  · intro h; rw [h]; simp

private def gaugeParams [CommRing K] (u : Kˣ) (p : AccParams K) : AccParams K :=
  ⟨p.a1, p.a12, (↑u⁻¹ : K) * p.b12, (u : K) * p.c12, p.d12,
   p.a13, (↑u⁻¹ : K) * p.x1, (↑u⁻¹ : K) ^ 2 * p.b13, (u : K) * p.x2, p.a2, (↑u⁻¹ : K) * p.x3,
   (u : K) ^ 2 * p.c13, (u : K) * p.x4, p.d13,
   p.a23, (↑u⁻¹ : K) * p.b23, (u : K) * p.c23, p.d23, p.a3⟩

private lemma toMatrix_gaugeParams [CommRing K] (u : Kˣ) (p : AccParams K) :
    (gaugeParams u p).toMatrix = gaugeConj u p.toMatrix := by
  have hu1 : (u : K) * (↑u⁻¹ : K) = 1 := Units.mul_inv u
  rw [← AccParams.toMatrix_ofMatrix (isACC_gaugeConj u (isACC_toMatrix p))]; congr 1
  apply AccParams.ext <;>
    simp only [gaugeParams, AccParams.ofMatrix_a1, AccParams.ofMatrix_a12,
      AccParams.ofMatrix_b12, AccParams.ofMatrix_c12, AccParams.ofMatrix_d12,
      AccParams.ofMatrix_a13, AccParams.ofMatrix_x1, AccParams.ofMatrix_b13,
      AccParams.ofMatrix_x2, AccParams.ofMatrix_a2, AccParams.ofMatrix_x3,
      AccParams.ofMatrix_c13, AccParams.ofMatrix_x4, AccParams.ofMatrix_d13,
      AccParams.ofMatrix_a23, AccParams.ofMatrix_b23, AccParams.ofMatrix_c23,
      AccParams.ofMatrix_d23, AccParams.ofMatrix_a3, gaugeConj_apply,
      AccParams.toMatrix_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, pow_one, Units.val_one, Units.val_pow_eq_pow_val]
  all_goals
    first
    | ring1
    | linear_combination -p.a12 * hu1
    | linear_combination -p.d12 * hu1
    | linear_combination -p.a13 * hu1
    | linear_combination -p.a2 * hu1
    | linear_combination -p.a23 * hu1
    | linear_combination -p.d13 * ((u : K) * (↑u⁻¹ : K) + 1) * hu1
    | linear_combination -p.d23 * ((u : K) * (↑u⁻¹ : K) + 1) * hu1
    | linear_combination -p.a3 * ((u : K) * (↑u⁻¹ : K) + 1) * hu1
    | linear_combination -p.x3 * (↑u⁻¹ : K) * hu1
    | linear_combination -p.b23 * (↑u⁻¹ : K) * hu1
    | linear_combination -p.x4 * (u : K) * hu1
    | linear_combination -p.c23 * (u : K) * hu1

/-- Composition of two `scaleParams` operations multiplies their scalars. -/
theorem scaleParams_scaleParams [Semigroup K] (c₁ c₂ : K) (p : AccParams K) :
    scaleParams c₁ (scaleParams c₂ p) = scaleParams (c₁ * c₂) p := by
  rw [scaleParams_def, scaleParams_def, scaleParams_def]; simp [mul_assoc]

/-- `02`-symmetry commutes with `scaleParams`. -/
theorem symParams_accSymZ_scaleParams [Semiring K] (c : K) (p : AccParams K) :
    symParams accSymZ (scaleParams c p) = scaleParams c (symParams accSymZ p) := by
  rw [symParams_accSymZ, symParams_accSymZ, scaleParams_def, rev02Params_def, rev02Params_def,
    scaleParams_def]

/-- `symParams g` preserves `Eqs109` for every `g : accSymGroup`. -/
theorem eqs109_symParams_iff [CommRing K] (g : accSymGroup) (p : AccParams K) :
    Eqs109 (symParams g p) ↔ Eqs109 p := by
  rw [← braidAnomaly_eq_zero_iff_eqs109, ← braidAnomaly_eq_zero_iff_eqs109,
    braidAnomaly_symParams_eq_zero_iff]

/-- Scaling by any `c : K` preserves `Eqs109`. -/
theorem eqs109_scaleParams [CommRing K] (c : K) {p : AccParams K} (hp : Eqs109 p) :
    Eqs109 (scaleParams c p) := by
  rw [← braidAnomaly_eq_zero_iff_eqs109] at hp ⊢
  rw [toMatrix_scaleParams, braidAnomaly_scaleMatrix, hp, smul_zero]

/-- Nonzero scaling preserves invertibility of `AccParams.toMatrix`. -/
theorem isUnit_scaleParams [Field K] {c : K} (hc : c ≠ 0) {p : AccParams K}
    (hu : IsUnit p.toMatrix) : IsUnit (scaleParams c p).toMatrix := by
  rw [toMatrix_scaleParams]; exact (isUnit_scaleMatrix (Units.mk0 c hc)).mpr hu

/-- Nonzero scaling preserves `IsCase5`. -/
theorem isCase5_scaleParams [Field K] {c : K} (hc : c ≠ 0) {p : AccParams K}
    (hp : IsCase5 p) : IsCase5 (scaleParams c p) := by
  rw [isCase5_iff] at hp ⊢; simp [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hc]

end BlockAndGaugeHelpers

section Block2ClassificationAndOrbit
variable {K : Type*}

/-- Diagonal-vanishing class of a `2 × 2` charge block:
`alpha` (`a ≠ 0, d ≠ 0`), `beta` (`a ≠ 0, d = 0`), `gamma` (`a = 0, d ≠ 0`),
`delta` (`a = 0, d = 0`). -/
inductive Block2Class : Type
  | alpha | beta | gamma | delta
  deriving DecidableEq, Repr

/-- Involution on `Block2Class` induced by swapping the two diagonal entries (`beta ↔ gamma`). -/
def Block2Class.swapDiag : Block2Class → Block2Class
  | .alpha => .alpha | .beta => .gamma | .gamma => .beta | .delta => .delta

@[simp] theorem Block2Class.swapDiag_alpha : Block2Class.alpha.swapDiag = .alpha := by rfl
@[simp] theorem Block2Class.swapDiag_beta : Block2Class.beta.swapDiag = .gamma := by rfl
@[simp] theorem Block2Class.swapDiag_gamma : Block2Class.gamma.swapDiag = .beta := by rfl
@[simp] theorem Block2Class.swapDiag_delta : Block2Class.delta.swapDiag = .delta := by rfl
@[simp] theorem Block2Class.swapDiag_swapDiag (c : Block2Class) :
    c.swapDiag.swapDiag = c := by cases c <;> rfl

/-- Relational specification of `Block2Class` on a `2 × 2` matrix `B`. -/
def IsBlock2Class [Zero K] (c : Block2Class) (B : Matrix (Fin 2) (Fin 2) K) : Prop :=
  match c with
  | .alpha => B 0 0 ≠ 0 ∧ B 1 1 ≠ 0
  | .beta => B 0 0 ≠ 0 ∧ B 1 1 = 0
  | .gamma => B 0 0 = 0 ∧ B 1 1 ≠ 0
  | .delta => B 0 0 = 0 ∧ B 1 1 = 0

@[simp] theorem isBlock2Class_alpha_iff [Zero K] (B : Matrix (Fin 2) (Fin 2) K) :
    IsBlock2Class .alpha B ↔ B 0 0 ≠ 0 ∧ B 1 1 ≠ 0 := Iff.rfl
@[simp] theorem isBlock2Class_beta_iff [Zero K] (B : Matrix (Fin 2) (Fin 2) K) :
    IsBlock2Class .beta B ↔ B 0 0 ≠ 0 ∧ B 1 1 = 0 := Iff.rfl
@[simp] theorem isBlock2Class_gamma_iff [Zero K] (B : Matrix (Fin 2) (Fin 2) K) :
    IsBlock2Class .gamma B ↔ B 0 0 = 0 ∧ B 1 1 ≠ 0 := Iff.rfl
@[simp] theorem isBlock2Class_delta_iff [Zero K] (B : Matrix (Fin 2) (Fin 2) K) :
    IsBlock2Class .delta B ↔ B 0 0 = 0 ∧ B 1 1 = 0 := Iff.rfl

/-- Assigns to any `2 × 2` matrix `B` its `Block2Class` according to the vanishing of
`B 0 0` and `B 1 1`. -/
noncomputable def block2Class [Zero K] (B : Matrix (Fin 2) (Fin 2) K) : Block2Class := by
  classical
  exact if B 0 0 ≠ 0 then (if B 1 1 ≠ 0 then .alpha else .beta)
    else (if B 1 1 ≠ 0 then .gamma else .delta)

/-- `block2Class B` satisfies `IsBlock2Class (block2Class B) B`. -/
theorem isBlock2Class_block2Class [Zero K] (B : Matrix (Fin 2) (Fin 2) K) :
    IsBlock2Class (block2Class B) B := by
  classical
  dsimp only [block2Class]; by_cases h0 : B 0 0 = 0 <;> by_cases h1 : B 1 1 = 0 <;> simp [h0, h1]

/-- Characterization of `block2Class B = c` via `IsBlock2Class c B`. -/
theorem block2Class_eq_iff [Zero K] (B : Matrix (Fin 2) (Fin 2) K) (c : Block2Class) :
    block2Class B = c ↔ IsBlock2Class c B := by
  have hb := isBlock2Class_block2Class B; cases h : block2Class B <;> cases c <;> simp_all

/-- Structural equations of `block12 p` for any invertible ACC Yang–Baxter solution. -/
theorem block12_class_spec [Field K] {p : AccParams K} (heq : Eqs109 p)
    (hu : IsUnit p.toMatrix) :
    match block2Class (block12 p) with
    | .alpha => p.a12 = p.a1 ∧ p.d12 = p.a1 ∧ p.b12 = 0 ∧ p.c12 = 0
    | .beta => p.a12 = p.a1 - p.b12 * p.c12 / p.a1 ∧ p.d12 = 0 ∧ p.b12 * p.c12 ≠ 0 ∧ p.a12 ≠ 0
    | .gamma => p.a12 = 0 ∧ p.d12 = p.a1 - p.b12 * p.c12 / p.a1 ∧ p.b12 * p.c12 ≠ 0 ∧ p.d12 ≠ 0
    | .delta => p.a12 = 0 ∧ p.d12 = 0 ∧ p.b12 * p.c12 ≠ 0 := by
  obtain ⟨ha1, hdet12, _, _, _⟩ := (isUnit_accMatrix_iff p).mp hu
  rw [det_block12] at hdet12
  have hbc := isBlock2Class_block2Class (block12 p)
  cases hc : block2Class (block12 p) <;> rw [hc] at hbc
  · simp only [isBlock2Class_alpha_iff, block12_00, block12_11] at hbc
    rcases hbc with ⟨ha12, hd12⟩
    have hc12 : p.c12 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp heq.a1).resolve_right hd12)).resolve_left ha12
    have hb12 : p.b12 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp heq.a2).resolve_right hd12)).resolve_left ha12
    have h29 := (mul_eq_zero.mp heq.a29).resolve_left ha12; rw [hc12, zero_mul, sub_zero] at h29
    have ha12_eq : p.a12 = p.a1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h29 :
        p.a1 * (p.a1 - p.a12) = 0)).resolve_left ha1)).symm
    have h31 := (mul_eq_zero.mp heq.a31).resolve_left hd12; rw [hc12, zero_mul, sub_zero] at h31
    have hd12_eq : p.d12 = p.a1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h31 :
        p.a1 * (p.a1 - p.d12) = 0)).resolve_left ha1)).symm
    exact ⟨ha12_eq, hd12_eq, hb12, hc12⟩
  · simp only [isBlock2Class_beta_iff, block12_00, block12_11] at hbc
    rcases hbc with ⟨ha12, hd12⟩; rw [hd12, mul_zero, zero_sub, neg_ne_zero] at hdet12
    have h29 := (mul_eq_zero.mp heq.a29).resolve_left ha12
    refine ⟨?_, hd12, hdet12, ha12⟩; field_simp [ha1]; linear_combination -h29
  · simp only [isBlock2Class_gamma_iff, block12_00, block12_11] at hbc
    rcases hbc with ⟨ha12, hd12⟩; rw [ha12, zero_mul, zero_sub, neg_ne_zero] at hdet12
    have h31 := (mul_eq_zero.mp heq.a31).resolve_left hd12
    refine ⟨ha12, ?_, hdet12, hd12⟩; field_simp [ha1]; linear_combination -h31
  · simp only [isBlock2Class_delta_iff, block12_00, block12_11] at hbc
    rcases hbc with ⟨ha12, hd12⟩; rw [ha12, zero_mul, zero_sub, neg_ne_zero] at hdet12
    exact ⟨ha12, hd12, hdet12⟩

/-- Structural equations of `block23 p` for any invertible ACC Yang–Baxter solution. -/
theorem block23_class_spec [Field K] {p : AccParams K} (heq : Eqs109 p)
    (hu : IsUnit p.toMatrix) :
    match block2Class (block23 p) with
    | .alpha => p.a23 = p.a3 ∧ p.d23 = p.a3 ∧ p.b23 = 0 ∧ p.c23 = 0
    | .beta => p.a23 = p.a3 - p.b23 * p.c23 / p.a3 ∧ p.d23 = 0 ∧ p.b23 * p.c23 ≠ 0 ∧ p.a23 ≠ 0
    | .gamma => p.a23 = 0 ∧ p.d23 = p.a3 - p.b23 * p.c23 / p.a3 ∧ p.b23 * p.c23 ≠ 0 ∧ p.d23 ≠ 0
    | .delta => p.a23 = 0 ∧ p.d23 = 0 ∧ p.b23 * p.c23 ≠ 0 := by
  obtain ⟨_, _, _, hdet23, ha3⟩ := (isUnit_accMatrix_iff p).mp hu
  rw [det_block23] at hdet23
  have hbc := isBlock2Class_block2Class (block23 p)
  cases hc : block2Class (block23 p) <;> rw [hc] at hbc
  · simp only [isBlock2Class_alpha_iff, block23_00, block23_11] at hbc
    rcases hbc with ⟨ha23, hd23⟩
    have hc23 : p.c23 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp heq.a3).resolve_right hd23)).resolve_left ha23
    have hb23 : p.b23 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp heq.a4).resolve_right hd23)).resolve_left ha23
    have h30 := (mul_eq_zero.mp heq.a30).resolve_left ha23; rw [hc23, zero_mul, zero_sub] at h30
    have ha23_eq : p.a23 = p.a3 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h30 :
        p.a3 * (p.a23 - p.a3) = 0)).resolve_left ha3)
    have h32 := (mul_eq_zero.mp heq.a32).resolve_left hd23; rw [hc23, zero_mul, zero_sub] at h32
    have hd23_eq : p.d23 = p.a3 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h32 :
        p.a3 * (p.d23 - p.a3) = 0)).resolve_left ha3)
    exact ⟨ha23_eq, hd23_eq, hb23, hc23⟩
  · simp only [isBlock2Class_beta_iff, block23_00, block23_11] at hbc
    rcases hbc with ⟨ha23, hd23⟩; rw [hd23, mul_zero, zero_sub, neg_ne_zero] at hdet23
    have h30 := (mul_eq_zero.mp heq.a30).resolve_left ha23
    refine ⟨?_, hd23, hdet23, ha23⟩; field_simp [ha3]; linear_combination h30
  · simp only [isBlock2Class_gamma_iff, block23_00, block23_11] at hbc
    rcases hbc with ⟨ha23, hd23⟩; rw [ha23, zero_mul, zero_sub, neg_ne_zero] at hdet23
    have h32 := (mul_eq_zero.mp heq.a32).resolve_left hd23
    refine ⟨ha23, ?_, hdet23, hd23⟩; field_simp [ha3]; linear_combination h32
  · simp only [isBlock2Class_delta_iff, block23_00, block23_11] at hbc
    rcases hbc with ⟨ha23, hd23⟩; rw [ha23, zero_mul, zero_sub, neg_ne_zero] at hdet23
    exact ⟨ha23, hd23, hdet23⟩

/-- The seven canonical `(block12, block23)` class pairs up to `<LR, 02>` symmetry. -/
def IsCanonicalBlockPair (q : Block2Class × Block2Class) : Prop :=
  q = (.alpha, .alpha) ∨ q = (.alpha, .beta) ∨ q = (.alpha, .delta) ∨
    q = (.beta, .beta) ∨ q = (.beta, .gamma) ∨ q = (.beta, .delta) ∨
    q = (.delta, .delta)

theorem isCanonicalBlockPair_iff (q : Block2Class × Block2Class) :
    IsCanonicalBlockPair q ↔
      q = (.alpha, .alpha) ∨ q = (.alpha, .beta) ∨ q = (.alpha, .delta) ∨
        q = (.beta, .beta) ∨ q = (.beta, .gamma) ∨ q = (.beta, .delta) ∨
        q = (.delta, .delta) := Iff.rfl

/-- `LR`-symmetry preserves `IsCase5`. -/
theorem isCase5_lrParams_iff [Zero K] (p : AccParams K) :
    IsCase5 (lrParams p) ↔ IsCase5 p := by
  simp only [isCase5_iff, lrParams_x1, lrParams_x2, lrParams_x3, lrParams_x4]; tauto

/-- `02`-symmetry preserves `IsCase5`. -/
theorem isCase5_rev02Params_iff [Zero K] (p : AccParams K) :
    IsCase5 (rev02Params p) ↔ IsCase5 p := by
  simp only [isCase5_iff, rev02Params_x1, rev02Params_x2, rev02Params_x3, rev02Params_x4]; tauto

/-- Every element of `{1, accSymL, accSymZ, accSymL * accSymZ}` preserves `IsCase5`. -/
theorem isCase5_symParams_of_mem [Zero K] {g : accSymGroup}
    (hg : g ∈ ({1, accSymL, accSymZ, accSymL * accSymZ} : Set accSymGroup))
    (p : AccParams K) : IsCase5 (symParams g p) ↔ IsCase5 p := by
  rcases hg with rfl | rfl | rfl | rfl <;> simp <;> tauto

/-- Left multiplication by `accSymZ` stabilizes `{1, accSymL, accSymZ, accSymL * accSymZ}`. -/
theorem accSymZ_mul_mem_klein {g : accSymGroup}
    (hg : g ∈ ({1, accSymL, accSymZ, accSymL * accSymZ} : Set accSymGroup)) :
    accSymZ * g ∈ ({1, accSymL, accSymZ, accSymL * accSymZ} : Set accSymGroup) := by
  rcases hg with rfl | rfl | rfl | rfl
  · simp
  · rw [accSymGroup_comm accSymZ accSymL]; simp
  · rw [accSymGroup_sq]; simp
  · rw [← mul_assoc, accSymGroup_comm accSymZ accSymL, mul_assoc, accSymGroup_sq, mul_one]; simp

@[simp] theorem block2Class_block12_lrParams [Zero K] (p : AccParams K) :
    block2Class (block12 (lrParams p)) = (block2Class (block12 p)).swapDiag := by
  rw [block2Class_eq_iff]; have hb := isBlock2Class_block2Class (block12 p); rw [lrParams_def]
  cases hc : block2Class (block12 p) <;> rw [hc] at hb <;> simp_all [and_comm]
@[simp] theorem block2Class_block23_lrParams [Zero K] (p : AccParams K) :
    block2Class (block23 (lrParams p)) = (block2Class (block23 p)).swapDiag := by
  rw [block2Class_eq_iff]; have hb := isBlock2Class_block2Class (block23 p); rw [lrParams_def]
  cases hc : block2Class (block23 p) <;> rw [hc] at hb <;> simp_all [and_comm]
@[simp] theorem block2Class_block12_rev02Params [Zero K] (p : AccParams K) :
    block2Class (block12 (rev02Params p)) = (block2Class (block23 p)).swapDiag := by
  rw [block2Class_eq_iff]; have hb := isBlock2Class_block2Class (block23 p); rw [rev02Params_def]
  cases hc : block2Class (block23 p) <;> rw [hc] at hb <;> simp_all [and_comm]
@[simp] theorem block2Class_block23_rev02Params [Zero K] (p : AccParams K) :
    block2Class (block23 (rev02Params p)) = (block2Class (block12 p)).swapDiag := by
  rw [block2Class_eq_iff]; have hb := isBlock2Class_block2Class (block12 p); rw [rev02Params_def]
  cases hc : block2Class (block12 p) <;> rw [hc] at hb <;> simp_all [and_comm]

/-- Nonzero scaling preserves `block2Class (block12 p)`. -/
theorem block2Class_block12_scaleParams [Field K] {c : K} (hc : c ≠ 0) (p : AccParams K) :
    block2Class (block12 (scaleParams c p)) = block2Class (block12 p) := by
  rw [block2Class_eq_iff]; have hb := isBlock2Class_block2Class (block12 p); rw [scaleParams_def]
  cases h : block2Class (block12 p) <;> rw [h] at hb <;>
    simp only [isBlock2Class_alpha_iff, isBlock2Class_beta_iff, isBlock2Class_gamma_iff,
      isBlock2Class_delta_iff, block12_00, block12_11, mul_eq_zero, ne_eq, not_or] at hb ⊢ <;>
    exact ⟨by tauto, by tauto⟩

/-- Nonzero scaling preserves `block2Class (block23 p)`. -/
theorem block2Class_block23_scaleParams [Field K] {c : K} (hc : c ≠ 0) (p : AccParams K) :
    block2Class (block23 (scaleParams c p)) = block2Class (block23 p) := by
  rw [block2Class_eq_iff]; have hb := isBlock2Class_block2Class (block23 p); rw [scaleParams_def]
  cases h : block2Class (block23 p) <;> rw [h] at hb <;>
    simp only [isBlock2Class_alpha_iff, isBlock2Class_beta_iff, isBlock2Class_gamma_iff,
      isBlock2Class_delta_iff, block23_00, block23_11, mul_eq_zero, ne_eq, not_or] at hb ⊢ <;>
    exact ⟨by tauto, by tauto⟩

/-- Orbit reduction of `2 × 2` block classes: `{1, accSymL, accSymZ, accSymL * accSymZ}`
preserves `IsCase5` and maps every `AccParams K` into one of the seven canonical block pairs. -/
theorem case5_block_orbit_reduction [Zero K] (p : AccParams K) :
    ∃ g ∈ ({1, accSymL, accSymZ, accSymL * accSymZ} : Set accSymGroup),
      IsCanonicalBlockPair
        (block2Class (block12 (symParams g p)), block2Class (block23 (symParams g p))) ∧
      (IsCase5 (symParams g p) ↔ IsCase5 p) := by
  cases h1 : block2Class (block12 p) <;> cases h2 : block2Class (block23 p) <;>
    solve
    | (refine ⟨1, by simp, ?_, isCase5_symParams_of_mem (by simp) p⟩
       simp [IsCanonicalBlockPair, h1, h2])
    | (refine ⟨accSymL, by simp, ?_, isCase5_symParams_of_mem (by simp) p⟩
       simp [IsCanonicalBlockPair, h1, h2])
    | (refine ⟨accSymZ, by simp, ?_, isCase5_symParams_of_mem (by simp) p⟩
       simp [IsCanonicalBlockPair, h1, h2])
    | (refine ⟨accSymL * accSymZ, by simp, ?_, isCase5_symParams_of_mem (by simp) p⟩
       simp [IsCanonicalBlockPair, h1, h2])

end Block2ClassificationAndOrbit

section Case5Families
variable {K : Type*}

/-- First `(α, β')` parameter family (`a₁ = a₂ = a₃ = 1`). -/
def case521Params [Field K] (b c x₃ : K) : AccParams K :=
  ⟨1, 1, 0, 0, 1, 1 - b * c, 0, b / c, -x₃ * c ^ 2, 1, x₃, c ^ 2, 0, 0, 1 - b * c, b, c, 0, 1⟩
theorem case521Params_def [Field K] (b c x₃ : K) :
    case521Params b c x₃ =
      ⟨1, 1, 0, 0, 1, 1 - b * c, 0, b / c, -x₃ * c ^ 2, 1, x₃, c ^ 2, 0, 0,
       1 - b * c, b, c, 0, 1⟩ := by rfl
/-- `9 × 9` matrix associated to `case521Params`. -/
def case521Matrix [Field K] (b c x₃ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case521Params b c x₃).toMatrix
theorem case521Matrix_def [Field K] (b c x₃ : K) :
    case521Matrix b c x₃ = (case521Params b c x₃).toMatrix := by rfl

/-- Second `(α, β')` parameter family (`a₁ = a₂ = 1`, `a₃ = -(b * c)`). -/
def case522Params [Field K] (b c x₃ : K) : AccParams K :=
  ⟨1, 1, 0, 0, 1, 1 - b * c, 0, -b ^ 2, x₃ * c / b, 1, x₃, -c / b, 0, 0,
   1 - b * c, b, c, 0, -(b * c)⟩
theorem case522Params_def [Field K] (b c x₃ : K) :
    case522Params b c x₃ =
      ⟨1, 1, 0, 0, 1, 1 - b * c, 0, -b ^ 2, x₃ * c / b, 1, x₃, -c / b, 0, 0,
       1 - b * c, b, c, 0, -(b * c)⟩ := by rfl
/-- `9 × 9` matrix associated to `case522Params`. -/
def case522Matrix [Field K] (b c x₃ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case522Params b c x₃).toMatrix
theorem case522Matrix_def [Field K] (b c x₃ : K) :
    case522Matrix b c x₃ = (case522Params b c x₃).toMatrix := by rfl

/-- Gauge-normalized `(α, δ')` parameter family with `ε₁ ^ 2 = 1` and `ε₂ ^ 2 = 1`. -/
def case53Params [Ring K] (ε₁ ε₂ x₂ : K) : AccParams K :=
  ⟨1, 1, 0, 0, 1, 0, 0, ε₁, x₂, 1, -x₂ * ε₁, ε₁, 0, 0, 0, ε₂, ε₂, 0, ε₁⟩
theorem case53Params_def [Ring K] (ε₁ ε₂ x₂ : K) :
    case53Params ε₁ ε₂ x₂ =
      ⟨1, 1, 0, 0, 1, 0, 0, ε₁, x₂, 1, -x₂ * ε₁, ε₁, 0, 0, 0, ε₂, ε₂, 0, ε₁⟩ := by rfl
/-- `9 × 9` matrix associated to `case53Params`. -/
def case53Matrix [Ring K] (ε₁ ε₂ x₂ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case53Params ε₁ ε₂ x₂).toMatrix
theorem case53Matrix_def [Ring K] (ε₁ ε₂ x₂ : K) :
    case53Matrix ε₁ ε₂ x₂ = (case53Params ε₁ ε₂ x₂).toMatrix := by rfl

/-- General `(α, δ')` parameter family with `a₁ = 1`, `ε₁ ^ 2 = 1`, and arbitrary `c = c₂₃ ≠ 0`. -/
def case53GenParams [Field K] (ε₁ c x₂ : K) : AccParams K :=
  ⟨1, 1, 0, 0, 1, 0, 0, ε₁ / c ^ 2, x₂, 1, -x₂ * ε₁ / c ^ 2, ε₁ * c ^ 2, 0, 0,
   0, 1 / c, c, 0, ε₁⟩
theorem case53GenParams_def [Field K] (ε₁ c x₂ : K) :
    case53GenParams ε₁ c x₂ =
      ⟨1, 1, 0, 0, 1, 0, 0, ε₁ / c ^ 2, x₂, 1, -x₂ * ε₁ / c ^ 2, ε₁ * c ^ 2, 0, 0,
       0, 1 / c, c, 0, ε₁⟩ := by rfl
/-- `9 × 9` matrix associated to `case53GenParams`. -/
def case53GenMatrix [Field K] (ε₁ c x₂ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case53GenParams ε₁ c x₂).toMatrix
theorem case53GenMatrix_def [Field K] (ε₁ c x₂ : K) :
    case53GenMatrix ε₁ c x₂ = (case53GenParams ε₁ c x₂).toMatrix := by rfl

/-- First `(β, β')` parameter family (`a₁ = a₂ = a₃ = 1`). -/
def case54aParams [Field K] (b c x₃ : K) : AccParams K :=
  ⟨1, 1 - b * c, b, c, 0, 1 - b * c, 0, b / c, -x₃ * c ^ 2, 1, x₃, c ^ 2, 0, 0,
   1 - b * c, b, c, 0, 1⟩
theorem case54aParams_def [Field K] (b c x₃ : K) :
    case54aParams b c x₃ =
      ⟨1, 1 - b * c, b, c, 0, 1 - b * c, 0, b / c, -x₃ * c ^ 2, 1, x₃, c ^ 2, 0, 0,
       1 - b * c, b, c, 0, 1⟩ := by rfl
/-- `9 × 9` matrix associated to `case54aParams`. -/
def case54aMatrix [Field K] (b c x₃ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case54aParams b c x₃).toMatrix
theorem case54aMatrix_def [Field K] (b c x₃ : K) :
    case54aMatrix b c x₃ = (case54aParams b c x₃).toMatrix := by rfl

/-- Second `(β, β')` parameter family (`a₁ = a₃ = 1`, `a₂ = -(b * c)`). -/
def case54bParams [Field K] (b c x₃ : K) : AccParams K :=
  ⟨1, 1 - b * c, b, c, 0, 1 - b * c, 0, b / c, x₃ * c / b, -(b * c), x₃, c ^ 2, 0, 0,
   1 - b * c, b, c, 0, 1⟩
theorem case54bParams_def [Field K] (b c x₃ : K) :
    case54bParams b c x₃ =
      ⟨1, 1 - b * c, b, c, 0, 1 - b * c, 0, b / c, x₃ * c / b, -(b * c), x₃, c ^ 2, 0, 0,
       1 - b * c, b, c, 0, 1⟩ := by rfl
/-- `9 × 9` matrix associated to `case54bParams`. -/
def case54bMatrix [Field K] (b c x₃ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case54bParams b c x₃).toMatrix
theorem case54bMatrix_def [Field K] (b c x₃ : K) :
    case54bMatrix b c x₃ = (case54bParams b c x₃).toMatrix := by rfl

/-- First `(β, γ')` parameter family (`a₁ = a₂ = a₃ = 1`, `ω ^ 2 + ω + 1 = 0`, `c ≠ 0`). -/
def case5511Params [Field K] (ω c x₂ : K) : AccParams K :=
  ⟨1, 1 - ω, ω / c, c, 0, 0, 0, ω / c ^ 2, x₂, 1, -x₂ * ω / c ^ 2, c ^ 2, 0, 1 - ω,
   0, ω ^ 2 / c, c * ω ^ 2, 1 - ω, 1⟩
theorem case5511Params_def [Field K] (ω c x₂ : K) :
    case5511Params ω c x₂ =
      ⟨1, 1 - ω, ω / c, c, 0, 0, 0, ω / c ^ 2, x₂, 1, -x₂ * ω / c ^ 2, c ^ 2, 0, 1 - ω,
       0, ω ^ 2 / c, c * ω ^ 2, 1 - ω, 1⟩ := by rfl
/-- `9 × 9` matrix associated to `case5511Params`. -/
def case5511Matrix [Field K] (ω c x₂ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case5511Params ω c x₂).toMatrix
theorem case5511Matrix_def [Field K] (ω c x₂ : K) :
    case5511Matrix ω c x₂ = (case5511Params ω c x₂).toMatrix := by rfl

/-- Second `(β, γ')` parameter family (`a₁ = a₂ = 1`, `a₃ = ς`, `ς ^ 2 = -1`, `c ≠ 0`). -/
def case5512Params [Field K] (ς c x₂ : K) : AccParams K :=
  ⟨1, ς + 1, -ς / c, c, 0, 0, 0, -ς / c ^ 2, x₂, 1, x₂ * ς / c ^ 2, c ^ 2, 0, ς + 1,
   0, -1 / c, ς * c, ς + 1, ς⟩
theorem case5512Params_def [Field K] (ς c x₂ : K) :
    case5512Params ς c x₂ =
      ⟨1, ς + 1, -ς / c, c, 0, 0, 0, -ς / c ^ 2, x₂, 1, x₂ * ς / c ^ 2, c ^ 2, 0, ς + 1,
       0, -1 / c, ς * c, ς + 1, ς⟩ := by rfl
/-- `9 × 9` matrix associated to `case5512Params`. -/
def case5512Matrix [Field K] (ς c x₂ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case5512Params ς c x₂).toMatrix
theorem case5512Matrix_def [Field K] (ς c x₂ : K) :
    case5512Matrix ς c x₂ = (case5512Params ς c x₂).toMatrix := by rfl

/-- `(δ, δ')` parameter family (`a₁ = a₃ = 1`, `a₂ = ε`, `ε ^ 2 = 1`, `b ≠ 0`). -/
def case57Params [Field K] (ε b x₂ x₃ : K) : AccParams K :=
  ⟨1, 0, b, 1 / b, 0, 0, 0, b ^ 2, x₂, ε, x₃, 1 / b ^ 2, 0, 0, 0, b, 1 / b, 0, 1⟩
theorem case57Params_def [Field K] (ε b x₂ x₃ : K) :
    case57Params ε b x₂ x₃ =
      ⟨1, 0, b, 1 / b, 0, 0, 0, b ^ 2, x₂, ε, x₃, 1 / b ^ 2, 0, 0, 0, b, 1 / b, 0, 1⟩ := by rfl
/-- `9 × 9` matrix associated to `case57Params`. -/
def case57Matrix [Field K] (ε b x₂ x₃ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case57Params ε b x₂ x₃).toMatrix
theorem case57Matrix_def [Field K] (ε b x₂ x₃ : K) :
    case57Matrix ε b x₂ x₃ = (case57Params ε b x₂ x₃).toMatrix := by rfl

private lemma case521_gauge [Field K] (b : K) {c : K} (hc : c ≠ 0) (x₃ : K) :
    case521Matrix b c x₃ = gaugeConj (Units.mk0 c hc) (case521Matrix (b * c) 1 (x₃ * c)) := by
  rw [case521Matrix_def, case521Matrix_def, ← toMatrix_gaugeParams]; congr 1
  dsimp only [gaugeParams, case521Params]; rw [Units.val_inv_eq_inv_val, Units.val_mk0]
  apply AccParams.ext <;> field_simp [hc] <;> ring1
private lemma case522_gauge [Field K] {b : K} (hb : b ≠ 0) (c x₃ : K) :
    case522Matrix b c x₃ =
      gaugeConj (Units.mk0 b⁻¹ (inv_ne_zero hb)) (case522Matrix 1 (b * c) (x₃ / b)) := by
  rw [case522Matrix_def, case522Matrix_def, ← toMatrix_gaugeParams]; congr 1
  dsimp only [gaugeParams, case522Params]; rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
  apply AccParams.ext <;> field_simp [hb] <;> ring1
private lemma case54a_gauge [Field K] (b : K) {c : K} (hc : c ≠ 0) (x₃ : K) :
    case54aMatrix b c x₃ = gaugeConj (Units.mk0 c hc) (case54aMatrix (b * c) 1 (x₃ * c)) := by
  rw [case54aMatrix_def, case54aMatrix_def, ← toMatrix_gaugeParams]; congr 1
  dsimp only [gaugeParams, case54aParams]; rw [Units.val_inv_eq_inv_val, Units.val_mk0]
  apply AccParams.ext <;> field_simp [hc] <;> ring1
private lemma case54b_gauge [Field K] {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (x₃ : K) :
    case54bMatrix b c x₃ =
      gaugeConj (Units.mk0 c hc) (case54bMatrix (b * c) 1 ((x₃ / b) * (b * c))) := by
  rw [case54bMatrix_def, case54bMatrix_def, ← toMatrix_gaugeParams]; congr 1
  dsimp only [gaugeParams, case54bParams]; rw [Units.val_inv_eq_inv_val, Units.val_mk0]
  apply AccParams.ext <;> field_simp [hb, hc] <;> ring1
private lemma case5511_gauge [Field K] (ω : K) {c : K} (hc : c ≠ 0) (x₂ : K) :
    case5511Matrix ω c x₂ = gaugeConj (Units.mk0 c hc) (case5511Matrix ω 1 (x₂ / c)) := by
  rw [case5511Matrix_def, case5511Matrix_def, ← toMatrix_gaugeParams]; congr 1
  dsimp only [gaugeParams, case5511Params]; rw [Units.val_inv_eq_inv_val, Units.val_mk0]
  apply AccParams.ext <;> field_simp [hc] <;> ring1
private lemma case5512_gauge [Field K] (ς : K) {c : K} (hc : c ≠ 0) (x₂ : K) :
    case5512Matrix ς c x₂ = gaugeConj (Units.mk0 c hc) (case5512Matrix ς 1 (x₂ / c)) := by
  rw [case5512Matrix_def, case5512Matrix_def, ← toMatrix_gaugeParams]; congr 1
  dsimp only [gaugeParams, case5512Params]; rw [Units.val_inv_eq_inv_val, Units.val_mk0]
  apply AccParams.ext <;> field_simp [hc] <;> ring1
private lemma case57_gauge [Field K] (ε : K) {b : K} (hb : b ≠ 0) (x₂ x₃ : K) :
    case57Matrix ε b x₂ x₃ =
      gaugeConj (Units.mk0 b⁻¹ (inv_ne_zero hb)) (case57Matrix ε 1 (x₂ * b) (x₃ / b)) := by
  rw [case57Matrix_def, case57Matrix_def, ← toMatrix_gaugeParams]; congr 1
  dsimp only [gaugeParams, case57Params]; rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
  apply AccParams.ext <;> field_simp [hb] <;> ring1

/-- `case521Matrix` satisfies additive charge conservation. -/
theorem isACC_case521Matrix [Field K] (b c x₃ : K) : IsACC (case521Matrix b c x₃) :=
  isACC_toMatrix _
/-- Braid Yang–Baxter soundness of `case521Matrix` for `c ≠ 0`. -/
theorem braidAnomaly_case521Matrix [Field K] (b : K) {c : K} (hc : c ≠ 0) (x₃ : K) :
    braidAnomaly (case521Matrix b c x₃) = 0 := by
  rw [case521_gauge b hc x₃, braidAnomaly_gaugeConj_eq_zero_iff _ (isACC_case521Matrix _ _ _),
    case521Matrix_def, braidAnomaly_eq_zero_iff_eqs109, eqs109_iff,
    eqsOneTerm_iff, eqsTwoTerm_iff, eqsThreeTerm_iff, eqsFourTerm_iff, eqsFiveTerm_iff]
  dsimp only [case521Params]; simp only [div_one, one_pow, mul_one]
  repeat' apply And.intro
  all_goals ring1
/-- Invertibility of `case521Matrix` holds when `b ≠ 0` and `c ≠ 0`. -/
theorem isUnit_case521Matrix [Field K] {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (x₃ : K) :
    IsUnit (case521Matrix b c x₃) := by
  rw [case521_gauge b hc x₃, gaugeConj_isUnit_iff, case521Matrix_def, isUnit_accMatrix_iff,
    det_block12, det_block13_of_x1_x4_zero rfl rfl, det_block23]
  dsimp only [case521Params]; simp [mul_ne_zero hb hc]
/-- Characteristic polynomial of `case521Matrix`: `(X - 1)^7 * (X + C (b * c))^2`. -/
theorem charpoly_case521Matrix [Field K] (b : K) {c : K} (hc : c ≠ 0) (x₃ : K) :
    (case521Matrix b c x₃).charpoly = (X - 1) ^ 7 * (X + C (b * c)) ^ 2 := by
  rw [case521_gauge b hc x₃, gaugeConj_charpoly, case521Matrix_def, charpoly_accMatrix,
    charpoly_block12, charpoly_block13_of_x1_x4_zero rfl rfl, charpoly_block23]
  dsimp only [case521Params]
  simp only [div_one, one_pow, mul_one, mul_zero, map_one, map_zero, map_sub]; ring1

/-- `case522Matrix` satisfies additive charge conservation. -/
theorem isACC_case522Matrix [Field K] (b c x₃ : K) : IsACC (case522Matrix b c x₃) :=
  isACC_toMatrix _
/-- Braid Yang–Baxter soundness of `case522Matrix` for `b ≠ 0`. -/
theorem braidAnomaly_case522Matrix [Field K] {b : K} (hb : b ≠ 0) (c x₃ : K) :
    braidAnomaly (case522Matrix b c x₃) = 0 := by
  rw [case522_gauge hb c x₃, braidAnomaly_gaugeConj_eq_zero_iff _ (isACC_case522Matrix _ _ _),
    case522Matrix_def, braidAnomaly_eq_zero_iff_eqs109, eqs109_iff,
    eqsOneTerm_iff, eqsTwoTerm_iff, eqsThreeTerm_iff, eqsFourTerm_iff, eqsFiveTerm_iff]
  dsimp only [case522Params]; simp only [div_one, one_pow, one_mul]
  repeat' apply And.intro
  all_goals ring1
/-- Invertibility of `case522Matrix` holds when `b ≠ 0` and `c ≠ 0`. -/
theorem isUnit_case522Matrix [Field K] {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (x₃ : K) :
    IsUnit (case522Matrix b c x₃) := by
  rw [case522_gauge hb c x₃, gaugeConj_isUnit_iff, case522Matrix_def, isUnit_accMatrix_iff,
    det_block12, det_block13_of_x1_x4_zero rfl rfl, det_block23]
  dsimp only [case522Params]; simp [mul_ne_zero hb hc]
/-- Characteristic polynomial of `case522Matrix`: `(X - 1)^6 * (X + C (b * c))^3`. -/
theorem charpoly_case522Matrix [Field K] {b : K} (hb : b ≠ 0) (c x₃ : K) :
    (case522Matrix b c x₃).charpoly = (X - 1) ^ 6 * (X + C (b * c)) ^ 3 := by
  rw [case522_gauge hb c x₃, gaugeConj_charpoly, case522Matrix_def, charpoly_accMatrix,
    charpoly_block12, charpoly_block13_of_x1_x4_zero rfl rfl, charpoly_block23]
  dsimp only [case522Params]
  simp only [div_one, one_pow, one_mul, mul_zero, neg_mul, mul_neg, neg_neg, map_one, map_zero,
    map_sub, map_neg]; ring1

/-- Subsumption of the general `(α, δ')` parameters `ε₁ = 1` into `case521Params`. -/
theorem case53GenParams_one_eq_case521Params [Field K] {c : K} (hc : c ≠ 0) (x₂ : K) :
    case53GenParams 1 c x₂ = case521Params c⁻¹ c (-x₂ / c ^ 2) := by
  apply AccParams.ext <;> dsimp only [case53GenParams, case521Params] <;> field_simp [hc] <;> ring1
/-- Subsumption of the general `(α, δ')` parameters `ε₁ = -1` into `case522Params`. -/
theorem case53GenParams_neg_one_eq_case522Params [Field K] {c : K} (hc : c ≠ 0) (x₂ : K) :
    case53GenParams (-1) c x₂ = case522Params c⁻¹ c (x₂ / c ^ 2) := by
  apply AccParams.ext <;> dsimp only [case53GenParams, case522Params] <;> field_simp [hc] <;> ring1
/-- Subsumption of the general `(α, δ')` matrix `ε₁ = 1` into `case521Matrix`. -/
theorem case53GenMatrix_one_eq_case521Matrix [Field K] {c : K} (hc : c ≠ 0) (x₂ : K) :
    case53GenMatrix 1 c x₂ = case521Matrix c⁻¹ c (-x₂ / c ^ 2) := by
  rw [case53GenMatrix_def, case521Matrix_def, case53GenParams_one_eq_case521Params hc x₂]
/-- Subsumption of the general `(α, δ')` matrix `ε₁ = -1` into `case522Matrix`. -/
theorem case53GenMatrix_neg_one_eq_case522Matrix [Field K] {c : K} (hc : c ≠ 0) (x₂ : K) :
    case53GenMatrix (-1) c x₂ = case522Matrix c⁻¹ c (x₂ / c ^ 2) := by
  rw [case53GenMatrix_def, case522Matrix_def, case53GenParams_neg_one_eq_case522Params hc x₂]
/-- Agreement of `case53Params` with `case53GenParams` whenever `ε₂ ^ 2 = 1`. -/
theorem case53Params_eq_case53GenParams [Field K] (ε₁ : K) {ε₂ : K} (hε₂ : ε₂ ^ 2 = 1) (x₂ : K) :
    case53Params ε₁ ε₂ x₂ = case53GenParams ε₁ ε₂ x₂ := by
  have hne : ε₂ ≠ 0 := by intro h0; rw [h0] at hε₂; norm_num at hε₂
  have hb23 : 1 / ε₂ = ε₂ := by field_simp [hne]; exact hε₂.symm
  rw [case53Params_def, case53GenParams_def, hε₂, div_one, div_one, mul_one, hb23]

/-- Explicit subsumption of `case53Params` (`ε₁ ^ 2 = 1`, `ε₂ ^ 2 = 1`) into `case521Params`
and `case522Params`. -/
theorem case53_subsumed [Field K] {ε₂ : K} (hε₂ : ε₂ ^ 2 = 1) (x₂ : K) :
    case53Params 1 ε₂ x₂ = case521Params ε₂ ε₂ (-x₂) ∧
      case53Params (-1) ε₂ x₂ = case522Params ε₂ ε₂ x₂ := by
  have hne : ε₂ ≠ 0 := by intro h0; rw [h0] at hε₂; norm_num at hε₂
  have hinv : ε₂⁻¹ = ε₂ := by field_simp [hne]; linear_combination -hε₂
  refine ⟨?_, ?_⟩
  · rw [case53Params_eq_case53GenParams 1 hε₂ x₂, case53GenParams_one_eq_case521Params hne x₂,
      hinv, hε₂, div_one]
  · rw [case53Params_eq_case53GenParams (-1) hε₂ x₂,
      case53GenParams_neg_one_eq_case522Params hne x₂, hinv, hε₂, div_one]

/-- Explicit subsumption of `case53Matrix 1 ε₂ x₂` (`ε₂ ^ 2 = 1`) into `case521Matrix`. -/
theorem case53Matrix_one_eq_case521Matrix [Field K] {ε₂ : K} (hε₂ : ε₂ ^ 2 = 1) (x₂ : K) :
    case53Matrix 1 ε₂ x₂ = case521Matrix ε₂ ε₂ (-x₂) := by
  rw [case53Matrix_def, case521Matrix_def, (case53_subsumed hε₂ x₂).1]
/-- Explicit subsumption of `case53Matrix (-1) ε₂ x₂` (`ε₂ ^ 2 = 1`) into `case522Matrix`. -/
theorem case53Matrix_neg_one_eq_case522Matrix [Field K] {ε₂ : K} (hε₂ : ε₂ ^ 2 = 1) (x₂ : K) :
    case53Matrix (-1) ε₂ x₂ = case522Matrix ε₂ ε₂ x₂ := by
  rw [case53Matrix_def, case522Matrix_def, (case53_subsumed hε₂ x₂).2]

/-- Braid Yang–Baxter soundness and invertibility of `case53Matrix` when `ε₁ ^ 2 = 1` and
`ε₂ ^ 2 = 1`. -/
theorem braidAnomaly_and_isUnit_case53Matrix [Field K] {ε₁ ε₂ : K} (hε₁ : ε₁ ^ 2 = 1)
    (hε₂ : ε₂ ^ 2 = 1) (x₂ : K) :
    braidAnomaly (case53Matrix ε₁ ε₂ x₂) = 0 ∧ IsUnit (case53Matrix ε₁ ε₂ x₂) := by
  have hne : ε₂ ≠ 0 := by intro h0; rw [h0] at hε₂; norm_num at hε₂
  rcases sq_eq_one_iff.mp hε₁ with rfl | rfl
  · rw [case53Matrix_one_eq_case521Matrix hε₂ x₂]
    exact ⟨braidAnomaly_case521Matrix ε₂ hne (-x₂), isUnit_case521Matrix hne hne (-x₂)⟩
  · rw [case53Matrix_neg_one_eq_case522Matrix hε₂ x₂]
    exact ⟨braidAnomaly_case522Matrix hne ε₂ x₂, isUnit_case522Matrix hne hne x₂⟩

/-- `case54aMatrix` satisfies additive charge conservation. -/
theorem isACC_case54aMatrix [Field K] (b c x₃ : K) : IsACC (case54aMatrix b c x₃) :=
  isACC_toMatrix _
/-- Braid Yang–Baxter soundness of `case54aMatrix` for `c ≠ 0`. -/
theorem braidAnomaly_case54aMatrix [Field K] (b : K) {c : K} (hc : c ≠ 0) (x₃ : K) :
    braidAnomaly (case54aMatrix b c x₃) = 0 := by
  rw [case54a_gauge b hc x₃, braidAnomaly_gaugeConj_eq_zero_iff _ (isACC_case54aMatrix _ _ _),
    case54aMatrix_def, braidAnomaly_eq_zero_iff_eqs109, eqs109_iff,
    eqsOneTerm_iff, eqsTwoTerm_iff, eqsThreeTerm_iff, eqsFourTerm_iff, eqsFiveTerm_iff]
  dsimp only [case54aParams]; simp only [div_one, one_pow, mul_one]
  repeat' apply And.intro
  all_goals ring1
/-- Invertibility of `case54aMatrix` holds when `b ≠ 0` and `c ≠ 0`. -/
theorem isUnit_case54aMatrix [Field K] {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (x₃ : K) :
    IsUnit (case54aMatrix b c x₃) := by
  rw [case54a_gauge b hc x₃, gaugeConj_isUnit_iff, case54aMatrix_def, isUnit_accMatrix_iff,
    det_block12, det_block13_of_x1_x4_zero rfl rfl, det_block23]
  dsimp only [case54aParams]; simp [mul_ne_zero hb hc]
/-- Characteristic polynomial of `case54aMatrix`: `(X - 1)^6 * (X + C (b * c))^3`. -/
theorem charpoly_case54aMatrix [Field K] (b : K) {c : K} (hc : c ≠ 0) (x₃ : K) :
    (case54aMatrix b c x₃).charpoly = (X - 1) ^ 6 * (X + C (b * c)) ^ 3 := by
  rw [case54a_gauge b hc x₃, gaugeConj_charpoly, case54aMatrix_def, charpoly_accMatrix,
    charpoly_block12, charpoly_block13_of_x1_x4_zero rfl rfl, charpoly_block23]
  dsimp only [case54aParams]; simp only [div_one, one_pow, mul_one, map_one, map_zero, map_sub]
  ring1

/-- `case54bMatrix` satisfies additive charge conservation. -/
theorem isACC_case54bMatrix [Field K] (b c x₃ : K) : IsACC (case54bMatrix b c x₃) :=
  isACC_toMatrix _
/-- Braid Yang–Baxter soundness of `case54bMatrix` for `b ≠ 0` and `c ≠ 0`. -/
theorem braidAnomaly_case54bMatrix [Field K] {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (x₃ : K) :
    braidAnomaly (case54bMatrix b c x₃) = 0 := by
  have hbc : b * c ≠ 0 := mul_ne_zero hb hc
  rw [case54b_gauge hb hc x₃, braidAnomaly_gaugeConj_eq_zero_iff _ (isACC_case54bMatrix _ _ _),
    case54bMatrix_def, braidAnomaly_eq_zero_iff_eqs109, eqs109_iff,
    eqsOneTerm_iff, eqsTwoTerm_iff, eqsThreeTerm_iff, eqsFourTerm_iff, eqsFiveTerm_iff]
  dsimp only [case54bParams]; simp only [div_one, one_pow, mul_one, mul_div_cancel_right₀ _ hbc]
  repeat' apply And.intro
  all_goals ring1
/-- Invertibility of `case54bMatrix` holds when `b ≠ 0` and `c ≠ 0`. -/
theorem isUnit_case54bMatrix [Field K] {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (x₃ : K) :
    IsUnit (case54bMatrix b c x₃) := by
  rw [case54b_gauge hb hc x₃, gaugeConj_isUnit_iff, case54bMatrix_def, isUnit_accMatrix_iff,
    det_block12, det_block13_of_x1_x4_zero rfl rfl, det_block23]
  dsimp only [case54bParams]; simp [mul_ne_zero hb hc]
/-- Characteristic polynomial of `case54bMatrix`: `(X - 1)^5 * (X + C (b * c))^4`. -/
theorem charpoly_case54bMatrix [Field K] {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (x₃ : K) :
    (case54bMatrix b c x₃).charpoly = (X - 1) ^ 5 * (X + C (b * c)) ^ 4 := by
  rw [case54b_gauge hb hc x₃, gaugeConj_charpoly, case54bMatrix_def, charpoly_accMatrix,
    charpoly_block12, charpoly_block13_of_x1_x4_zero rfl rfl, charpoly_block23]
  dsimp only [case54bParams]
  simp only [div_one, one_pow, mul_one, map_one, map_zero, map_sub, map_neg]; ring1

/-- `case5511Matrix` satisfies additive charge conservation. -/
theorem isACC_case5511Matrix [Field K] (ω c x₂ : K) : IsACC (case5511Matrix ω c x₂) :=
  isACC_toMatrix _
/-- Braid Yang–Baxter soundness of `case5511Matrix` when `ω ^ 2 + ω + 1 = 0` and `c ≠ 0`. -/
theorem braidAnomaly_case5511Matrix [Field K] {ω c : K} (hω : ω ^ 2 + ω + 1 = 0)
    (hc : c ≠ 0) (x₂ : K) : braidAnomaly (case5511Matrix ω c x₂) = 0 := by
  have h2 : ω ^ 2 = -ω - 1 := by linear_combination hω
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h4 : ω ^ 4 = ω := by linear_combination (ω ^ 2 - ω) * hω
  have h5 : ω ^ 5 = -ω - 1 := by linear_combination (ω ^ 3 - ω ^ 2 + 1) * hω
  rw [case5511_gauge ω hc x₂, braidAnomaly_gaugeConj_eq_zero_iff _ (isACC_case5511Matrix _ _ _),
    case5511Matrix_def, braidAnomaly_eq_zero_iff_eqs109, eqs109_iff,
    eqsOneTerm_iff, eqsTwoTerm_iff, eqsThreeTerm_iff, eqsFourTerm_iff, eqsFiveTerm_iff]
  dsimp only [case5511Params]; simp only [div_one, one_pow, one_mul]
  repeat' apply And.intro
  all_goals
    first
    | ring1
    | (ring_nf; (repeat (first | rw [h5] | rw [h4] | rw [h3] | rw [h2])); ring1)
/-- Invertibility of `case5511Matrix` when `ω ^ 2 + ω + 1 = 0` and `c ≠ 0`. -/
theorem isUnit_case5511Matrix [Field K] {ω c : K} (hω : ω ^ 2 + ω + 1 = 0)
    (hc : c ≠ 0) (x₂ : K) : IsUnit (case5511Matrix ω c x₂) := by
  have hω0 : ω ≠ 0 := by intro h0; rw [h0] at hω; norm_num at hω
  rw [case5511_gauge ω hc x₂, gaugeConj_isUnit_iff, case5511Matrix_def, isUnit_accMatrix_iff,
    det_block12, det_block13_of_x1_x4_zero rfl rfl, det_block23]
  dsimp only [case5511Params]; simp [hω0]
/-- Characteristic polynomial of `case5511Matrix`: `(X - 1)^6 * (X + C ω)^3`,
with eigenvalue `-ω` of multiplicity `3`. -/
theorem charpoly_case5511Matrix [Field K] {ω c : K} (hω : ω ^ 2 + ω + 1 = 0)
    (hc : c ≠ 0) (x₂ : K) :
    (case5511Matrix ω c x₂).charpoly = (X - 1) ^ 6 * (X + C ω) ^ 3 := by
  have h4 : ω ^ 2 * ω ^ 2 = ω := by linear_combination (ω ^ 2 - ω) * hω
  rw [case5511_gauge ω hc x₂, gaugeConj_charpoly, case5511Matrix_def, charpoly_accMatrix,
    charpoly_block12, charpoly_block13_of_x1_x4_zero rfl rfl, charpoly_block23]
  dsimp only [case5511Params]
  simp only [div_one, one_pow, one_mul, mul_one, h4, map_one, map_zero, map_sub]; ring1

/-- `case5512Matrix` satisfies additive charge conservation. -/
theorem isACC_case5512Matrix [Field K] (ς c x₂ : K) : IsACC (case5512Matrix ς c x₂) :=
  isACC_toMatrix _
/-- Braid Yang–Baxter soundness of `case5512Matrix` when `ς ^ 2 = -1` and `c ≠ 0`. -/
theorem braidAnomaly_case5512Matrix [Field K] {ς c : K} (hς : ς ^ 2 = -1)
    (hc : c ≠ 0) (x₂ : K) : braidAnomaly (case5512Matrix ς c x₂) = 0 := by
  have h3 : ς ^ 3 = -ς := by linear_combination ς * hς
  rw [case5512_gauge ς hc x₂, braidAnomaly_gaugeConj_eq_zero_iff _ (isACC_case5512Matrix _ _ _),
    case5512Matrix_def, braidAnomaly_eq_zero_iff_eqs109, eqs109_iff,
    eqsOneTerm_iff, eqsTwoTerm_iff, eqsThreeTerm_iff, eqsFourTerm_iff, eqsFiveTerm_iff]
  dsimp only [case5512Params]; simp only [div_one, one_pow, mul_one]
  repeat' apply And.intro
  all_goals
    first
    | ring1
    | (ring_nf; (repeat (first | rw [h3] | rw [hς])); ring1)
/-- Invertibility of `case5512Matrix` when `ς ^ 2 = -1` and `c ≠ 0`. -/
theorem isUnit_case5512Matrix [Field K] {ς c : K} (hς : ς ^ 2 = -1)
    (hc : c ≠ 0) (x₂ : K) : IsUnit (case5512Matrix ς c x₂) := by
  have hς0 : ς ≠ 0 := by intro h0; rw [h0] at hς; norm_num at hς
  rw [case5512_gauge ς hc x₂, gaugeConj_isUnit_iff, case5512Matrix_def, isUnit_accMatrix_iff,
    det_block12, det_block13_of_x1_x4_zero rfl rfl, det_block23]
  dsimp only [case5512Params]; simp [hς0]
/-- Characteristic polynomial of `case5512Matrix`: `(X - 1)^5 * (X - C ς)^4`. -/
theorem charpoly_case5512Matrix [Field K] (ς : K) {c : K} (hc : c ≠ 0) (x₂ : K) :
    (case5512Matrix ς c x₂).charpoly = (X - 1) ^ 5 * (X - C ς) ^ 4 := by
  rw [case5512_gauge ς hc x₂, gaugeConj_charpoly, case5512Matrix_def, charpoly_accMatrix,
    charpoly_block12, charpoly_block13_of_x1_x4_zero rfl rfl, charpoly_block23]
  dsimp only [case5512Params]
  simp only [div_one, one_pow, mul_one, neg_mul, one_mul, map_one, map_zero, map_add, map_neg]
  ring1

/-- `case57Matrix` satisfies additive charge conservation. -/
theorem isACC_case57Matrix [Field K] (ε b x₂ x₃ : K) : IsACC (case57Matrix ε b x₂ x₃) :=
  isACC_toMatrix _
/-- Braid Yang–Baxter soundness of `case57Matrix` when `ε ^ 2 = 1` and `b ≠ 0`. -/
theorem braidAnomaly_case57Matrix [Field K] {ε b : K} (hε : ε ^ 2 = 1)
    (hb : b ≠ 0) (x₂ x₃ : K) : braidAnomaly (case57Matrix ε b x₂ x₃) = 0 := by
  rw [case57_gauge ε hb x₂ x₃, braidAnomaly_gaugeConj_eq_zero_iff _ (isACC_case57Matrix _ _ _ _),
    case57Matrix_def, braidAnomaly_eq_zero_iff_eqs109, eqs109_iff,
    eqsOneTerm_iff, eqsTwoTerm_iff, eqsThreeTerm_iff, eqsFourTerm_iff, eqsFiveTerm_iff]
  dsimp only [case57Params]; simp only [div_one, one_pow]
  repeat' apply And.intro
  all_goals
    first
    | ring1
    | (ring_nf; rw [hε]; ring1)
/-- Invertibility of `case57Matrix` when `ε ^ 2 = 1` and `b ≠ 0`. -/
theorem isUnit_case57Matrix [Field K] {ε b : K} (hε : ε ^ 2 = 1)
    (hb : b ≠ 0) (x₂ x₃ : K) : IsUnit (case57Matrix ε b x₂ x₃) := by
  have hε0 : ε ≠ 0 := by intro h0; rw [h0] at hε; norm_num at hε
  rw [case57_gauge ε hb x₂ x₃, gaugeConj_isUnit_iff, case57Matrix_def, isUnit_accMatrix_iff,
    det_block12, det_block13_of_x1_x4_zero rfl rfl, det_block23]
  dsimp only [case57Params]; simp [hε0]
/-- General characteristic polynomial of `case57Matrix`: `(X - 1)^5 * (X + 1)^3 * (X - C ε)`. -/
theorem charpoly_case57Matrix [Field K] (ε : K) {b : K} (hb : b ≠ 0) (x₂ x₃ : K) :
    (case57Matrix ε b x₂ x₃).charpoly = (X - 1) ^ 5 * (X + 1) ^ 3 * (X - C ε) := by
  rw [case57_gauge ε hb x₂ x₃, gaugeConj_charpoly, case57Matrix_def, charpoly_accMatrix,
    charpoly_block12, charpoly_block13_of_x1_x4_zero rfl rfl, charpoly_block23]
  dsimp only [case57Params]; simp only [div_one, one_pow, mul_one, map_one, map_zero]; ring1
/-- Characteristic polynomial of `case57Matrix` for `ε = 1`: `(X - 1)^6 * (X + 1)^3`. -/
theorem charpoly_case57Matrix_one [Field K] {b : K} (hb : b ≠ 0) (x₂ x₃ : K) :
    (case57Matrix 1 b x₂ x₃).charpoly = (X - 1) ^ 6 * (X + 1) ^ 3 := by
  rw [charpoly_case57Matrix 1 hb x₂ x₃, map_one]; ring1
/-- Characteristic polynomial of `case57Matrix` for `ε = -1`: `(X - 1)^5 * (X + 1)^4`. -/
theorem charpoly_case57Matrix_neg_one [Field K] {b : K} (hb : b ≠ 0) (x₂ x₃ : K) :
    (case57Matrix (-1) b x₂ x₃).charpoly = (X - 1) ^ 5 * (X + 1) ^ 4 := by
  rw [charpoly_case57Matrix (-1) hb x₂ x₃, map_neg, map_one]; ring1

end Case5Families

section SubcaseCompleteness
variable {K : Type*} [Field K]

private lemma eq_of_mul_sub_zero {a x y : K} (ha : a ≠ 0) (h : a * (x - y) = 0) : x = y :=
  sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)
private lemma zero_of_mul_zero {a x : K} (ha : a ≠ 0) (h : a * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left ha

/-- Nonexistence of invertible ACC Yang–Baxter solutions with block classes `(α, α')`
and `IsCase5`. -/
theorem no_sol_case51 {p : AccParams K} (heq : Eqs109 p) (hu : IsUnit p.toMatrix)
    (hc5 : IsCase5 p) (h12 : block2Class (block12 p) = .alpha)
    (h23 : block2Class (block23 p) = .alpha) : False := by
  obtain ⟨ha1, _, _, _, _⟩ := (isUnit_accMatrix_iff p).mp hu
  have hainv : p.a1⁻¹ ≠ 0 := inv_ne_zero ha1
  set q := scaleParams p.a1⁻¹ p
  have heq' : Eqs109 q := eqs109_scaleParams p.a1⁻¹ heq
  have hu' : IsUnit q.toMatrix := isUnit_scaleParams hainv hu
  have hc5' : IsCase5 q := isCase5_scaleParams hainv hc5
  have hqa1 : q.a1 = 1 := by dsimp only [q]; rw [scaleParams_def]; exact inv_mul_cancel₀ ha1
  have h12' : block2Class (block12 q) = .alpha := by
    rw [block2Class_block12_scaleParams hainv p, h12]
  have h23' : block2Class (block23 q) = .alpha := by
    rw [block2Class_block23_scaleParams hainv p, h23]
  have s12 := block12_class_spec heq' hu'; rw [h12', hqa1] at s12
  rcases s12 with ⟨ha12, hd12, hb12, hc12⟩
  have s23 := block23_class_spec heq' hu'; rw [h23'] at s23
  rcases s23 with ⟨ha23, hd23, hb23, hc23⟩
  obtain ⟨_, _, hdet13, _, ha3⟩ := (isUnit_accMatrix_iff q).mp hu'
  obtain ⟨hx1, _, hx3, hx4⟩ := (isCase5_iff q).mp hc5'
  have h85 := heq'.a85; rw [hb12, hc12, hb23, hc23, ha12, ha23] at h85
  have hqa3 : q.a3 = 1 := eq_of_mul_sub_zero ha3 (by linear_combination -h85)
  rw [hqa3] at ha23 hd23
  have h86 := heq'.a86; rw [hx1, hx4, ha12, hb12, hc12] at h86
  have h106 := heq'.a106; rw [hd12, ha23, hc23, hb12] at h106
  have h108 := heq'.a108; rw [hc12, hb23, hd23, ha12] at h108
  have hdet0 : q.x3 * (block13 q).det = 0 := by
    rw [det_block13_of_x1_x4_zero hx1 hx4]
    linear_combination q.a2 * q.a13 * h106 + q.a2 * q.b13 * h108 -
      q.a2 * (q.x3 * q.a13 - q.x2 * q.b13) * h86
  exact mul_ne_zero hx3 hdet13 hdet0

/-- Completeness for `(α, β')` with `a₁ = 1`: every invertible `IsCase5` solution equals
`case521Params` or `case522Params` with `b * c ≠ 1`. -/
theorem case52_complete {p : AccParams K} (heq : Eqs109 p) (hu : IsUnit p.toMatrix)
    (hc5 : IsCase5 p) (ha1 : p.a1 = 1) (h12 : block2Class (block12 p) = .alpha)
    (h23 : block2Class (block23 p) = .beta) :
    p.b23 ≠ 0 ∧ p.c23 ≠ 0 ∧ p.b23 * p.c23 ≠ 1 ∧ p.x3 ≠ 0 ∧
      (p = case521Params p.b23 p.c23 p.x3 ∨ p = case522Params p.b23 p.c23 p.x3) := by
  have s12 := block12_class_spec heq hu; rw [h12, ha1] at s12
  rcases s12 with ⟨ha12, hd12, hb12, hc12⟩
  have s23 := block23_class_spec heq hu; rw [h23] at s23
  rcases s23 with ⟨_, hd23, hbc23, ha23_ne⟩
  have hb23 : p.b23 ≠ 0 := left_ne_zero_of_mul hbc23
  have hc23 : p.c23 ≠ 0 := right_ne_zero_of_mul hbc23
  obtain ⟨_, _, _, _, ha3⟩ := (isUnit_accMatrix_iff p).mp hu
  obtain ⟨hx1, hx2, hx3, hx4⟩ := (isCase5_iff p).mp hc5
  have h39 := (mul_eq_zero.mp heq.a39).resolve_left hx2; rw [hd23] at h39
  have hc13_a3 : p.c13 * p.a3 = p.c23 ^ 2 := by linear_combination h39
  have h43 := (mul_eq_zero.mp heq.a43).resolve_left hx3; rw [hd23] at h43
  have hb13_c23 : p.c23 * p.b13 = p.a3 * p.b23 := by linear_combination h43
  have hb13_ne : p.b13 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hb13_c23; exact mul_ne_zero ha3 hb23 hb13_c23.symm
  have h58 := heq.a58; rw [hx1, ha12, hd23] at h58
  have hd13 : p.d13 = 0 := zero_of_mul_zero hb13_ne (by linear_combination h58)
  have h76 := heq.a76; rw [hd13, ha1, hd12] at h76
  have ha2 : p.a2 = 1 := eq_of_mul_sub_zero hx3 (by linear_combination h76)
  have h54 := heq.a54; rw [hx1, hd23, ha12] at h54
  have ha13 : p.a13 = p.a23 := eq_of_mul_sub_zero hb23 (by linear_combination h54)
  have h85 := heq.a85; rw [hb12, hc12, ha12, ha13] at h85
  have ha23_val : p.a23 = 1 - p.b23 * p.c23 :=
    eq_of_mul_sub_zero ha23_ne (by linear_combination -h85)
  have hbc_ne1 : p.b23 * p.c23 ≠ 1 := fun h1 ↦ ha23_ne (by rw [ha23_val, h1, sub_self])
  have h104 := heq.a104; rw [ha2, hd12, hd13, ha1, hc12] at h104
  have hx2_c13 : p.x2 = -p.x3 * p.c13 := by linear_combination h104
  have h30 := (mul_eq_zero.mp heq.a30).resolve_left ha23_ne; rw [ha23_val] at h30
  have hquad : (p.a3 - 1) * (p.a3 + p.b23 * p.c23) = 0 := by linear_combination -h30
  refine ⟨hb23, hc23, hbc_ne1, hx3, ?_⟩
  rcases mul_eq_zero.mp hquad with ha3_1 | ha3_2
  · left
    have ha3_eq : p.a3 = 1 := sub_eq_zero.mp ha3_1
    rw [ha3_eq, mul_one] at hc13_a3; rw [ha3_eq, one_mul] at hb13_c23
    have hb13_val : p.b13 = p.b23 / p.c23 := by field_simp [hc23]; linear_combination hb13_c23
    apply AccParams.ext <;> simp [case521Params, ha1, ha12, hb12, hc12, hd12, ha13, ha23_val,
      hx1, hx2_c13, hc13_a3, hb13_val, ha2, hx4, hd13, hd23, ha3_eq]
  · right
    have ha3_eq : p.a3 = -(p.b23 * p.c23) := eq_neg_of_add_eq_zero_left ha3_2
    have hc13_val : p.c13 = -p.c23 / p.b23 := by
      rw [ha3_eq] at hc13_a3; field_simp [hb23]
      exact eq_of_mul_sub_zero hc23 (by linear_combination -hc13_a3)
    have hb13_val : p.b13 = -p.b23 ^ 2 := by
      rw [ha3_eq] at hb13_c23
      exact eq_neg_of_add_eq_zero_left (zero_of_mul_zero hc23 (by linear_combination hb13_c23))
    have hx2_val : p.x2 = p.x3 * p.c23 / p.b23 := by rw [hx2_c13, hc13_val]; ring
    apply AccParams.ext <;> simp [case522Params, ha1, ha12, hb12, hc12, hd12, ha13, ha23_val,
      hx1, hx2_val, hc13_val, hb13_val, ha2, hx4, hd13, hd23, ha3_eq]

/-- Completeness for `(α, δ')` with `a₁ = 1`: every invertible `IsCase5` solution equals
`case53GenParams p.a3 p.c23 p.x2` with `p.a3 ^ 2 = 1` and `p.c23 ≠ 0`. -/
theorem case53_complete {p : AccParams K} (heq : Eqs109 p) (hu : IsUnit p.toMatrix)
    (hc5 : IsCase5 p) (ha1 : p.a1 = 1) (h12 : block2Class (block12 p) = .alpha)
    (h23 : block2Class (block23 p) = .delta) :
    p.a3 ^ 2 = 1 ∧ p.c23 ≠ 0 ∧ p.x2 ≠ 0 ∧ p = case53GenParams p.a3 p.c23 p.x2 := by
  have s12 := block12_class_spec heq hu; rw [h12, ha1] at s12
  rcases s12 with ⟨ha12, hd12, hb12, hc12⟩
  have s23 := block23_class_spec heq hu; rw [h23] at s23
  rcases s23 with ⟨ha23, hd23, hbc23⟩
  have hb23 : p.b23 ≠ 0 := left_ne_zero_of_mul hbc23
  have hc23 : p.c23 ≠ 0 := right_ne_zero_of_mul hbc23
  obtain ⟨hx1, hx2, hx3, hx4⟩ := (isCase5_iff p).mp hc5
  have h54 := heq.a54; rw [hx1, hd23, ha12, ha23] at h54
  have ha13 : p.a13 = 0 := zero_of_mul_zero hb23 (by linear_combination h54)
  have h62 := heq.a62; rw [hx4, hd12, hd23, ha23] at h62
  have hd13 : p.d13 = 0 := zero_of_mul_zero hb23 (by linear_combination h62)
  have h76 := heq.a76; rw [hd13, ha1, hd12] at h76
  have ha2 : p.a2 = 1 := eq_of_mul_sub_zero hx3 (by linear_combination h76)
  have h102 := heq.a102; rw [ha1, hb12, ha2, ha12, hd13, ha13] at h102
  have hx3_val : p.x3 = -p.x2 * p.b13 := by linear_combination h102
  have h104 := heq.a104; rw [ha2, hd12, hd13, ha1, hc12, hx3_val] at h104
  have hbc13 : p.b13 * p.c13 = 1 := eq_of_mul_sub_zero hx2 (by linear_combination -h104)
  have h91 := heq.a91; rw [hx1, ha12, hd23, ha13] at h91
  have hbc23_one : p.b23 * p.c23 = 1 := by linear_combination hbc13 - h91
  have h39 := (mul_eq_zero.mp heq.a39).resolve_left hx2; rw [hd23] at h39
  have h40 := (mul_eq_zero.mp heq.a40).resolve_left hx2; rw [ha23] at h40
  have hc13_val : p.c13 = p.a3 * p.c23 ^ 2 := by
    linear_combination p.c23 * h40 - p.c13 * hbc23_one
  have ha3_sq : p.a3 ^ 2 = 1 := by
    rw [hc13_val] at h39
    exact eq_of_mul_sub_zero (pow_ne_zero 2 hc23) (by linear_combination h39)
  have hb13_val : p.b13 = p.a3 / p.c23 ^ 2 := by
    rw [hc13_val] at hbc13; field_simp [hc23]
    linear_combination p.a3 * hbc13 - p.b13 * p.c23 ^ 2 * ha3_sq
  have hb23_val : p.b23 = 1 / p.c23 := by field_simp [hc23]; linear_combination hbc23_one
  have hx3_gen : p.x3 = -p.x2 * p.a3 / p.c23 ^ 2 := by rw [hx3_val, hb13_val]; ring
  refine ⟨ha3_sq, hc23, hx2, ?_⟩
  apply AccParams.ext <;> simp [case53GenParams, ha1, ha12, hb12, hc12, hd12, ha13, hx1,
    hb13_val, ha2, hx3_gen, hc13_val, hx4, hd13, ha23, hb23_val, hd23]

/-- Completeness for `(β, β')` with `a₁ = 1`: every invertible `IsCase5` solution equals
`case54aParams` or `case54bParams` with `b * c ≠ 1`. -/
theorem case54_complete {p : AccParams K} (heq : Eqs109 p) (hu : IsUnit p.toMatrix)
    (hc5 : IsCase5 p) (ha1 : p.a1 = 1) (h12 : block2Class (block12 p) = .beta)
    (h23 : block2Class (block23 p) = .beta) :
    p.b12 ≠ 0 ∧ p.c12 ≠ 0 ∧ p.b12 * p.c12 ≠ 1 ∧ p.x3 ≠ 0 ∧
      (p = case54aParams p.b12 p.c12 p.x3 ∨ p = case54bParams p.b12 p.c12 p.x3) := by
  have s12 := block12_class_spec heq hu; rw [h12, ha1, div_one] at s12
  rcases s12 with ⟨ha12_val, hd12, hbc12, ha12_ne⟩
  have hb12 : p.b12 ≠ 0 := left_ne_zero_of_mul hbc12
  have hc12 : p.c12 ≠ 0 := right_ne_zero_of_mul hbc12
  have hbc12_ne1 : p.b12 * p.c12 ≠ 1 := fun h1 ↦ ha12_ne (by rw [ha12_val, h1, sub_self])
  have s23 := block23_class_spec heq hu; rw [h23] at s23
  rcases s23 with ⟨_, hd23, _, ha23_ne⟩
  obtain ⟨_, _, hdet13, _, ha3⟩ := (isUnit_accMatrix_iff p).mp hu
  obtain ⟨hx1, hx2, hx3, hx4⟩ := (isCase5_iff p).mp hc5
  have ha2_ne : p.a2 ≠ 0 :=
    left_ne_zero_of_mul (by rwa [det_block13_of_x1_x4_zero hx1 hx4] at hdet13)
  have h38 := (mul_eq_zero.mp heq.a38).resolve_left hx2; rw [ha1, hd12] at h38
  have hc13 : p.c13 = p.c12 ^ 2 := by linear_combination h38
  have hc13_ne : p.c13 ≠ 0 := by rw [hc13]; exact pow_ne_zero 2 hc12
  have h39 := (mul_eq_zero.mp heq.a39).resolve_left hx2; rw [hd23, hc13] at h39
  have h61 := heq.a61; rw [hx4, hd23] at h61
  have hd13 : p.d13 = 0 :=
    zero_of_mul_zero (mul_ne_zero hc13_ne ha12_ne) (by linear_combination h61)
  have h41 := (mul_eq_zero.mp heq.a41).resolve_left hx3; rw [ha1, hd12] at h41
  have hb13_c12 : p.c12 * p.b13 = p.b12 := by linear_combination -h41
  have hb13_val : p.b13 = p.b12 / p.c12 := by field_simp [hc12]; linear_combination hb13_c12
  have h78 := heq.a78; rw [hd12, hd13] at h78
  have ha13 : p.a13 = p.a12 :=
    eq_of_mul_sub_zero (mul_ne_zero hx3 hc12) (by linear_combination h78)
  have h82 := (mul_eq_zero.mp heq.a82).resolve_left hx3; rw [hd12, hd23] at h82
  have hb23_eq : p.b23 = p.b12 := eq_of_mul_sub_zero ha2_ne (by linear_combination -h82)
  have h43 := (mul_eq_zero.mp heq.a43).resolve_left hx3; rw [hd23, hb23_eq] at h43
  have hc23_a3 : p.c23 = p.a3 * p.c12 :=
    eq_of_mul_sub_zero hb12 (by linear_combination p.c12 * h43 - p.c23 * hb13_c12)
  have ha3_eq : p.a3 = 1 := by
    rw [hc23_a3] at h39
    exact eq_of_mul_sub_zero (mul_ne_zero (pow_ne_zero 2 hc12) ha3) (by linear_combination -h39)
  have hc23_eq : p.c23 = p.c12 := by rw [hc23_a3, ha3_eq, one_mul]
  have h30 := (mul_eq_zero.mp heq.a30).resolve_left ha23_ne
  rw [ha3_eq, hb23_eq, hc23_eq] at h30
  have ha23_val : p.a23 = 1 - p.b12 * p.c12 := by linear_combination h30
  have h74 := heq.a74; rw [ha1, ha13, hc13] at h74
  have hx2_a2 : p.x2 * p.a2 + p.x3 * p.c12 ^ 2 = 0 :=
    zero_of_mul_zero ha12_ne (by linear_combination -h74)
  have h86 := heq.a86; rw [hx1, hx4] at h86
  have h86' : -p.a12 * p.a2 - p.b12 * p.c12 + p.a2 ^ 2 = 0 :=
    zero_of_mul_zero ha12_ne (by linear_combination h86)
  rw [ha12_val] at h86'
  have hquad : (p.a2 - 1) * (p.a2 + p.b12 * p.c12) = 0 := by linear_combination h86'
  refine ⟨hb12, hc12, hbc12_ne1, hx3, ?_⟩
  rcases mul_eq_zero.mp hquad with ha2_1 | ha2_2
  · left
    have ha2_eq : p.a2 = 1 := sub_eq_zero.mp ha2_1
    have hx2_eq : p.x2 = -p.x3 * p.c12 ^ 2 := by rw [ha2_eq] at hx2_a2; linear_combination hx2_a2
    apply AccParams.ext <;> simp [case54aParams, ha1, ha12_val, hd12, ha13, hx1, hb13_val,
      hx2_eq, ha2_eq, hc13, hx4, hd13, ha23_val, hb23_eq, hc23_eq, hd23, ha3_eq]
  · right
    have ha2_eq : p.a2 = -(p.b12 * p.c12) := eq_neg_of_add_eq_zero_left ha2_2
    have hx2_eq : p.x2 = p.x3 * p.c12 / p.b12 := by
      rw [ha2_eq] at hx2_a2; field_simp [hb12]
      exact eq_of_mul_sub_zero hc12 (by linear_combination -hx2_a2)
    apply AccParams.ext <;> simp [case54bParams, ha1, ha12_val, hd12, ha13, hx1, hb13_val,
      hx2_eq, ha2_eq, hc13, hx4, hd13, ha23_val, hb23_eq, hc23_eq, hd23, ha3_eq]

/-- Dichotomy for `block12` of class `beta` in `IsCase5`: `a₁₃` and `d₁₃` cannot both vanish
and cannot both be nonzero. -/
theorem case55_a13_d13_dichotomy {p : AccParams K} (heq : Eqs109 p) (hu : IsUnit p.toMatrix)
    (hc5 : IsCase5 p) (h12 : block2Class (block12 p) = .beta) :
    (p.a13 = 0 ∧ p.d13 ≠ 0) ∨ (p.d13 = 0 ∧ p.a13 ≠ 0) := by
  have s12 := block12_class_spec heq hu; rw [h12] at s12
  rcases s12 with ⟨_, hd12, hbc12, ha12_ne⟩
  have hb12 : p.b12 ≠ 0 := left_ne_zero_of_mul hbc12
  have hc12 : p.c12 ≠ 0 := right_ne_zero_of_mul hbc12
  obtain ⟨ha1, _, _, _, _⟩ := (isUnit_accMatrix_iff p).mp hu
  obtain ⟨hx1, hx2, hx3, _⟩ := (isCase5_iff p).mp hc5
  have h29 := (mul_eq_zero.mp heq.a29).resolve_left ha12_ne
  have h38 := (mul_eq_zero.mp heq.a38).resolve_left hx2; rw [hd12] at h38
  have h41 := (mul_eq_zero.mp heq.a41).resolve_left hx3; rw [hd12] at h41
  have hbc13 : p.b13 * p.c13 = p.b12 * p.c12 :=
    eq_of_mul_sub_zero (mul_ne_zero ha1 hc12)
      (by linear_combination p.b13 * p.c12 * h38 - p.c12 ^ 2 * h41)
  have h52 := heq.a52; rw [hx1] at h52
  have ha13_a12 : p.a13 * (p.a13 - p.a12) = 0 :=
    zero_of_mul_zero ha1 (by linear_combination h52 + p.a13 * h29 - p.a13 * hbc13)
  have h78 := heq.a78; rw [hd12] at h78
  by_cases ha13 : p.a13 = 0
  · exact Or.inl ⟨ha13, fun hd13 ↦ mul_ne_zero (mul_ne_zero hx3 hc12) ha12_ne
      (by rw [ha13, hd13] at h78; linear_combination -h78)⟩
  · have ha13_eq : p.a13 = p.a12 := eq_of_mul_sub_zero ha13 ha13_a12
    rw [ha13_eq] at h78
    exact Or.inr ⟨zero_of_mul_zero (mul_ne_zero hx2 hb12) (by linear_combination -h78), ha13⟩

/-- Completeness for `(β, γ')` with `a₁ = 1`, `a₁₃ = 0`, `d₁₃ ≠ 0`: every invertible `IsCase5`
solution equals `case5511Params` or `case5512Params`. -/
theorem case551_complete {p : AccParams K} (heq : Eqs109 p) (hu : IsUnit p.toMatrix)
    (hc5 : IsCase5 p) (ha1 : p.a1 = 1) (h12 : block2Class (block12 p) = .beta)
    (h23 : block2Class (block23 p) = .gamma) (ha13 : p.a13 = 0) (hd13_ne : p.d13 ≠ 0) :
    p.c12 ≠ 0 ∧ p.x2 ≠ 0 ∧
      (((p.b12 * p.c12) ^ 2 + p.b12 * p.c12 + 1 = 0 ∧ p.b12 * p.c12 ≠ 1 ∧
          p = case5511Params (p.b12 * p.c12) p.c12 p.x2) ∨
       (p.a3 ^ 2 = -1 ∧ p.a3 + 1 ≠ 0 ∧ p = case5512Params p.a3 p.c12 p.x2)) := by
  have s12 := block12_class_spec heq hu; rw [h12, ha1, div_one] at s12
  rcases s12 with ⟨ha12_val, hd12, hbc12, ha12_ne⟩
  have hb12 : p.b12 ≠ 0 := left_ne_zero_of_mul hbc12
  have hc12 : p.c12 ≠ 0 := right_ne_zero_of_mul hbc12
  have s23 := block23_class_spec heq hu; rw [h23] at s23
  rcases s23 with ⟨ha23, _, hbc23, hd23_ne⟩
  have hb23 : p.b23 ≠ 0 := left_ne_zero_of_mul hbc23
  obtain ⟨_, _, _, _, ha3⟩ := (isUnit_accMatrix_iff p).mp hu
  obtain ⟨hx1, hx2, hx3, hx4⟩ := (isCase5_iff p).mp hc5
  have h38 := (mul_eq_zero.mp heq.a38).resolve_left hx2; rw [ha1, hd12] at h38
  have hc13 : p.c13 = p.c12 ^ 2 := by linear_combination h38
  have h41 := (mul_eq_zero.mp heq.a41).resolve_left hx3; rw [ha1, hd12] at h41
  have hb13_c12 : p.c12 * p.b13 = p.b12 := by linear_combination -h41
  have hbc13 : p.b13 * p.c13 = p.b12 * p.c12 := by rw [hc13]; linear_combination p.c12 * hb13_c12
  have h44 := (mul_eq_zero.mp heq.a44).resolve_left hx3; rw [ha23] at h44
  have ha3_b13 : p.a3 * p.b13 = p.b23 ^ 2 := by linear_combination h44
  have h40 := (mul_eq_zero.mp heq.a40).resolve_left hx2; rw [ha23] at h40
  have hc13_b23 : p.c13 * p.b23 = p.c23 * p.a3 := by linear_combination h40
  have hbc23_eq : p.b23 * p.c23 = p.b12 * p.c12 :=
    eq_of_mul_sub_zero (mul_ne_zero ha3 hb23)
      (by linear_combination -p.c13 * p.b23 * ha3_b13 - p.b23 ^ 2 * hc13_b23 +
        p.a3 * p.b23 * hbc13)
  have h66 := heq.a66; rw [hx4, ha1] at h66
  have hd13_val : p.d13 = 1 - p.b12 * p.c12 :=
    eq_of_mul_sub_zero hd13_ne (by linear_combination h66 - p.d13 * hbc13)
  have h63 := heq.a63; rw [hx4, hd12] at h63
  have hd23_val : p.d23 = 1 - p.b12 * p.c12 :=
    (eq_of_mul_sub_zero (x := p.d23) (y := p.a12) (mul_ne_zero hb12 hd13_ne)
      (by linear_combination h63)).trans ha12_val
  have h74 := heq.a74; rw [ha1, ha13] at h74
  have ha2 : p.a2 = 1 := eq_of_mul_sub_zero (mul_ne_zero hx2 ha12_ne) (by linear_combination -h74)
  have h76 := heq.a76; rw [ha1, hd12] at h76
  have hx3_val : p.x3 = -p.x2 * p.b13 :=
    eq_of_mul_sub_zero hd13_ne (by linear_combination h76)
  have h82 := (mul_eq_zero.mp heq.a82).resolve_left hx3; rw [ha2, hd12, hd23_val] at h82
  have hb23_val : p.b23 = p.b12 ^ 2 * p.c12 := by linear_combination -h82
  have h32 := (mul_eq_zero.mp heq.a32).resolve_left hd23_ne
  have hquad : (p.a3 - 1) * (p.a3 + p.b12 * p.c12) = 0 := by
    linear_combination -h32 + hbc23_eq + p.a3 * hd23_val
  have ha3_bc4 : p.a3 * (p.b12 * p.c12) = (p.b12 * p.c12) ^ 4 := by
    rw [hb23_val] at ha3_b13
    linear_combination p.c12 ^ 2 * ha3_b13 - p.a3 * p.c12 * hb13_c12
  refine ⟨hc12, hx2, ?_⟩
  rcases mul_eq_zero.mp hquad with ha3_1 | ha3_2
  · left
    have ha3_eq : p.a3 = 1 := sub_eq_zero.mp ha3_1
    set ω := p.b12 * p.c12
    have hω1 : ω ≠ 1 := fun h1 ↦ ha12_ne (by rw [ha12_val]; exact sub_eq_zero.mpr h1.symm)
    have hω_eq : ω * (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      have h14 : ω = ω ^ 4 := by simpa [ha3_eq, ω] using ha3_bc4
      linear_combination -h14
    have hω_quad : ω ^ 2 + ω + 1 = 0 :=
      zero_of_mul_zero (mul_ne_zero hbc12 (sub_ne_zero.mpr hω1)) hω_eq
    have hb12_val : p.b12 = ω / p.c12 := (mul_div_cancel_right₀ p.b12 hc12).symm
    have hb13_val : p.b13 = ω / p.c12 ^ 2 := by
      field_simp [hc12]; linear_combination p.c12 * hb13_c12
    have hx3_ω : p.x3 = -p.x2 * ω / p.c12 ^ 2 := by rw [hx3_val, hb13_val]; ring
    have hb23_ω : p.b23 = ω ^ 2 / p.c12 := by rw [hb23_val]; field_simp [hc12]; ring
    have hc23_ω : p.c23 = p.c12 * ω ^ 2 := by
      rw [ha3_eq, mul_one, hc13, hb23_ω] at hc13_b23
      field_simp [hc12] at hc13_b23; linear_combination -hc13_b23
    refine ⟨hω_quad, hω1, ?_⟩
    apply AccParams.ext <;> simp [case5511Params, ha1, ha12_val, hb12_val, hd12, ha13, hx1,
      hb13_val, ha2, hx3_ω, hc13, hx4, hd13_val, ha23, hb23_ω, hc23_ω, hd23_val, ha3_eq]
  · right
    have hbc_ς : p.b12 * p.c12 = -p.a3 := by linear_combination ha3_2
    have hς1 : p.a3 + 1 ≠ 0 := fun h0 ↦ ha12_ne (by rw [ha12_val, hbc_ς]; linear_combination h0)
    have hς_sq : p.a3 ^ 2 = -1 := eq_neg_of_add_eq_zero_left
      (zero_of_mul_zero (pow_ne_zero 2 ha3) (by rw [hbc_ς] at ha3_bc4; linear_combination -ha3_bc4))
    have hb12_val : p.b12 = -p.a3 / p.c12 := by field_simp [hc12]; linear_combination hbc_ς
    have hb13_val : p.b13 = -p.a3 / p.c12 ^ 2 := by
      field_simp [hc12]; linear_combination p.c12 * hb13_c12 + hbc_ς
    have hx3_ς : p.x3 = p.x2 * p.a3 / p.c12 ^ 2 := by rw [hx3_val, hb13_val]; ring
    have hb23_ς : p.b23 = -1 / p.c12 := by
      rw [hb23_val]; field_simp [hc12]
      linear_combination (p.b12 * p.c12 - p.a3) * hbc_ς + hς_sq
    have hc23_ς : p.c23 = p.a3 * p.c12 := by
      rw [hc13, hb23_ς] at hc13_b23; field_simp [hc12] at hc13_b23
      exact eq_of_mul_sub_zero ha3 (by linear_combination -hc13_b23 - p.c12 * hς_sq)
    have ha12_ς : p.a12 = p.a3 + 1 := by rw [ha12_val, hbc_ς]; ring
    have hd13_ς : p.d13 = p.a3 + 1 := by rw [hd13_val, hbc_ς]; ring
    have hd23_ς : p.d23 = p.a3 + 1 := by rw [hd23_val, hbc_ς]; ring
    refine ⟨hς_sq, hς1, ?_⟩
    apply AccParams.ext <;> simp [case5512Params, ha1, ha12_ς, hb12_val, hd12, ha13, hx1,
      hb13_val, ha2, hx3_ς, hc13, hx4, hd13_ς, ha23, hb23_ς, hc23_ς, hd23_ς]

/-- Reduction of the `(β, γ')` branch `d₁₃ = 0, a₁₃ ≠ 0` to `a₁₃ = 0, d₁₃ ≠ 0` via `accSymZ`
(`02`-symmetry) followed by scaling by `p.a3⁻¹`. -/
theorem case552_rev02_reduces_to_551 {p : AccParams K} (heq : Eqs109 p)
    (hu : IsUnit p.toMatrix) (hc5 : IsCase5 p) (h12 : block2Class (block12 p) = .beta)
    (h23 : block2Class (block23 p) = .gamma) (hd13 : p.d13 = 0) (ha13 : p.a13 ≠ 0) :
    let q := scaleParams p.a3⁻¹ (symParams accSymZ p)
    Eqs109 q ∧ IsUnit q.toMatrix ∧ IsCase5 q ∧ q.a1 = 1 ∧
      block2Class (block12 q) = .beta ∧ block2Class (block23 q) = .gamma ∧
      q.a13 = 0 ∧ q.d13 ≠ 0 := by
  obtain ⟨_, _, _, _, ha3⟩ := (isUnit_accMatrix_iff p).mp hu
  have ha3i : p.a3⁻¹ ≠ 0 := inv_ne_zero ha3
  dsimp only
  have heqZ : Eqs109 (symParams accSymZ p) := (eqs109_symParams_iff accSymZ p).mpr heq
  have huZ : IsUnit (symParams accSymZ p).toMatrix := (isUnit_symParams_iff accSymZ p).mpr hu
  have hc5Z : IsCase5 (symParams accSymZ p) := by
    rw [symParams_accSymZ, isCase5_rev02Params_iff]; exact hc5
  refine ⟨eqs109_scaleParams p.a3⁻¹ heqZ, isUnit_scaleParams ha3i huZ,
    isCase5_scaleParams ha3i hc5Z, ?_, ?_, ?_, ?_, ?_⟩
  · rw [symParams_accSymZ, rev02Params_def, scaleParams_def]; exact inv_mul_cancel₀ ha3
  · rw [block2Class_block12_scaleParams ha3i, symParams_accSymZ, block2Class_block12_rev02Params,
      h23]; rfl
  · rw [block2Class_block23_scaleParams ha3i, symParams_accSymZ, block2Class_block23_rev02Params,
      h12]; rfl
  · rw [symParams_accSymZ, rev02Params_def, scaleParams_def, hd13, mul_zero]
  · rw [symParams_accSymZ, rev02Params_def, scaleParams_def]; exact mul_ne_zero ha3i ha13

/-- Nonexistence of invertible ACC Yang–Baxter solutions with block classes `(β, δ')`
and `IsCase5`. -/
theorem no_sol_case56 {p : AccParams K} (heq : Eqs109 p) (hu : IsUnit p.toMatrix)
    (hc5 : IsCase5 p) (h12 : block2Class (block12 p) = .beta)
    (h23 : block2Class (block23 p) = .delta) : False := by
  have s12 := block12_class_spec heq hu; rw [h12] at s12
  rcases s12 with ⟨_, hd12, hbc12, ha12_ne⟩
  have hb12 : p.b12 ≠ 0 := left_ne_zero_of_mul hbc12
  have hc12 : p.c12 ≠ 0 := right_ne_zero_of_mul hbc12
  have s23 := block23_class_spec heq hu; rw [h23] at s23
  rcases s23 with ⟨ha23, hd23, hbc23⟩
  have hb23 : p.b23 ≠ 0 := left_ne_zero_of_mul hbc23
  obtain ⟨hx1, _, hx3, hx4⟩ := (isCase5_iff p).mp hc5
  have h54 := heq.a54; rw [hx1, hd23, ha23] at h54
  have ha13 : p.a13 = 0 := zero_of_mul_zero (mul_ne_zero hb23 ha12_ne) (by linear_combination h54)
  have h63 := heq.a63; rw [hx4, hd12, hd23] at h63
  have hd13 : p.d13 = 0 := zero_of_mul_zero (mul_ne_zero hb12 ha12_ne) (by linear_combination -h63)
  have h78 := heq.a78; rw [hd12, hd13, ha13] at h78
  exact mul_ne_zero (mul_ne_zero hx3 hc12) ha12_ne (by linear_combination -h78)

/-- Completeness for `(δ, δ')` with `a₁ = 1`: every invertible `IsCase5` solution equals
`case57Params p.a2 p.b12 p.x2 p.x3` with `p.a2 ^ 2 = 1` and `p.b12 ≠ 0`. -/
theorem case57_complete {p : AccParams K} (heq : Eqs109 p) (hu : IsUnit p.toMatrix)
    (hc5 : IsCase5 p) (ha1 : p.a1 = 1) (h12 : block2Class (block12 p) = .delta)
    (h23 : block2Class (block23 p) = .delta) :
    p.a2 ^ 2 = 1 ∧ p.b12 ≠ 0 ∧ p.x2 ≠ 0 ∧ p.x3 ≠ 0 ∧
      p = case57Params p.a2 p.b12 p.x2 p.x3 := by
  have s12 := block12_class_spec heq hu; rw [h12] at s12
  rcases s12 with ⟨ha12, hd12, hbc12⟩
  have hb12 : p.b12 ≠ 0 := left_ne_zero_of_mul hbc12
  have hc12 : p.c12 ≠ 0 := right_ne_zero_of_mul hbc12
  have s23 := block23_class_spec heq hu; rw [h23] at s23
  rcases s23 with ⟨ha23, hd23, _⟩
  obtain ⟨_, _, hdet13, _, _⟩ := (isUnit_accMatrix_iff p).mp hu
  obtain ⟨hx1, hx2, hx3, hx4⟩ := (isCase5_iff p).mp hc5
  have ha2_ne : p.a2 ≠ 0 :=
    left_ne_zero_of_mul (by rwa [det_block13_of_x1_x4_zero hx1 hx4] at hdet13)
  have h81 := (mul_eq_zero.mp heq.a81).resolve_left hx2; rw [ha12, ha23] at h81
  have hc23_eq : p.c23 = p.c12 := eq_of_mul_sub_zero ha2_ne (by linear_combination -h81)
  have h82 := (mul_eq_zero.mp heq.a82).resolve_left hx3; rw [hd12, hd23] at h82
  have hb23_eq : p.b23 = p.b12 := eq_of_mul_sub_zero ha2_ne (by linear_combination -h82)
  have h38 := (mul_eq_zero.mp heq.a38).resolve_left hx2; rw [ha1, hd12] at h38
  have hc13_eq : p.c13 = p.c12 ^ 2 := by linear_combination h38
  have h42 := (mul_eq_zero.mp heq.a42).resolve_left hx3; rw [ha1, ha12] at h42
  have hb13_eq : p.b13 = p.b12 ^ 2 := by linear_combination h42
  have h39 := (mul_eq_zero.mp heq.a39).resolve_left hx2; rw [hd23, hc13_eq, hc23_eq] at h39
  have ha3_eq : p.a3 = 1 := eq_of_mul_sub_zero (pow_ne_zero 2 hc12) (by linear_combination h39)
  have h40 := (mul_eq_zero.mp heq.a40).resolve_left hx2
  rw [ha23, hc13_eq, hb23_eq, hc23_eq, ha3_eq] at h40
  have hbc_one : p.b12 * p.c12 = 1 := eq_of_mul_sub_zero hc12 (by linear_combination h40)
  have hbc13_one : p.c13 * p.b13 = 1 := by
    rw [hc13_eq, hb13_eq]; linear_combination (p.b12 * p.c12 + 1) * hbc_one
  have h52 := heq.a52; rw [hx1, ha1, hbc13_one] at h52
  have ha13 : p.a13 = 0 := sq_eq_zero_iff.mp (by linear_combination h52)
  have h66 := heq.a66; rw [hx4, ha1, hbc13_one] at h66
  have hd13 : p.d13 = 0 := sq_eq_zero_iff.mp (by linear_combination h66)
  have h106 := heq.a106; rw [hd12, ha23, hc23_eq] at h106
  have ha2_sq : p.a2 ^ 2 = 1 :=
    eq_of_mul_sub_zero hx3 (by linear_combination h106 + p.x3 * hbc_one)
  have hc12_val : p.c12 = 1 / p.b12 := by field_simp [hb12]; linear_combination hbc_one
  have hc13_val : p.c13 = 1 / p.b12 ^ 2 := by rw [hc13_eq, hc12_val]; ring
  refine ⟨ha2_sq, hb12, hx2, hx3, ?_⟩
  apply AccParams.ext <;> simp [case57Params, ha1, ha12, hc12_val, hd12, ha13, hx1, hb13_eq,
    hc13_val, hx4, hd13, ha23, hb23_eq, hc23_eq, hd23, ha3_eq]

/-- Complete classification of invertible ACC braid Yang–Baxter solutions satisfying `IsCase5`:
every such `9 × 9` matrix `M` is equivalent via `Kˣ` scaling and
`{1, accSymL, accSymZ, accSymL * accSymZ}` to one of the seven non-redundant families
(`case521Matrix`, `case522Matrix`, `case54aMatrix`, `case54bMatrix`, `case5511Matrix`,
`case5512Matrix`, or `case57Matrix`). -/
theorem case5_complete {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hacc : IsACC M) (hu : IsUnit M) (hybe : braidAnomaly M = 0)
    (hc5 : IsCase5 (AccParams.ofMatrix M)) :
    ∃ (s : Kˣ) (g : accSymGroup),
      g ∈ ({1, accSymL, accSymZ, accSymL * accSymZ} : Set accSymGroup) ∧
      let N := scaleMatrix (s : K) (applyEntryPerm g.1 M)
      (∃ b c x₃ : K, b ≠ 0 ∧ c ≠ 0 ∧ x₃ ≠ 0 ∧ N = case521Matrix b c x₃) ∨
      (∃ b c x₃ : K, b ≠ 0 ∧ c ≠ 0 ∧ x₃ ≠ 0 ∧ N = case522Matrix b c x₃) ∨
      (∃ b c x₃ : K, b ≠ 0 ∧ c ≠ 0 ∧ b * c ≠ 1 ∧ x₃ ≠ 0 ∧ N = case54aMatrix b c x₃) ∨
      (∃ b c x₃ : K, b ≠ 0 ∧ c ≠ 0 ∧ b * c ≠ 1 ∧ x₃ ≠ 0 ∧ N = case54bMatrix b c x₃) ∨
      (∃ ω c x₂ : K, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₂ ≠ 0 ∧
        N = case5511Matrix ω c x₂) ∨
      (∃ ς c x₂ : K, ς ^ 2 = -1 ∧ ς + 1 ≠ 0 ∧ c ≠ 0 ∧ x₂ ≠ 0 ∧
        N = case5512Matrix ς c x₂) ∨
      (∃ ε b x₂ x₃ : K, ε ^ 2 = 1 ∧ b ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧
        N = case57Matrix ε b x₂ x₃) := by
  set p₀ := AccParams.ofMatrix M
  have hp₀M : p₀.toMatrix = M := AccParams.toMatrix_ofMatrix hacc
  have heq₀ : Eqs109 p₀ := (braidAnomaly_eq_zero_iff_eqs109 p₀).mp (by rwa [hp₀M])
  have hu₀ : IsUnit p₀.toMatrix := by rwa [hp₀M]
  obtain ⟨g, hg, hcanon, hc5g⟩ := case5_block_orbit_reduction p₀
  set p₁ := symParams g p₀
  have heq₁ : Eqs109 p₁ := (eqs109_symParams_iff g p₀).mpr heq₀
  have hu₁ : IsUnit p₁.toMatrix := (isUnit_symParams_iff g p₀).mpr hu₀
  have hc5₁ : IsCase5 p₁ := hc5g.mpr hc5
  obtain ⟨ha1₁, _, _, _, _⟩ := (isUnit_accMatrix_iff p₁).mp hu₁
  have hainv : p₁.a1⁻¹ ≠ 0 := inv_ne_zero ha1₁
  set s₁ : Kˣ := Units.mk0 p₁.a1⁻¹ hainv
  set q := scaleParams (s₁ : K) p₁
  have hqM : q.toMatrix = scaleMatrix (s₁ : K) (applyEntryPerm g.1 M) := by
    rw [toMatrix_scaleParams, toMatrix_symParams, hp₀M]
  have heq : Eqs109 q := eqs109_scaleParams (s₁ : K) heq₁
  have huq : IsUnit q.toMatrix := isUnit_scaleParams hainv hu₁
  have hc5q : IsCase5 q := isCase5_scaleParams hainv hc5₁
  have hqa1 : q.a1 = 1 := by dsimp only [q]; rw [scaleParams_def]; exact inv_mul_cancel₀ ha1₁
  have hb12q : block2Class (block12 q) = block2Class (block12 p₁) :=
    block2Class_block12_scaleParams hainv p₁
  have hb23q : block2Class (block23 q) = block2Class (block23 p₁) :=
    block2Class_block23_scaleParams hainv p₁
  rw [isCanonicalBlockPair_iff, ← hb12q, ← hb23q, Prod.ext_iff, Prod.ext_iff, Prod.ext_iff,
    Prod.ext_iff, Prod.ext_iff, Prod.ext_iff, Prod.ext_iff] at hcanon
  rcases hcanon with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (no_sol_case51 heq huq hc5q h1 h2).elim
  · obtain ⟨hb, hc, _, hx3, hsol | hsol⟩ := case52_complete heq huq hc5q hqa1 h1 h2
    · exact ⟨s₁, g, hg, Or.inl ⟨q.b23, q.c23, q.x3, hb, hc, hx3,
        hqM.symm.trans ((congrArg AccParams.toMatrix hsol).trans (case521Matrix_def _ _ _).symm)⟩⟩
    · exact ⟨s₁, g, hg, Or.inr (Or.inl ⟨q.b23, q.c23, q.x3, hb, hc, hx3,
        hqM.symm.trans ((congrArg AccParams.toMatrix hsol).trans (case522Matrix_def _ _ _).symm)⟩)⟩
  · obtain ⟨ha3_sq, hc23, hx2, hsol⟩ := case53_complete heq huq hc5q hqa1 h1 h2
    have hci : q.c23⁻¹ ≠ 0 := inv_ne_zero hc23
    have hx3_1 : -q.x2 / q.c23 ^ 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx2) (pow_ne_zero 2 hc23)
    have hx3_2 : q.x2 / q.c23 ^ 2 ≠ 0 := div_ne_zero hx2 (pow_ne_zero 2 hc23)
    have hqGen : scaleMatrix (s₁ : K) (applyEntryPerm g.1 M) =
        case53GenMatrix q.a3 q.c23 q.x2 :=
      hqM.symm.trans ((congrArg AccParams.toMatrix hsol).trans (case53GenMatrix_def _ _ _).symm)
    rcases sq_eq_one_iff.mp ha3_sq with ha3_1 | ha3_2
    · refine ⟨s₁, g, hg, Or.inl ⟨q.c23⁻¹, q.c23, -q.x2 / q.c23 ^ 2, hci, hc23, hx3_1, ?_⟩⟩
      rw [hqGen, ha3_1, case53GenMatrix_one_eq_case521Matrix hc23]
    · refine ⟨s₁, g, hg,
        Or.inr (Or.inl ⟨q.c23⁻¹, q.c23, q.x2 / q.c23 ^ 2, hci, hc23, hx3_2, ?_⟩)⟩
      rw [hqGen, ha3_2, case53GenMatrix_neg_one_eq_case522Matrix hc23]
  · obtain ⟨hb, hc, hbc1, hx3, hsol | hsol⟩ := case54_complete heq huq hc5q hqa1 h1 h2
    · exact ⟨s₁, g, hg, Or.inr (Or.inr (Or.inl ⟨q.b12, q.c12, q.x3, hb, hc, hbc1, hx3,
        hqM.symm.trans ((congrArg AccParams.toMatrix hsol).trans (case54aMatrix_def _ _ _).symm)⟩))⟩
    · exact ⟨s₁, g, hg, Or.inr (Or.inr (Or.inr (Or.inl ⟨q.b12, q.c12, q.x3, hb, hc, hbc1, hx3,
        hqM.symm.trans ((congrArg AccParams.toMatrix hsol).trans
          (case54bMatrix_def _ _ _).symm)⟩)))⟩
  · rcases case55_a13_d13_dichotomy heq huq hc5q h1 with ⟨ha13, hd13⟩ | ⟨hd13, ha13⟩
    · obtain ⟨hc, hx2, ⟨hω, hω1, hsol⟩ | ⟨hς, hς1, hsol⟩⟩ :=
        case551_complete heq huq hc5q hqa1 h1 h2 ha13 hd13
      · exact ⟨s₁, g, hg, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨q.b12 * q.c12, q.c12, q.x2, hω, hω1, hc, hx2,
            hqM.symm.trans ((congrArg AccParams.toMatrix hsol).trans
              (case5511Matrix_def _ _ _).symm)⟩))))⟩
      · exact ⟨s₁, g, hg, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨q.a3, q.c12, q.x2, hς, hς1, hc, hx2,
            hqM.symm.trans ((congrArg AccParams.toMatrix hsol).trans
              (case5512Matrix_def _ _ _).symm)⟩)))))⟩
    · obtain ⟨heq', hu', hc5', ha1', h1', h2', ha13', hd13'⟩ :=
        case552_rev02_reduces_to_551 heq huq hc5q h1 h2 hd13 ha13
      obtain ⟨_, _, _, _, ha3q⟩ := (isUnit_accMatrix_iff q).mp huq
      set s₂ : Kˣ := Units.mk0 q.a3⁻¹ (inv_ne_zero ha3q)
      set r := scaleParams (s₂ : K) (symParams accSymZ q)
      have hrEq : r = scaleParams (↑(s₂ * s₁) : K) (symParams (accSymZ * g) p₀) := by
        dsimp only [r, q, p₁]
        rw [symParams_accSymZ_scaleParams, scaleParams_scaleParams, symParams_mul, Units.val_mul]
      have hrM : r.toMatrix = scaleMatrix (↑(s₂ * s₁) : K) (applyEntryPerm (accSymZ * g).1 M) := by
        rw [hrEq, toMatrix_scaleParams, toMatrix_symParams, hp₀M]
      obtain ⟨hc, hx2, ⟨hω, hω1, hsol⟩ | ⟨hς, hς1, hsol⟩⟩ :=
        case551_complete heq' hu' hc5' ha1' h1' h2' ha13' hd13'
      · exact ⟨s₂ * s₁, accSymZ * g, accSymZ_mul_mem_klein hg,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨r.b12 * r.c12, r.c12, r.x2, hω, hω1, hc, hx2,
              hrM.symm.trans ((congrArg AccParams.toMatrix hsol).trans
                (case5511Matrix_def _ _ _).symm)⟩))))⟩
      · exact ⟨s₂ * s₁, accSymZ * g, accSymZ_mul_mem_klein hg,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨r.a3, r.c12, r.x2, hς, hς1, hc, hx2,
              hrM.symm.trans ((congrArg AccParams.toMatrix hsol).trans
                (case5512Matrix_def _ _ _).symm)⟩)))))⟩
  · exact (no_sol_case56 heq huq hc5q h1 h2).elim
  · obtain ⟨ha2_sq, hb, hx2, hx3, hsol⟩ := case57_complete heq huq hc5q hqa1 h1 h2
    exact ⟨s₁, g, hg, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨q.a2, q.b12, q.x2, q.x3, ha2_sq, hb, hx2, hx3,
        hqM.symm.trans ((congrArg AccParams.toMatrix hsol).trans
          (case57Matrix_def _ _ _ _).symm)⟩)))))⟩

end SubcaseCompleteness

end Papers.arxiv_2310_03816
