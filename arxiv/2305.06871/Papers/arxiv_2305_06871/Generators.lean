module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Kozlov, "Conservation laws of mean
   field games equations", arXiv:2305.06871 (v1), https://arxiv.org/abs/2305.06871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06871.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Symmetry Generators of the 1D Mean Field Games System

Defines the basis, special, and logarithmic Lie point symmetry generators appearing in the
group and conservation-law classifications of the 1D state-independent MFG system, together with
their smoothness, algebraic specialization identities, and exact prolongation/partial-derivative
evaluations.

## Main declarations

- `genX1`, `genX2`, `genX3`, `genXf`: basic translation/shift generators and logarithmic-coupling
  scaling generator.
- `genXa4`, `genYa4`, `genXb4`, `genYb4`, `genXc`, `genXc4`, `genXc5`: special power, exponential,
  and quadratic Hamiltonian symmetry generators.
- `genXLog`, `genYLog`, `genXZLog`, `genYZLog`: symmetry and variational/divergence generators for
  the logarithmic (`H(z) = ln z`) and entropic (`H(z) = z ln z`) Hamiltonian branches.
- Smoothness (`isSmoothGenerator_*`) and algebraic relation theorems (`genXa4_eq_genYa4`,
  `genXb4_eq_genYb4`, `genXa4_two_two_eq_genXc4`, `genYLog_eq_add_smul`,
  `genXZLog_neg_one_eq_genYZLog`).

## Source correspondence

Corresponds to Theorem 4.1 (`\label{theorem-symmetries}`, equations `\label{basis}`–
`\label{special_5b}`), Table 1, Section 5 (`\label{special_2_specified}` and subsections
5.2(a)–(c)), and Table 2 of `arXiv:2305.06871v1`, plus the two repaired logarithmic Hamiltonian
generators documented in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2305_06871

public section

/-! ### Named Symmetry Generators -/

/-- Time translation generator `X_1 = ∂_t`. -/
def genX1 : PointGenerator :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- Space translation generator `X_2 = ∂_x`. -/
def genX2 : PointGenerator :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩

/-- Value-function shift generator `X_3 = ∂_u`. -/
def genX3 : PointGenerator :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0⟩

/-- Logarithmic-coupling scaling/shift generator `X_f = α t ∂_u - m ∂_m`. -/
def genXf (α : ℝ) : PointGenerator :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun p ↦ α * p.1, fun p ↦ -p.2.2.2⟩

/-- Power-Hamiltonian / power-coupling scaling generator
`X_4^a = 2(p-1) t ∂_t + (p-1) x ∂_x + (p-2) u ∂_u - (p/γ) m ∂_m`. -/
noncomputable def genXa4 (p γ : ℝ) : PointGenerator :=
  ⟨fun q ↦ 2 * (p - 1) * q.1,
   fun q ↦ (p - 1) * q.2.1,
   fun q ↦ (p - 2) * q.2.2.1,
   fun q ↦ -(p / γ) * q.2.2.2⟩

/-- Variational power-Hamiltonian scaling generator
`Y_4^a = 2(p-1) t ∂_t + (p-1) x ∂_x + (p-2) u ∂_u - (2p-3) m ∂_m`. -/
def genYa4 (p : ℝ) : PointGenerator :=
  ⟨fun q ↦ 2 * (p - 1) * q.1,
   fun q ↦ (p - 1) * q.2.1,
   fun q ↦ (p - 2) * q.2.2.1,
   fun q ↦ -(2 * p - 3) * q.2.2.2⟩

/-- Exponential-Hamiltonian / power-coupling generator
`X_4^b = 2 t ∂_t + x ∂_x + (u - x/k) ∂_u - (1/γ) m ∂_m`. -/
noncomputable def genXb4 (k γ : ℝ) : PointGenerator :=
  ⟨fun q ↦ 2 * q.1,
   fun q ↦ q.2.1,
   fun q ↦ q.2.2.1 - q.2.1 / k,
   fun q ↦ -(1 / γ) * q.2.2.2⟩

/-- Divergence-symmetry specialization `Y_4^b = X_4^b|_{γ = 1/2}`. -/
noncomputable def genYb4 (k : ℝ) : PointGenerator :=
  ⟨fun q ↦ 2 * q.1,
   fun q ↦ q.2.1,
   fun q ↦ q.2.2.1 - q.2.1 / k,
   fun q ↦ -2 * q.2.2.2⟩

/-- Galilean boost generator `X^c = t ∂_x - x ∂_u` for quadratic Hamiltonian. -/
def genXc : PointGenerator :=
  ⟨fun _ ↦ 0, fun q ↦ q.1, fun q ↦ -q.2.1, fun _ ↦ 0⟩

/-- Quadratic-Hamiltonian / quadratic-coupling scaling generator
`X_4^c = Y_4^c = 2 t ∂_t + x ∂_x - m ∂_m`. -/
def genXc4 : PointGenerator :=
  ⟨fun q ↦ 2 * q.1, fun q ↦ q.2.1, fun _ ↦ 0, fun q ↦ -q.2.2.2⟩

/-- Quadratic-Hamiltonian / quadratic-coupling projective generator
`X_5^c = t^2 ∂_t + t x ∂_x + (-x^2/2 + ε t) ∂_u - t m ∂_m`. -/
noncomputable def genXc5 (ε : ℝ) : PointGenerator :=
  ⟨fun q ↦ q.1 ^ 2,
   fun q ↦ q.1 * q.2.1,
   fun q ↦ -(q.2.1 ^ 2 / 2) + ε * q.1,
   fun q ↦ -q.1 * q.2.2.2⟩

/-- Logarithmic-Hamiltonian (`H(z) = ln z`) scaling/shift generator
`X_{ln} = 2 t ∂_t + x ∂_x + (2 u + t) ∂_u` admitted for arbitrary `f(m)`. -/
def genXLog : PointGenerator :=
  ⟨fun q ↦ 2 * q.1, fun q ↦ q.2.1, fun q ↦ 2 * q.2.2.1 + q.1, fun _ ↦ 0⟩

/-- Variational symmetry `Y_{ln} = X_{ln} + 3 X_f` for `H(z) = ln z` and `f(m) = α ln m`. -/
def genYLog (α : ℝ) : PointGenerator :=
  ⟨fun q ↦ 2 * q.1,
   fun q ↦ q.2.1,
   fun q ↦ 2 * q.2.2.1 + (1 + 3 * α) * q.1,
   fun q ↦ -3 * q.2.2.2⟩

/-- Entropic-Hamiltonian (`H(z) = z ln z`) symmetry generator
`X_{z ln z} = -t ∂_x + u ∂_u + (1/γ) m ∂_m` for `f(m) = α m^γ`. -/
noncomputable def genXZLog (γ : ℝ) : PointGenerator :=
  ⟨fun _ ↦ 0, fun q ↦ -q.1, fun q ↦ q.2.2.1, fun q ↦ (1 / γ) * q.2.2.2⟩

/-- Divergence-symmetry specialization `Y_{z ln z} = -t ∂_x + u ∂_u - m ∂_m`
for `H(z) = z ln z` and `f(m) = α / m`. -/
def genYZLog : PointGenerator :=
  ⟨fun _ ↦ 0, fun q ↦ -q.1, fun q ↦ q.2.2.1, fun q ↦ -q.2.2.2⟩

/-! ### Component Evaluation Lemmas -/

@[simp] lemma genX1_ξt (q : ℝ × ℝ × ℝ × ℝ) : genX1.ξt q = 1 := by rfl
@[simp] lemma genX1_ξx (q : ℝ × ℝ × ℝ × ℝ) : genX1.ξx q = 0 := by rfl
@[simp] lemma genX1_ηu (q : ℝ × ℝ × ℝ × ℝ) : genX1.ηu q = 0 := by rfl
@[simp] lemma genX1_ηm (q : ℝ × ℝ × ℝ × ℝ) : genX1.ηm q = 0 := by rfl

@[simp] lemma genX2_ξt (q : ℝ × ℝ × ℝ × ℝ) : genX2.ξt q = 0 := by rfl
@[simp] lemma genX2_ξx (q : ℝ × ℝ × ℝ × ℝ) : genX2.ξx q = 1 := by rfl
@[simp] lemma genX2_ηu (q : ℝ × ℝ × ℝ × ℝ) : genX2.ηu q = 0 := by rfl
@[simp] lemma genX2_ηm (q : ℝ × ℝ × ℝ × ℝ) : genX2.ηm q = 0 := by rfl

@[simp] lemma genX3_ξt (q : ℝ × ℝ × ℝ × ℝ) : genX3.ξt q = 0 := by rfl
@[simp] lemma genX3_ξx (q : ℝ × ℝ × ℝ × ℝ) : genX3.ξx q = 0 := by rfl
@[simp] lemma genX3_ηu (q : ℝ × ℝ × ℝ × ℝ) : genX3.ηu q = 1 := by rfl
@[simp] lemma genX3_ηm (q : ℝ × ℝ × ℝ × ℝ) : genX3.ηm q = 0 := by rfl

@[simp] lemma genXf_ξt (α : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genXf α).ξt q = 0 := by rfl
@[simp] lemma genXf_ξx (α : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genXf α).ξx q = 0 := by rfl
@[simp] lemma genXf_ηu (α : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genXf α).ηu q = α * q.1 := by rfl
@[simp] lemma genXf_ηm (α : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genXf α).ηm q = -q.2.2.2 := by rfl

@[simp] lemma genXa4_ξt (p γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genXa4 p γ).ξt q = 2 * (p - 1) * q.1 := by rfl
@[simp] lemma genXa4_ξx (p γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genXa4 p γ).ξx q = (p - 1) * q.2.1 := by rfl
@[simp] lemma genXa4_ηu (p γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genXa4 p γ).ηu q = (p - 2) * q.2.2.1 := by rfl
@[simp] lemma genXa4_ηm (p γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genXa4 p γ).ηm q = -(p / γ) * q.2.2.2 := by rfl

@[simp] lemma genYa4_ξt (p : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genYa4 p).ξt q = 2 * (p - 1) * q.1 := by rfl
@[simp] lemma genYa4_ξx (p : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genYa4 p).ξx q = (p - 1) * q.2.1 := by rfl
@[simp] lemma genYa4_ηu (p : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genYa4 p).ηu q = (p - 2) * q.2.2.1 := by rfl
@[simp] lemma genYa4_ηm (p : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genYa4 p).ηm q = -(2 * p - 3) * q.2.2.2 := by rfl

@[simp] lemma genXb4_ξt (k γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genXb4 k γ).ξt q = 2 * q.1 := by rfl
@[simp] lemma genXb4_ξx (k γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genXb4 k γ).ξx q = q.2.1 := by rfl
@[simp] lemma genXb4_ηu (k γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genXb4 k γ).ηu q = q.2.2.1 - q.2.1 / k := by rfl
@[simp] lemma genXb4_ηm (k γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genXb4 k γ).ηm q = -(1 / γ) * q.2.2.2 := by rfl

@[simp] lemma genYb4_ξt (k : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genYb4 k).ξt q = 2 * q.1 := by rfl
@[simp] lemma genYb4_ξx (k : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genYb4 k).ξx q = q.2.1 := by rfl
@[simp] lemma genYb4_ηu (k : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genYb4 k).ηu q = q.2.2.1 - q.2.1 / k := by rfl
@[simp] lemma genYb4_ηm (k : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genYb4 k).ηm q = -2 * q.2.2.2 := by rfl

@[simp] lemma genXc_ξt (q : ℝ × ℝ × ℝ × ℝ) : genXc.ξt q = 0 := by rfl
@[simp] lemma genXc_ξx (q : ℝ × ℝ × ℝ × ℝ) : genXc.ξx q = q.1 := by rfl
@[simp] lemma genXc_ηu (q : ℝ × ℝ × ℝ × ℝ) : genXc.ηu q = -q.2.1 := by rfl
@[simp] lemma genXc_ηm (q : ℝ × ℝ × ℝ × ℝ) : genXc.ηm q = 0 := by rfl

@[simp] lemma genXc4_ξt (q : ℝ × ℝ × ℝ × ℝ) : genXc4.ξt q = 2 * q.1 := by rfl
@[simp] lemma genXc4_ξx (q : ℝ × ℝ × ℝ × ℝ) : genXc4.ξx q = q.2.1 := by rfl
@[simp] lemma genXc4_ηu (q : ℝ × ℝ × ℝ × ℝ) : genXc4.ηu q = 0 := by rfl
@[simp] lemma genXc4_ηm (q : ℝ × ℝ × ℝ × ℝ) : genXc4.ηm q = -q.2.2.2 := by rfl

@[simp] lemma genXc5_ξt (ε : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genXc5 ε).ξt q = q.1 ^ 2 := by rfl
@[simp] lemma genXc5_ξx (ε : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genXc5 ε).ξx q = q.1 * q.2.1 := by rfl
@[simp] lemma genXc5_ηu (ε : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genXc5 ε).ηu q = -(q.2.1 ^ 2 / 2) + ε * q.1 := by rfl
@[simp] lemma genXc5_ηm (ε : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genXc5 ε).ηm q = -q.1 * q.2.2.2 := by rfl

@[simp] lemma genXLog_ξt (q : ℝ × ℝ × ℝ × ℝ) : genXLog.ξt q = 2 * q.1 := by rfl
@[simp] lemma genXLog_ξx (q : ℝ × ℝ × ℝ × ℝ) : genXLog.ξx q = q.2.1 := by rfl
@[simp] lemma genXLog_ηu (q : ℝ × ℝ × ℝ × ℝ) : genXLog.ηu q = 2 * q.2.2.1 + q.1 := by rfl
@[simp] lemma genXLog_ηm (q : ℝ × ℝ × ℝ × ℝ) : genXLog.ηm q = 0 := by rfl

@[simp] lemma genYLog_ξt (α : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genYLog α).ξt q = 2 * q.1 := by rfl
@[simp] lemma genYLog_ξx (α : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genYLog α).ξx q = q.2.1 := by rfl
@[simp] lemma genYLog_ηu (α : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genYLog α).ηu q = 2 * q.2.2.1 + (1 + 3 * α) * q.1 := by rfl
@[simp] lemma genYLog_ηm (α : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genYLog α).ηm q = -3 * q.2.2.2 := by rfl

@[simp] lemma genXZLog_ξt (γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genXZLog γ).ξt q = 0 := by rfl
@[simp] lemma genXZLog_ξx (γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genXZLog γ).ξx q = -q.1 := by rfl
@[simp] lemma genXZLog_ηu (γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (genXZLog γ).ηu q = q.2.2.1 := by rfl
@[simp] lemma genXZLog_ηm (γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (genXZLog γ).ηm q = (1 / γ) * q.2.2.2 := by rfl

@[simp] lemma genYZLog_ξt (q : ℝ × ℝ × ℝ × ℝ) : genYZLog.ξt q = 0 := by rfl
@[simp] lemma genYZLog_ξx (q : ℝ × ℝ × ℝ × ℝ) : genYZLog.ξx q = -q.1 := by rfl
@[simp] lemma genYZLog_ηu (q : ℝ × ℝ × ℝ × ℝ) : genYZLog.ηu q = q.2.2.1 := by rfl
@[simp] lemma genYZLog_ηm (q : ℝ × ℝ × ℝ × ℝ) : genYZLog.ηm q = -q.2.2.2 := by rfl

/-! ### Algebraic Relations Between Named Generators -/

/-- `Y_4^a` equals `X_4^a` at `γ = p / (2p - 3)` when `p ≠ 0`. -/
theorem genXa4_eq_genYa4 {p : ℝ} (hp : p ≠ 0) :
    genXa4 p (p / (2 * p - 3)) = genYa4 p := by
  ext q <;> simp [div_div_eq_mul_div, mul_div_cancel_left₀ _ hp]

/-- `Y_4^b` equals `X_4^b` at `γ = 1/2`. -/
theorem genXb4_eq_genYb4 (k : ℝ) : genXb4 k (1 / 2) = genYb4 k := by
  ext q <;> simp

/-- `X_4^c` equals `X_4^a` at `p = 2, γ = 2`. -/
theorem genXa4_two_two_eq_genXc4 : genXa4 2 2 = genXc4 := by
  ext q
  · simp only [genXa4_ξt, genXc4_ξt]; ring
  · simp only [genXa4_ξx, genXc4_ξx]; ring
  · simp only [genXa4_ηu, genXc4_ηu]; ring
  · simp only [genXa4_ηm, genXc4_ηm]; ring

/-- `Y_4^a` at `p = 2` equals `X_4^c`. -/
theorem genYa4_two_eq_genXc4 : genYa4 2 = genXc4 := by
  ext q
  · simp only [genYa4_ξt, genXc4_ξt]; ring
  · simp only [genYa4_ξx, genXc4_ξx]; ring
  · simp only [genYa4_ηu, genXc4_ηu]; ring
  · simp only [genYa4_ηm, genXc4_ηm]; ring

/-- `Y_{ln}` equals `X_{ln} + 3 • X_f`. -/
theorem genYLog_eq_add_smul (α : ℝ) : genYLog α = genXLog + (3 : ℝ) • genXf α := by
  ext q
  · simp only [genYLog_ξt, add_ξt, Pi.add_apply, smul_ξt, Pi.smul_apply, smul_eq_mul,
      genXLog_ξt, genXf_ξt]; ring
  · simp only [genYLog_ξx, add_ξx, Pi.add_apply, smul_ξx, Pi.smul_apply, smul_eq_mul,
      genXLog_ξx, genXf_ξx]; ring
  · simp only [genYLog_ηu, add_ηu, Pi.add_apply, smul_ηu, Pi.smul_apply, smul_eq_mul,
      genXLog_ηu, genXf_ηu]; ring
  · simp only [genYLog_ηm, add_ηm, Pi.add_apply, smul_ηm, Pi.smul_apply, smul_eq_mul,
      genXLog_ηm, genXf_ηm]; ring

/-- `Y_{z ln z}` equals `X_{z ln z}` at `γ = -1`. -/
theorem genXZLog_neg_one_eq_genYZLog : genXZLog (-1) = genYZLog := by
  ext q <;> simp

/-! ### Smoothness of All Named Generators -/

private lemma contDiff_coordT : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1) :=
  contDiff_fst

private lemma contDiff_coordX : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) :=
  contDiff_fst.comp contDiff_snd

private lemma contDiff_coordU : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) :=
  contDiff_fst.comp (contDiff_snd.comp contDiff_snd)

private lemma contDiff_coordM : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) :=
  contDiff_snd.comp (contDiff_snd.comp contDiff_snd)

private lemma isSmoothGenerator_of_contDiff {X : PointGenerator} {k : WithTop ℕ∞}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)}
    (h1 : ContDiff ℝ (⊤ : ℕ∞) X.ξt) (h2 : ContDiff ℝ (⊤ : ℕ∞) X.ξx)
    (h3 : ContDiff ℝ (⊤ : ℕ∞) X.ηu) (h4 : ContDiff ℝ (⊤ : ℕ∞) X.ηm)
    (hk : k ≤ (⊤ : ℕ∞)) : IsSmoothGenerator k Ω X :=
  isSmoothGenerator_iff.mpr ⟨(h1.of_le hk).contDiffOn, (h2.of_le hk).contDiffOn,
    (h3.of_le hk).contDiffOn, (h4.of_le hk).contDiffOn⟩

/-- `genX1` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genX1 (Ω : Set (ℝ × ℝ × ℝ × ℝ)) : IsSmoothGenerator 3 Ω genX1 :=
  isSmoothGenerator_of_contDiff contDiff_const contDiff_const contDiff_const contDiff_const
    (by simp)

/-- `genX2` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genX2 (Ω : Set (ℝ × ℝ × ℝ × ℝ)) : IsSmoothGenerator 3 Ω genX2 :=
  isSmoothGenerator_of_contDiff contDiff_const contDiff_const contDiff_const contDiff_const
    (by simp)

/-- `genX3` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genX3 (Ω : Set (ℝ × ℝ × ℝ × ℝ)) : IsSmoothGenerator 3 Ω genX3 :=
  isSmoothGenerator_of_contDiff contDiff_const contDiff_const contDiff_const contDiff_const
    (by simp)

/-- `genXf` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genXf (α : ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsSmoothGenerator 3 Ω (genXf α) :=
  isSmoothGenerator_of_contDiff contDiff_const contDiff_const
    (contDiff_const.mul contDiff_coordT) contDiff_coordM.neg (by simp)

/-- `genXa4` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genXa4 (p γ : ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsSmoothGenerator 3 Ω (genXa4 p γ) :=
  isSmoothGenerator_of_contDiff (contDiff_const.mul contDiff_coordT)
    (contDiff_const.mul contDiff_coordX) (contDiff_const.mul contDiff_coordU)
    (contDiff_const.mul contDiff_coordM) (by simp)

/-- `genYa4` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genYa4 (p : ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsSmoothGenerator 3 Ω (genYa4 p) :=
  isSmoothGenerator_of_contDiff (contDiff_const.mul contDiff_coordT)
    (contDiff_const.mul contDiff_coordX) (contDiff_const.mul contDiff_coordU)
    (contDiff_const.mul contDiff_coordM) (by simp)

/-- `genXb4` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genXb4 (k γ : ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsSmoothGenerator 3 Ω (genXb4 k γ) :=
  isSmoothGenerator_of_contDiff (contDiff_const.mul contDiff_coordT) contDiff_coordX
    (contDiff_coordU.sub (contDiff_coordX.div_const k))
    (contDiff_const.mul contDiff_coordM) (by simp)

/-- `genYb4` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genYb4 (k : ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsSmoothGenerator 3 Ω (genYb4 k) :=
  isSmoothGenerator_of_contDiff (contDiff_const.mul contDiff_coordT) contDiff_coordX
    (contDiff_coordU.sub (contDiff_coordX.div_const k))
    (contDiff_const.mul contDiff_coordM) (by simp)

/-- `genXc` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genXc (Ω : Set (ℝ × ℝ × ℝ × ℝ)) : IsSmoothGenerator 3 Ω genXc :=
  isSmoothGenerator_of_contDiff contDiff_const contDiff_coordT contDiff_coordX.neg
    contDiff_const (by simp)

/-- `genXc4` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genXc4 (Ω : Set (ℝ × ℝ × ℝ × ℝ)) : IsSmoothGenerator 3 Ω genXc4 :=
  isSmoothGenerator_of_contDiff (contDiff_const.mul contDiff_coordT) contDiff_coordX
    contDiff_const contDiff_coordM.neg (by simp)

/-- `genXc5` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genXc5 (ε : ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsSmoothGenerator 3 Ω (genXc5 ε) :=
  isSmoothGenerator_of_contDiff (contDiff_coordT.pow 2)
    (contDiff_coordT.mul contDiff_coordX)
    (((contDiff_coordX.pow 2).div_const 2).neg.add (contDiff_const.mul contDiff_coordT))
    (contDiff_coordT.neg.mul contDiff_coordM) (by simp)

/-- `genXLog` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genXLog (Ω : Set (ℝ × ℝ × ℝ × ℝ)) : IsSmoothGenerator 3 Ω genXLog :=
  isSmoothGenerator_of_contDiff (contDiff_const.mul contDiff_coordT) contDiff_coordX
    ((contDiff_const.mul contDiff_coordU).add contDiff_coordT) contDiff_const (by simp)

/-- `genYLog` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genYLog (α : ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsSmoothGenerator 3 Ω (genYLog α) :=
  isSmoothGenerator_of_contDiff (contDiff_const.mul contDiff_coordT) contDiff_coordX
    ((contDiff_const.mul contDiff_coordU).add (contDiff_const.mul contDiff_coordT))
    (contDiff_const.mul contDiff_coordM) (by simp)

/-- `genXZLog` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genXZLog (γ : ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsSmoothGenerator 3 Ω (genXZLog γ) :=
  isSmoothGenerator_of_contDiff contDiff_const contDiff_coordT.neg contDiff_coordU
    (contDiff_const.mul contDiff_coordM) (by simp)

/-- `genYZLog` is `C^3` on every set `Ω`. -/
theorem isSmoothGenerator_genYZLog (Ω : Set (ℝ × ℝ × ℝ × ℝ)) : IsSmoothGenerator 3 Ω genYZLog :=
  isSmoothGenerator_of_contDiff contDiff_const contDiff_coordT.neg contDiff_coordU
    contDiff_coordM.neg (by simp)

end

end Papers.arxiv_2305_06871
