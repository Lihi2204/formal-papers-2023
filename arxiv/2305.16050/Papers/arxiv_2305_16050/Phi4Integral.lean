module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v2), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16050.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Repulsive $\Phi^4$ Path Integral Model

Rigorous finite-dimensional $\Phi^4$ field-theoretic partition function, free energy, and
normalized expectations on `FieldSpace p = EuclideanSpace ℝ (Fin p)` for bare potentials
`(V₁, V₂) ∈ ParamSpace p` in the open convex convergence domain where `-V₂` is positive definite
and `V₄` is a repulsive 4-point scattering tensor.

## Main declarations

* `Papers.arxiv_2305_16050.IsSymm4Tensor`, `Papers.arxiv_2305_16050.IsRepulsive4Tensor`:
  permutation symmetry and repulsive non-positivity of the 4-point scattering tensor `V₄`.
* `Papers.arxiv_2305_16050.phi4Quadratic`, `Papers.arxiv_2305_16050.phi4Quartic`,
  `Papers.arxiv_2305_16050.phi4Action`, `Papers.arxiv_2305_16050.posDefNegDomain`:
  polynomial action (in the Vasiliev `+S` convention) and its open convex convergence domain.
* `Papers.arxiv_2305_16050.phi4Partition`, `Papers.arxiv_2305_16050.phi4FreeEnergy`,
  `Papers.arxiv_2305_16050.phi4Expect`: partition function `Z`, free energy `W = Real.log Z`,
  and normalized field-theory expectation values.
* `Papers.arxiv_2305_16050.contDiffOn_phi4Partition`,
  `Papers.arxiv_2305_16050.contDiffOn_phi4FreeEnergy`: `C^∞` smoothness of `Z`, `W`, and all
  polynomial moments on `posDefNegDomain p`.
* `Papers.arxiv_2305_16050.partial2_phi4Partition_eq_half_partial1_partial1`: exact Schwinger
  partial differential equation relating `∂Z/∂V₂` and `∂²Z/(∂V₁)²`.
* `Papers.arxiv_2305_16050.partial2_phi4FreeEnergy_eq`: exact identity expressing the
  disconnected 2-point function `∂W/∂V₂` in terms of `G₂` and `G₁`.
* `Papers.arxiv_2305_16050.fderiv_snd_phi4FreeEnergy_pos`,
  `Papers.arxiv_2305_16050.fderiv_snd_phi4FreeEnergy_v1_pos`,
  `Papers.arxiv_2305_16050.phi4CovMatrix_posDef`: strict convexity of `W` and positive
  definiteness of the connected 2-point covariance matrix `G₂`.

## Source correspondence

Corresponds to Section 2 (`eq:action`–`eq:Schwartz`) and Appendix A (Eqs. 36–38,
`Paper.tex:759–780`) of `Paper.tex` (arXiv:2305.16050v2), using the
consistent Vasiliev `exp(+S)` sign matching Eqs. (5) and (37); see
`README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes` for the sign convention in Eq. (2) and factor `1/2` in
the disconnected 2-point relation.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2305_16050

/-! ### 1. Action, Repulsivity, and Convergence Domain -/

section ActionAndDomain

variable {p : ℕ}

/-- Full permutation symmetry of a 4-point scattering tensor `V₄` in all four quantum-number
arguments. -/
def IsSymm4Tensor (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 4)) (idx : Fin 4 → Fin p),
    V₄ (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) (idx (σ 3)) =
      V₄ (idx 0) (idx 1) (idx 2) (idx 3)

theorem IsSymm4Tensor_def (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    IsSymm4Tensor V₄ ↔ ∀ (σ : Equiv.Perm (Fin 4)) (idx : Fin 4 → Fin p),
      V₄ (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) (idx (σ 3)) =
        V₄ (idx 0) (idx 1) (idx 2) (idx 3) := by
  rfl

theorem isSymm4Tensor_zero : IsSymm4Tensor (0 : Fin p → Fin p → Fin p → Fin p → ℝ) := by
  intro _ _
  rfl

theorem IsSymm4Tensor.swap01 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (h : IsSymm4Tensor V₄) (a b c d : Fin p) : V₄ b a c d = V₄ a b c d := by
  have h' := h (Equiv.swap 0 1) ![a, b, c, d]
  have h2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  simpa [h2, h3] using h'

theorem IsSymm4Tensor.swap12 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (h : IsSymm4Tensor V₄) (a b c d : Fin p) : V₄ a c b d = V₄ a b c d := by
  have h' := h (Equiv.swap 1 2) ![a, b, c, d]
  have h0 : (Equiv.swap (1 : Fin 4) 2) 0 = 0 := by decide
  have h3 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
  simpa [h0, h3] using h'

theorem IsSymm4Tensor.swap23 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (h : IsSymm4Tensor V₄) (a b c d : Fin p) : V₄ a b d c = V₄ a b c d := by
  have h' := h (Equiv.swap 2 3) ![a, b, c, d]
  have h0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  simpa [h0, h1] using h'

/-- Repulsivity condition on the 4-point scattering tensor `V₄` ensuring convergence of the
`exp(+S)` path integral. -/
def IsRepulsive4Tensor (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) : Prop :=
  ∀ x : FieldSpace p,
    ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
      V₄ a b c d * x a * x b * x c * x d ≤ 0

theorem IsRepulsive4Tensor_def (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    IsRepulsive4Tensor V₄ ↔ ∀ x : FieldSpace p,
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        V₄ a b c d * x a * x b * x c * x d ≤ 0 := by
  rfl

theorem isRepulsive4Tensor_zero :
    IsRepulsive4Tensor (0 : Fin p → Fin p → Fin p → Fin p → ℝ) := fun x ↦ by simp

/-- Quadratic term `(1 / 2) * ∑ a b, V₂ a b * x a * x b` in the $\Phi^4$ action. -/
def phi4Quadratic (V₂ : SymMat p) (x : FieldSpace p) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * x a * x b

theorem phi4Quadratic_def (V₂ : SymMat p) (x : FieldSpace p) :
    phi4Quadratic V₂ x =
      (1 / 2 : ℝ) * ∑ a : Fin p, ∑ b : Fin p,
        (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * x a * x b := by
  rfl

/-- Quartic scattering term `(1 / 24) * ∑ a b c d, V₄ a b c d * x a * x b * x c * x d` in the
$\Phi^4$ action. -/
def phi4Quartic (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (x : FieldSpace p) : ℝ :=
  (1 / 24 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
    V₄ a b c d * x a * x b * x c * x d

theorem phi4Quartic_def (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (x : FieldSpace p) :
    phi4Quartic V₄ x =
      (1 / 24 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        V₄ a b c d * x a * x b * x c * x d := by
  rfl

/-- Polynomial $\Phi^4$ action `S[Φ]` in the Vasiliev `+S` convention. -/
def phi4Action (V₁ : FieldSpace p) (V₂ : SymMat p)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (x : FieldSpace p) : ℝ :=
  ⟪V₁, x⟫ + phi4Quadratic V₂ x + phi4Quartic V₄ x

theorem phi4Action_def (V₁ : FieldSpace p) (V₂ : SymMat p)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (x : FieldSpace p) :
    phi4Action V₁ V₂ V₄ x = ⟪V₁, x⟫ + phi4Quadratic V₂ x + phi4Quartic V₄ x := by
  rfl

@[simp]
theorem phi4Quadratic_zero_left (x : FieldSpace p) : phi4Quadratic 0 x = 0 := by
  simp [phi4Quadratic_def]

@[simp]
theorem phi4Quadratic_zero_right (V₂ : SymMat p) : phi4Quadratic V₂ 0 = 0 := by
  simp [phi4Quadratic_def]

@[simp]
theorem phi4Quadratic_neg_left (V₂ : SymMat p) (x : FieldSpace p) :
    phi4Quadratic (-V₂) x = -phi4Quadratic V₂ x := by
  simp [phi4Quadratic_def, Finset.sum_neg_distrib]

@[simp]
theorem phi4Quadratic_neg_right (V₂ : SymMat p) (x : FieldSpace p) :
    phi4Quadratic V₂ (-x) = phi4Quadratic V₂ x := by
  simp only [phi4Quadratic_def, PiLp.neg_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

theorem phi4Quadratic_add_left (V₂ W₂ : SymMat p) (x : FieldSpace p) :
    phi4Quadratic (V₂ + W₂) x = phi4Quadratic V₂ x + phi4Quadratic W₂ x := by
  simp only [phi4Quadratic_def, Submodule.coe_add, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib, mul_add]

theorem phi4Quadratic_smul_left (c : ℝ) (V₂ : SymMat p) (x : FieldSpace p) :
    phi4Quadratic (c • V₂) x = c * phi4Quadratic V₂ x := by
  simp only [phi4Quadratic_def, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  ring_nf

theorem phi4Quadratic_symBasisMat (a b : Fin p) (x : FieldSpace p) :
    phi4Quadratic (symBasisMat a b) x = (1 / 2 : ℝ) * (x a * x b) := by
  rw [phi4Quadratic_def]
  suffices hsum : (∑ c : Fin p, ∑ d : Fin p,
      ((symBasisMat a b : SymMat p) : Matrix (Fin p) (Fin p) ℝ) c d * x c * x d) =
      x a * x b by rw [hsum]
  simp only [coe_symBasisMat_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have hs1 : (∑ c : Fin p, ∑ d : Fin p,
      (1 / 2 : ℝ) * (if c = a ∧ d = b then 1 else 0) * x c * x d) =
      (1 / 2 : ℝ) * (x a * x b) := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [mul_assoc]
      · intro d _ hd; simp [hd]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro c _ hc; exact Finset.sum_eq_zero fun d _ ↦ by simp [hc]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hs2 : (∑ c : Fin p, ∑ d : Fin p,
      (1 / 2 : ℝ) * (if c = b ∧ d = a then 1 else 0) * x c * x d) =
      (1 / 2 : ℝ) * (x b * x a) := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp [mul_assoc]
      · intro d _ hd; simp [hd]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro c _ hc; exact Finset.sum_eq_zero fun d _ ↦ by simp [hc]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [hs1, hs2]; ring

theorem phi4Quadratic_add_right (V₂ : SymMat p) (x y : FieldSpace p) :
    phi4Quadratic V₂ (x + y) = phi4Quadratic V₂ x + phi4Quadratic V₂ y +
      ∑ a : Fin p, ∑ b : Fin p, (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * x a * y b := by
  simp only [phi4Quadratic_def, PiLp.add_apply]
  have h1 : (∑ a : Fin p, ∑ b : Fin p,
      (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * (x a + y a) * (x b + y b)) =
      (∑ a : Fin p, ∑ b : Fin p, (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * x a * x b) +
      (∑ a : Fin p, ∑ b : Fin p, (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * y a * y b) +
      (∑ a : Fin p, ∑ b : Fin p, (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * x a * y b) +
      (∑ a : Fin p, ∑ b : Fin p, (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * y a * x b) := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]; ring
  have h2 : (∑ a : Fin p, ∑ b : Fin p, (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * y a * x b) =
      ∑ a : Fin p, ∑ b : Fin p, (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * x a * y b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [selfAdjoint.coe_apply_comm V₂ b a]; ring
  rw [h1, h2]; ring

theorem phi4Quadratic_eVec_eVec (V₂ : SymMat p) (a b : Fin p) :
    phi4Quadratic V₂ (eVec a + eVec b) - phi4Quadratic V₂ (eVec a) - phi4Quadratic V₂ (eVec b) =
      (V₂ : Matrix (Fin p) (Fin p) ℝ) a b := by
  rw [phi4Quadratic_add_right]
  have hsum : (∑ c : Fin p, ∑ d : Fin p,
      (V₂ : Matrix (Fin p) (Fin p) ℝ) c d * (eVec a) c * (eVec b) d) =
      (V₂ : Matrix (Fin p) (Fin p) ℝ) a b := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro d _ hd; simp [eVec_apply, hd]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro c _ hc; exact Finset.sum_eq_zero fun d _ ↦ by simp [eVec_apply, hc]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hsum]; ring

@[simp]
theorem phi4Quartic_neg (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (x : FieldSpace p) :
    phi4Quartic V₄ (-x) = phi4Quartic V₄ x := by
  simp only [phi4Quartic_def, PiLp.neg_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

theorem isRepulsive4Tensor_iff_phi4Quartic_nonpos
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    IsRepulsive4Tensor V₄ ↔ ∀ x : FieldSpace p, phi4Quartic V₄ x ≤ 0 := by
  simp only [IsRepulsive4Tensor_def, phi4Quartic_def]
  exact ⟨fun h x ↦ mul_nonpos_of_nonneg_of_nonpos (by norm_num) (h x),
    fun h x ↦ by have := h x; linarith⟩

theorem IsRepulsive4Tensor.phi4Quartic_nonpos {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsRepulsive4Tensor V₄) (x : FieldSpace p) : phi4Quartic V₄ x ≤ 0 :=
  (isRepulsive4Tensor_iff_phi4Quartic_nonpos V₄).mp hV₄ x

@[simp]
theorem phi4Action_neg_v1_neg (V₁ : FieldSpace p) (V₂ : SymMat p)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (x : FieldSpace p) :
    phi4Action (-V₁) V₂ V₄ (-x) = phi4Action V₁ V₂ V₄ x := by
  simp [phi4Action_def]

@[fun_prop]
theorem continuous_phi4Quadratic (V₂ : SymMat p) : Continuous (phi4Quadratic V₂) := by
  change Continuous (fun x ↦ phi4Quadratic V₂ x)
  simp only [phi4Quadratic_def]
  fun_prop

@[fun_prop]
theorem continuous_phi4Quartic (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    Continuous (phi4Quartic V₄) := by
  change Continuous (fun x ↦ phi4Quartic V₄ x)
  simp only [phi4Quartic_def]
  fun_prop

@[fun_prop]
theorem continuous_phi4Action (V₁ : FieldSpace p) (V₂ : SymMat p)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    Continuous (phi4Action V₁ V₂ V₄) := by
  change Continuous (fun x ↦ phi4Action V₁ V₂ V₄ x)
  simp only [phi4Action_def]
  fun_prop

/-- Open convex convergence domain of bare parameters `(V₁, V₂)` for which `-V₂` is positive
definite. -/
def posDefNegDomain (p : ℕ) : Set (ParamSpace p) :=
  {z : ParamSpace p | (-(z.2 : Matrix (Fin p) (Fin p) ℝ)).PosDef}

theorem posDefNegDomain_def (p : ℕ) :
    posDefNegDomain p = {z : ParamSpace p | (-(z.2 : Matrix (Fin p) (Fin p) ℝ)).PosDef} := by
  rfl

@[simp]
theorem mem_posDefNegDomain_iff (z : ParamSpace p) :
    z ∈ posDefNegDomain p ↔ (-(z.2 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
  rfl

theorem isOpen_posDefNegDomain (p : ℕ) : IsOpen (posDefNegDomain p) := by
  have hpre : posDefNegDomain p = (fun z : ParamSpace p ↦ -z.2) ⁻¹'
      {A : SymMat p | (A : Matrix (Fin p) (Fin p) ℝ).PosDef} := by
    ext z; simp [posDefNegDomain_def]
  rw [hpre]
  exact (TauCeti.isOpen_posDefMatrix p).preimage continuous_snd.neg

theorem convex_posDefNegDomain (p : ℕ) : Convex ℝ (posDefNegDomain p) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_posDefNegDomain_iff] at hz₁ hz₂ ⊢
  have hmat : -(((a • z₁ + b • z₂).2 : SymMat p) : Matrix (Fin p) (Fin p) ℝ) =
      a • (-(z₁.2 : Matrix (Fin p) (Fin p) ℝ)) +
        b • (-(z₂.2 : Matrix (Fin p) (Fin p) ℝ)) := by
    simp [smul_neg, add_comm]
  rw [hmat]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hz₂
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hz₁
    · exact (hz₁.smul ha_pos).add (hz₂.smul hb_pos)

theorem nonempty_posDefNegDomain (p : ℕ) : (posDefNegDomain p).Nonempty := by
  refine ⟨(0, -(⟨1, IsSelfAdjoint.one _⟩ : SymMat p)), ?_⟩
  simp only [mem_posDefNegDomain_iff, NegMemClass.coe_neg, neg_neg]
  exact Matrix.PosDef.one

end ActionAndDomain

/-! ### 2. Partition Function, Free Energy, and Expectations -/

section Definitions

variable {p : ℕ}

/-- Partition function `Z = N * ∫ exp(S)` of the $\Phi^4$ field theory. -/
def phi4Partition (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (z : ParamSpace p) : ℝ :=
  N * ∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 V₄ x)

theorem phi4Partition_def (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (z : ParamSpace p) :
    phi4Partition N V₄ z = N * ∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 V₄ x) := by
  rfl

/-- Free-energy functional `W = Real.log Z` of the $\Phi^4$ field theory. -/
def phi4FreeEnergy (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (z : ParamSpace p) : ℝ :=
  Real.log (phi4Partition N V₄ z)

theorem phi4FreeEnergy_def (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (z : ParamSpace p) :
    phi4FreeEnergy N V₄ z = Real.log (phi4Partition N V₄ z) := by
  rfl

/-- Normalized expectation value `⟨f⟩ = (∫ f exp(S)) / (∫ exp(S))` of an observable `f`. -/
def phi4Expect (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (z : ParamSpace p)
    (f : FieldSpace p → ℝ) : ℝ :=
  (∫ x : FieldSpace p, f x * Real.exp (phi4Action z.1 z.2 V₄ x)) /
    (∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 V₄ x))

theorem phi4Expect_def (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (z : ParamSpace p)
    (f : FieldSpace p → ℝ) :
    phi4Expect V₄ z f =
      (∫ x : FieldSpace p, f x * Real.exp (phi4Action z.1 z.2 V₄ x)) /
        (∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 V₄ x)) := by
  rfl

theorem phi4Expect_eq_div_phi4Partition {N : ℝ} (hN : N ≠ 0)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (z : ParamSpace p) (f : FieldSpace p → ℝ) :
    phi4Expect V₄ z f =
      (N * ∫ x : FieldSpace p, f x * Real.exp (phi4Action z.1 z.2 V₄ x)) /
        phi4Partition N V₄ z := by
  rw [phi4Expect_def, phi4Partition_def, mul_div_mul_left _ _ hN]

theorem phi4Partition_even_v1 (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (V₁ : FieldSpace p) (V₂ : SymMat p) :
    phi4Partition N V₄ (-V₁, V₂) = phi4Partition N V₄ (V₁, V₂) := by
  rw [phi4Partition_def, phi4Partition_def]
  congr 1
  have hmp : MeasurePreserving
      (LinearIsometryEquiv.neg ℝ : FieldSpace p ≃ₗᵢ[ℝ] FieldSpace p).toMeasurableEquiv
      volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have hint := hmp.integral_comp' (fun x : FieldSpace p ↦ Real.exp (phi4Action (-V₁) V₂ V₄ x))
  simpa using hint.symm

theorem phi4FreeEnergy_even_v1 (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (V₁ : FieldSpace p) (V₂ : SymMat p) :
    phi4FreeEnergy N V₄ (-V₁, V₂) = phi4FreeEnergy N V₄ (V₁, V₂) := by
  rw [phi4FreeEnergy_def, phi4Partition_even_v1, phi4FreeEnergy_def]

end Definitions

/-! ### 3. Coercivity, Moment Integrability, and Positivity -/

section IntegrabilityAndPositivity

variable {p : ℕ}

private lemma exists_bound_pow_mul_exp_sub_sq (R c : ℝ) (hc : 0 < c) (m : ℕ) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ m * Real.exp (R * r - c * r ^ 2) ≤ C * Real.exp (-r) := by
  let C₁ : ℝ := 2 ^ m * (2 + (m.factorial : ℝ) / (c / 2) ^ m)
  let C₂ : ℝ := Real.exp ((R + 1) ^ 2 / (2 * c))
  refine ⟨C₁ * C₂, by positivity, fun r hr ↦ ?_⟩
  have hpow : (1 + r) ^ m ≤ C₁ * Real.exp ((c / 2) * r ^ 2) := by
    have h1 : (1 + r) ^ m ≤ 2 ^ m * (1 + r ^ m) := by
      rcases le_total r 1 with hr1 | hr1
      · have hp1 : (1 + r) ^ m ≤ 2 ^ m := by gcongr; linarith
        exact hp1.trans (le_mul_of_one_le_right (by positivity)
          (by have := pow_nonneg hr m; linarith))
      · have hp1 : (1 + r) ^ m ≤ (2 * r) ^ m := by gcongr; linarith
        rw [mul_pow] at hp1
        exact hp1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h2 : r ^ m ≤ 1 + r ^ (2 * m) := by
      rcases le_total r 1 with hr1 | hr1
      · linarith [pow_le_one₀ (n := m) hr hr1, pow_nonneg hr (2 * m)]
      · linarith [pow_le_pow_right₀ hr1 (show m ≤ 2 * m by omega)]
    have h3 : r ^ (2 * m) ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * r ^ 2) := by
      have hexp := Real.pow_div_factorial_le_exp (x := (c / 2) * r ^ 2) (by positivity) m
      rw [mul_pow, ← pow_mul] at hexp
      have hfac : (0 : ℝ) < m.factorial := by positivity
      have hcm : (0 : ℝ) < (c / 2) ^ m := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hcm]
      rw [div_le_iff₀ hfac] at hexp
      nlinarith
    have hexp_ge : 1 ≤ Real.exp ((c / 2) * r ^ 2) := Real.one_le_exp (by positivity)
    have h2m : 1 + r ^ m ≤ 2 + r ^ (2 * m) := by linarith
    have h2e : 2 + r ^ (2 * m) ≤ 2 * Real.exp ((c / 2) * r ^ 2) +
        ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * r ^ 2) := by linarith
    calc (1 + r) ^ m ≤ 2 ^ m * (1 + r ^ m) := h1
      _ ≤ 2 ^ m * (2 + r ^ (2 * m)) := mul_le_mul_of_nonneg_left h2m (by positivity)
      _ ≤ 2 ^ m * (2 * Real.exp ((c / 2) * r ^ 2) +
          ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * r ^ 2)) :=
          mul_le_mul_of_nonneg_left h2e (by positivity)
      _ = C₁ * Real.exp ((c / 2) * r ^ 2) := by simp only [C₁]; ring
  have hsq : (R + 1) * r - (c / 2) * r ^ 2 ≤ (R + 1) ^ 2 / (2 * c) := by
    have hnn : 0 ≤ (c / 2) * (r - (R + 1) / c) ^ 2 := by positivity
    have hid : (c / 2) * (r - (R + 1) / c) ^ 2 =
        (c / 2) * r ^ 2 - (R + 1) * r + (R + 1) ^ 2 / (2 * c) := by field_simp; ring
    linarith
  have hexp2 : Real.exp ((c / 2) * r ^ 2) * Real.exp (R * r - c * r ^ 2) ≤
      C₂ * Real.exp (-r) := by
    rw [← Real.exp_add]
    have hsum : (c / 2) * r ^ 2 + (R * r - c * r ^ 2) =
        ((R + 1) * r - (c / 2) * r ^ 2) + (-r) := by ring
    rw [hsum, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsq) (Real.exp_pos _).le
  calc (1 + r) ^ m * Real.exp (R * r - c * r ^ 2)
      ≤ (C₁ * Real.exp ((c / 2) * r ^ 2)) * Real.exp (R * r - c * r ^ 2) := by gcongr
    _ = C₁ * (Real.exp ((c / 2) * r ^ 2) * Real.exp (R * r - c * r ^ 2)) := by ring
    _ ≤ C₁ * (C₂ * Real.exp (-r)) := by gcongr
    _ = (C₁ * C₂) * Real.exp (-r) := by ring

private lemma exists_pos_coercivity_of_posDef {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    ∃ μ > 0, ∀ x : FieldSpace p,
      μ * ‖x‖ ^ 2 ≤ ∑ a : Fin p, ∑ b : Fin p, A a b * x a * x b := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨1, one_pos, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
    let q : FieldSpace p → ℝ := fun x ↦ ∑ a : Fin p, ∑ b : Fin p, A a b * x a * x b
    have hq_cont : Continuous q := by fun_prop
    have hS_ne : (Metric.sphere (0 : FieldSpace p) 1).Nonempty :=
      ⟨eVec ⟨0, hp_pos⟩, by simp [eVec_def, PiLp.norm_single]⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere (0 : FieldSpace p) 1).exists_isMinOn hS_ne hq_cont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have hn : ‖x₀‖ = 1 := by simpa using hx₀_mem
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    have hq_pos : 0 < q x₀ := by
      have hdot := hA.dotProduct_mulVec_pos fun h0 ↦ hx₀_ne (WithLp.ofLp_injective 2 h0)
      have heq : q x₀ = star x₀.ofLp ⬝ᵥ (A *ᵥ x₀.ofLp) := by
        simp only [q, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      simpa [heq] using hdot
    refine ⟨q x₀, hq_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx, q]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu_mem : ((‖x‖⁻¹) • x) ∈ Metric.sphere (0 : FieldSpace p) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnx.ne']
      have hmin : q x₀ ≤ q ((‖x‖⁻¹) • x) := hx₀_min hu_mem
      have hqu : q ((‖x‖⁻¹) • x) = (‖x‖⁻¹) ^ 2 * q x := by
        simp only [q, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hqu] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖x‖)
      have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnx.ne'
      calc q x₀ * ‖x‖ ^ 2 ≤ (‖x‖⁻¹) ^ 2 * q x * ‖x‖ ^ 2 := hmul
        _ = q x := by field_simp

private lemma sum_abs_sub_mul_le (M N : SymMat p) (x : FieldSpace p) :
    |∑ a : Fin p, ∑ b : Fin p,
        ((M : Matrix (Fin p) (Fin p) ℝ) a b - (N : Matrix (Fin p) (Fin p) ℝ) a b) *
          x a * x b| ≤
      (∑ a : Fin p, ∑ b : Fin p, ‖symBasisMat a b‖) * ‖M - N‖ * ‖x‖ ^ 2 := by
  calc |∑ a : Fin p, ∑ b : Fin p,
          ((M : Matrix (Fin p) (Fin p) ℝ) a b - (N : Matrix (Fin p) (Fin p) ℝ) a b) *
            x a * x b|
      ≤ ∑ a : Fin p, ∑ b : Fin p,
          |((M : Matrix (Fin p) (Fin p) ℝ) a b - (N : Matrix (Fin p) (Fin p) ℝ) a b) *
            x a * x b| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a : Fin p, ∑ b : Fin p, (‖symBasisMat a b‖ * ‖M - N‖) * ‖x‖ * ‖x‖ := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hmat : |(M : Matrix (Fin p) (Fin p) ℝ) a b -
            (N : Matrix (Fin p) (Fin p) ℝ) a b| ≤ ‖symBasisMat a b‖ * ‖M - N‖ := by
          have heq : (M : Matrix (Fin p) (Fin p) ℝ) a b -
              (N : Matrix (Fin p) (Fin p) ℝ) a b = ⟪symBasisMat a b, M - N⟫ := by
            rw [inner_symBasisMat_left]; rfl
          rw [heq]; exact abs_real_inner_le_norm _ _
        have hxa : |x a| ≤ ‖x‖ := PiLp.norm_apply_le x a
        have hxb : |x b| ≤ ‖x‖ := PiLp.norm_apply_le x b
        gcongr
    _ = (∑ a : Fin p, ∑ b : Fin p, ‖symBasisMat a b‖) * ‖M - N‖ * ‖x‖ ^ 2 := by
        simp only [← Finset.sum_mul]; ring

private lemma exists_local_domination_phi4Action
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z₀ : ParamSpace p} (hz₀ : z₀ ∈ posDefNegDomain p) (m : ℕ) :
    ∃ δ > 0, ∃ C > 0,
      Metric.ball z₀ δ ⊆ posDefNegDomain p ∧
      ∀ z ∈ Metric.ball z₀ δ, ∀ x : FieldSpace p,
        (1 + ‖x‖) ^ m * Real.exp (phi4Action z.1 z.2 V₄ x) ≤ C * Real.exp (-‖x‖) := by
  rw [mem_posDefNegDomain_iff] at hz₀
  obtain ⟨μ, hμ, hcoerc⟩ := exists_pos_coercivity_of_posDef hz₀
  let K : ℝ := ∑ a : Fin p, ∑ b : Fin p, ‖symBasisMat a b‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let δ₁ : ℝ := (μ / 2) / (1 + K)
  have hδ₁ : 0 < δ₁ := div_pos (half_pos hμ) (by linarith)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp (isOpen_posDefNegDomain p) z₀ hz₀
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨C, hC, hbound⟩ :=
    exists_bound_pow_mul_exp_sub_sq (‖z₀.1‖ + δ) (μ / 4) (by positivity) m
  refine ⟨δ, hδ, C, hC, (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂,
    fun z hz x ↦ ?_⟩
  have hz_dist : ‖z - z₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
  have hv₁ : ‖z.1‖ ≤ ‖z₀.1‖ + δ := by
    have h1 : ‖z.1 - z₀.1‖ ≤ ‖z - z₀‖ := norm_fst_le (z - z₀)
    have h3 : ‖z.1‖ ≤ ‖z₀.1‖ + ‖z.1 - z₀.1‖ := by
      simpa using norm_add_le z₀.1 (z.1 - z₀.1)
    linarith
  have hv₂ : (μ / 2) * ‖x‖ ^ 2 ≤
      -(∑ a : Fin p, ∑ b : Fin p, (z.2 : Matrix (Fin p) (Fin p) ℝ) a b * x a * x b) := by
    have hnorm2 : ‖z₀.2 - z.2‖ ≤ ‖z - z₀‖ := by
      rw [← norm_neg (z₀.2 - z.2), neg_sub]; exact norm_snd_le (z - z₀)
    have hKnorm : K * ‖z₀.2 - z.2‖ ≤ μ / 2 := by
      have h1 : ‖z - z₀‖ < δ₁ := hz_dist.trans_le (min_le_left _ _)
      have h2 : K * ‖z₀.2 - z.2‖ ≤ K * δ₁ := mul_le_mul_of_nonneg_left (hnorm2.trans h1.le) hK
      have h3 : K * δ₁ ≤ μ / 2 := by
        simp only [δ₁]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      exact h2.trans h3
    have hsub_le : (∑ a : Fin p, ∑ b : Fin p,
        (-(z₀.2 : Matrix (Fin p) (Fin p) ℝ) a b) * x a * x b) -
        (∑ a : Fin p, ∑ b : Fin p, (-(z.2 : Matrix (Fin p) (Fin p) ℝ) a b) * x a * x b) ≤
        K * ‖z₀.2 - z.2‖ * ‖x‖ ^ 2 := by
      have heq : (∑ a : Fin p, ∑ b : Fin p,
          (-(z₀.2 : Matrix (Fin p) (Fin p) ℝ) a b) * x a * x b) -
          (∑ a : Fin p, ∑ b : Fin p, (-(z.2 : Matrix (Fin p) (Fin p) ℝ) a b) * x a * x b) =
          -(∑ a : Fin p, ∑ b : Fin p,
            ((z₀.2 : Matrix (Fin p) (Fin p) ℝ) a b -
              (z.2 : Matrix (Fin p) (Fin p) ℝ) a b) * x a * x b) := by
        have hsub1 : (∑ a : Fin p, ∑ b : Fin p,
            (-(z₀.2 : Matrix (Fin p) (Fin p) ℝ) a b) * x a * x b) =
            -(∑ a : Fin p, ∑ b : Fin p,
              (z₀.2 : Matrix (Fin p) (Fin p) ℝ) a b * x a * x b) := by
          simp [neg_mul, Finset.sum_neg_distrib]
        have hsub2 : (∑ a : Fin p, ∑ b : Fin p,
            (-(z.2 : Matrix (Fin p) (Fin p) ℝ) a b) * x a * x b) =
            -(∑ a : Fin p, ∑ b : Fin p,
              (z.2 : Matrix (Fin p) (Fin p) ℝ) a b * x a * x b) := by
          simp [neg_mul, Finset.sum_neg_distrib]
        rw [hsub1, hsub2, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub]
        congr 1
        simp only [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [heq]; exact (neg_le_abs _).trans (sum_abs_sub_mul_le z₀.2 z.2 x)
    have hcoerc0 := hcoerc x
    simp only [Matrix.neg_apply] at hcoerc0
    have heq_neg : -(∑ a : Fin p, ∑ b : Fin p,
        (z.2 : Matrix (Fin p) (Fin p) ℝ) a b * x a * x b) =
        ∑ a : Fin p, ∑ b : Fin p, (-(z.2 : Matrix (Fin p) (Fin p) ℝ) a b) * x a * x b := by
      simp [neg_mul, Finset.sum_neg_distrib]
    rw [heq_neg]
    have hk2 : K * ‖z₀.2 - z.2‖ * ‖x‖ ^ 2 ≤ (μ / 2) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hKnorm (sq_nonneg ‖x‖)
    linarith
  have hact : phi4Action z.1 z.2 V₄ x ≤ (‖z₀.1‖ + δ) * ‖x‖ - (μ / 4) * ‖x‖ ^ 2 := by
    rw [phi4Action_def]
    have h1 : ⟪z.1, x⟫ ≤ (‖z₀.1‖ + δ) * ‖x‖ :=
      (real_inner_le_norm z.1 x).trans (mul_le_mul_of_nonneg_right hv₁ (norm_nonneg x))
    have h2 : phi4Quadratic z.2 x ≤ -(μ / 4) * ‖x‖ ^ 2 := by rw [phi4Quadratic_def]; linarith
    linarith [hV₄.phi4Quartic_nonpos x]
  calc (1 + ‖x‖) ^ m * Real.exp (phi4Action z.1 z.2 V₄ x)
      ≤ (1 + ‖x‖) ^ m * Real.exp ((‖z₀.1‖ + δ) * ‖x‖ - (μ / 4) * ‖x‖ ^ 2) := by gcongr
    _ ≤ C * Real.exp (-‖x‖) := hbound ‖x‖ (norm_nonneg x)

theorem integrable_norm_pow_mul_exp_phi4Action
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (m : ℕ) :
    Integrable (fun x : FieldSpace p ↦
      (1 + ‖x‖) ^ m * Real.exp (phi4Action z.1 z.2 V₄ x)) volume := by
  obtain ⟨δ, hδ, C, _, _, hdom⟩ := exists_local_domination_phi4Action hV₄ hz m
  have h_exp : Integrable (fun x : FieldSpace p ↦ C * Real.exp (-‖x‖)) volume := by
    simpa [one_mul] using
      (TauCeti.integrable_exp_neg_mul_norm (volume : Measure (FieldSpace p)) one_pos).const_mul C
  have hcont : Continuous (fun x : FieldSpace p ↦
      (1 + ‖x‖) ^ m * Real.exp (phi4Action z.1 z.2 V₄ x)) :=
    ((continuous_const.add continuous_norm).pow m).mul
      (Real.continuous_exp.comp (continuous_phi4Action z.1 z.2 V₄))
  refine h_exp.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hdom z (Metric.mem_ball_self hδ) x

theorem integrable_exp_phi4Action
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    Integrable (fun x : FieldSpace p ↦ Real.exp (phi4Action z.1 z.2 V₄ x)) volume := by
  simpa using integrable_norm_pow_mul_exp_phi4Action hV₄ hz 0

theorem integrable_smul_exp_phi4Action
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p)
    {P : FieldSpace p → F} (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) :
    Integrable (fun x : FieldSpace p ↦ Real.exp (phi4Action z.1 z.2 V₄ x) • P x) volume := by
  obtain ⟨C, M, hP_bound⟩ := hP_poly
  have hbase := (integrable_norm_pow_mul_exp_phi4Action hV₄ hz M).const_mul C
  have hcont : Continuous (fun x : FieldSpace p ↦
      Real.exp (phi4Action z.1 z.2 V₄ x) • P x) :=
    (Real.continuous_exp.comp (continuous_phi4Action z.1 z.2 V₄)).smul hP_cont
  refine hbase.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (phi4Action z.1 z.2 V₄ x) * ‖P x‖
      ≤ Real.exp (phi4Action z.1 z.2 V₄ x) * (C * (1 + ‖x‖) ^ M) :=
        mul_le_mul_of_nonneg_left (hP_bound x) (Real.exp_pos _).le
    _ = C * ((1 + ‖x‖) ^ M * Real.exp (phi4Action z.1 z.2 V₄ x)) := by ring

theorem integrable_mul_exp_phi4Action
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p)
    {P : FieldSpace p → ℝ} (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) :
    Integrable (fun x : FieldSpace p ↦ P x * Real.exp (phi4Action z.1 z.2 V₄ x)) volume := by
  simpa [smul_eq_mul, mul_comm] using integrable_smul_exp_phi4Action hV₄ hz hP_cont hP_poly

theorem integral_exp_phi4Action_pos
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    0 < ∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 V₄ x) := by
  have hint := integrable_exp_phi4Action hV₄ hz
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun x : FieldSpace p ↦ Real.exp (phi4Action z.1 z.2 V₄ x)) =
      Set.univ := by ext x; simp [(Real.exp_pos _).ne']
  rw [hsupp]
  exact (Metric.measure_ball_pos volume (0 : FieldSpace p) one_pos).trans_le
    (measure_mono (Set.subset_univ _))

theorem phi4Partition_pos {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) : 0 < phi4Partition N V₄ z := by
  rw [phi4Partition_def]; exact mul_pos hN (integral_exp_phi4Action_pos hV₄ hz)

theorem phi4Partition_ne_zero {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) : phi4Partition N V₄ z ≠ 0 :=
  (phi4Partition_pos hN hV₄ hz).ne'

theorem phi4Expect_const {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (c : ℝ) :
    phi4Expect V₄ z (fun _ ↦ c) = c := by
  rw [phi4Expect_def]
  simp_rw [MeasureTheory.integral_const_mul]
  field_simp [(integral_exp_phi4Action_pos hV₄ hz).ne']

theorem phi4Expect_add (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (z : ParamSpace p)
    {f g : FieldSpace p → ℝ}
    (hf : Integrable (fun x ↦ f x * Real.exp (phi4Action z.1 z.2 V₄ x)) volume)
    (hg : Integrable (fun x ↦ g x * Real.exp (phi4Action z.1 z.2 V₄ x)) volume) :
    phi4Expect V₄ z (fun x ↦ f x + g x) = phi4Expect V₄ z f + phi4Expect V₄ z g := by
  simp only [phi4Expect_def, add_mul]; rw [MeasureTheory.integral_add hf hg, add_div]

theorem phi4Expect_sub (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (z : ParamSpace p)
    {f g : FieldSpace p → ℝ}
    (hf : Integrable (fun x ↦ f x * Real.exp (phi4Action z.1 z.2 V₄ x)) volume)
    (hg : Integrable (fun x ↦ g x * Real.exp (phi4Action z.1 z.2 V₄ x)) volume) :
    phi4Expect V₄ z (fun x ↦ f x - g x) = phi4Expect V₄ z f - phi4Expect V₄ z g := by
  simp only [phi4Expect_def, sub_mul]; rw [MeasureTheory.integral_sub hf hg, sub_div]

theorem phi4Expect_const_mul (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (z : ParamSpace p) (c : ℝ) (f : FieldSpace p → ℝ) :
    phi4Expect V₄ z (fun x ↦ c * f x) = c * phi4Expect V₄ z f := by
  simp only [phi4Expect_def, mul_assoc, MeasureTheory.integral_const_mul, mul_div_assoc]

theorem phi4Expect_nonneg {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsRepulsive4Tensor V₄) {z : ParamSpace p} (hz : z ∈ posDefNegDomain p)
    {f : FieldSpace p → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ phi4Expect V₄ z f := by
  rw [phi4Expect_def]
  exact div_nonneg (MeasureTheory.integral_nonneg fun x ↦
    mul_nonneg (hf x) (Real.exp_pos _).le) (integral_exp_phi4Action_pos hV₄ hz).le

end IntegrabilityAndPositivity

/-! ### 4. Smoothness (`ContDiffOn ℝ ∞`) and Differentiation Under the Integral -/

section Smoothness

variable {p : ℕ}

private def pCoord1CLM (p : ℕ) (a : Fin p) : ParamSpace p →L[ℝ] ℝ :=
  (EuclideanSpace.proj a).comp (ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p))

private def pCoord2CLM (p : ℕ) (a b : Fin p) : ParamSpace p →L[ℝ] ℝ :=
  { toFun := fun z ↦ (z.2 : Matrix (Fin p) (Fin p) ℝ) a b
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (selfAdjoint.continuous_coe_apply a b).comp continuous_snd }

@[simp]
private lemma pCoord1CLM_apply (a : Fin p) (z : ParamSpace p) : pCoord1CLM p a z = z.1 a := rfl

@[simp]
private lemma pCoord2CLM_apply (a b : Fin p) (z : ParamSpace p) :
    pCoord2CLM p a b z = (z.2 : Matrix (Fin p) (Fin p) ℝ) a b := rfl

private def actionLin (x : FieldSpace p) : ParamSpace p →L[ℝ] ℝ :=
  ∑ a : Fin p, x a • pCoord1CLM p a +
    ∑ a : Fin p, ∑ b : Fin p, ((1 / 2 : ℝ) * (x a * x b)) • pCoord2CLM p a b

private lemma actionLin_apply (x : FieldSpace p) (h : ParamSpace p) :
    actionLin x h = ⟪h.1, x⟫ + phi4Quadratic h.2 x := by
  simp only [actionLin, add_apply, sum_apply,
    smul_apply, smul_eq_mul, pCoord1CLM_apply, pCoord2CLM_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, phi4Quadratic_def]
  have h2 : (∑ a : Fin p, ∑ b : Fin p, (1 / 2 : ℝ) * (x a * x b) *
      (h.2 : Matrix (Fin p) (Fin p) ℝ) a b) =
      (1 / 2 : ℝ) * ∑ a : Fin p, ∑ b : Fin p,
        (h.2 : Matrix (Fin p) (Fin p) ℝ) a b * x a * x b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [h2]

private lemma continuous_actionLin : Continuous (fun x : FieldSpace p ↦ actionLin x) := by
  change Continuous (fun x : FieldSpace p ↦ ∑ a : Fin p, x a • pCoord1CLM p a +
    ∑ a : Fin p, ∑ b : Fin p, ((1 / 2 : ℝ) * (x a * x b)) • pCoord2CLM p a b)
  fun_prop

private lemma norm_actionLin_le :
    ∃ C₀ ≥ 0, ∀ x : FieldSpace p, ‖actionLin x‖ ≤ C₀ * (1 + ‖x‖) ^ 2 := by
  let C₁ : ℝ := ∑ a : Fin p, ‖pCoord1CLM p a‖
  let C₂ : ℝ := ∑ a : Fin p, ∑ b : Fin p, (1 / 2 : ℝ) * ‖pCoord2CLM p a b‖
  have hC₁_nn : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ ContinuousLinearMap.opNorm_nonneg _
  have hC₂_nn : 0 ≤ C₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C₁ + C₂, by positivity, fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun h ↦ ?_⟩
  have h1 : |∑ a : Fin p, x a * h.1 a| ≤ C₁ * (1 + ‖x‖) ^ 2 * ‖h‖ := by
    calc |∑ a : Fin p, x a * h.1 a|
        ≤ ∑ a : Fin p, |x a * h.1 a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin p, ‖x‖ * (‖pCoord1CLM p a‖ * ‖h‖) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (PiLp.norm_apply_le x a)
            (by simpa [pCoord1CLM_apply] using (pCoord1CLM p a).le_opNorm h)
            (abs_nonneg _) (norm_nonneg x)
      _ = C₁ * ‖x‖ * ‖h‖ := by
          simp only [C₁, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ ≤ C₁ * (1 + ‖x‖) ^ 2 * ‖h‖ := by
          have : ‖x‖ ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
          gcongr
  have h2 : |phi4Quadratic h.2 x| ≤ C₂ * (1 + ‖x‖) ^ 2 * ‖h‖ := by
    rw [phi4Quadratic_def, abs_mul, abs_of_nonneg (by norm_num)]
    have hC₂_eq : C₂ = (1 / 2 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ‖pCoord2CLM p a b‖ := by
      simp [C₂, Finset.mul_sum]
    calc (1 / 2 : ℝ) * |∑ a : Fin p, ∑ b : Fin p,
            (h.2 : Matrix (Fin p) (Fin p) ℝ) a b * x a * x b|
        ≤ (1 / 2 : ℝ) * ∑ a : Fin p, ∑ b : Fin p,
            |(h.2 : Matrix (Fin p) (Fin p) ℝ) a b * x a * x b| := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (1 / 2 : ℝ) * ∑ a : Fin p, ∑ b : Fin p,
            (‖pCoord2CLM p a b‖ * ‖h‖) * ‖x‖ * ‖x‖ := by
          gcongr with a _ b _
          rw [abs_mul, abs_mul]
          have hm : |(h.2 : Matrix (Fin p) (Fin p) ℝ) a b| ≤ ‖pCoord2CLM p a b‖ * ‖h‖ := by
            simpa [pCoord2CLM_apply] using (pCoord2CLM p a b).le_opNorm h
          exact mul_le_mul (mul_le_mul hm (PiLp.norm_apply_le x a) (abs_nonneg _)
            (by positivity)) (PiLp.norm_apply_le x b) (abs_nonneg _) (by positivity)
      _ = C₂ * ‖x‖ ^ 2 * ‖h‖ := by
          rw [hC₂_eq]; simp only [← Finset.sum_mul]; ring
      _ ≤ C₂ * (1 + ‖x‖) ^ 2 * ‖h‖ := by
          have : ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
          gcongr
  have hsum : actionLin x h = (∑ a : Fin p, x a * h.1 a) + phi4Quadratic h.2 x := by
    rw [actionLin_apply, PiLp.inner_apply]; congr 1
  rw [Real.norm_eq_abs, hsum]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma hasFDerivAt_phi4Action (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (z : ParamSpace p) (x : FieldSpace p) :
    HasFDerivAt (fun w : ParamSpace p ↦ phi4Action w.1 w.2 V₄ x) (actionLin x) z := by
  have heq : (fun w : ParamSpace p ↦ phi4Action w.1 w.2 V₄ x) =
      fun w ↦ actionLin x w + phi4Quartic V₄ x := by
    ext w; rw [phi4Action_def, actionLin_apply]
  rw [heq]
  exact (actionLin x).hasFDerivAt.add_const (phi4Quartic V₄ x)

private lemma continuous_actionLin_smulRight
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : FieldSpace p → F} (hP_cont : Continuous P) :
    Continuous (fun x : FieldSpace p ↦ (actionLin x).smulRight (P x)) :=
  (ContinuousLinearMap.smulRightL ℝ (ParamSpace p) F).continuous₂.comp₂
    continuous_actionLin hP_cont

private lemma norm_actionLin_mul_norm_le {F : Type*} [NormedAddCommGroup F]
    {P : FieldSpace p → F} {C C₀ : ℝ} {M : ℕ}
    (hlin : ∀ x : FieldSpace p, ‖actionLin x‖ ≤ C₀ * (1 + ‖x‖) ^ 2)
    (hP_bound : ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) (x : FieldSpace p) :
    ‖actionLin x‖ * ‖P x‖ ≤ (|C| * C₀) * (1 + ‖x‖) ^ (M + 2) := by
  have hp1 : ‖P x‖ ≤ |C| * (1 + ‖x‖) ^ M :=
    (hP_bound x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  calc ‖actionLin x‖ * ‖P x‖ ≤ (C₀ * (1 + ‖x‖) ^ 2) * (|C| * (1 + ‖x‖) ^ M) :=
        mul_le_mul (hlin x) hp1 (norm_nonneg _) ((norm_nonneg _).trans (hlin x))
    _ = (|C| * C₀) * (1 + ‖x‖) ^ (M + 2) := by rw [pow_add]; ring

private lemma integrable_actionLin_smulRight_exp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p)
    {P : FieldSpace p → F} (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) :
    Integrable (fun x : FieldSpace p ↦
      Real.exp (phi4Action z.1 z.2 V₄ x) • ((actionLin x).smulRight (P x))) volume := by
  obtain ⟨C, M, hP_bound⟩ := hP_poly
  obtain ⟨C₀, _, hlin⟩ := norm_actionLin_le (p := p)
  refine integrable_smul_exp_phi4Action (F := ParamSpace p →L[ℝ] F) hV₄ hz
    (continuous_actionLin_smulRight hP_cont) ⟨|C| * C₀, M + 2, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact norm_actionLin_mul_norm_le hlin hP_bound x

private lemma hasFDerivAt_integral_smul_exp_phi4Action
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z₀ : ParamSpace p} (hz₀ : z₀ ∈ posDefNegDomain p)
    {P : FieldSpace p → F} (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) :
    HasFDerivAt
      (fun z : ParamSpace p ↦ ∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 V₄ x) • P x)
      (∫ x : FieldSpace p,
        Real.exp (phi4Action z₀.1 z₀.2 V₄ x) • ((actionLin x).smulRight (P x)))
      z₀ := by
  obtain ⟨C, M, hP_bound⟩ := hP_poly
  obtain ⟨C₀, hC₀, hlin⟩ := norm_actionLin_le (p := p)
  obtain ⟨δ, hδ, C_b, _, _, hdom⟩ := exists_local_domination_phi4Action hV₄ hz₀ (M + 2)
  let bound : FieldSpace p → ℝ := fun x ↦ (|C| * C₀ * C_b) * Real.exp (-‖x‖)
  have hbound_int : Integrable bound volume := by
    simpa [one_mul, bound] using
      (TauCeti.integrable_exp_neg_mul_norm (volume : Measure (FieldSpace p)) one_pos).const_mul
        (|C| * C₀ * C_b)
  have hP'_cont := continuous_actionLin_smulRight hP_cont
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := F) (H := ParamSpace p)
    (F' := fun z x ↦ Real.exp (phi4Action z.1 z.2 V₄ x) • ((actionLin x).smulRight (P x)))
    (Metric.ball_mem_nhds z₀ hδ) ?_ ?_ ?_ ?_ hbound_int ?_
  · exact Filter.Eventually.of_forall fun z ↦
      Continuous.aestronglyMeasurable
        ((Real.continuous_exp.comp (continuous_phi4Action z.1 z.2 V₄)).smul hP_cont)
  · exact integrable_smul_exp_phi4Action hV₄ hz₀ hP_cont ⟨C, M, hP_bound⟩
  · exact Continuous.aestronglyMeasurable
      ((Real.continuous_exp.comp (continuous_phi4Action z₀.1 z₀.2 V₄)).smul hP'_cont)
  · refine Filter.Eventually.of_forall fun x z hz ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ContinuousLinearMap.norm_smulRight_apply]
    have h1 := norm_actionLin_mul_norm_le hlin hP_bound x
    calc Real.exp (phi4Action z.1 z.2 V₄ x) * (‖actionLin x‖ * ‖P x‖)
        ≤ Real.exp (phi4Action z.1 z.2 V₄ x) * ((|C| * C₀) * (1 + ‖x‖) ^ (M + 2)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (|C| * C₀) * ((1 + ‖x‖) ^ (M + 2) * Real.exp (phi4Action z.1 z.2 V₄ x)) := by ring
      _ ≤ (|C| * C₀) * (C_b * Real.exp (-‖x‖)) :=
          mul_le_mul_of_nonneg_left (hdom z hz x) (by positivity)
      _ = bound x := by simp only [bound]; ring
  · refine Filter.Eventually.of_forall fun x z _ ↦ ?_
    have hd := ((hasFDerivAt_phi4Action V₄ z x).exp).smul_const (P x)
    have hlin_eq : (Real.exp (phi4Action z.1 z.2 V₄ x) • actionLin x).smulRight (P x) =
        Real.exp (phi4Action z.1 z.2 V₄ x) • (actionLin x).smulRight (P x) :=
      ContinuousLinearMap.ext fun w ↦ by
        simp [ContinuousLinearMap.smulRight_apply, smul_apply, smul_smul]
    rw [hlin_eq] at hd
    exact hd

private lemma contDiffOn_nat_integral_smul_exp_phi4Action
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄) (n : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (P : FieldSpace p → F), Continuous P →
      (∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) →
      ContDiffOn ℝ (n : ℕ)
        (fun z : ParamSpace p ↦ ∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 V₄ x) • P x)
        (posDefNegDomain p) := by
  induction n with
  | zero =>
    intro F _ _ P hP_cont hP_poly
    have hdiff : DifferentiableOn ℝ
        (fun z : ParamSpace p ↦ ∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 V₄ x) • P x)
        (posDefNegDomain p) := fun z hz ↦
      (hasFDerivAt_integral_smul_exp_phi4Action hV₄ hz hP_cont hP_poly).differentiableAt
        |>.differentiableWithinAt
    exact (contDiffOn_zero).mpr hdiff.continuousOn
  | succ n ih =>
    intro F _ _ P hP_cont hP_poly
    rw [Nat.cast_add, Nat.cast_one,
      contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_posDefNegDomain p)]
    refine ⟨fun z hz ↦ (hasFDerivAt_integral_smul_exp_phi4Action hV₄ hz hP_cont hP_poly)
      |>.differentiableAt.differentiableWithinAt, fun h ↦ False.elim (by simp at h), ?_⟩
    have ⟨C, M, hP_bound⟩ := hP_poly
    obtain ⟨C₀, _, hlin⟩ := norm_actionLin_le (p := p)
    let P' : FieldSpace p → (ParamSpace p →L[ℝ] F) := fun x ↦ (actionLin x).smulRight (P x)
    have hP'_cont : Continuous P' := continuous_actionLin_smulRight hP_cont
    have hP'_poly : ∃ C' M', ∀ x : FieldSpace p, ‖P' x‖ ≤ C' * (1 + ‖x‖) ^ M' := by
      refine ⟨|C| * C₀, M + 2, fun x ↦ ?_⟩
      rw [show ‖P' x‖ = ‖actionLin x‖ * ‖P x‖ from ContinuousLinearMap.norm_smulRight_apply _ _]
      exact norm_actionLin_mul_norm_le hlin hP_bound x
    exact (ih P' hP'_cont hP'_poly).congr fun z hz ↦
      (hasFDerivAt_integral_smul_exp_phi4Action hV₄ hz hP_cont hP_poly).fderiv

theorem contDiffOn_integral_smul_exp_phi4Action
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {P : FieldSpace p → F} (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) :
    ContDiffOn ℝ ∞
      (fun z : ParamSpace p ↦ ∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 V₄ x) • P x)
      (posDefNegDomain p) :=
  contDiffOn_infty.mpr fun n ↦
    contDiffOn_nat_integral_smul_exp_phi4Action hV₄ n P hP_cont hP_poly

theorem contDiffOn_integral_mul_exp_phi4Action
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {P : FieldSpace p → ℝ} (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) :
    ContDiffOn ℝ ∞
      (fun z : ParamSpace p ↦ ∫ x : FieldSpace p, P x * Real.exp (phi4Action z.1 z.2 V₄ x))
      (posDefNegDomain p) := by
  simpa [smul_eq_mul, mul_comm] using
    contDiffOn_integral_smul_exp_phi4Action hV₄ hP_cont hP_poly

theorem contDiffOn_phi4Partition (N : ℝ)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄) :
    ContDiffOn ℝ ∞ (phi4Partition N V₄) (posDefNegDomain p) := by
  have heq : phi4Partition N V₄ =
      fun z : ParamSpace p ↦ N * ∫ x : FieldSpace p, 1 * Real.exp (phi4Action z.1 z.2 V₄ x) := by
    ext z; simp [phi4Partition_def]
  rw [heq]
  exact contDiffOn_const.mul
    (contDiffOn_integral_mul_exp_phi4Action hV₄ continuous_const ⟨1, 0, fun x ↦ by simp⟩)

theorem contDiffOn_phi4FreeEnergy {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄) :
    ContDiffOn ℝ ∞ (phi4FreeEnergy N V₄) (posDefNegDomain p) := by
  have heq : phi4FreeEnergy N V₄ = fun z ↦ Real.log (phi4Partition N V₄ z) :=
    funext fun z ↦ phi4FreeEnergy_def N V₄ z
  rw [heq]
  exact (contDiffOn_phi4Partition N hV₄).log fun z hz ↦ phi4Partition_ne_zero hN hV₄ hz

theorem contDiffOn_phi4Expect
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {P : FieldSpace p → ℝ} (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) :
    ContDiffOn ℝ ∞ (fun z : ParamSpace p ↦ phi4Expect V₄ z P) (posDefNegDomain p) := by
  have heq : (fun z : ParamSpace p ↦ phi4Expect V₄ z P) =
      fun z ↦ (∫ x : FieldSpace p, P x * Real.exp (phi4Action z.1 z.2 V₄ x)) /
        (∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 V₄ x)) :=
    funext fun z ↦ phi4Expect_def V₄ z P
  rw [heq]
  refine (contDiffOn_integral_mul_exp_phi4Action hV₄ hP_cont hP_poly).div ?_ fun z hz ↦
    (integral_exp_phi4Action_pos hV₄ hz).ne'
  simpa only [one_mul] using
    contDiffOn_integral_mul_exp_phi4Action (P := fun _ : FieldSpace p ↦ (1 : ℝ))
      hV₄ continuous_const ⟨1, 0, fun x ↦ by simp⟩

end Smoothness

/-! ### 5. Exact Derivatives, Schwinger PDE, and Strict Convexity -/

section DerivativesAndConvexity

variable {p : ℕ}

private lemma integrable_actionLin_smul_exp
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    Integrable (fun x : FieldSpace p ↦
      Real.exp (phi4Action z.1 z.2 V₄ x) • ((actionLin x).smulRight (1 : ℝ))) volume :=
  integrable_actionLin_smulRight_exp hV₄ hz continuous_const ⟨1, 0, fun x ↦ by simp⟩

private lemma hasFDerivAt_phi4Partition_aux (N : ℝ)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    HasFDerivAt (phi4Partition N V₄)
      (N • ∫ x : FieldSpace p,
        Real.exp (phi4Action z.1 z.2 V₄ x) • ((actionLin x).smulRight (1 : ℝ))) z := by
  have heq : phi4Partition N V₄ = fun w : ParamSpace p ↦
      N * ∫ x : FieldSpace p, Real.exp (phi4Action w.1 w.2 V₄ x) • (1 : ℝ) := by
    ext w; simp [phi4Partition_def]
  rw [heq]
  exact (hasFDerivAt_integral_smul_exp_phi4Action hV₄ hz
    (P := fun _ : FieldSpace p ↦ (1 : ℝ)) continuous_const ⟨1, 0, fun x ↦ by simp⟩).const_mul N

theorem hasFDerivAt_phi4Partition (N : ℝ)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    HasFDerivAt (phi4Partition N V₄) (fderiv ℝ (phi4Partition N V₄) z) z :=
  (hasFDerivAt_phi4Partition_aux N hV₄ hz).differentiableAt.hasFDerivAt

theorem fderiv_phi4Partition_apply (N : ℝ)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (h : ParamSpace p) :
    fderiv ℝ (phi4Partition N V₄) z h =
      N * ∫ x : FieldSpace p,
        (⟪h.1, x⟫ + phi4Quadratic h.2 x) * Real.exp (phi4Action z.1 z.2 V₄ x) := by
  rw [(hasFDerivAt_phi4Partition_aux N hV₄ hz).fderiv, smul_apply, smul_eq_mul]
  congr 1
  rw [ContinuousLinearMap.integral_apply (integrable_actionLin_smul_exp hV₄ hz)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [ContinuousLinearMap.smulRight_apply, actionLin_apply, mul_comm]

theorem partial1_phi4Partition (N : ℝ)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (a : Fin p) :
    partial1 (phi4Partition N V₄) a z =
      N * ∫ x : FieldSpace p, x a * Real.exp (phi4Action z.1 z.2 V₄ x) := by
  rw [partial1_def, fderiv_phi4Partition_apply N hV₄ hz (eVec a, 0)]
  simp

theorem partial2_phi4Partition (N : ℝ)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (a b : Fin p) :
    partial2 (phi4Partition N V₄) a b z = (1 / 2 : ℝ) *
      (N * ∫ x : FieldSpace p, (x a * x b) * Real.exp (phi4Action z.1 z.2 V₄ x)) := by
  rw [partial2_def, fderiv_phi4Partition_apply N hV₄ hz (0, symBasisMat a b)]
  simp [phi4Quadratic_symBasisMat, mul_assoc, MeasureTheory.integral_const_mul]
  ring

theorem partial1_partial1_phi4Partition (N : ℝ)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (a b : Fin p) :
    partial1 (partial1 (phi4Partition N V₄) a) b z =
      N * ∫ x : FieldSpace p, (x a * x b) * Real.exp (phi4Action z.1 z.2 V₄ x) := by
  have hev : partial1 (phi4Partition N V₄) a =ᶠ[𝓝 z]
      fun w ↦ N * ∫ x : FieldSpace p, x a * Real.exp (phi4Action w.1 w.2 V₄ x) := by
    filter_upwards [(isOpen_posDefNegDomain p).mem_nhds hz] with w hw
    exact partial1_phi4Partition N hV₄ hw a
  rw [partial1_congr_of_eventuallyEq hev]
  have hbase := hasFDerivAt_integral_smul_exp_phi4Action hV₄ hz
    (P := fun x : FieldSpace p ↦ x a) (PiLp.continuous_apply 2 _ a)
    ⟨1, 1, fun x ↦ by
      rw [Real.norm_eq_abs, one_mul, pow_one]
      exact (PiLp.norm_apply_le x a).trans (by linarith [norm_nonneg x])⟩
  have hderiv : HasFDerivAt
      (fun w : ParamSpace p ↦ N * ∫ x : FieldSpace p, x a * Real.exp (phi4Action w.1 w.2 V₄ x))
      (N • ∫ x : FieldSpace p,
        Real.exp (phi4Action z.1 z.2 V₄ x) • ((actionLin x).smulRight (x a))) z := by
    have heq : (fun w : ParamSpace p ↦
        N * ∫ x : FieldSpace p, x a * Real.exp (phi4Action w.1 w.2 V₄ x)) =
        fun w ↦ N * ∫ x : FieldSpace p, Real.exp (phi4Action w.1 w.2 V₄ x) • x a := by
      ext w; congr 1
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp [smul_eq_mul, mul_comm])
    rw [heq]; exact hbase.const_mul N
  rw [partial1_def, hderiv.fderiv, smul_apply, smul_eq_mul]
  congr 1
  have hint_P : Integrable (fun x : FieldSpace p ↦
      Real.exp (phi4Action z.1 z.2 V₄ x) • ((actionLin x).smulRight (x a))) volume :=
    integrable_actionLin_smulRight_exp hV₄ hz (PiLp.continuous_apply 2 _ a)
      ⟨1, 1, fun x ↦ by
        rw [Real.norm_eq_abs, one_mul, pow_one]
        exact (PiLp.norm_apply_le x a).trans (by linarith [norm_nonneg x])⟩
  rw [ContinuousLinearMap.integral_apply hint_P]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [ContinuousLinearMap.smulRight_apply, actionLin_apply]; ring

/-- Exact Schwinger partial differential equation relating `∂Z/∂V₂` and `∂²Z/(∂V₁)²`. -/
theorem partial2_phi4Partition_eq_half_partial1_partial1 (N : ℝ)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (a b : Fin p) :
    partial2 (phi4Partition N V₄) a b z =
      (1 / 2 : ℝ) * partial1 (partial1 (phi4Partition N V₄) a) b z := by
  rw [partial2_phi4Partition N hV₄ hz a b, partial1_partial1_phi4Partition N hV₄ hz a b]

theorem fderiv_phi4FreeEnergy_apply {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (h : ParamSpace p) :
    fderiv ℝ (phi4FreeEnergy N V₄) z h =
      phi4Expect V₄ z (fun x ↦ ⟪h.1, x⟫ + phi4Quadratic h.2 x) := by
  have hz_diff := hasFDerivAt_phi4Partition N hV₄ hz
  have hw_diff : HasFDerivAt (phi4FreeEnergy N V₄)
      ((phi4Partition N V₄ z)⁻¹ • fderiv ℝ (phi4Partition N V₄) z) z := by
    have heq : phi4FreeEnergy N V₄ = fun w ↦ Real.log (phi4Partition N V₄ w) :=
      funext fun w ↦ phi4FreeEnergy_def N V₄ w
    rw [heq]; exact hz_diff.log (phi4Partition_ne_zero hN hV₄ hz)
  rw [hw_diff.fderiv, smul_apply, smul_eq_mul,
    fderiv_phi4Partition_apply N hV₄ hz h, phi4Expect_eq_div_phi4Partition hN.ne']
  ring

theorem partial1_phi4FreeEnergy {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (a : Fin p) :
    partial1 (phi4FreeEnergy N V₄) a z = phi4Expect V₄ z (fun x ↦ x a) := by
  rw [partial1_def, fderiv_phi4FreeEnergy_apply hN hV₄ hz (eVec a, 0)]
  simp

theorem partial2_phi4FreeEnergy {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (a b : Fin p) :
    partial2 (phi4FreeEnergy N V₄) a b z = (1 / 2 : ℝ) * phi4Expect V₄ z (fun x ↦ x a * x b) := by
  rw [partial2_def, fderiv_phi4FreeEnergy_apply hN hV₄ hz (0, symBasisMat a b)]
  simp [phi4Quadratic_symBasisMat, phi4Expect_const_mul]

theorem partial1_phi4FreeEnergy_zero_v1 {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : (0, V₂) ∈ posDefNegDomain p) (a : Fin p) :
    partial1 (phi4FreeEnergy N V₄) a (0, V₂) = 0 := by
  rw [partial1_phi4FreeEnergy hN hV₄ hV₂ a, phi4Expect_def]
  have hmp : MeasurePreserving
      (LinearIsometryEquiv.neg ℝ : FieldSpace p ≃ₗᵢ[ℝ] FieldSpace p).toMeasurableEquiv
      volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have hint := hmp.integral_comp'
    (fun x : FieldSpace p ↦ x a * Real.exp (phi4Action 0 V₂ V₄ x))
  have hneg : (∫ x : FieldSpace p, (-x) a * Real.exp (phi4Action 0 V₂ V₄ (-x))) =
      -(∫ x : FieldSpace p, x a * Real.exp (phi4Action 0 V₂ V₄ x)) := by
    have heq : (fun x : FieldSpace p ↦ (-x) a * Real.exp (phi4Action 0 V₂ V₄ (-x))) =
        fun x ↦ -(x a * Real.exp (phi4Action 0 V₂ V₄ x)) := by
      ext x
      have hact := phi4Action_neg_v1_neg (0 : FieldSpace p) V₂ V₄ x
      rw [neg_zero] at hact
      rw [PiLp.neg_apply, hact]; ring
    rw [heq, MeasureTheory.integral_neg]
  have hzero : ∫ x : FieldSpace p, x a * Real.exp (phi4Action 0 V₂ V₄ x) = 0 := by
    have h1 : ∫ x : FieldSpace p, (-x) a * Real.exp (phi4Action 0 V₂ V₄ (-x)) =
        ∫ x : FieldSpace p, x a * Real.exp (phi4Action 0 V₂ V₄ x) := by simpa using hint
    linarith
  rw [hzero, zero_div]

private lemma fderiv_phi4Expect_eq {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsRepulsive4Tensor V₄) {z : ParamSpace p} (hz : z ∈ posDefNegDomain p)
    {P : FieldSpace p → ℝ} (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) (h : ParamSpace p) :
    fderiv ℝ (fun w ↦ phi4Expect V₄ w P) z h =
      phi4Expect V₄ z (fun x ↦ P x * (⟪h.1, x⟫ + phi4Quadratic h.2 x)) -
        phi4Expect V₄ z P * phi4Expect V₄ z (fun x ↦ ⟪h.1, x⟫ + phi4Quadratic h.2 x) := by
  let num : ParamSpace p → ℝ :=
    fun w ↦ ∫ x : FieldSpace p, Real.exp (phi4Action w.1 w.2 V₄ x) • P x
  let den : ParamSpace p → ℝ :=
    fun w ↦ ∫ x : FieldSpace p, Real.exp (phi4Action w.1 w.2 V₄ x) • (1 : ℝ)
  have hnum_deriv := hasFDerivAt_integral_smul_exp_phi4Action hV₄ hz hP_cont hP_poly
  have hden_deriv := hasFDerivAt_integral_smul_exp_phi4Action hV₄ hz
    (P := fun _ : FieldSpace p ↦ (1 : ℝ)) continuous_const ⟨1, 0, fun x ↦ by simp⟩
  have hden_pos : 0 < den z := by
    simpa [den, smul_eq_mul] using integral_exp_phi4Action_pos hV₄ hz
  have hdiv := hnum_deriv.mul ((hasFDerivAt_inv hden_pos.ne').comp z hden_deriv)
  have heq : (fun w ↦ phi4Expect V₄ w P) = fun w ↦ num w * (den w)⁻¹ := by
    ext w; simp [phi4Expect_def, div_eq_mul_inv, num, den, smul_eq_mul, mul_comm]
  rw [heq]
  change fderiv ℝ (num * ((fun t : ℝ ↦ t⁻¹) ∘ den)) z h = _
  rw [hdiv.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hint_P' : Integrable (fun x : FieldSpace p ↦
      Real.exp (phi4Action z.1 z.2 V₄ x) • ((actionLin x).smulRight (P x))) volume :=
    integrable_actionLin_smulRight_exp hV₄ hz hP_cont hP_poly
  have hnum' : (∫ x : FieldSpace p,
      Real.exp (phi4Action z.1 z.2 V₄ x) • ((actionLin x).smulRight (P x))) h =
      ∫ x : FieldSpace p,
        (P x * (⟪h.1, x⟫ + phi4Quadratic h.2 x)) * Real.exp (phi4Action z.1 z.2 V₄ x) := by
    rw [ContinuousLinearMap.integral_apply hint_P']
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [ContinuousLinearMap.smulRight_apply, actionLin_apply]; ring
  have hden' : (∫ x : FieldSpace p,
      Real.exp (phi4Action z.1 z.2 V₄ x) • ((actionLin x).smulRight (1 : ℝ))) h =
      ∫ x : FieldSpace p,
        (⟪h.1, x⟫ + phi4Quadratic h.2 x) * Real.exp (phi4Action z.1 z.2 V₄ x) := by
    rw [ContinuousLinearMap.integral_apply (integrable_actionLin_smul_exp hV₄ hz)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [ContinuousLinearMap.smulRight_apply, actionLin_apply, mul_comm]
  rw [hnum', hden']
  have hnum_eq : (∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 V₄ x) * P x) =
      ∫ x : FieldSpace p, P x * Real.exp (phi4Action z.1 z.2 V₄ x) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have hden_eq : den z = ∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 V₄ x) := by
    simp [den, smul_eq_mul]
  dsimp only [Function.comp_def]
  rw [hnum_eq, hden_eq, phi4Expect_def, phi4Expect_def, phi4Expect_def]
  have hI_ne : (∫ x : FieldSpace p, Real.exp (phi4Action z.1 z.2 V₄ x)) ≠ 0 :=
    (integral_exp_phi4Action_pos hV₄ hz).ne'
  field_simp [hI_ne]
  ring

theorem partial1_partial1_phi4FreeEnergy {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (a b : Fin p) :
    partial1 (partial1 (phi4FreeEnergy N V₄) a) b z =
      phi4Expect V₄ z (fun x ↦ x a * x b) -
        phi4Expect V₄ z (fun x ↦ x a) * phi4Expect V₄ z (fun x ↦ x b) := by
  have hev : partial1 (phi4FreeEnergy N V₄) a =ᶠ[𝓝 z]
      fun w ↦ phi4Expect V₄ w (fun x ↦ x a) := by
    filter_upwards [(isOpen_posDefNegDomain p).mem_nhds hz] with w hw
    exact partial1_phi4FreeEnergy hN hV₄ hw a
  rw [partial1_congr_of_eventuallyEq hev, partial1_def]
  have hf := fderiv_phi4Expect_eq hV₄ hz (P := fun x : FieldSpace p ↦ x a)
    (PiLp.continuous_apply 2 _ a) ⟨1, 1, fun x ↦ by
      rw [Real.norm_eq_abs, one_mul, pow_one]
      exact (PiLp.norm_apply_le x a).trans (by linarith [norm_nonneg x])⟩ (eVec b, 0)
  simpa using hf

/-- Exact identity relating the disconnected 2-point derivative `∂W/∂V₂` to `G₂` and `G₁`. -/
theorem partial2_phi4FreeEnergy_eq {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (a b : Fin p) :
    partial2 (phi4FreeEnergy N V₄) a b z =
      (1 / 2 : ℝ) * (partial1 (partial1 (phi4FreeEnergy N V₄) a) b z +
        partial1 (phi4FreeEnergy N V₄) a z * partial1 (phi4FreeEnergy N V₄) b z) := by
  rw [partial2_phi4FreeEnergy hN hV₄ hz a b, partial1_partial1_phi4FreeEnergy hN hV₄ hz a b,
    partial1_phi4FreeEnergy hN hV₄ hz a, partial1_phi4FreeEnergy hN hV₄ hz b]
  ring

theorem fderiv_snd_phi4FreeEnergy_eq_variance {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (h : ParamSpace p) :
    fderiv ℝ (fun w ↦ fderiv ℝ (phi4FreeEnergy N V₄) w h) z h =
      phi4Expect V₄ z (fun x ↦
        ((⟪h.1, x⟫ + phi4Quadratic h.2 x) -
          phi4Expect V₄ z (fun y ↦ ⟪h.1, y⟫ + phi4Quadratic h.2 y)) ^ 2) := by
  let T : FieldSpace p → ℝ := fun x ↦ ⟪h.1, x⟫ + phi4Quadratic h.2 x
  have hT_cont : Continuous T :=
    (continuous_const.inner continuous_id).add (continuous_phi4Quadratic h.2)
  have hT_poly : ∃ C M, ∀ x : FieldSpace p, ‖T x‖ ≤ C * (1 + ‖x‖) ^ M := by
    obtain ⟨C₀, _, hlin⟩ := norm_actionLin_le (p := p)
    refine ⟨C₀ * ‖h‖, 2, fun x ↦ ?_⟩
    rw [show T x = actionLin x h from (actionLin_apply x h).symm]
    exact ((actionLin x).le_opNorm h).trans
      ((mul_le_mul_of_nonneg_right (hlin x) (norm_nonneg h)).trans_eq (by ring))
  have hev : (fun w ↦ fderiv ℝ (phi4FreeEnergy N V₄) w h) =ᶠ[𝓝 z]
      fun w ↦ phi4Expect V₄ w T := by
    filter_upwards [(isOpen_posDefNegDomain p).mem_nhds hz] with w hw
    exact fderiv_phi4FreeEnergy_apply hN hV₄ hw h
  rw [hev.fderiv_eq]
  have hder := fderiv_phi4Expect_eq hV₄ hz hT_cont hT_poly h
  have hvar : phi4Expect V₄ z (fun x ↦ (T x - phi4Expect V₄ z T) ^ 2) =
      phi4Expect V₄ z (fun x ↦ T x * T x) - phi4Expect V₄ z T * phi4Expect V₄ z T := by
    let μ : ℝ := phi4Expect V₄ z T
    have hT_int := integrable_mul_exp_phi4Action hV₄ hz hT_cont hT_poly
    obtain ⟨C_T, M_T, hT_b⟩ := hT_poly
    have hT2_int :
        Integrable (fun x ↦ (T x * T x) * Real.exp (phi4Action z.1 z.2 V₄ x)) volume := by
      refine integrable_mul_exp_phi4Action hV₄ hz (hT_cont.mul hT_cont)
        ⟨|C_T| ^ 2, M_T + M_T, fun x ↦ ?_⟩
      rw [Real.norm_eq_abs, abs_mul]
      have hx : |T x| ≤ |C_T| * (1 + ‖x‖) ^ M_T :=
        (hT_b x).trans (mul_le_mul_of_nonneg_right (le_abs_self C_T) (by positivity))
      calc |T x| * |T x| ≤ (|C_T| * (1 + ‖x‖) ^ M_T) * (|C_T| * (1 + ‖x‖) ^ M_T) :=
            mul_self_le_mul_self (abs_nonneg _) hx
        _ = |C_T| ^ 2 * (1 + ‖x‖) ^ (M_T + M_T) := by rw [pow_add]; ring
    have hconst_int :
        Integrable (fun x ↦ (μ ^ 2) * Real.exp (phi4Action z.1 z.2 V₄ x)) volume :=
      (integrable_exp_phi4Action hV₄ hz).const_mul (μ ^ 2)
    have h2μ_int :
        Integrable (fun x ↦ (2 * μ * T x) * Real.exp (phi4Action z.1 z.2 V₄ x)) volume := by
      simpa [mul_assoc] using hT_int.const_mul (2 * μ)
    have hsub_int :
        Integrable (fun x ↦ (T x * T x - 2 * μ * T x) * Real.exp (phi4Action z.1 z.2 V₄ x))
          volume :=
      (hT2_int.sub h2μ_int).congr (Filter.Eventually.of_forall fun x ↦ by simp [sub_mul])
    have hexp_eq : (fun x : FieldSpace p ↦ (T x - μ) ^ 2) =
        fun x ↦ (T x * T x - 2 * μ * T x) + μ ^ 2 := funext fun x ↦ by ring
    rw [hexp_eq, phi4Expect_add V₄ z hsub_int hconst_int,
      phi4Expect_sub V₄ z hT2_int h2μ_int, phi4Expect_const hV₄ hz, phi4Expect_const_mul]
    simp only [μ]; ring
  rw [hder, hvar]

theorem fderiv_snd_phi4FreeEnergy_pos {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) {h : ParamSpace p} (hh : h ≠ 0) :
    0 < fderiv ℝ (fun w ↦ fderiv ℝ (phi4FreeEnergy N V₄) w h) z h := by
  rw [fderiv_snd_phi4FreeEnergy_eq_variance hN hV₄ hz h]
  let T : FieldSpace p → ℝ := fun x ↦ ⟪h.1, x⟫ + phi4Quadratic h.2 x
  let μ : ℝ := phi4Expect V₄ z T
  let g : FieldSpace p → ℝ := fun x ↦ (T x - μ) ^ 2 * Real.exp (phi4Action z.1 z.2 V₄ x)
  have hg_cont : Continuous g :=
    (((continuous_const.inner continuous_id).add (continuous_phi4Quadratic h.2)).sub
      continuous_const |>.pow 2).mul
      (Real.continuous_exp.comp (continuous_phi4Action z.1 z.2 V₄))
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hg_int : Integrable g volume := by
    obtain ⟨C₀, _, hlin⟩ := norm_actionLin_le (p := p)
    refine integrable_mul_exp_phi4Action hV₄ hz
      (((continuous_const.inner continuous_id).add (continuous_phi4Quadratic h.2)).sub
        continuous_const |>.pow 2)
      ⟨(C₀ * ‖h‖ + |μ|) ^ 2, 4, fun x ↦ ?_⟩
    have hTx : |T x| ≤ C₀ * ‖h‖ * (1 + ‖x‖) ^ 2 := by
      rw [show T x = actionLin x h from (actionLin_apply x h).symm, ← Real.norm_eq_abs]
      exact ((actionLin x).le_opNorm h).trans
        ((mul_le_mul_of_nonneg_right (hlin x) (norm_nonneg h)).trans_eq (by ring))
    have h1x : (1 : ℝ) ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
    have habs : |T x - μ| ≤ (C₀ * ‖h‖ + |μ|) * (1 + ‖x‖) ^ 2 := by
      calc |T x - μ| ≤ |T x| + |μ| := abs_sub _ _
        _ ≤ C₀ * ‖h‖ * (1 + ‖x‖) ^ 2 + |μ| * (1 + ‖x‖) ^ 2 :=
            add_le_add hTx (le_mul_of_one_le_right (abs_nonneg μ) h1x)
        _ = (C₀ * ‖h‖ + |μ|) * (1 + ‖x‖) ^ 2 := by ring
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs (T x - μ)]
    exact (sq_le_sq' (by linarith [abs_nonneg (T x - μ)]) habs).trans_eq (by ring)
  rw [phi4Expect_def]
  refine div_pos (lt_of_le_of_ne (MeasureTheory.integral_nonneg hg_nn) ?_)
    (integral_exp_phi4Action_pos hV₄ hz)
  intro hzero
  have hae : g =ᵐ[volume] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hg_nn) hg_int).mp hzero.symm
  have hall : g = 0 := MeasureTheory.Measure.eq_of_ae_eq hae hg_cont continuous_zero
  have hTeq : ∀ x : FieldSpace p, T x = μ := fun x ↦ by
    have hsq : (T x - μ) ^ 2 = 0 :=
      (mul_eq_zero.mp (congrFun hall x)).resolve_right (Real.exp_pos _).ne'
    linarith [sq_eq_zero_iff.mp hsq]
  have hμ0 : μ = 0 := by simpa [T] using (hTeq 0).symm
  have hT0 : ∀ x : FieldSpace p, T x = 0 := fun x ↦ (hTeq x).trans hμ0
  have hh1 : h.1 = 0 := by
    have hinner : ∀ x : FieldSpace p, ⟪h.1, x⟫ = 0 := fun x ↦ by
      have hp1 := hT0 x; have hm1 := hT0 (-x)
      simp only [T, inner_neg_right, phi4Quadratic_neg_right] at hp1 hm1; linarith
    have hi := hinner h.1
    rw [real_inner_self_eq_norm_sq] at hi
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have hh2 : h.2 = 0 := by
    have hquad : ∀ x : FieldSpace p, phi4Quadratic h.2 x = 0 := fun x ↦ by
      simpa [T, hh1] using hT0 x
    apply Subtype.ext; ext a b
    have h1 := hquad (eVec a + eVec b); have h2 := hquad (eVec a); have h3 := hquad (eVec b)
    have hdiff := phi4Quadratic_eVec_eVec h.2 a b
    simp only [ZeroMemClass.coe_zero, Matrix.zero_apply]
    linarith
  exact hh (Prod.ext hh1 hh2)

theorem fderiv_snd_phi4FreeEnergy_v1_pos {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) {v₁ : FieldSpace p} (hv₁ : v₁ ≠ 0) :
    0 < fderiv ℝ (fun w₁ ↦ fderiv ℝ (fun u₁ ↦ phi4FreeEnergy N V₄ (u₁, z.2)) w₁ v₁) z.1 v₁ := by
  let W := phi4FreeEnergy N V₄
  let ι : FieldSpace p → ParamSpace p := fun u₁ ↦ (u₁, z.2)
  have hι : ∀ u₁, HasFDerivAt ι (ContinuousLinearMap.inl ℝ (FieldSpace p) (SymMat p)) u₁ :=
    fun u₁ ↦ (hasFDerivAt_id u₁).prodMk (hasFDerivAt_const z.2 u₁)
  have hcd2 : ContDiffOn ℝ (2 : ℕ∞ω) W (posDefNegDomain p) :=
    (contDiffOn_phi4FreeEnergy hN hV₄).of_le (by simp)
  have hdom : ∀ w₁ : FieldSpace p, (w₁, z.2) ∈ posDefNegDomain p := fun w₁ ↦
    (mem_posDefNegDomain_iff (w₁, z.2)).mpr ((mem_posDefNegDomain_iff z).mp hz)
  have heq : (fun w₁ ↦ fderiv ℝ (fun u₁ ↦ W (u₁, z.2)) w₁ v₁) =
      fun w₁ ↦ fderiv ℝ W (w₁, z.2) (v₁, 0) := by
    ext w₁
    have hW_diff : DifferentiableAt ℝ W (w₁, z.2) :=
      (hcd2.differentiableOn (by norm_num) (w₁, z.2) (hdom w₁)).differentiableAt
        ((isOpen_posDefNegDomain p).mem_nhds (hdom w₁))
    have hcomp := hW_diff.hasFDerivAt.comp w₁ (hι w₁)
    change fderiv ℝ (W ∘ ι) w₁ v₁ = _
    rw [hcomp.fderiv]; rfl
  rw [heq]
  have hf_diff : DifferentiableAt ℝ (fun w ↦ fderiv ℝ W w (v₁, 0)) z := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ W) z :=
      (hcd2.contDiffAt ((isOpen_posDefNegDomain p).mem_nhds hz)).fderiv_right (by norm_num)
    exact (hfd.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hcomp2 := hf_diff.hasFDerivAt.comp z.1 (hι z.1)
  change 0 < fderiv ℝ ((fun w ↦ fderiv ℝ W w (v₁, 0)) ∘ ι) z.1 v₁
  rw [hcomp2.fderiv]
  have hne : ((v₁, (0 : SymMat p)) : ParamSpace p) ≠ 0 := fun h0 ↦ hv₁ (congrArg Prod.fst h0)
  simpa [ι] using fderiv_snd_phi4FreeEnergy_pos hN hV₄ hz hne

/-- Connected 2-point covariance matrix `(G₂)_{ab} = ∂²W / (∂V₁^a ∂V₁^b)`. -/
def phi4CovMatrix (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (z : ParamSpace p) : Matrix (Fin p) (Fin p) ℝ :=
  fun a b ↦ partial1 (partial1 (phi4FreeEnergy N V₄) a) b z

theorem phi4CovMatrix_def (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (z : ParamSpace p) (a b : Fin p) :
    phi4CovMatrix N V₄ z a b = partial1 (partial1 (phi4FreeEnergy N V₄) a) b z := by
  rfl

theorem phi4CovMatrix_posDef {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    (phi4CovMatrix N V₄ z).PosDef := by
  let W := phi4FreeEnergy N V₄
  have hcd2 : ContDiffAt ℝ 2 W z :=
    ((contDiffOn_phi4FreeEnergy hN hV₄).of_le (m := (2 : ℕ∞ω)) (by simp)).contDiffAt
      ((isOpen_posDefNegDomain p).mem_nhds hz)
  have hsym : (phi4CovMatrix N V₄ z).IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, phi4CovMatrix_def]
    exact partial1_partial1_comm hcd2 b a
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun v hv ↦ ?_
  let v₁ : FieldSpace p := WithLp.toLp 2 v
  have hv₁ : v₁ ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  have hne : ((v₁, (0 : SymMat p)) : ParamSpace p) ≠ 0 := fun h0 ↦ hv₁ (congrArg Prod.fst h0)
  have hpos := fderiv_snd_phi4FreeEnergy_pos hN hV₄ hz hne
  have hexp : (fun w ↦ fderiv ℝ W w (v₁, 0)) =
      fun w ↦ ∑ a : Fin p, v a * partial1 W a w := by
    ext w
    rw [fderiv_paramSpace_apply]
    simp [v₁]
  have hfd_a : ∀ a : Fin p, DifferentiableAt ℝ (partial1 W a) z := fun a ↦
    (contDiffAt_partial1 hcd2 a).differentiableAt one_ne_zero
  have hsum_deriv : HasFDerivAt (fun w ↦ ∑ a : Fin p, v a * partial1 W a w)
      (∑ a : Fin p, v a • fderiv ℝ (partial1 W a) z) z :=
    HasFDerivAt.fun_sum fun a _ ↦ ((hfd_a a).hasFDerivAt.const_mul (v a))
  have hquad : fderiv ℝ (fun w ↦ fderiv ℝ W w (v₁, 0)) z (v₁, 0) =
      star v ⬝ᵥ ((phi4CovMatrix N V₄ z) *ᵥ v) := by
    rw [hexp, hsum_deriv.fderiv, sum_apply]
    simp only [smul_apply, smul_eq_mul, star_trivial, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [fderiv_paramSpace_apply]
    dsimp only [W]
    simp [v₁, phi4CovMatrix_def, mul_comm]
  linarith

end DerivativesAndConvexity

end Papers.arxiv_2305_16050
