module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04857.AppendixBIdentities
public import Papers.arxiv_2304_04857.PreFieldStrength

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Admissible Lagrangian Gauge Models, Covariant Equations of Motion, and $\mathfrak{su}(2)$ Remark

This module formalizes the Lagrangian gauge model definitions, divergence-free admissibility
criteria, covariant equations of motion $\mathcal{E}_C^a$, and $\mathfrak{su}(2)$ remarks from
Section 2.1 of V. G. Kupriyanov, M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`).

## Main declarations

* `Papers.«arxiv-2304.04857».minkowskiMetric`,
  `Papers.«arxiv-2304.04857».minkowskiMetric_symm`,
  `Papers.«arxiv-2304.04857».minkowskiMetric_four_eq`,
  `Papers.«arxiv-2304.04857».minkowskiMetric4`,
  `Papers.«arxiv-2304.04857».covFieldStrengthUp`, and
  `Papers.«arxiv-2304.04857».gaugeLagrangianDensity`: The $d$-dimensional Minkowski metric
  $\eta = \mathrm{diag}(+1, -1, \dots, -1)$ on $\mathcal{M} = \mathbb{R}^d$ and its 4D
  specialization `minkowskiMetric4`, raised deformed field strength $\mathcal{F}^{ab}$, and gauge
  Lagrangian density $-\frac{1}{4}\mathcal{F}_{ab}\mathcal{F}_{cd}\eta^{ca}\eta^{bd}$
  (Eq. (2.7)).
* `Papers.«arxiv-2304.04857».IsBivectorDivergenceFree`,
  `Papers.«arxiv-2304.04857».IsAdmissibleLieStructure`, and
  `Papers.«arxiv-2304.04857».isBivectorDivergenceFree_liePoisson_iff`: The compatibility condition
  $\partial_a \Theta^{ab} = 0$ (Eq. (2.8)) and equivalence with $f^{ab}_a = 0$
  (Eq. (2.9)).
* `Papers.«arxiv-2304.04857».covEOMQuadraticTerm` and `Papers.«arxiv-2304.04857».covEOM`: The
  quadratic structure-constant correction and manifestly gauge-covariant equations of motion
  $\mathcal{E}_C^a$ (Proposition 2.2 and Eq. (2.33)).
* `Papers.«arxiv-2304.04857».su2StructureConstants`,
  `Papers.«arxiv-2304.04857».su2_covEOMQuadraticTerm_eq_zero`,
  `Papers.«arxiv-2304.04857».su2WithTimeStructureConstants`, and
  `Papers.«arxiv-2304.04857».su2WithTime_covEOMQuadraticTerm_ne_zero`: The 3D $\mathfrak{su}(2)$
  and 4D $\mathfrak{su}(2) \times \mathbb{R}$ examples from the Remark after Proposition 2.2.

## Source correspondence

* Section 2.1.1, Eq. (2.7) (lines 344–346): `minkowskiMetric`,
  `minkowskiMetric_symm`, `minkowskiMetric_four_eq`, `minkowskiMetric4`, `gaugeLagrangianDensity`
* Section 2.1.1, Eqs. (2.8)–(2.9) (lines 347–354):
  `IsBivectorDivergenceFree`, `IsAdmissibleLieStructure`,
  `isBivectorDivergenceFree_liePoisson_iff`
* Section 2.1.1, Proposition 2.2 (lines 358–368) and Eq. (2.33) (line
  497): `covFieldStrengthUp`, `covEOMQuadraticTerm`, `covEOM`
* Section 2.1.1, Remark (lines 375–380): `su2StructureConstants`,
  `su2_covEOMQuadraticTerm_eq_zero`, `su2WithTimeStructureConstants`,
  `su2WithTime_covEOMQuadraticTerm_ne_zero`
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section AdmissibleLagrangianModels

variable {d : ℕ}

/-- The $d$-dimensional Minkowski metric $\eta = \mathrm{diag}(+1, -1, \dots, -1)$ on
$\mathcal{M} = \mathbb{R}^d$ (Eq. (2.7), lines 344–346). -/
def minkowskiMetric (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ if i.val = 0 then (1 : ℝ) else -1

lemma minkowskiMetric_def (d : ℕ) :
    minkowskiMetric d = Matrix.diagonal fun i ↦ if i.val = 0 then (1 : ℝ) else -1 := by
  rw [minkowskiMetric]

@[simp]
lemma minkowskiMetric_diag (d : ℕ) (a : Fin d) :
    minkowskiMetric d a a = if a.val = 0 then 1 else -1 := by
  rw [minkowskiMetric_def, Matrix.diagonal_apply_eq]

@[simp]
lemma minkowskiMetric_offDiag {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    minkowskiMetric d a b = 0 := by
  rw [minkowskiMetric_def, Matrix.diagonal_apply_ne _ hab]

/-- Symmetry of the $d$-dimensional Minkowski metric $\eta_{ab} = \eta_{ba}$. -/
theorem minkowskiMetric_symm (d : ℕ) (a b : Fin d) :
    minkowskiMetric d a b = minkowskiMetric d b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · rw [minkowskiMetric_offDiag hab, minkowskiMetric_offDiag (Ne.symm hab)]

/-- The 4-dimensional Minkowski metric $\eta = \mathrm{diag}(+1, -1, -1, -1)$
(4D specialization of Eq. (2.7), lines 344–346). -/
def minkowskiMetric4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, -1]

lemma minkowskiMetric4_def :
    minkowskiMetric4 = Matrix.diagonal ![1, -1, -1, -1] := by
  rw [minkowskiMetric4]

theorem minkowskiMetric4_symm (a b : Fin 4) :
    minkowskiMetric4 a b = minkowskiMetric4 b a := by
  fin_cases a <;> fin_cases b <;> simp [minkowskiMetric4_def]

lemma minkowskiMetric4_zero_zero : minkowskiMetric4 0 0 = 1 := by
  rw [minkowskiMetric4_def]
  simp

lemma minkowskiMetric4_one_one : minkowskiMetric4 1 1 = -1 := by
  rw [minkowskiMetric4_def]
  simp

lemma minkowskiMetric4_two_two : minkowskiMetric4 2 2 = -1 := by
  rw [minkowskiMetric4_def]
  simp

lemma minkowskiMetric4_three_three : minkowskiMetric4 3 3 = -1 := by
  rw [minkowskiMetric4_def]
  simp

@[simp]
lemma minkowskiMetric4_diag (a : Fin 4) :
    minkowskiMetric4 a a = if a = 0 then 1 else -1 := by
  fin_cases a <;> simp [minkowskiMetric4_def]

@[simp]
lemma minkowskiMetric4_offDiag {a b : Fin 4} (hab : a ≠ b) :
    minkowskiMetric4 a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [minkowskiMetric4_def]

/-- In dimension $d = 4$, `minkowskiMetric 4` agrees with `minkowskiMetric4`. -/
theorem minkowskiMetric_four_eq : minkowskiMetric 4 = minkowskiMetric4 := by
  rw [minkowskiMetric_def, minkowskiMetric4_def]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The index-raised deformed field strength
$\mathcal{F}^{ab}(x) = \eta^{ac} \eta^{bd} \mathcal{F}_{cd}(x)$. -/
noncomputable def covFieldStrengthUp (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b : Fin d) : ℝ :=
  ∑ c : Fin d, ∑ d' : Fin d,
    η a c * η b d' * covFieldStrength sc γ ρ A x c d'

lemma covFieldStrengthUp_def (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b : Fin d) :
    covFieldStrengthUp sc η γ ρ A x a b =
      ∑ c : Fin d, ∑ d' : Fin d,
        η a c * η b d' * covFieldStrength sc γ ρ A x c d' := by
  rw [covFieldStrengthUp]

/-- Skew-symmetry of the index-raised deformed field strength $\mathcal{F}^{ab}(x)$:
$\mathcal{F}^{ab}(x) = -\mathcal{F}^{ba}(x)$. -/
theorem covFieldStrengthUp_skew (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b : Fin d) :
    covFieldStrengthUp sc η γ ρ A x a b = -covFieldStrengthUp sc η γ ρ A x b a := by
  rw [covFieldStrengthUp_def, covFieldStrengthUp_def, ← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d' _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [covFieldStrength_skew sc γ ρ A x d' c]
  ring

@[simp]
theorem covFieldStrengthUp_self (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    covFieldStrengthUp sc η γ ρ A x a a = 0 := by
  have h := covFieldStrengthUp_skew sc η γ ρ A x a a
  linarith

/-- The classical gauge Lagrangian density
$\mathcal{L}_g(A)(x) = -\frac{1}{4}\mathcal{F}_{ab}\mathcal{F}_{cd}\eta^{ca}\eta^{bd}$
(Eq. (2.7), lines 344–346). -/
noncomputable def gaugeLagrangianDensity (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  -(1 / 4 : ℝ) *
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
      covFieldStrength sc γ ρ A x a b *
        covFieldStrength sc γ ρ A x c d' *
        η c a * η b d'

lemma gaugeLagrangianDensity_def (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    gaugeLagrangianDensity sc η γ ρ A x =
      -(1 / 4 : ℝ) *
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrength sc γ ρ A x a b *
            covFieldStrength sc γ ρ A x c d' *
            η c a * η b d' := by
  rw [gaugeLagrangianDensity]

/-- The compatibility condition $\partial_a \Theta^{ab}(x) = 0$ ensuring gauge invariance of the
unweighted classical action $S_g[A]$ (Eq. (2.8), line 349). -/
def IsBivectorDivergenceFree (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (x : Fin d → ℝ) (b : Fin d),
    ∑ a : Fin d, partialDeriv a (fun y ↦ Θ y a b) x = 0

lemma isBivectorDivergenceFree_def (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    IsBivectorDivergenceFree Θ =
      (∀ (x : Fin d → ℝ) (b : Fin d),
        ∑ a : Fin d, partialDeriv a (fun y ↦ Θ y a b) x = 0) := by
  rw [IsBivectorDivergenceFree]

@[simp]
lemma isBivectorDivergenceFree_iff (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    IsBivectorDivergenceFree Θ ↔
      ∀ (x : Fin d → ℝ) (b : Fin d),
        ∑ a : Fin d, partialDeriv a (fun y ↦ Θ y a b) x = 0 := by
  rw [isBivectorDivergenceFree_def]

/-- The admissibility (unimodularity) condition $f^{ab}_a = 0$ on Lie algebra structure constants
(Eq. (2.9), line 353). -/
def IsAdmissibleLieStructure (sc : LieStructureConstants d) : Prop :=
  ∀ b : Fin d, ∑ a : Fin d, sc.f a b a = 0

lemma isAdmissibleLieStructure_def (sc : LieStructureConstants d) :
    IsAdmissibleLieStructure sc = (∀ b : Fin d, ∑ a : Fin d, sc.f a b a = 0) := by
  rw [IsAdmissibleLieStructure]

@[simp]
lemma isAdmissibleLieStructure_iff (sc : LieStructureConstants d) :
    IsAdmissibleLieStructure sc ↔ ∀ b : Fin d, ∑ a : Fin d, sc.f a b a = 0 := by
  rw [isAdmissibleLieStructure_def]

/-- For a Poisson bivector of Lie-algebraic type $\Theta^{ab}(x) = f^{ab}_c x^c$, the
compatibility condition $\partial_a \Theta^{ab} = 0$ (Eq. (2.8)) is equivalent to the
structure-constant condition $f^{ab}_a = 0$ (Eq. (2.9), lines 347–354). -/
theorem isBivectorDivergenceFree_liePoisson_iff (sc : LieStructureConstants d) :
    IsBivectorDivergenceFree (liePoissonBivector sc) ↔ IsAdmissibleLieStructure sc := by
  rw [isBivectorDivergenceFree_iff, isAdmissibleLieStructure_iff]
  simp only [oneForm_bracket_eq_structureConstants]
  exact ⟨fun h b ↦ h 0 b, fun h _ b ↦ h b⟩

/-- The quadratic structure-constant modification term
$\frac{1}{2}\mathcal{F}_{de} f^{de}_b \mathcal{F}^{ab} -
\mathcal{F}_{de} f^{ae}_b \mathcal{F}^{db}$ appearing in the covariant equations of motion
$\mathcal{E}_C^a$ (Proposition 2.2, line 366, and Remark, line 377). -/
noncomputable def covEOMQuadraticTerm (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) (a : Fin d) : ℝ :=
  let FUp : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun p q ↦ ∑ r : Fin d, ∑ s : Fin d, η p r * η q s * F r s
  (1 / 2 : ℝ) *
      (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, F d' e * sc.f d' e b * FUp a b) -
    (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, F d' e * sc.f a e b * FUp d' b)

lemma covEOMQuadraticTerm_def (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) (a : Fin d) :
    covEOMQuadraticTerm sc η F a =
      let FUp : Matrix (Fin d) (Fin d) ℝ :=
        Matrix.of fun p q ↦ ∑ r : Fin d, ∑ s : Fin d, η p r * η q s * F r s
      (1 / 2 : ℝ) *
          (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, F d' e * sc.f d' e b * FUp a b) -
        (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, F d' e * sc.f a e b * FUp d' b) := by
  rw [covEOMQuadraticTerm]

/-- The manifestly gauge-covariant equations of motion expression
$\mathcal{E}_C^a := \mathcal{D}_c \mathcal{F}^{ca} +
\frac{1}{2}\mathcal{F}_{de} f^{de}_b \mathcal{F}^{ab} -
\mathcal{F}_{de} f^{ae}_b \mathcal{F}^{db}$ (Proposition 2.2, lines 365–366,
and Eq. (2.33), line 497). -/
noncomputable def covEOM (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) : ℝ :=
  (∑ c : Fin d, covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a) x) +
    (1 / 2 : ℝ) *
      (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        covFieldStrength sc γ ρ A x d' e * sc.f d' e b *
          covFieldStrengthUp sc η γ ρ A x a b) -
    (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
      covFieldStrength sc γ ρ A x d' e * sc.f a e b *
        covFieldStrengthUp sc η γ ρ A x d' b)

lemma covEOM_def (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    covEOM sc η γ ρ A x a =
      (∑ c : Fin d, covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a) x) +
        (1 / 2 : ℝ) *
          (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x d' e * sc.f d' e b *
              covFieldStrengthUp sc η γ ρ A x a b) -
        (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x d' e * sc.f a e b *
            covFieldStrengthUp sc η γ ρ A x d' b) := by
  rw [covEOM]

end AdmissibleLagrangianModels

section Su2Remark

private def su2Coeff (a b c : Fin 3) : ℤ :=
  if a = 0 ∧ b = 1 ∧ c = 2 then 1
  else if a = 1 ∧ b = 2 ∧ c = 0 then 1
  else if a = 2 ∧ b = 0 ∧ c = 1 then 1
  else if a = 1 ∧ b = 0 ∧ c = 2 then -1
  else if a = 2 ∧ b = 1 ∧ c = 0 then -1
  else if a = 0 ∧ b = 2 ∧ c = 1 then -1
  else 0

private lemma su2_f_eq (lam : ℝ) (a b c : Fin 3) :
    (if a = 0 ∧ b = 1 ∧ c = 2 then lam
      else if a = 1 ∧ b = 2 ∧ c = 0 then lam
      else if a = 2 ∧ b = 0 ∧ c = 1 then lam
      else if a = 1 ∧ b = 0 ∧ c = 2 then -lam
      else if a = 2 ∧ b = 1 ∧ c = 0 then -lam
      else if a = 0 ∧ b = 2 ∧ c = 1 then -lam
      else 0) = lam * (su2Coeff a b c : ℝ) := by
  dsimp only [su2Coeff]
  split_ifs <;> simp

private lemma su2Coeff_skew :
    ∀ a b c : Fin 3, su2Coeff a b c = -su2Coeff b a c := by decide

private lemma su2Coeff_jacobi :
    ∀ j k a i : Fin 3,
      ∑ l : Fin 3,
        (su2Coeff k l i * su2Coeff j a l +
          su2Coeff j l i * su2Coeff a k l +
          su2Coeff a l i * su2Coeff k j l) = 0 := by decide

/-- The 3-dimensional $\mathfrak{su}(2)$ structure constants $f^{ab}_c = \lambda \varepsilon_{abc}$
(Section 2.1.1, Remark, line 375). -/
def su2StructureConstants (lam : ℝ) : LieStructureConstants 3 where
  f a b c :=
    if a = 0 ∧ b = 1 ∧ c = 2 then lam
    else if a = 1 ∧ b = 2 ∧ c = 0 then lam
    else if a = 2 ∧ b = 0 ∧ c = 1 then lam
    else if a = 1 ∧ b = 0 ∧ c = 2 then -lam
    else if a = 2 ∧ b = 1 ∧ c = 0 then -lam
    else if a = 0 ∧ b = 2 ∧ c = 1 then -lam
    else 0
  skew a b c := by
    simp only [su2_f_eq, su2Coeff_skew a b c, Int.cast_neg, mul_neg]
  jacobi j k a i := by
    simp only [su2_f_eq]
    have hsum :
        (∑ l : Fin 3,
          (lam * (su2Coeff k l i : ℝ) * (lam * (su2Coeff j a l : ℝ)) +
            lam * (su2Coeff j l i : ℝ) * (lam * (su2Coeff a k l : ℝ)) +
            lam * (su2Coeff a l i : ℝ) * (lam * (su2Coeff k j l : ℝ)))) =
          (lam * lam) *
            ((∑ l : Fin 3,
              (su2Coeff k l i * su2Coeff j a l +
                su2Coeff j l i * su2Coeff a k l +
                su2Coeff a l i * su2Coeff k j l) : ℤ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hsum, su2Coeff_jacobi j k a i, Int.cast_zero, mul_zero]

/-- The 3D $\mathfrak{su}(2)$ structure constants satisfy the admissibility condition
$f^{ab}_a = 0$ (Eq. (2.9)). -/
theorem isAdmissible_su2StructureConstants (lam : ℝ) :
    IsAdmissibleLieStructure (su2StructureConstants lam) := by
  rw [isAdmissibleLieStructure_iff]
  intro b
  fin_cases b <;> simp [su2StructureConstants, Fin.sum_univ_three]

/-- Remark after Proposition 2.2 (lines 375–379): in the 3-dimensional case with
$\mathfrak{su}(2)$ non-commutativity, the quadratic combination
$\frac{1}{2}\mathcal{F}_{de} f^{de}_b \mathcal{F}^{ab} -
\mathcal{F}_{de} f^{ae}_b \mathcal{F}^{db}$ vanishes identically for every antisymmetric field
strength tensor $\mathcal{F}_{ab}$. -/
theorem su2_covEOMQuadraticTerm_eq_zero (lam : ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (hF : ∀ a b : Fin 3, F a b = -F b a) (a : Fin 3) :
    covEOMQuadraticTerm (su2StructureConstants lam) (1 : Matrix (Fin 3) (Fin 3) ℝ) F a = 0 := by
  have h00 : F 0 0 = 0 := by linarith [hF 0 0]
  have h11 : F 1 1 = 0 := by linarith [hF 1 1]
  have h22 : F 2 2 = 0 := by linarith [hF 2 2]
  have h10 : F 1 0 = -F 0 1 := hF 1 0
  have h20 : F 2 0 = -F 0 2 := hF 2 0
  have h21 : F 2 1 = -F 1 2 := hF 2 1
  rw [covEOMQuadraticTerm_def]
  fin_cases a <;>
    simp [su2StructureConstants, Fin.sum_univ_three, Matrix.one_apply,
      h00, h11, h22, h10, h20, h21] <;>
    ring

private def su2WithTimeCoeff (a b c : Fin 4) : ℤ :=
  if a = 1 ∧ b = 2 ∧ c = 3 then 1
  else if a = 2 ∧ b = 3 ∧ c = 1 then 1
  else if a = 3 ∧ b = 1 ∧ c = 2 then 1
  else if a = 2 ∧ b = 1 ∧ c = 3 then -1
  else if a = 3 ∧ b = 2 ∧ c = 1 then -1
  else if a = 1 ∧ b = 3 ∧ c = 2 then -1
  else 0

private lemma su2WithTime_f_eq (lam : ℝ) (a b c : Fin 4) :
    (if a = 1 ∧ b = 2 ∧ c = 3 then lam
      else if a = 2 ∧ b = 3 ∧ c = 1 then lam
      else if a = 3 ∧ b = 1 ∧ c = 2 then lam
      else if a = 2 ∧ b = 1 ∧ c = 3 then -lam
      else if a = 3 ∧ b = 2 ∧ c = 1 then -lam
      else if a = 1 ∧ b = 3 ∧ c = 2 then -lam
      else 0) = lam * (su2WithTimeCoeff a b c : ℝ) := by
  dsimp only [su2WithTimeCoeff]
  split_ifs <;> simp

private lemma su2WithTimeCoeff_skew :
    ∀ a b c : Fin 4, su2WithTimeCoeff a b c = -su2WithTimeCoeff b a c := by decide

private lemma su2WithTimeCoeff_jacobi :
    ∀ j k a i : Fin 4,
      ∑ l : Fin 4,
        (su2WithTimeCoeff k l i * su2WithTimeCoeff j a l +
          su2WithTimeCoeff j l i * su2WithTimeCoeff a k l +
          su2WithTimeCoeff a l i * su2WithTimeCoeff k j l) = 0 := by decide

/-- The 4-dimensional $\mathfrak{su}(2) \times \mathbb{R}$ structure constants obtained by adding a
commuting time coordinate $x^0$ to 3D $\mathfrak{su}(2)$ on spatial indices $\{1, 2, 3\}$
(Section 2.1.1, Remark, line 380). -/
def su2WithTimeStructureConstants (lam : ℝ) : LieStructureConstants 4 where
  f a b c :=
    if a = 1 ∧ b = 2 ∧ c = 3 then lam
    else if a = 2 ∧ b = 3 ∧ c = 1 then lam
    else if a = 3 ∧ b = 1 ∧ c = 2 then lam
    else if a = 2 ∧ b = 1 ∧ c = 3 then -lam
    else if a = 3 ∧ b = 2 ∧ c = 1 then -lam
    else if a = 1 ∧ b = 3 ∧ c = 2 then -lam
    else 0
  skew a b c := by
    simp only [su2WithTime_f_eq, su2WithTimeCoeff_skew a b c, Int.cast_neg, mul_neg]
  jacobi j k a i := by
    simp only [su2WithTime_f_eq]
    have hsum :
        (∑ l : Fin 4,
          (lam * (su2WithTimeCoeff k l i : ℝ) * (lam * (su2WithTimeCoeff j a l : ℝ)) +
            lam * (su2WithTimeCoeff j l i : ℝ) * (lam * (su2WithTimeCoeff a k l : ℝ)) +
            lam * (su2WithTimeCoeff a l i : ℝ) * (lam * (su2WithTimeCoeff k j l : ℝ)))) =
          (lam * lam) *
            ((∑ l : Fin 4,
              (su2WithTimeCoeff k l i * su2WithTimeCoeff j a l +
                su2WithTimeCoeff j l i * su2WithTimeCoeff a k l +
                su2WithTimeCoeff a l i * su2WithTimeCoeff k j l) : ℤ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hsum, su2WithTimeCoeff_jacobi j k a i, Int.cast_zero, mul_zero]

/-- The 4D $\mathfrak{su}(2) \times \mathbb{R}$ structure constants still satisfy the admissibility
condition $f^{ab}_a = 0$. -/
theorem isAdmissible_su2WithTimeStructureConstants (lam : ℝ) :
    IsAdmissibleLieStructure (su2WithTimeStructureConstants lam) := by
  rw [isAdmissibleLieStructure_iff]
  intro b
  fin_cases b <;> simp [su2WithTimeStructureConstants, Fin.sum_univ_four]

/-- Remark after Proposition 2.2 (line 380): adding a fourth commuting coordinate (time $x^0$) to
$\mathfrak{su}(2)$ breaks the vanishing of the quadratic combination
$\frac{1}{2}\mathcal{F}_{de} f^{de}_b \mathcal{F}^{ab} -
\mathcal{F}_{de} f^{ae}_b \mathcal{F}^{db}$. -/
theorem su2WithTime_covEOMQuadraticTerm_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ (F : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ a b : Fin 4, F a b = -F b a) ∧
      covEOMQuadraticTerm (su2WithTimeStructureConstants lam) minkowskiMetric4 F 0 ≠ 0 := by
  let F : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]
  refine ⟨F, ?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [F]
  · have hval :
        covEOMQuadraticTerm (su2WithTimeStructureConstants lam) minkowskiMetric4 F 0 = -lam := by
      rw [covEOMQuadraticTerm_def]
      simp [su2WithTimeStructureConstants, minkowskiMetric4_def, F,
        Fin.sum_univ_four, Matrix.diagonal_apply]
      ring
    rw [hval]
    exact neg_ne_zero.mpr hlam

end Su2Remark

end Papers.arxiv_2304_04857
