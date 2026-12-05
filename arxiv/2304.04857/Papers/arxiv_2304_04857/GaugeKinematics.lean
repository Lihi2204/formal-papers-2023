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

public import Papers.arxiv_2304_04857.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic

/-!
# Master Equations, Gauge Kinematics, and Gauge Algebra Closure

This module formalizes the gauge-kinematic objects and master equations from Section 1 (Eqs.
(1.8)–(1.13), Table 1, and the identity-matrix remarks) and
Section 2.2 (Eq. (2.26)) of V. G. Kupriyanov, M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`).

## Main declarations

* `Papers.«arxiv-2304.04857».FirstMasterEquation`,
  `Papers.«arxiv-2304.04857».SecondMasterEquation`,
  `Papers.«arxiv-2304.04857».MasterEquations`,
  `Papers.«arxiv-2304.04857».masterEquations_id_zero`,
  `Papers.«arxiv-2304.04857».firstMasterEquation_one_iff`,
  `Papers.«arxiv-2304.04857».secondMasterEquation_const`, and
  `Papers.«arxiv-2304.04857».masterEquations_one_iff`: The first and second master equations for
  $(\gamma, \rho)$ (Eq. (1.12)), together with constant-matrix and identity-matrix
  characterizations.
* `Papers.«arxiv-2304.04857».CommutativeMatrixLimit`: The classical limit condition
  $\lim_{\lambda \to 0} M_\lambda(A) = \mathbb{1}$ (Eq. (1.13)).
* `Papers.«arxiv-2304.04857».gaugeTransformPotential`,
  `Papers.«arxiv-2304.04857».covFieldStrength`, `Papers.«arxiv-2304.04857».covDeriv`,
  `Papers.«arxiv-2304.04857».classicalFieldStrength`, and
  `Papers.«arxiv-2304.04857».gaugeTransformPotential_tendsto`: Table 1
  definitions of $\delta_f A_a$, $\mathcal{F}_{ab}$, and $\mathcal{D}_a \psi$, together with
  their classical Maxwell limit (`covFieldStrength_zero_id`, `covDeriv_zero_id`,
  `gaugeTransformPotential_zero_id`, and `gaugeTransformPotential_tendsto` for Eq.
  (1.9)).
* `Papers.«arxiv-2304.04857».gaugeVariationCommutator`,
  `Papers.«arxiv-2304.04857».GaugeAlgebraClosure`, and
  `Papers.«arxiv-2304.04857».gaugeAlgebraClosure_of_firstMasterEquation`: Closure of the gauge
  algebra $[\delta_f, \delta_g] A = \delta_{\{f, g\}} A$ (Eq. (1.8)) derived directly from
  the first master equation and the Jacobi identity for the Lie-Poisson bracket.

## Source correspondence

* Section 1, Eq. (1.8) (line 179): `gaugeVariationCommutator`, `GaugeAlgebraClosure`,
  `gaugeVariationCommutator_eq_of_firstMasterEquation`,
  `gaugeAlgebraClosure_of_firstMasterEquation`
* Section 1, Eq. (1.9) (line 184): `gaugeTransformPotential_tendsto`
* Section 1, Eq. (1.12) (lines 204–209; first eq lines 205–206, second eq line
  207): `FirstMasterEquation`, `SecondMasterEquation`, `MasterEquations`,
  `masterEquations_id_zero`
* Section 1, Eq. (1.13) (line 214): `CommutativeMatrixLimit`
* Section 1, Table 1 (lines 219–229): `gaugeTransformPotential`,
  `covFieldStrength`, `covDeriv`
* Section 1, identity-matrix remarks (lines 274–276): `firstMasterEquation_one_iff`,
  `secondMasterEquation_const`, `masterEquations_one_iff`
* Section 2.2, Eq. (2.26) (line 454, classical field strength):
  `classicalFieldStrength`
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section MasterEquationsAndGaugeObjects

variable {d : ℕ}

/-- The first master equation for $\gamma(A)$ (Eq. (1.12), lines 205–206):
$\gamma^j_i \partial_A^i \gamma^k_l - \gamma^k_i \partial_A^i \gamma^j_l = \gamma^i_l f^{jk}_i$.
Here the upper index is the row index and the lower index is the column index (`γ A j i` denotes
$\gamma^j_i(A)$). -/
def FirstMasterEquation (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (A : Fin d → ℝ) (j k l : Fin d),
    ∑ i : Fin d,
      (γ A j i * partialDeriv i (fun A' ↦ γ A' k l) A -
        γ A k i * partialDeriv i (fun A' ↦ γ A' j l) A) =
    ∑ i : Fin d, γ A i l * sc.f j k i

lemma firstMasterEquation_def (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    FirstMasterEquation sc γ =
      (∀ (A : Fin d → ℝ) (j k l : Fin d),
        ∑ i : Fin d,
          (γ A j i * partialDeriv i (fun A' ↦ γ A' k l) A -
            γ A k i * partialDeriv i (fun A' ↦ γ A' j l) A) =
        ∑ i : Fin d, γ A i l * sc.f j k i) := by
  rw [FirstMasterEquation]

@[simp]
lemma firstMasterEquation_iff (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    FirstMasterEquation sc γ ↔
      ∀ (A : Fin d → ℝ) (j k l : Fin d),
        ∑ i : Fin d,
          (γ A j i * partialDeriv i (fun A' ↦ γ A' k l) A -
            γ A k i * partialDeriv i (fun A' ↦ γ A' j l) A) =
        ∑ i : Fin d, γ A i l * sc.f j k i := by
  rw [firstMasterEquation_def]

/-- The second master equation coupling $\gamma(A)$ and $\rho(A)$ (Eq. (1.12),
line 207):
$\gamma^j_l \partial_A^l \rho^i_a + \rho^l_a \partial_A^i \gamma^j_l = 0$. -/
def SecondMasterEquation (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (A : Fin d → ℝ) (a i j : Fin d),
    ∑ l : Fin d,
      (γ A j l * partialDeriv l (fun A' ↦ ρ A' i a) A +
        ρ A l a * partialDeriv i (fun A' ↦ γ A' j l) A) = 0

lemma secondMasterEquation_def (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    SecondMasterEquation γ ρ =
      (∀ (A : Fin d → ℝ) (a i j : Fin d),
        ∑ l : Fin d,
          (γ A j l * partialDeriv l (fun A' ↦ ρ A' i a) A +
            ρ A l a * partialDeriv i (fun A' ↦ γ A' j l) A) = 0) := by
  rw [SecondMasterEquation]

@[simp]
lemma secondMasterEquation_iff (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    SecondMasterEquation γ ρ ↔
      ∀ (A : Fin d → ℝ) (a i j : Fin d),
        ∑ l : Fin d,
          (γ A j l * partialDeriv l (fun A' ↦ ρ A' i a) A +
            ρ A l a * partialDeriv i (fun A' ↦ γ A' j l) A) = 0 := by
  rw [secondMasterEquation_def]

/-- The combined system of master equations for $\gamma(A)$ and $\rho(A)$
(Eq. (1.12)). -/
def MasterEquations (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  FirstMasterEquation sc γ ∧ SecondMasterEquation γ ρ

lemma masterEquations_def (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    MasterEquations sc γ ρ = (FirstMasterEquation sc γ ∧ SecondMasterEquation γ ρ) := by
  rw [MasterEquations]

@[simp]
lemma masterEquations_iff (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    MasterEquations sc γ ρ ↔ FirstMasterEquation sc γ ∧ SecondMasterEquation γ ρ := by
  rw [masterEquations_def]

lemma MasterEquations.first {sc : LieStructureConstants d}
    {γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (h : MasterEquations sc γ ρ) : FirstMasterEquation sc γ := by
  rw [masterEquations_iff] at h
  exact h.1

lemma MasterEquations.second {sc : LieStructureConstants d}
    {γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (h : MasterEquations sc γ ρ) : SecondMasterEquation γ ρ := by
  rw [masterEquations_iff] at h
  exact h.2

/-- In the commutative limit ($f^{ab}_c = 0$), the constant identity matrices
$\gamma(A) = \mathbb{1}$ and $\rho(A) = \mathbb{1}$ solve the master equations. -/
theorem masterEquations_id_zero :
    MasterEquations (LieStructureConstants.zero d)
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [masterEquations_iff, firstMasterEquation_iff, secondMasterEquation_iff]
  refine ⟨fun A j k l ↦ ?_, fun A a i j ↦ ?_⟩ <;> simp

/-- The identity matrix $\gamma(A) = \mathbb{1}$ solves the first master equation
(1.12) if and only if all Lie structure constants vanish ($f^{jk}_l = 0$,
corresponding to constant Poisson bivector $\Theta$; `main.tex`, line 274). -/
theorem firstMasterEquation_one_iff (sc : LieStructureConstants d) :
    FirstMasterEquation sc (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) ↔
      ∀ j k l : Fin d, sc.f j k l = 0 := by
  rw [firstMasterEquation_iff]
  constructor
  · intro h j k l
    have h0 := h (fun _ ↦ 0) j k l
    simp only [Dynamics.partialDeriv_const, mul_zero, sub_self, Finset.sum_const_zero,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h0
    exact h0.symm
  · intro hf A j k l
    simp [hf]

/-- Any pair of field-independent constant matrices $\gamma(A) = C_1$ and $\rho(A) = C_2$
(in particular $\gamma = \rho = \mathbb{1}$) solves the second master equation
(1.12) unconditionally (`main.tex`, line 276). -/
theorem secondMasterEquation_const (C₁ C₂ : Matrix (Fin d) (Fin d) ℝ) :
    SecondMasterEquation (fun _ ↦ C₁) (fun _ ↦ C₂) := by
  rw [secondMasterEquation_iff]
  intro A a i j
  simp

/-- The identity-matrix ansatz $(\gamma, \rho) = (\mathbb{1}, \mathbb{1})$ solves the combined
master equations (1.12) if and only if $f^{jk}_l = 0$ (`main.tex`,
lines 274–276). -/
theorem masterEquations_one_iff (sc : LieStructureConstants d) :
    MasterEquations sc (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) ↔
      ∀ j k l : Fin d, sc.f j k l = 0 := by
  rw [masterEquations_iff, firstMasterEquation_one_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, secondMasterEquation_const 1 1⟩⟩

/-- The classical/commutative limit condition $\lim_{\lambda \to 0} M_\lambda(A) = \mathbb{1}$
for a one-parameter family of field-dependent matrices $M_\lambda(A)$ (Eq. (1.13),
line 214). -/
def CommutativeMatrixLimit (M : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (A : Fin d → ℝ) (i j : Fin d),
    Filter.Tendsto (fun lam ↦ M lam A i j) (nhds 0)
      (nhds ((1 : Matrix (Fin d) (Fin d) ℝ) i j))

lemma commutativeMatrixLimit_def (M : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    CommutativeMatrixLimit M =
      (∀ (A : Fin d → ℝ) (i j : Fin d),
        Filter.Tendsto (fun lam ↦ M lam A i j) (nhds 0)
          (nhds ((1 : Matrix (Fin d) (Fin d) ℝ) i j))) := by
  rw [CommutativeMatrixLimit]

@[simp]
lemma commutativeMatrixLimit_iff (M : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    CommutativeMatrixLimit M ↔
      ∀ (A : Fin d → ℝ) (i j : Fin d),
        Filter.Tendsto (fun lam ↦ M lam A i j) (nhds 0)
          (nhds ((1 : Matrix (Fin d) (Fin d) ℝ) i j)) := by
  rw [commutativeMatrixLimit_def]

/-- The deformed infinitesimal gauge transformation of the gauge potential $A_a(x)$ by a gauge
parameter $f(x)$ (Table 1, row 1):
$\delta_f A_a(x) = \gamma^r_a(A(x)) \partial_r f(x) + \{A_a, f\}(x)$. -/
noncomputable def gaugeTransformPotential (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f : (Fin d → ℝ) → ℝ) (A : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (a : Fin d) : ℝ :=
  ∑ r : Fin d, γ (A x) r a * partialDeriv r f x +
    liePoissonBracket sc (fun y ↦ A y a) f x

lemma gaugeTransformPotential_def (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f : (Fin d → ℝ) → ℝ) (A : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (a : Fin d) :
    gaugeTransformPotential sc γ f A x a =
      ∑ r : Fin d, γ (A x) r a * partialDeriv r f x +
        liePoissonBracket sc (fun y ↦ A y a) f x := by
  rw [gaugeTransformPotential]

/-- The gauge-covariant deformed field strength $\mathcal{F}_{ab}(x)$ (Table 1,
row 2):
$\mathcal{F}_{ab}(x) = \rho^c_a(A) \rho^d_b(A) (\gamma^l_c(A) \partial_l A_d -
\gamma^l_d(A) \partial_l A_c + \{A_c, A_d\})$. -/
noncomputable def covFieldStrength (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b : Fin d) : ℝ :=
  ∑ c : Fin d, ∑ d' : Fin d,
    ρ (A x) c a * ρ (A x) d' b *
      (∑ l : Fin d, γ (A x) l c * partialDeriv l (fun y ↦ A y d') x -
        ∑ l : Fin d, γ (A x) l d' * partialDeriv l (fun y ↦ A y c) x +
        liePoissonBracket sc (fun y ↦ A y c) (fun y ↦ A y d') x)

lemma covFieldStrength_def (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b : Fin d) :
    covFieldStrength sc γ ρ A x a b =
      ∑ c : Fin d, ∑ d' : Fin d,
        ρ (A x) c a * ρ (A x) d' b *
          (∑ l : Fin d, γ (A x) l c * partialDeriv l (fun y ↦ A y d') x -
            ∑ l : Fin d, γ (A x) l d' * partialDeriv l (fun y ↦ A y c) x +
            liePoissonBracket sc (fun y ↦ A y c) (fun y ↦ A y d') x) := by
  rw [covFieldStrength]

/-- The deformed field strength $\mathcal{F}_{ab}(x)$ is skew-symmetric in its indices $(a, b)$:
$\mathcal{F}_{ab}(x) = -\mathcal{F}_{ba}(x)$. -/
theorem covFieldStrength_skew (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b : Fin d) :
    covFieldStrength sc γ ρ A x a b = -covFieldStrength sc γ ρ A x b a := by
  rw [covFieldStrength_def, covFieldStrength_def]
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d' _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [liePoissonBracket_skew sc (fun y ↦ A y d') (fun y ↦ A y c) x]
  ring

@[simp]
theorem covFieldStrength_self (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    covFieldStrength sc γ ρ A x a a = 0 := by
  have h := covFieldStrength_skew sc γ ρ A x a a
  linarith

/-- The gauge-covariant derivative $\mathcal{D}_a \psi(x)$ of a covariant field $\psi(x)$
(Table 1, row 3):
$\mathcal{D}_a \psi(x) = \rho^m_a(A(x)) (\gamma^\ell_m(A(x)) \partial_\ell \psi(x) +
\{A_m, \psi\}(x))$. -/
noncomputable def covDeriv (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (a : Fin d) (ψ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ m : Fin d,
    ρ (A x) m a *
      (∑ l : Fin d, γ (A x) l m * partialDeriv l ψ x +
        liePoissonBracket sc (fun y ↦ A y m) ψ x)

lemma covDeriv_def (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (a : Fin d) (ψ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    covDeriv sc γ ρ A a ψ x =
      ∑ m : Fin d,
        ρ (A x) m a *
          (∑ l : Fin d, γ (A x) l m * partialDeriv l ψ x +
            liePoissonBracket sc (fun y ↦ A y m) ψ x) := by
  rw [covDeriv]

@[simp]
lemma covDeriv_const (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (a : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    covDeriv sc γ ρ A a (fun _ ↦ c) x = 0 := by
  rw [covDeriv_def]
  simp_rw [Dynamics.partialDeriv_const, liePoissonBracket_const_right]
  simp

lemma covDeriv_add (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (a : Fin d)
    {ψ₁ ψ₂ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ x) (hψ₂ : DifferentiableAt ℝ ψ₂ x) :
    covDeriv sc γ ρ A a (fun y ↦ ψ₁ y + ψ₂ y) x =
      covDeriv sc γ ρ A a ψ₁ x + covDeriv sc γ ρ A a ψ₂ x := by
  rw [covDeriv_def, covDeriv_def, covDeriv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [liePoissonBracket_add_right _ _ hψ₁ hψ₂]
  have hsum :
      (∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ ψ₁ y + ψ₂ y) x) =
        (∑ l : Fin d, γ (A x) l m * partialDeriv l ψ₁ x) +
          (∑ l : Fin d, γ (A x) l m * partialDeriv l ψ₂ x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Dynamics.partialDeriv_add l hψ₁ hψ₂]
    ring
  rw [hsum]
  ring

lemma covDeriv_sub (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (a : Fin d)
    {ψ₁ ψ₂ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ x) (hψ₂ : DifferentiableAt ℝ ψ₂ x) :
    covDeriv sc γ ρ A a (fun y ↦ ψ₁ y - ψ₂ y) x =
      covDeriv sc γ ρ A a ψ₁ x - covDeriv sc γ ρ A a ψ₂ x := by
  rw [covDeriv_def, covDeriv_def, covDeriv_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpb :
      liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ ψ₁ y - ψ₂ y) x =
        liePoissonBracket sc (fun y ↦ A y m) ψ₁ x -
          liePoissonBracket sc (fun y ↦ A y m) ψ₂ x := by
    simp_rw [liePoissonBracket_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Dynamics.partialDeriv_sub j hψ₁ hψ₂]
    ring
  have hsum :
      (∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ ψ₁ y - ψ₂ y) x) =
        (∑ l : Fin d, γ (A x) l m * partialDeriv l ψ₁ x) -
          (∑ l : Fin d, γ (A x) l m * partialDeriv l ψ₂ x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Dynamics.partialDeriv_sub l hψ₁ hψ₂]
    ring
  rw [hpb, hsum]
  ring

@[simp]
lemma covDeriv_const_mul (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (a : Fin d) (c : ℝ)
    (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    covDeriv sc γ ρ A a (fun y ↦ c * ψ y) x = c * covDeriv sc γ ρ A a ψ x := by
  rw [covDeriv_def, covDeriv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [Dynamics.partialDeriv_const_mul]
  have h1 :
      (∑ l : Fin d, γ (A x) l m * (c * partialDeriv l ψ x)) =
        c * ∑ l : Fin d, γ (A x) l m * partialDeriv l ψ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 :
      liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ c * ψ y) x =
        c * liePoissonBracket sc (fun y ↦ A y m) ψ x := by
    simp_rw [liePoissonBracket_apply, Dynamics.partialDeriv_const_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  ring

/-- The Leibniz rule for the gauge-covariant derivative $\mathcal{D}_a$:
$\mathcal{D}_a(\psi_1 \psi_2) = (\mathcal{D}_a \psi_1)\psi_2 + \psi_1 (\mathcal{D}_a \psi_2)$. -/
theorem covDeriv_mul (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (a : Fin d)
    {ψ₁ ψ₂ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ x) (hψ₂ : DifferentiableAt ℝ ψ₂ x) :
    covDeriv sc γ ρ A a (fun y ↦ ψ₁ y * ψ₂ y) x =
      covDeriv sc γ ρ A a ψ₁ x * ψ₂ x + ψ₁ x * covDeriv sc γ ρ A a ψ₂ x := by
  rw [covDeriv_def, covDeriv_def, covDeriv_def, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [liePoissonBracket_mul_right _ _ hψ₁ hψ₂]
  have hsum :
      (∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ ψ₁ y * ψ₂ y) x) =
        (∑ l : Fin d, γ (A x) l m * partialDeriv l ψ₁ x) * ψ₂ x +
          ψ₁ x * (∑ l : Fin d, γ (A x) l m * partialDeriv l ψ₂ x) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Dynamics.partialDeriv_mul l hψ₁ hψ₂]
    ring
  rw [hsum]
  ring

lemma covDeriv_sum {ι : Type*} (s : Finset ι) (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (a : Fin d)
    (Ψ : ι → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hΨ : ∀ i ∈ s, DifferentiableAt ℝ (Ψ i) x) :
    covDeriv sc γ ρ A a (fun y ↦ ∑ i ∈ s, Ψ i y) x =
      ∑ i ∈ s, covDeriv sc γ ρ A a (Ψ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    have h₀ : DifferentiableAt ℝ (Ψ i₀) x := hΨ i₀ (Finset.mem_insert_self i₀ s)
    have hs : ∀ i ∈ s, DifferentiableAt ℝ (Ψ i) x :=
      fun i hi ↦ hΨ i (Finset.mem_insert_of_mem hi)
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, Ψ i y) x :=
      DifferentiableAt.fun_sum hs
    have hfun :
        (fun y ↦ ∑ i ∈ insert i₀ s, Ψ i y) =
          fun y ↦ Ψ i₀ y + ∑ i ∈ s, Ψ i y := by
      ext y
      exact Finset.sum_insert hi₀
    rw [hfun, covDeriv_add sc γ ρ A a h₀ hsum_diff, Finset.sum_insert hi₀, ih hs]

/-- The classical/commutative field strength $F_{ab}(x) = \partial_a A_b(x) - \partial_b A_a(x)$
(Eq. (2.26), line 454). -/
noncomputable def classicalFieldStrength (A : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (a b : Fin d) : ℝ :=
  partialDeriv a (fun y ↦ A y b) x - partialDeriv b (fun y ↦ A y a) x

lemma classicalFieldStrength_def (A : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (a b : Fin d) :
    classicalFieldStrength A x a b =
      partialDeriv a (fun y ↦ A y b) x - partialDeriv b (fun y ↦ A y a) x := by
  rw [classicalFieldStrength]

theorem classicalFieldStrength_skew (A : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (a b : Fin d) :
    classicalFieldStrength A x a b = -classicalFieldStrength A x b a := by
  rw [classicalFieldStrength_def, classicalFieldStrength_def]
  ring

@[simp]
theorem classicalFieldStrength_self (A : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (a : Fin d) :
    classicalFieldStrength A x a a = 0 := by
  rw [classicalFieldStrength_def]
  ring

/-- In the commutative limit ($f^{ab}_c = 0$, $\gamma = \mathbb{1}$, $\rho = \mathbb{1}$), the
deformed field strength $\mathcal{F}_{ab}$ reduces to the classical Maxwell field strength
$F_{ab} = \partial_a A_b - \partial_b A_a$. -/
@[simp]
theorem covFieldStrength_zero_id (A : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (a b : Fin d) :
    covFieldStrength (LieStructureConstants.zero d)
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) A x a b =
      classicalFieldStrength A x a b := by
  rw [covFieldStrength_def, classicalFieldStrength_def]
  simp [Matrix.one_apply]

/-- In the commutative limit ($f^{ab}_c = 0$, $\gamma = \mathbb{1}$, $\rho = \mathbb{1}$), the
gauge-covariant derivative $\mathcal{D}_a \psi$ reduces to the partial derivative
$\partial_a \psi$. -/
@[simp]
theorem covDeriv_zero_id (A : (Fin d → ℝ) → (Fin d → ℝ))
    (a : Fin d) (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    covDeriv (LieStructureConstants.zero d)
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) A a ψ x =
      partialDeriv a ψ x := by
  rw [covDeriv_def]
  simp [Matrix.one_apply]

/-- In the commutative limit ($f^{ab}_c = 0$, $\gamma = \mathbb{1}$), the deformed gauge
transformation $\delta_f A_a$ reduces to the standard $U(1)$ gauge transformation
$\partial_a f$. -/
@[simp]
theorem gaugeTransformPotential_zero_id (f : (Fin d → ℝ) → ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    gaugeTransformPotential (LieStructureConstants.zero d)
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) f A x a =
      partialDeriv a f x := by
  rw [gaugeTransformPotential_def]
  simp [Matrix.one_apply]

/-- As the deformation scale $\lambda \to 0$ with $f^{ab}_c \mapsto \lambda f^{ab}_c$ and
$\lim_{\lambda \to 0} \gamma_\lambda(A) = \mathbb{1}$ (`CommutativeMatrixLimit γ`), the
deformed gauge transformation $\delta_f A_a(x)$ converges pointwise to the classical $U(1)$ gauge
transformation $\partial_a f(x)$ (Eq. (1.9), line 184). -/
theorem gaugeTransformPotential_tendsto (sc : LieStructureConstants d)
    (γ : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (hγ : CommutativeMatrixLimit γ)
    (f : (Fin d → ℝ) → ℝ) (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    Filter.Tendsto (fun lam ↦ gaugeTransformPotential (sc.smul lam) (γ lam) f A x a)
      (nhds 0) (nhds (partialDeriv a f x)) := by
  have hpb :
      ∀ lam : ℝ,
        liePoissonBracket (sc.smul lam) (fun y ↦ A y a) f x =
          lam * liePoissonBracket sc (fun y ↦ A y a) f x := by
    intro lam
    simp only [liePoissonBracket_apply, LieStructureConstants.smul_f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsum_c :
        (∑ c : Fin d, lam * sc.f p q c * x c) = lam * ∑ c : Fin d, sc.f p q c * x c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsum_c]
    ring
  have hfn :
      (fun lam ↦ gaugeTransformPotential (sc.smul lam) (γ lam) f A x a) =
        fun lam ↦
          (∑ r : Fin d, γ lam (A x) r a * partialDeriv r f x) +
            lam * liePoissonBracket sc (fun y ↦ A y a) f x := by
    ext lam
    rw [gaugeTransformPotential_def, hpb lam]
  rw [hfn]
  have hsum :
      Filter.Tendsto (fun lam ↦ ∑ r : Fin d, γ lam (A x) r a * partialDeriv r f x)
        (nhds 0) (nhds (partialDeriv a f x)) := by
    have hlim :
        (∑ r : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) r a * partialDeriv r f x) =
          partialDeriv a f x := by
      simp [Matrix.one_apply]
    rw [← hlim]
    refine tendsto_finsetSum Finset.univ fun r _ ↦ ?_
    exact (hγ (A x) r a).mul_const (partialDeriv r f x)
  have hbr :
      Filter.Tendsto (fun lam ↦ lam * liePoissonBracket sc (fun y ↦ A y a) f x)
        (nhds 0) (nhds 0) := by
    have ht :
        Filter.Tendsto (fun lam ↦ lam * liePoissonBracket sc (fun y ↦ A y a) f x)
          (nhds 0) (nhds (0 * liePoissonBracket sc (fun y ↦ A y a) f x)) :=
      Filter.tendsto_id.mul_const _
    rwa [zero_mul] at ht
  have hzero : partialDeriv a f x + 0 = partialDeriv a f x := add_zero _
  rw [← hzero]
  exact hsum.add hbr

end MasterEquationsAndGaugeObjects

section GaugeAlgebra

variable {d : ℕ}

/-- The commutator $[\delta_f, \delta_g] A_a(x)$ of two infinitesimal gauge transformations acting
on the gauge potential $A(x)$, computed via the directional variation
$\delta_f (\delta_g A) - \delta_g (\delta_f A)$. -/
noncomputable def gaugeVariationCommutator (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f g : (Fin d → ℝ) → ℝ) (A : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (a : Fin d) : ℝ :=
  ((∑ r : Fin d, ∑ i : Fin d,
      gaugeTransformPotential sc γ f A x i *
        partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r g x) +
    liePoissonBracket sc (fun y ↦ gaugeTransformPotential sc γ f A y a) g x) -
  ((∑ r : Fin d, ∑ i : Fin d,
      gaugeTransformPotential sc γ g A x i *
        partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r f x) +
    liePoissonBracket sc (fun y ↦ gaugeTransformPotential sc γ g A y a) f x)

lemma gaugeVariationCommutator_def (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f g : (Fin d → ℝ) → ℝ) (A : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (a : Fin d) :
    gaugeVariationCommutator sc γ f g A x a =
      ((∑ r : Fin d, ∑ i : Fin d,
          gaugeTransformPotential sc γ f A x i *
            partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r g x) +
        liePoissonBracket sc (fun y ↦ gaugeTransformPotential sc γ f A y a) g x) -
      ((∑ r : Fin d, ∑ i : Fin d,
          gaugeTransformPotential sc γ g A x i *
            partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r f x) +
        liePoissonBracket sc (fun y ↦ gaugeTransformPotential sc γ g A y a) f x) := by
  rw [gaugeVariationCommutator]

/-- Closure of the gauge algebra $[\delta_f, \delta_g] A = \delta_{\{f, g\}} A$
(Eq. (1.8), line 179). -/
def GaugeAlgebraClosure (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f g : (Fin d → ℝ) → ℝ) (A : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ (x : Fin d → ℝ) (a : Fin d),
    gaugeVariationCommutator sc γ f g A x a =
      gaugeTransformPotential sc γ (liePoissonBracket sc f g) A x a

lemma gaugeAlgebraClosure_def (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f g : (Fin d → ℝ) → ℝ) (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    GaugeAlgebraClosure sc γ f g A =
      (∀ (x : Fin d → ℝ) (a : Fin d),
        gaugeVariationCommutator sc γ f g A x a =
          gaugeTransformPotential sc γ (liePoissonBracket sc f g) A x a) := by
  rw [GaugeAlgebraClosure]

@[simp]
lemma gaugeAlgebraClosure_iff (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f g : (Fin d → ℝ) → ℝ) (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    GaugeAlgebraClosure sc γ f g A ↔
      ∀ (x : Fin d → ℝ) (a : Fin d),
        gaugeVariationCommutator sc γ f g A x a =
          gaugeTransformPotential sc γ (liePoissonBracket sc f g) A x a := by
  rw [gaugeAlgebraClosure_def]

private lemma liePoissonBracket_sum_left {ι : Type*} (s : Finset ι)
    (sc : LieStructureConstants d) (F : ι → (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ)
    {x : Fin d → ℝ} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    liePoissonBracket sc (fun y ↦ ∑ i ∈ s, F i y) g x =
      ∑ i ∈ s, liePoissonBracket sc (F i) g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    have h₀ : DifferentiableAt ℝ (F i₀) x := hF i₀ (Finset.mem_insert_self i₀ s)
    have hs : ∀ i ∈ s, DifferentiableAt ℝ (F i) x :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, F i y) x :=
      DifferentiableAt.fun_sum hs
    have hfun :
        (fun y ↦ ∑ i ∈ insert i₀ s, F i y) = fun y ↦ F i₀ y + ∑ i ∈ s, F i y := by
      ext y; exact Finset.sum_insert hi₀
    rw [hfun, liePoissonBracket_add_left sc g h₀ hsum_diff, Finset.sum_insert hi₀, ih hs]

private lemma liePoissonBracket_comp_left {d₁ d₂ : ℕ} (sc : LieStructureConstants d₁)
    (Φ : (Fin d₂ → ℝ) → ℝ) (g : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)) (h : (Fin d₁ → ℝ) → ℝ)
    (x : Fin d₁ → ℝ) (hΦ : DifferentiableAt ℝ Φ (g x))
    (hg : ∀ s : Fin d₂, DifferentiableAt ℝ (fun y ↦ g y s) x) :
    liePoissonBracket sc (fun y ↦ Φ (g y)) h x =
      ∑ s : Fin d₂, partialDeriv s Φ (g x) * liePoissonBracket sc (fun y ↦ g y s) h x := by
  rw [liePoissonBracket_skew sc (fun y ↦ Φ (g y)) h x,
    liePoissonBracket_comp_right sc h Φ g x hΦ hg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [liePoissonBracket_skew sc h (fun y ↦ g y s) x]
  ring

private lemma differentiableAt_liePoissonBracket (sc : LieStructureConstants d)
    {u v : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    DifferentiableAt ℝ (liePoissonBracket sc u v) x := by
  have hfn :
      liePoissonBracket sc u v =
        fun y ↦ ∑ p : Fin d, ∑ q : Fin d,
          liePoissonBivector sc y p q * (partialDeriv p u y * partialDeriv q v y) := by
    ext y
    rw [liePoissonBracket_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [liePoissonBivector_apply]
    ring
  rw [hfn]
  refine DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦ ?_
  exact (differentiableAt_liePoissonBivector sc p q x).fun_mul
    ((Dynamics.differentiableAt_partialDeriv hu p).fun_mul
      (Dynamics.differentiableAt_partialDeriv hv q))

private lemma liePoissonBracket_gaugeTransform_expand (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f g : (Fin d → ℝ) → ℝ) (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d)
    (hf : ContDiffAt ℝ 2 f x)
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    (hγ : ∀ r : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r a) (A x)) :
    liePoissonBracket sc (fun y ↦ gaugeTransformPotential sc γ f A y a) g x =
      (∑ r : Fin d, ∑ i : Fin d,
        partialDeriv r f x * partialDeriv i (fun A' ↦ γ A' r a) (A x) *
          liePoissonBracket sc (fun y ↦ A y i) g x) +
      (∑ r : Fin d, γ (A x) r a * liePoissonBracket sc (partialDeriv r f) g x) +
      liePoissonBracket sc (liePoissonBracket sc (fun y ↦ A y a) f) g x := by
  have hfun :
      (fun y ↦ gaugeTransformPotential sc γ f A y a) =
        fun y ↦ (∑ r : Fin d, γ (A y) r a * partialDeriv r f y) +
          liePoissonBracket sc (fun z ↦ A z a) f y := by
    ext y
    exact gaugeTransformPotential_def sc γ f A y a
  have hA_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x :=
    fun i ↦ (hA i).differentiableAt (by norm_num)
  have hγA_diff : ∀ r : Fin d, DifferentiableAt ℝ (fun y ↦ γ (A y) r a) x :=
    fun r ↦ (hγ r).comp x (differentiableAt_pi.mpr hA_diff)
  have hdf_diff : ∀ r : Fin d, DifferentiableAt ℝ (partialDeriv r f) x :=
    fun r ↦ Dynamics.differentiableAt_partialDeriv hf r
  have hterm_diff :
      ∀ r : Fin d, DifferentiableAt ℝ (fun y ↦ γ (A y) r a * partialDeriv r f y) x :=
    fun r ↦ (hγA_diff r).fun_mul (hdf_diff r)
  have hsum_diff :
      DifferentiableAt ℝ (fun y ↦ ∑ r : Fin d, γ (A y) r a * partialDeriv r f y) x :=
    DifferentiableAt.fun_sum fun r _ ↦ hterm_diff r
  have hpb_diff : DifferentiableAt ℝ (liePoissonBracket sc (fun z ↦ A z a) f) x :=
    differentiableAt_liePoissonBracket sc (hA a) hf
  rw [hfun, liePoissonBracket_add_left sc g hsum_diff hpb_diff,
    liePoissonBracket_sum_left Finset.univ sc _ g (fun r _ ↦ hterm_diff r)]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [liePoissonBracket_mul_left sc g (hγA_diff r) (hdf_diff r),
    liePoissonBracket_comp_left sc (fun A' ↦ γ A' r a) A g x (hγ r) hA_diff,
    Finset.sum_mul]
  have h1 :
      (∑ i : Fin d, partialDeriv i (fun A' ↦ γ A' r a) (A x) *
        liePoissonBracket sc (fun y ↦ A y i) g x * partialDeriv r f x) =
      ∑ i : Fin d, partialDeriv r f x * partialDeriv i (fun A' ↦ γ A' r a) (A x) *
        liePoissonBracket sc (fun y ↦ A y i) g x := by
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1]

/-- Pointwise gauge algebra closure at $(x, a)$ under the first master equation
(1.12) and $C^2$ regularity (Eq. (1.8), line 179). -/
theorem gaugeVariationCommutator_eq_of_firstMasterEquation (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f g : (Fin d → ℝ) → ℝ) (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d)
    (h1 : FirstMasterEquation sc γ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    (hγ : ∀ r : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r a) (A x)) :
    gaugeVariationCommutator sc γ f g A x a =
      gaugeTransformPotential sc γ (liePoissonBracket sc f g) A x a := by
  rw [gaugeVariationCommutator_def,
    liePoissonBracket_gaugeTransform_expand sc γ f g A x a hf hA hγ,
    liePoissonBracket_gaugeTransform_expand sc γ g f A x a hg hA hγ]
  have hjac_A :
      liePoissonBracket sc (liePoissonBracket sc (fun y ↦ A y a) f) g x -
        liePoissonBracket sc (liePoissonBracket sc (fun y ↦ A y a) g) f x =
      liePoissonBracket sc (fun y ↦ A y a) (liePoissonBracket sc f g) x := by
    have hj := liePoissonBracket_jacobiAt sc (hA a) hf hg
    have h1' :
        liePoissonBracket sc g (liePoissonBracket sc (fun y ↦ A y a) f) x =
          -liePoissonBracket sc (liePoissonBracket sc (fun y ↦ A y a) f) g x :=
      liePoissonBracket_skew sc g (liePoissonBracket sc (fun y ↦ A y a) f) x
    have h2' :
        liePoissonBracket sc f (liePoissonBracket sc g (fun y ↦ A y a)) x =
          liePoissonBracket sc (liePoissonBracket sc (fun y ↦ A y a) g) f x := by
      have hneg :
          liePoissonBracket sc g (fun y ↦ A y a) =
            fun y ↦ -liePoissonBracket sc (fun z ↦ A z a) g y := by
        ext y; exact liePoissonBracket_skew sc g (fun z ↦ A z a) y
      rw [hneg, liePoissonBracket_neg_right,
        liePoissonBracket_skew sc f (liePoissonBracket sc (fun y ↦ A y a) g) x]
      ring
    linarith
  have hderiv_diff :
      ∀ r : Fin d,
        liePoissonBracket sc (partialDeriv r f) g x -
          liePoissonBracket sc (partialDeriv r g) f x =
        partialDeriv r (liePoissonBracket sc f g) x -
          ∑ p : Fin d, ∑ q : Fin d, sc.f p q r * partialDeriv p f x * partialDeriv q g x := by
    intro r
    have hpd := partialDeriv_liePoissonBracket sc hf hg r
    have hl1 :
        liePoissonBracket sc (partialDeriv r f) g x =
          ∑ p : Fin d, ∑ q : Fin d,
            liePoissonBivector sc x p q *
              partialDeriv r (partialDeriv p f) x * partialDeriv q g x := by
      rw [liePoissonBracket_apply]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [liePoissonBivector_apply, Dynamics.partialDeriv_comm hf p r]
    have hl2 :
        -liePoissonBracket sc (partialDeriv r g) f x =
          ∑ p : Fin d, ∑ q : Fin d,
            liePoissonBivector sc x p q *
              partialDeriv p f x * partialDeriv r (partialDeriv q g) x := by
      rw [liePoissonBracket_skew sc (partialDeriv r g) f x, neg_neg, liePoissonBracket_apply]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [liePoissonBivector_apply, Dynamics.partialDeriv_comm hg q r]
    have hsplit_pd :
        (∑ i : Fin d, ∑ j : Fin d,
          liePoissonBivector sc x i j *
            (partialDeriv r (partialDeriv i f) x * partialDeriv j g x +
              partialDeriv i f x * partialDeriv r (partialDeriv j g) x)) =
        (∑ p : Fin d, ∑ q : Fin d,
          liePoissonBivector sc x p q * partialDeriv r (partialDeriv p f) x * partialDeriv q g x) +
        (∑ p : Fin d, ∑ q : Fin d,
          liePoissonBivector sc x p q * partialDeriv p f x *
            partialDeriv r (partialDeriv q g) x) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring)
        (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring)
    linarith
  have hmaster_cancel :
      (∑ r : Fin d, ∑ i : Fin d,
        ((gaugeTransformPotential sc γ f A x i *
            partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r g x +
          partialDeriv r f x * partialDeriv i (fun A' ↦ γ A' r a) (A x) *
            liePoissonBracket sc (fun y ↦ A y i) g x) -
        (gaugeTransformPotential sc γ g A x i *
            partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r f x +
          partialDeriv r g x * partialDeriv i (fun A' ↦ γ A' r a) (A x) *
            liePoissonBracket sc (fun y ↦ A y i) f x))) =
      ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d,
        γ (A x) r a * sc.f p q r * partialDeriv p f x * partialDeriv q g x := by
    simp_rw [gaugeTransformPotential_def]
    have hpt :
        ∀ r : Fin d,
          (∑ i : Fin d,
            (((∑ p : Fin d, γ (A x) p i * partialDeriv p f x +
                liePoissonBracket sc (fun y ↦ A y i) f x) *
                  partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r g x +
                partialDeriv r f x * partialDeriv i (fun A' ↦ γ A' r a) (A x) *
                  liePoissonBracket sc (fun y ↦ A y i) g x) -
              ((∑ q : Fin d, γ (A x) q i * partialDeriv q g x +
                  liePoissonBracket sc (fun y ↦ A y i) g x) *
                    partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r f x +
                partialDeriv r g x * partialDeriv i (fun A' ↦ γ A' r a) (A x) *
                  liePoissonBracket sc (fun y ↦ A y i) f x))) =
          ∑ i : Fin d,
            ((∑ p : Fin d, γ (A x) p i * partialDeriv p f x) *
                partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r g x -
              (∑ q : Fin d, γ (A x) q i * partialDeriv q g x) *
                partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r f x) := by
      intro r
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hpt]
    have hsplit :
        (∑ r : Fin d, ∑ i : Fin d,
          ((∑ p : Fin d, γ (A x) p i * partialDeriv p f x) *
              partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r g x -
            (∑ q : Fin d, γ (A x) q i * partialDeriv q g x) *
              partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r f x)) =
        ∑ p : Fin d, ∑ q : Fin d,
          (∑ i : Fin d,
            (γ (A x) p i * partialDeriv i (fun A' ↦ γ A' q a) (A x) -
              γ (A x) q i * partialDeriv i (fun A' ↦ γ A' p a) (A x))) *
          partialDeriv p f x * partialDeriv q g x := by
      simp only [Finset.sum_sub_distrib, Finset.sum_mul]
      have hs1 :
          (∑ r : Fin d, ∑ i : Fin d, ∑ p : Fin d,
            γ (A x) p i * partialDeriv p f x *
              partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r g x) =
          ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin d,
            γ (A x) p i * partialDeriv i (fun A' ↦ γ A' q a) (A x) *
              partialDeriv p f x * partialDeriv q g x := by
        have hstep :
            (∑ r : Fin d, ∑ i : Fin d, ∑ p : Fin d,
              γ (A x) p i * partialDeriv p f x *
                partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r g x) =
            ∑ r : Fin d, ∑ p : Fin d, ∑ i : Fin d,
              γ (A x) p i * partialDeriv i (fun A' ↦ γ A' r a) (A x) *
                partialDeriv p f x * partialDeriv r g x :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hstep, Finset.sum_comm]
      have hs2 :
          (∑ r : Fin d, ∑ i : Fin d, ∑ q : Fin d,
            γ (A x) q i * partialDeriv q g x *
              partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r f x) =
          ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin d,
            γ (A x) q i * partialDeriv i (fun A' ↦ γ A' p a) (A x) *
              partialDeriv p f x * partialDeriv q g x := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hs1, hs2]
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]
    rw [hsplit]
    simp_rw [h1 (A x) _ _ a, Finset.sum_mul]
  have hgam_sum :
      (∑ r : Fin d, γ (A x) r a * liePoissonBracket sc (partialDeriv r f) g x) -
        (∑ r : Fin d, γ (A x) r a * liePoissonBracket sc (partialDeriv r g) f x) =
      (∑ r : Fin d, γ (A x) r a * partialDeriv r (liePoissonBracket sc f g) x) -
        ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d,
          γ (A x) r a * sc.f p q r * partialDeriv p f x * partialDeriv q g x := by
    rw [← Finset.sum_sub_distrib]
    have hterm :
        ∀ r : Fin d,
          γ (A x) r a * liePoissonBracket sc (partialDeriv r f) g x -
            γ (A x) r a * liePoissonBracket sc (partialDeriv r g) f x =
          γ (A x) r a * partialDeriv r (liePoissonBracket sc f g) x -
            ∑ p : Fin d, ∑ q : Fin d,
              γ (A x) r a * sc.f p q r * partialDeriv p f x * partialDeriv q g x := by
      intro r
      rw [← mul_sub, hderiv_diff r, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
  rw [gaugeTransformPotential_def]
  have hreorg :
      ((∑ r : Fin d, ∑ i : Fin d,
          gaugeTransformPotential sc γ f A x i *
            partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r g x) +
        ((∑ r : Fin d, ∑ i : Fin d,
            partialDeriv r f x * partialDeriv i (fun A' ↦ γ A' r a) (A x) *
              liePoissonBracket sc (fun y ↦ A y i) g x) +
          (∑ r : Fin d, γ (A x) r a * liePoissonBracket sc (partialDeriv r f) g x) +
          liePoissonBracket sc (liePoissonBracket sc (fun y ↦ A y a) f) g x)) -
      ((∑ r : Fin d, ∑ i : Fin d,
          gaugeTransformPotential sc γ g A x i *
            partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r f x) +
        ((∑ r : Fin d, ∑ i : Fin d,
            partialDeriv r g x * partialDeriv i (fun A' ↦ γ A' r a) (A x) *
              liePoissonBracket sc (fun y ↦ A y i) f x) +
          (∑ r : Fin d, γ (A x) r a * liePoissonBracket sc (partialDeriv r g) f x) +
          liePoissonBracket sc (liePoissonBracket sc (fun y ↦ A y a) g) f x)) =
      (∑ r : Fin d, ∑ i : Fin d,
        ((gaugeTransformPotential sc γ f A x i *
            partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r g x +
          partialDeriv r f x * partialDeriv i (fun A' ↦ γ A' r a) (A x) *
            liePoissonBracket sc (fun y ↦ A y i) g x) -
        (gaugeTransformPotential sc γ g A x i *
            partialDeriv i (fun A' ↦ γ A' r a) (A x) * partialDeriv r f x +
          partialDeriv r g x * partialDeriv i (fun A' ↦ γ A' r a) (A x) *
            liePoissonBracket sc (fun y ↦ A y i) f x))) +
      ((∑ r : Fin d, γ (A x) r a * liePoissonBracket sc (partialDeriv r f) g x) -
        (∑ r : Fin d, γ (A x) r a * liePoissonBracket sc (partialDeriv r g) f x)) +
      (liePoissonBracket sc (liePoissonBracket sc (fun y ↦ A y a) f) g x -
        liePoissonBracket sc (liePoissonBracket sc (fun y ↦ A y a) g) f x) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hreorg, hmaster_cancel, hgam_sum, hjac_A]
  ring

/-- Gauge algebra closure $[\delta_f, \delta_g] A = \delta_{\{f, g\}} A$ (Eq. (1.8),
line 179) follows globally from the first master equation (1.12), $C^2$ regularity
of $f, g, A$, and differentiability of $\gamma$. -/
theorem gaugeAlgebraClosure_of_firstMasterEquation (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f g : (Fin d → ℝ) → ℝ) (A : (Fin d → ℝ) → (Fin d → ℝ))
    (h1 : FirstMasterEquation sc γ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hA : ContDiff ℝ 2 A)
    (hγ : ∀ (B : Fin d → ℝ) (r a : Fin d), DifferentiableAt ℝ (fun A' ↦ γ A' r a) B) :
    GaugeAlgebraClosure sc γ f g A := by
  intro x a
  exact gaugeVariationCommutator_eq_of_firstMasterEquation sc γ f g A x a h1
    hf.contDiffAt hg.contDiffAt
    (fun i ↦ (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).contDiffAt.comp x hA.contDiffAt)
    (fun r ↦ hγ (A x) r a)

end GaugeAlgebra

end Papers.arxiv_2304_04857
