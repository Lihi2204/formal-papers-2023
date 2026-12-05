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

public import Papers.arxiv_2304_04857.LagrangianDynamics

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Ring

/-!
# First-Order Jet-Space Lagrangian and Variational Momentum Derivatives

This module defines the first-order jet-space pre-field strength, covariant field strength, gauge
Lagrangian, and Euler-Lagrange variational operator for Section 2.1.1 of V. G. Kupriyanov,
M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`), and
computes the canonical momentum $\frac{\partial L_g}{\partial(\partial_l A_a)}$.

## Main declarations

* `Papers.«arxiv-2304.04857».preFieldStrengthJet`,
  `Papers.«arxiv-2304.04857».covFieldStrengthJet`, and
  `Papers.«arxiv-2304.04857».gaugeLagrangianJet`: First-order jet lifts $P_{ab}(x, q, v)$,
  $\mathcal{F}_{ab}(x, q, v)$, and $L_g(x, q, v)$ of the classical gauge Lagrangian
  (2.7).
* `Papers.«arxiv-2304.04857».eulerLagrangeOperator` and
  `Papers.«arxiv-2304.04857».eulerLagrangeEOM`: Pointwise first-order Euler-Lagrange operator
  $\frac{\delta S}{\delta A_a}$ and $\mathcal{E}_{EL}^a := \frac{\delta S_g}{\delta A_a}$
  (Eq. (2.10)).
* `Papers.«arxiv-2304.04857».covDerivCoeff` and
  `Papers.«arxiv-2304.04857».fderiv_gaugeLagrangianJet_single`: Linear differential operator
  coefficients of $\mathcal{D}_c$ and exact evaluation of the canonical momentum
  $\frac{\partial L_g}{\partial(\partial_l A_a)} = -\mathcal{F}^{cd} \rho^a_d K_{lc}$.

## Source correspondence

* Section 2.1.1, Eq. (2.7) & Proposition 2.2 (lines 344–374):
  `preFieldStrengthJet`, `covFieldStrengthJet`, `gaugeLagrangianJet`, `eulerLagrangeOperator`,
  `eulerLagrangeEOM`, `covDerivCoeff`, `fderiv_gaugeLagrangianJet_single`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section EulerLagrangeJetSetup

variable {d : ℕ}

private lemma sum_swap_12_34 {ι : Type*} [Fintype ι] (g : ι → ι → ι → ι → ℝ) :
    (∑ a' : ι, ∑ b' : ι, ∑ c : ι, ∑ d' : ι, g a' b' c d') =
      ∑ c : ι, ∑ d' : ι, ∑ a' : ι, ∑ b' : ι, g a' b' c d' := by
  calc
    (∑ a' : ι, ∑ b' : ι, ∑ c : ι, ∑ d' : ι, g a' b' c d')
      = ∑ a' : ι, ∑ c : ι, ∑ b' : ι, ∑ d' : ι, g a' b' c d' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : ι, ∑ a' : ι, ∑ b' : ι, ∑ d' : ι, g a' b' c d' := Finset.sum_comm
    _ = ∑ c : ι, ∑ a' : ι, ∑ d' : ι, ∑ b' : ι, g a' b' c d' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : ι, ∑ d' : ι, ∑ a' : ι, ∑ b' : ι, g a' b' c d' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- First-order jet-space pre-field strength $P_{ab}(x, q, v) =
\gamma^l_a(q) v_{lb} - \gamma^l_b(q) v_{la} + \Theta^{ij}(x) v_{ia} v_{jb}$, where $q = A(x)$
and $v_{la} = \partial_l A_a(x)$. -/
noncomputable def preFieldStrengthJet (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x q : Fin d → ℝ) (v : Fin d → Fin d → ℝ) (a b : Fin d) : ℝ :=
  ∑ l : Fin d, γ q l a * v l b - ∑ l : Fin d, γ q l b * v l a +
    ∑ i : Fin d, ∑ j : Fin d, liePoissonBivector sc x i j * v i a * v j b

lemma preFieldStrengthJet_def (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x q : Fin d → ℝ) (v : Fin d → Fin d → ℝ) (a b : Fin d) :
    preFieldStrengthJet sc γ x q v a b =
      ∑ l : Fin d, γ q l a * v l b - ∑ l : Fin d, γ q l b * v l a +
        ∑ i : Fin d, ∑ j : Fin d, liePoissonBivector sc x i j * v i a * v j b := by
  rw [preFieldStrengthJet]

theorem preFieldStrengthJet_skew (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x q : Fin d → ℝ) (v : Fin d → Fin d → ℝ) (a b : Fin d) :
    preFieldStrengthJet sc γ x q v a b = -preFieldStrengthJet sc γ x q v b a := by
  rw [preFieldStrengthJet_def, preFieldStrengthJet_def]
  have hpb :
      (∑ i : Fin d, ∑ j : Fin d, liePoissonBivector sc x i j * v i a * v j b) =
      -(∑ i : Fin d, ∑ j : Fin d, liePoissonBivector sc x i j * v i b * v j a) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [liePoissonBivector_skew sc x j i]
    ring
  rw [hpb]
  ring

/-- First-order jet-space covariant field strength
$\mathcal{F}_{ab}(x, q, v) = \rho^c_a(q) \rho^d_b(q) P_{cd}(x, q, v)$. -/
noncomputable def covFieldStrengthJet (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x q : Fin d → ℝ) (v : Fin d → Fin d → ℝ) (a b : Fin d) : ℝ :=
  ∑ c : Fin d, ∑ d' : Fin d, ρ q c a * ρ q d' b * preFieldStrengthJet sc γ x q v c d'

lemma covFieldStrengthJet_def (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x q : Fin d → ℝ) (v : Fin d → Fin d → ℝ) (a b : Fin d) :
    covFieldStrengthJet sc γ ρ x q v a b =
      ∑ c : Fin d, ∑ d' : Fin d, ρ q c a * ρ q d' b * preFieldStrengthJet sc γ x q v c d' := by
  rw [covFieldStrengthJet]

theorem covFieldStrengthJet_skew (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x q : Fin d → ℝ) (v : Fin d → Fin d → ℝ) (a b : Fin d) :
    covFieldStrengthJet sc γ ρ x q v a b = -covFieldStrengthJet sc γ ρ x q v b a := by
  rw [covFieldStrengthJet_def, covFieldStrengthJet_def, ← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d' _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [preFieldStrengthJet_skew sc γ x q v d' c]
  ring

lemma covFieldStrengthJet_eval (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b : Fin d) :
    covFieldStrengthJet sc γ ρ x (A x) (fun l c ↦ partialDeriv l (fun z ↦ A z c) x) a b =
      covFieldStrength sc γ ρ A x a b := by
  rw [covFieldStrengthJet_def, covFieldStrength_def]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
  rw [preFieldStrengthJet_def, liePoissonBracket_apply]
  congr 1
  simp only [liePoissonBivector_apply]

/-- First-order jet-space gauge Lagrangian density
$L_g(x, q, v) = -\frac{1}{4}\mathcal{F}_{ab}(x,q,v)\mathcal{F}_{cd}(x,q,v)\eta^{ca}\eta^{bd}$
corresponding to Eq. (2.7) (line 344). -/
noncomputable def gaugeLagrangianJet (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x q : Fin d → ℝ) (v : Fin d → Fin d → ℝ) : ℝ :=
  -(1 / 4 : ℝ) *
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
      covFieldStrengthJet sc γ ρ x q v a b *
        covFieldStrengthJet sc γ ρ x q v c d' * η c a * η b d'

lemma gaugeLagrangianJet_def (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x q : Fin d → ℝ) (v : Fin d → Fin d → ℝ) :
    gaugeLagrangianJet sc η γ ρ x q v =
      -(1 / 4 : ℝ) *
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrengthJet sc γ ρ x q v a b *
            covFieldStrengthJet sc γ ρ x q v c d' * η c a * η b d' := by
  rw [gaugeLagrangianJet]

theorem gaugeLagrangianJet_eval (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    gaugeLagrangianJet sc η γ ρ x (A x) (fun l c ↦ partialDeriv l (fun z ↦ A z c) x) =
      gaugeLagrangianDensity sc η γ ρ A x := by
  rw [gaugeLagrangianJet_def, gaugeLagrangianDensity_def]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
  rw [covFieldStrengthJet_eval, covFieldStrengthJet_eval]

/-- The pointwise first-order Euler-Lagrange variational derivative
$\frac{\delta S}{\delta A_a}(x) =
\frac{\partial L}{\partial A_a}\big|_{q = A(x), v = \partial A(x)} -
\sum_{l} \frac{\partial}{\partial x^l}\left(\frac{\partial L}{\partial(\partial_l A_a)}\right)$
of any first-order Lagrangian $L(x, q, v)$. -/
noncomputable def eulerLagrangeOperator
    (L : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → Fin d → ℝ) → ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) : ℝ :=
  partialDeriv a
    (fun q' ↦ L x q' (fun r c ↦ partialDeriv r (fun z ↦ A z c) x)) (A x) -
    ∑ l : Fin d,
      partialDeriv l
        (fun y ↦
          fderiv ℝ (fun v' ↦ L y (A y) v')
            (fun r c ↦ partialDeriv r (fun z ↦ A z c) y)
            (Pi.single l (Pi.single a (1 : ℝ)))) x

lemma eulerLagrangeOperator_def
    (L : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → Fin d → ℝ) → ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    eulerLagrangeOperator L A x a =
      partialDeriv a
        (fun q' ↦ L x q' (fun r c ↦ partialDeriv r (fun z ↦ A z c) x)) (A x) -
        ∑ l : Fin d,
          partialDeriv l
            (fun y ↦
              fderiv ℝ (fun v' ↦ L y (A y) v')
                (fun r c ↦ partialDeriv r (fun z ↦ A z c) y)
                (Pi.single l (Pi.single a (1 : ℝ)))) x := by
  rw [eulerLagrangeOperator]

/-- The Euler-Lagrange equations-of-motion operator
$\mathcal{E}_{EL}^a := \frac{\delta S_g}{\delta A_a}$ of the gauge action (2.7)
(Proposition 2.2, Eq. (2.10), line 361). -/
noncomputable def eulerLagrangeEOM (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) : ℝ :=
  eulerLagrangeOperator (gaugeLagrangianJet sc η γ ρ) A x a

lemma eulerLagrangeEOM_def (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    eulerLagrangeEOM sc η γ ρ A x a =
      eulerLagrangeOperator (gaugeLagrangianJet sc η γ ρ) A x a := by
  rw [eulerLagrangeEOM]

/-- The first-order differential operator coefficients $K^c_l(y)$ such that
$\mathcal{D}_c \psi(x) = \sum_l K^c_l(x) \partial_l \psi(x)$. -/
noncomputable def covDerivCoeff (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (y : Fin d → ℝ) (l c : Fin d) : ℝ :=
  ∑ m : Fin d, ρ (A y) m c *
    (γ (A y) l m + ∑ i : Fin d, liePoissonBivector sc y i l * partialDeriv i (fun z ↦ A z m) y)

lemma covDerivCoeff_def (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (y : Fin d → ℝ) (l c : Fin d) :
    covDerivCoeff sc γ ρ A y l c =
      ∑ m : Fin d, ρ (A y) m c *
        (γ (A y) l m +
          ∑ i : Fin d, liePoissonBivector sc y i l * partialDeriv i (fun z ↦ A z m) y) := by
  rw [covDerivCoeff]

lemma covDeriv_eq_sum_covDerivCoeff (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (c : Fin d) :
    covDeriv sc γ ρ A c ψ x =
      ∑ l : Fin d, covDerivCoeff sc γ ρ A x l c * partialDeriv l ψ x := by
  rw [covDeriv_def]
  have hterm :
      ∀ m : Fin d,
        ρ (A x) m c *
          (∑ l : Fin d, γ (A x) l m * partialDeriv l ψ x +
            liePoissonBracket sc (fun y ↦ A y m) ψ x) =
        ∑ l : Fin d,
          ρ (A x) m c *
            (γ (A x) l m +
              ∑ i : Fin d, liePoissonBivector sc x i l * partialDeriv i (fun z ↦ A z m) x) *
            partialDeriv l ψ x := by
    intro m
    rw [liePoissonBracket_def, noncanonicalBracket_eq_sum, Finset.sum_comm,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring)
  simp_rw [hterm, covDerivCoeff_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul]

private noncomputable def entryProj (r c : Fin d) : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) c).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) r)

private lemma entryProj_single (l a r c : Fin d) :
    entryProj r c (Pi.single l (Pi.single a (1 : ℝ))) =
      if r = l ∧ c = a then (1 : ℝ) else 0 := by
  change ((Pi.single l (Pi.single a (1 : ℝ)) : Fin d → Fin d → ℝ) r c) = _
  by_cases hr : r = l <;> by_cases hc : c = a <;> simp [hr, hc]

private noncomputable def preFieldStrengthJetVDeriv (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (y q : Fin d → ℝ) (v : Fin d → Fin d → ℝ) (m n : Fin d) :
    (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
  (∑ l : Fin d, γ q l m • entryProj l n) -
    (∑ l : Fin d, γ q l n • entryProj l m) +
    ∑ i : Fin d, ∑ j : Fin d,
      liePoissonBivector sc y i j •
        (v i m • entryProj j n + v j n • entryProj i m)

private lemma hasFDerivAt_preFieldStrengthJet_v (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (y q : Fin d → ℝ) (v : Fin d → Fin d → ℝ) (m n : Fin d) :
    HasFDerivAt (fun v' ↦ preFieldStrengthJet sc γ y q v' m n)
      (preFieldStrengthJetVDeriv sc γ y q v m n) v := by
  simp only [preFieldStrengthJet_def, preFieldStrengthJetVDeriv]
  refine ((HasFDerivAt.fun_sum fun l _ ↦ (entryProj l n).hasFDerivAt.const_mul _).sub
    (HasFDerivAt.fun_sum fun l _ ↦ (entryProj l m).hasFDerivAt.const_mul _)).add
    (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_)
  have hmul :
      HasFDerivAt (fun v' ↦ v' i m * v' j n)
        (v i m • entryProj j n + v j n • entryProj i m) v :=
    (entryProj i m).hasFDerivAt.mul (entryProj j n).hasFDerivAt
  have hconst := hmul.const_mul (liePoissonBivector sc y i j)
  refine hconst.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v' ↦ ?_)
  ring

private lemma preFieldStrengthJetVDeriv_single (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (y q : Fin d → ℝ) (v : Fin d → Fin d → ℝ) (m n l a : Fin d) :
    preFieldStrengthJetVDeriv sc γ y q v m n (Pi.single l (Pi.single a (1 : ℝ))) =
      (if n = a then γ q l m + ∑ i : Fin d, liePoissonBivector sc y i l * v i m else 0) -
        (if m = a then γ q l n + ∑ i : Fin d, liePoissonBivector sc y i l * v i n else 0) := by
  simp only [preFieldStrengthJetVDeriv, add_apply, sub_apply, sum_apply, smul_apply, smul_eq_mul,
    entryProj_single]
  have h1 :
      (∑ r : Fin d, γ q r m * if r = l ∧ n = a then (1 : ℝ) else 0) =
        if n = a then γ q l m else 0 := by
    by_cases hn : n = a <;> simp [hn]
  have h2 :
      (∑ r : Fin d, γ q r n * if r = l ∧ m = a then (1 : ℝ) else 0) =
        if m = a then γ q l n else 0 := by
    by_cases hm : m = a <;> simp [hm]
  have h3 :
      (∑ i : Fin d, ∑ j : Fin d,
        liePoissonBivector sc y i j *
          (v i m * (if j = l ∧ n = a then (1 : ℝ) else 0) +
            v j n * (if i = l ∧ m = a then (1 : ℝ) else 0))) =
      (if n = a then ∑ i : Fin d, liePoissonBivector sc y i l * v i m else 0) -
        (if m = a then ∑ j : Fin d, liePoissonBivector sc y j l * v j n else 0) := by
    have hsplit :
        (∑ i : Fin d, ∑ j : Fin d,
          liePoissonBivector sc y i j *
            (v i m * (if j = l ∧ n = a then (1 : ℝ) else 0) +
              v j n * (if i = l ∧ m = a then (1 : ℝ) else 0))) =
        (∑ i : Fin d, ∑ j : Fin d,
          liePoissonBivector sc y i j * v i m * (if j = l ∧ n = a then (1 : ℝ) else 0)) +
          (∑ i : Fin d, ∑ j : Fin d,
            liePoissonBivector sc y i j * v j n * (if i = l ∧ m = a then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    have ha :
        (∑ i : Fin d, ∑ j : Fin d,
          liePoissonBivector sc y i j * v i m * (if j = l ∧ n = a then (1 : ℝ) else 0)) =
        if n = a then ∑ i : Fin d, liePoissonBivector sc y i l * v i m else 0 := by
      by_cases hn : n = a <;> simp [hn]
    have hb :
        (∑ i : Fin d, ∑ j : Fin d,
          liePoissonBivector sc y i j * v j n * (if i = l ∧ m = a then (1 : ℝ) else 0)) =
        -(if m = a then ∑ j : Fin d, liePoissonBivector sc y j l * v j n else 0) := by
      by_cases hm : m = a
      · rw [Finset.sum_comm]
        simp only [hm, ↓reduceIte, and_true, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [liePoissonBivector_skew sc y l j]
        ring
      · simp [hm]
    rw [ha, hb]
    ring
  rw [h1, h2, h3]
  by_cases hn : n = a <;> by_cases hm : m = a <;> simp [hn, hm]; ring

/-- Exact pointwise canonical momentum $\frac{\partial L_g}{\partial(\partial_l A_a)}$ of the
jet-space gauge Lagrangian (2.7):
$\frac{\partial L_g}{\partial(\partial_l A_a)} = -\mathcal{F}^{cd}\rho^a_d K^c_l$. -/
lemma fderiv_gaugeLagrangianJet_single (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ p q : Fin d, η p q = η q p)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (y : Fin d → ℝ) (l a : Fin d) :
    fderiv ℝ (fun v' ↦ gaugeLagrangianJet sc η γ ρ y (A y) v')
      (fun r c ↦ partialDeriv r (fun z ↦ A z c) y)
      (Pi.single l (Pi.single a (1 : ℝ))) =
    -∑ c : Fin d, ∑ d' : Fin d,
      covFieldStrengthUp sc η γ ρ A y c d' * ρ (A y) a d' *
        covDerivCoeff sc γ ρ A y l c := by
  let v : Fin d → Fin d → ℝ := fun r c ↦ partialDeriv r (fun z ↦ A z c) y
  let fDerivCov : Fin d → Fin d → (Fin d → Fin d → ℝ) →L[ℝ] ℝ := fun c d' ↦
    ∑ m : Fin d, ∑ n : Fin d,
      (ρ (A y) m c * ρ (A y) n d') • preFieldStrengthJetVDeriv sc γ y (A y) v m n
  have hCov : ∀ c d' : Fin d,
      HasFDerivAt (fun v' ↦ covFieldStrengthJet sc γ ρ y (A y) v' c d') (fDerivCov c d') v := by
    intro c d'
    simp only [covFieldStrengthJet_def, fDerivCov]
    refine HasFDerivAt.fun_sum fun m _ ↦ HasFDerivAt.fun_sum fun n _ ↦ ?_
    exact ((hasFDerivAt_preFieldStrengthJet_v sc γ y (A y) v m n).const_mul _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v' ↦ by ring)
  let fDerivL : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
    -(1 / 4 : ℝ) • ∑ a' : Fin d, ∑ b' : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
      ((covFieldStrength sc γ ρ A y c d' * η c a' * η b' d') • fDerivCov a' b' +
        (covFieldStrength sc γ ρ A y a' b' * η c a' * η b' d') • fDerivCov c d')
  have hL : HasFDerivAt (fun v' ↦ gaugeLagrangianJet sc η γ ρ y (A y) v') fDerivL v := by
    have hLfn :
        (fun v' ↦ gaugeLagrangianJet sc η γ ρ y (A y) v') =
          fun v' ↦ -(1 / 4 : ℝ) * ∑ a' : Fin d, ∑ b' : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
            covFieldStrengthJet sc γ ρ y (A y) v' a' b' *
              covFieldStrengthJet sc γ ρ y (A y) v' c d' * η c a' * η b' d' := by
      ext v'; exact gaugeLagrangianJet_def sc η γ ρ y (A y) v'
    rw [hLfn]
    refine (HasFDerivAt.fun_sum fun a' _ ↦ HasFDerivAt.fun_sum fun b' _ ↦
      HasFDerivAt.fun_sum fun c _ ↦ HasFDerivAt.fun_sum fun d' _ ↦ ?_).const_mul _
    have hmul :
        HasFDerivAt
          (fun v' ↦ covFieldStrengthJet sc γ ρ y (A y) v' a' b' *
            covFieldStrengthJet sc γ ρ y (A y) v' c d')
          (covFieldStrengthJet sc γ ρ y (A y) v a' b' • fDerivCov c d' +
            covFieldStrengthJet sc γ ρ y (A y) v c d' • fDerivCov a' b') v :=
      (hCov a' b').mul (hCov c d')
    have hcm :
        HasFDerivAt
          (fun v' ↦ covFieldStrengthJet sc γ ρ y (A y) v' a' b' *
            covFieldStrengthJet sc γ ρ y (A y) v' c d' * η c a' * η b' d')
          ((η c a' * η b' d') •
            (covFieldStrengthJet sc γ ρ y (A y) v a' b' • fDerivCov c d' +
              covFieldStrengthJet sc γ ρ y (A y) v c d' • fDerivCov a' b')) v :=
      (hmul.const_mul (η c a' * η b' d')).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v' ↦ by ring)
    refine hcm.congr_fderiv ?_
    ext E
    simp only [v, covFieldStrengthJet_eval, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [hL.fderiv]
  simp only [fDerivL, smul_apply, sum_apply, add_apply, smul_eq_mul]
  let E : Fin d → Fin d → ℝ := Pi.single l (Pi.single a (1 : ℝ))
  have hsymm :
      (∑ a' : Fin d, ∑ b' : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
        (covFieldStrength sc γ ρ A y c d' * η c a' * η b' d' * fDerivCov a' b' E +
          covFieldStrength sc γ ρ A y a' b' * η c a' * η b' d' * fDerivCov c d' E)) =
      2 * ∑ a' : Fin d, ∑ b' : Fin d,
        covFieldStrengthUp sc η γ ρ A y a' b' * fDerivCov a' b' E := by
    have hhalf1 :
        (∑ a' : Fin d, ∑ b' : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrength sc γ ρ A y c d' * η c a' * η b' d' * fDerivCov a' b' E) =
        ∑ a' : Fin d, ∑ b' : Fin d, covFieldStrengthUp sc η γ ρ A y a' b' * fDerivCov a' b' E := by
      refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [covFieldStrengthUp_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [hη c a']
      ring
    have hhalf2 :
        (∑ a' : Fin d, ∑ b' : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrength sc γ ρ A y a' b' * η c a' * η b' d' * fDerivCov c d' E) =
        ∑ a' : Fin d, ∑ b' : Fin d, covFieldStrengthUp sc η γ ρ A y a' b' * fDerivCov a' b' E := by
      rw [sum_swap_12_34 (fun a' b' c d' ↦
        covFieldStrength sc γ ρ A y a' b' * η c a' * η b' d' * fDerivCov c d' E)]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [covFieldStrengthUp_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [hη d' b']
      ring
    simp_rw [Finset.sum_add_distrib]
    rw [hhalf1, hhalf2]
    ring
  rw [hsymm]
  have hcontract :
      (∑ c : Fin d, ∑ d' : Fin d, covFieldStrengthUp sc η γ ρ A y c d' * fDerivCov c d' E) =
      2 * ∑ c : Fin d, ∑ d' : Fin d,
        covFieldStrengthUp sc η γ ρ A y c d' * ρ (A y) a d' * covDerivCoeff sc γ ρ A y l c := by
    have hterm :
        ∀ c d' : Fin d,
          fDerivCov c d' E =
            (∑ m : Fin d, ρ (A y) m c * ρ (A y) a d' *
              (γ (A y) l m + ∑ i : Fin d, liePoissonBivector sc y i l * v i m)) -
            (∑ n : Fin d, ρ (A y) a c * ρ (A y) n d' *
              (γ (A y) l n + ∑ i : Fin d, liePoissonBivector sc y i l * v i n)) := by
      intro c d'
      simp only [fDerivCov, E, sum_apply, smul_apply, smul_eq_mul,
        preFieldStrengthJetVDeriv_single]
      have hsub :
          (∑ m : Fin d, ∑ n : Fin d, ρ (A y) m c * ρ (A y) n d' *
            ((if n = a then γ (A y) l m +
                ∑ i : Fin d, liePoissonBivector sc y i l * v i m else 0) -
              (if m = a then γ (A y) l n +
                ∑ i : Fin d, liePoissonBivector sc y i l * v i n else 0))) =
          (∑ m : Fin d, ∑ n : Fin d, ρ (A y) m c * ρ (A y) n d' *
            (if n = a then γ (A y) l m +
              ∑ i : Fin d, liePoissonBivector sc y i l * v i m else 0)) -
          (∑ m : Fin d, ∑ n : Fin d, ρ (A y) m c * ρ (A y) n d' *
            (if m = a then γ (A y) l n +
              ∑ i : Fin d, liePoissonBivector sc y i l * v i n else 0)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsub]
      congr 1
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
    have hflip :
        (∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrengthUp sc η γ ρ A y c d' *
            ∑ n : Fin d, ρ (A y) a c * ρ (A y) n d' *
              (γ (A y) l n + ∑ i : Fin d, liePoissonBivector sc y i l * v i n)) =
        -(∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrengthUp sc η γ ρ A y c d' *
            ∑ m : Fin d, ρ (A y) m c * ρ (A y) a d' *
              (γ (A y) l m + ∑ i : Fin d, liePoissonBivector sc y i l * v i m)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [covFieldStrengthUp_skew sc η γ ρ A y c d', neg_mul, neg_neg, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hflip, sub_neg_eq_add, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [covDerivCoeff_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by dsimp only [v]; ring
  rw [hcontract]
  ring

end EulerLagrangeJetSetup

end Papers.arxiv_2304_04857
