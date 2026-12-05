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

public import Papers.arxiv_2304_04857.BianchiAndCommutatorDefs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic

/-!
# Pre-Vielbein Operators and Master-Equation Calculus Helpers

This module introduces the pre-vielbein covariant derivative `preCovDeriv` ($\tilde{\mathcal{D}}_m$)
and pre-vielbein field strength `preFieldStrength` ($\tilde{\mathcal{F}}_{mn}$) satisfying
$\mathcal{D}_a = \rho^m_a \tilde{\mathcal{D}}_m$ and
$\mathcal{F}_{ab} = \rho^m_a \rho^n_b \tilde{\mathcal{F}}_{mn}$, together with their Leibniz,
differentiability, and master-equation identities used to prove both Eq. (2.5) and
Eq. (2.1) in `CovDerivCommutator.lean` and `DeformedBianchi.lean`.

## Main declarations

* `Papers.«arxiv-2304.04857».preCovDeriv` and
  `Papers.«arxiv-2304.04857».preFieldStrength`: Pre-vielbein covariant derivative and field
  strength prior to $\rho$-contraction.
* `Papers.«arxiv-2304.04857».covDeriv_eq_sum_preCovDeriv` and
  `Papers.«arxiv-2304.04857».covFieldStrength_eq_sum_preFieldStrength`: Contraction formulas
  relating $\mathcal{D}_a, \mathcal{F}_{ab}$ to $\tilde{\mathcal{D}}_m, \tilde{\mathcal{F}}_{mn}$.
* `Papers.«arxiv-2304.04857».bianchiTensorB_contract_rho` and
  `Papers.«arxiv-2304.04857».master_deriv_rho_antisymm_gamma_gamma`: Master-equation reductions for
  antisymmetrized $\rho$-derivatives.
* `Papers.«arxiv-2304.04857».partialDeriv_preCovDeriv`,
  `Papers.«arxiv-2304.04857».liePoissonBracket_preCovDeriv`, and
  `Papers.«arxiv-2304.04857».liePoissonBracket_preFieldStrength_left`: First-order derivative and
  Lie-Poisson bracket expansions for $\tilde{\mathcal{D}}_n$ and $\tilde{\mathcal{F}}_{mn}$.

## Source correspondence

* Section 1, Table 1 and Eq. (1.12) (lines 203–229):
  `preCovDeriv`, `preFieldStrength`, `master_deriv_rho_antisymm_gamma_gamma`
* Section 2, Eqs. (2.1), (2.2), (2.5) (lines 291–323):
  `bianchiTensorB_contract_rho`, `covDeriv_eq_sum_preCovDeriv`,
  `covFieldStrength_eq_sum_preFieldStrength`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section PreFieldStrengthAndPoissonCalculus

variable {d : ℕ}

lemma liePoissonBracket_finset_sum_left {ι : Type*} (s : Finset ι)
    (sc : LieStructureConstants d) (F : ι → (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ)
    {x : Fin d → ℝ} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    liePoissonBracket sc (fun y ↦ ∑ i ∈ s, F i y) g x =
      ∑ i ∈ s, liePoissonBracket sc (F i) g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    have h₀ := hF i₀ (Finset.mem_insert_self i₀ s)
    have hs : ∀ i ∈ s, DifferentiableAt ℝ (F i) x :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert i₀ s, F i y) = fun y ↦ F i₀ y + ∑ i ∈ s, F i y := by
      ext y; exact Finset.sum_insert hi₀
    rw [hfun, liePoissonBracket_add_left sc g h₀ (DifferentiableAt.fun_sum hs),
      Finset.sum_insert hi₀, ih hs]

lemma liePoissonBracket_finset_sum_right {ι : Type*} (s : Finset ι)
    (sc : LieStructureConstants d) (f : (Fin d → ℝ) → ℝ) (G : ι → (Fin d → ℝ) → ℝ)
    {x : Fin d → ℝ} (hG : ∀ i ∈ s, DifferentiableAt ℝ (G i) x) :
    liePoissonBracket sc f (fun y ↦ ∑ i ∈ s, G i y) x =
      ∑ i ∈ s, liePoissonBracket sc f (G i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    have h₀ := hG i₀ (Finset.mem_insert_self i₀ s)
    have hs : ∀ i ∈ s, DifferentiableAt ℝ (G i) x :=
      fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert i₀ s, G i y) = fun y ↦ G i₀ y + ∑ i ∈ s, G i y := by
      ext y; exact Finset.sum_insert hi₀
    rw [hfun, liePoissonBracket_add_right sc f h₀ (DifferentiableAt.fun_sum hs),
      Finset.sum_insert hi₀, ih hs]

lemma liePoissonBracket_comp_left {d₁ d₂ : ℕ} (sc : LieStructureConstants d₁)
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

lemma differentiableAt_liePoissonBracket (sc : LieStructureConstants d)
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

private lemma sum_rhoInv_rho_collapse (ρM ρInvM : Matrix (Fin d) (Fin d) ℝ)
    (h_inv : ρInvM * ρM = 1) (D : Fin d → Fin d → ℝ) (s r : Fin d) :
    (∑ d' : Fin d, ∑ e : Fin d,
      (∑ j : Fin d, ∑ m : Fin d, ρInvM d' j * D j m * ρInvM e m) * ρM s d' * ρM r e) =
      D s r := by
  have hcomm : ρM * ρInvM = 1 := mul_eq_one_comm.mpr h_inv
  have hdelta : ∀ s' j : Fin d,
      (∑ l : Fin d, ρM s' l * ρInvM l j) = if s' = j then 1 else 0 := by
    intro s' j
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hcomm s') j
  have he : ∀ d' : Fin d,
      (∑ e : Fin d,
        (∑ j : Fin d, ∑ m : Fin d, ρInvM d' j * D j m * ρInvM e m) * ρM s d' * ρM r e) =
      ∑ j : Fin d, ρM s d' * ρInvM d' j * D j r := by
    intro d'
    have he1 :
        (∑ e : Fin d,
          (∑ j : Fin d, ∑ m : Fin d, ρInvM d' j * D j m * ρInvM e m) * ρM s d' * ρM r e) =
        ∑ j : Fin d, ∑ m : Fin d,
          (ρM s d' * ρInvM d' j * D j m) * (∑ e : Fin d, ρM r e * ρInvM e m) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
    rw [he1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hdelta r]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hd :
      (∑ j : Fin d, ∑ d' : Fin d, ρM s d' * ρInvM d' j * D j r) =
      ∑ j : Fin d, (∑ d' : Fin d, ρM s d' * ρInvM d' j) * D j r :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
  rw [hd]
  simp [hdelta s, ite_mul]

/-- Contracting $\mathcal{B}_b{}^{de}(A)$ with $\rho^s_d(A)\rho^r_e(A)$ recovers the
antisymmetrized derivative $\partial_A^s \rho^r_b(A) - \partial_A^r \rho^s_b(A)$ when
$\rho^{-1}(A)\rho(A) = \mathbb{1}$. -/
lemma bianchiTensorB_contract_rho (ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin d → ℝ) (h_inv : ρInv A * ρ A = 1) (b s r : Fin d) :
    ∑ d' : Fin d, ∑ e : Fin d, bianchiTensorB ρ ρInv A b d' e * ρ A s d' * ρ A r e =
      partialDeriv s (fun A' ↦ ρ A' r b) A - partialDeriv r (fun A' ↦ ρ A' s b) A := by
  simp_rw [bianchiTensorB_def]
  exact sum_rhoInv_rho_collapse (ρ A) (ρInv A) h_inv
    (fun j m ↦ partialDeriv j (fun A' ↦ ρ A' m b) A -
      partialDeriv m (fun A' ↦ ρ A' j b) A) s r

/-- Master-equation reduction of $\gamma^l_j \gamma^r_n (\partial_A^j \rho^n_v -
\partial_A^n \rho^j_v)$ to $\rho^n_v \gamma^p_n f^{lr}_p$. -/
lemma master_deriv_rho_antisymm_gamma_gamma (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)} (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (A : Fin d → ℝ)
    (hA : A ∈ U) (h1 : FirstMasterEquationOn sc U γ) (h2 : SecondMasterEquationOn U γ ρ)
    (v l r : Fin d) :
    ∑ j : Fin d, ∑ n : Fin d,
      γ A l j * γ A r n *
        (partialDeriv j (fun A' ↦ ρ A' n v) A - partialDeriv n (fun A' ↦ ρ A' j v) A) =
      ∑ n : Fin d, ∑ p : Fin d, ρ A n v * γ A p n * sc.f l r p := by
  have hSecond :
      ∀ s c : Fin d,
        ∑ j : Fin d, γ A s j * partialDeriv j (fun A' ↦ ρ A' c v) A =
          -∑ j : Fin d, ρ A j v * partialDeriv c (fun A' ↦ γ A' s j) A := by
    intro s c
    rw [secondMasterEquationOn_iff] at h2
    have h := h2 A hA v c s
    have hadd :
        (∑ j : Fin d, γ A s j * partialDeriv j (fun A' ↦ ρ A' c v) A) +
          (∑ j : Fin d, ρ A j v * partialDeriv c (fun A' ↦ γ A' s j) A) = 0 := by
      simpa only [Finset.sum_add_distrib] using h
    linarith
  have hlhs :
      (∑ j : Fin d, ∑ n : Fin d,
        γ A l j * γ A r n *
          (partialDeriv j (fun A' ↦ ρ A' n v) A - partialDeriv n (fun A' ↦ ρ A' j v) A)) =
      (∑ n : Fin d, γ A r n * (∑ j : Fin d, γ A l j * partialDeriv j (fun A' ↦ ρ A' n v) A)) -
        (∑ j : Fin d, γ A l j * (∑ n : Fin d, γ A r n * partialDeriv n (fun A' ↦ ρ A' j v) A)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hlhs]
  simp_rw [hSecond l, hSecond r]
  have hmerge :
      (∑ n : Fin d, γ A r n * -∑ j : Fin d, ρ A j v * partialDeriv n (fun A' ↦ γ A' l j) A) -
        (∑ j : Fin d, γ A l j * -∑ n : Fin d, ρ A n v * partialDeriv j (fun A' ↦ γ A' r n) A) =
      ∑ n : Fin d, ρ A n v *
        ∑ j : Fin d,
          (γ A l j * partialDeriv j (fun A' ↦ γ A' r n) A -
            γ A r j * partialDeriv j (fun A' ↦ γ A' l n) A) := by
    simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmerge]
  rw [firstMasterEquationOn_iff] at h1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [h1 A hA l r n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- The pre-vielbein covariant derivative operator
$\tilde{\mathcal{D}}_m \psi(x) = \gamma^l_m(A(x)) \partial_l \psi(x) + \{A_m, \psi\}(x)$. -/
noncomputable def preCovDeriv (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (m : Fin d) (ψ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ l : Fin d, γ (A x) l m * partialDeriv l ψ x +
    liePoissonBracket sc (fun y ↦ A y m) ψ x

lemma preCovDeriv_def (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (m : Fin d) (ψ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    preCovDeriv sc γ A m ψ x =
      ∑ l : Fin d, γ (A x) l m * partialDeriv l ψ x +
        liePoissonBracket sc (fun y ↦ A y m) ψ x := by
  rw [preCovDeriv]

/-- The pre-vielbein field strength
$\tilde{\mathcal{F}}_{mn}(x) = \gamma^l_m(A) \partial_l A_n - \gamma^l_n(A) \partial_l A_m +
\{A_m, A_n\}$. -/
noncomputable def preFieldStrength (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (m n : Fin d) : ℝ :=
  (∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ A y n) x) -
    (∑ l : Fin d, γ (A x) l n * partialDeriv l (fun y ↦ A y m) x) +
    liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y n) x

lemma preFieldStrength_def (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (m n : Fin d) :
    preFieldStrength sc γ A x m n =
      (∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ A y n) x) -
        (∑ l : Fin d, γ (A x) l n * partialDeriv l (fun y ↦ A y m) x) +
        liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y n) x := by
  rw [preFieldStrength]

lemma preFieldStrength_skew (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (m n : Fin d) :
    preFieldStrength sc γ A x m n = -preFieldStrength sc γ A x n m := by
  simp only [preFieldStrength_def]
  rw [liePoissonBracket_skew sc (fun y ↦ A y m) (fun y ↦ A y n) x]
  ring

lemma covFieldStrength_eq_sum_preFieldStrength (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b : Fin d) :
    covFieldStrength sc γ ρ A x a b =
      ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) m a * ρ (A x) n b * preFieldStrength sc γ A x m n := by
  rw [covFieldStrength_def]
  rfl

lemma covDeriv_eq_sum_preCovDeriv (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (a : Fin d) (ψ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    covDeriv sc γ ρ A a ψ x = ∑ m : Fin d, ρ (A x) m a * preCovDeriv sc γ A m ψ x := by
  rw [covDeriv_def]
  rfl

private lemma partialDeriv_comp_field (Φ : (Fin d → ℝ) → ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hΦ : DifferentiableAt ℝ Φ (A x))
    (hA : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x) (l : Fin d) :
    partialDeriv l (fun y ↦ Φ (A y)) x =
      ∑ j : Fin d, partialDeriv j Φ (A x) * partialDeriv l (fun y ↦ A y j) x :=
  Dynamics.partialDeriv_comp_vec hΦ (differentiableAt_pi.mpr hA) l

lemma preCovDeriv_comp_field (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (Φ : (Fin d → ℝ) → ℝ)
    (hΦ : DifferentiableAt ℝ Φ (A x))
    (hA : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x) (m : Fin d) :
    preCovDeriv sc γ A m (fun y ↦ Φ (A y)) x =
      ∑ j : Fin d, partialDeriv j Φ (A x) * preCovDeriv sc γ A m (fun y ↦ A y j) x := by
  simp only [preCovDeriv_def]
  simp_rw [partialDeriv_comp_field Φ A x hΦ hA,
    liePoissonBracket_comp_right sc (fun y ↦ A y m) Φ A x hΦ hA, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_add, mul_comm (partialDeriv j Φ (A x)) (liePoissonBracket _ _ _ _), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ by ring

lemma differentiableAt_preCovDeriv (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiffAt ℝ 2 ψ x) (n : Fin d) :
    DifferentiableAt ℝ (preCovDeriv sc γ A n ψ) x := by
  have hA_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x :=
    fun i ↦ (hA i).differentiableAt (by norm_num)
  have hfn :
      preCovDeriv sc γ A n ψ =
        fun y ↦ ∑ l : Fin d, γ (A y) l n * partialDeriv l ψ y +
          liePoissonBracket sc (fun z ↦ A z n) ψ y := rfl
  rw [hfn]
  refine DifferentiableAt.fun_add (DifferentiableAt.fun_sum fun l _ ↦ ?_)
    (differentiableAt_liePoissonBracket sc (hA n) hψ)
  exact ((hγ l n).comp x (differentiableAt_pi.mpr hA_diff)).fun_mul
    (Dynamics.differentiableAt_partialDeriv hψ l)

lemma differentiableAt_preFieldStrength (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x) (m n : Fin d) :
    DifferentiableAt ℝ (fun y ↦ preFieldStrength sc γ A y m n) x := by
  have hA_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x :=
    fun i ↦ (hA i).differentiableAt (by norm_num)
  have hdA : ∀ l k : Fin d, DifferentiableAt ℝ (partialDeriv l (fun z ↦ A z k)) x :=
    fun l k ↦ Dynamics.differentiableAt_partialDeriv (hA k) l
  have hγA : ∀ l k : Fin d, DifferentiableAt ℝ (fun y ↦ γ (A y) l k) x :=
    fun l k ↦ (hγ l k).comp x (differentiableAt_pi.mpr hA_diff)
  exact ((DifferentiableAt.fun_sum fun l _ ↦ (hγA l m).fun_mul (hdA l n)).fun_sub
    (DifferentiableAt.fun_sum fun l _ ↦ (hγA l n).fun_mul (hdA l m))).fun_add
    (differentiableAt_liePoissonBracket sc (hA m) (hA n))

lemma partialDeriv_preCovDeriv (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiffAt ℝ 2 ψ x) (n l : Fin d) :
    partialDeriv l (preCovDeriv sc γ A n ψ) x =
      (∑ r : Fin d, ∑ j : Fin d,
        partialDeriv j (fun A' ↦ γ A' r n) (A x) *
          partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) +
      (∑ r : Fin d, γ (A x) r n * partialDeriv l (partialDeriv r ψ) x) +
      (∑ p : Fin d, ∑ q : Fin d,
        sc.f p q l * partialDeriv p (fun y ↦ A y n) x * partialDeriv q ψ x) +
      (∑ p : Fin d, ∑ q : Fin d,
        liePoissonBivector sc x p q *
          (partialDeriv l (partialDeriv p (fun y ↦ A y n)) x * partialDeriv q ψ x +
            partialDeriv p (fun y ↦ A y n) x * partialDeriv l (partialDeriv q ψ) x)) := by
  have hA_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x :=
    fun i ↦ (hA i).differentiableAt (by norm_num)
  have hγA : ∀ r : Fin d, DifferentiableAt ℝ (fun y ↦ γ (A y) r n) x :=
    fun r ↦ (hγ r n).comp x (differentiableAt_pi.mpr hA_diff)
  have hdψ : ∀ r : Fin d, DifferentiableAt ℝ (partialDeriv r ψ) x :=
    fun r ↦ Dynamics.differentiableAt_partialDeriv hψ r
  have hsum_diff :
      DifferentiableAt ℝ (fun y ↦ ∑ r : Fin d, γ (A y) r n * partialDeriv r ψ y) x :=
    DifferentiableAt.fun_sum fun r _ ↦ (hγA r).fun_mul (hdψ r)
  have hfn :
      preCovDeriv sc γ A n ψ =
        fun y ↦ (∑ r : Fin d, γ (A y) r n * partialDeriv r ψ y) +
          liePoissonBracket sc (fun z ↦ A z n) ψ y := rfl
  rw [hfn, Dynamics.partialDeriv_add l hsum_diff (differentiableAt_liePoissonBracket sc (hA n) hψ),
    Dynamics.partialDeriv_finset_sum Finset.univ l (fun r _ ↦ (hγA r).fun_mul (hdψ r)),
    partialDeriv_liePoissonBracket sc (hA n) hψ l]
  have h1 :
      (∑ r : Fin d, partialDeriv l (fun y ↦ γ (A y) r n * partialDeriv r ψ y) x) =
      (∑ r : Fin d, ∑ j : Fin d,
        partialDeriv j (fun A' ↦ γ A' r n) (A x) *
          partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) +
      (∑ r : Fin d, γ (A x) r n * partialDeriv l (partialDeriv r ψ) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Dynamics.partialDeriv_mul l (hγA r) (hdψ r),
      partialDeriv_comp_field (fun A' ↦ γ A' r n) A x (hγ r n) hA_diff l, Finset.sum_mul]
  rw [h1]
  ring

lemma liePoissonBracket_preCovDeriv (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiffAt ℝ 2 ψ x) (m n : Fin d) :
    liePoissonBracket sc (fun y ↦ A y m) (preCovDeriv sc γ A n ψ) x =
      (∑ r : Fin d, ∑ j : Fin d,
        partialDeriv j (fun A' ↦ γ A' r n) (A x) *
          liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x * partialDeriv r ψ x) +
      (∑ r : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        γ (A x) r n * liePoissonBivector sc x p q *
          partialDeriv p (fun y ↦ A y m) x * partialDeriv q (partialDeriv r ψ) x) +
      liePoissonBracket sc (fun y ↦ A y m) (liePoissonBracket sc (fun y ↦ A y n) ψ) x := by
  have hA_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x :=
    fun i ↦ (hA i).differentiableAt (by norm_num)
  have hγA : ∀ r : Fin d, DifferentiableAt ℝ (fun y ↦ γ (A y) r n) x :=
    fun r ↦ (hγ r n).comp x (differentiableAt_pi.mpr hA_diff)
  have hdψ : ∀ r : Fin d, DifferentiableAt ℝ (partialDeriv r ψ) x :=
    fun r ↦ Dynamics.differentiableAt_partialDeriv hψ r
  have hsum_diff :
      DifferentiableAt ℝ (fun y ↦ ∑ r : Fin d, γ (A y) r n * partialDeriv r ψ y) x :=
    DifferentiableAt.fun_sum fun r _ ↦ (hγA r).fun_mul (hdψ r)
  have hfn :
      preCovDeriv sc γ A n ψ =
        fun y ↦ (∑ r : Fin d, γ (A y) r n * partialDeriv r ψ y) +
          liePoissonBracket sc (fun z ↦ A z n) ψ y := rfl
  rw [hfn, liePoissonBracket_add_right sc (fun y ↦ A y m) hsum_diff
      (differentiableAt_liePoissonBracket sc (hA n) hψ),
    liePoissonBracket_finset_sum_right Finset.univ sc (fun y ↦ A y m) _
      (fun r _ ↦ (hγA r).fun_mul (hdψ r))]
  have h1 :
      (∑ r : Fin d, liePoissonBracket sc (fun y ↦ A y m)
        (fun y ↦ γ (A y) r n * partialDeriv r ψ y) x) =
      (∑ r : Fin d, ∑ j : Fin d,
        partialDeriv j (fun A' ↦ γ A' r n) (A x) *
          liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x * partialDeriv r ψ x) +
      (∑ r : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        γ (A x) r n * liePoissonBivector sc x p q *
          partialDeriv p (fun y ↦ A y m) x * partialDeriv q (partialDeriv r ψ) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [liePoissonBracket_mul_right sc (fun y ↦ A y m) (hγA r) (hdψ r),
      liePoissonBracket_comp_right sc (fun y ↦ A y m) (fun A' ↦ γ A' r n) A x (hγ r n) hA_diff,
      Finset.sum_mul]
    congr 1
    rw [liePoissonBracket_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [liePoissonBivector_apply]
    ring
  rw [h1]

lemma liePoissonBracket_preFieldStrength_left (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    (ψ : (Fin d → ℝ) → ℝ) (m n : Fin d) :
    liePoissonBracket sc (fun y ↦ preFieldStrength sc γ A y m n) ψ x =
      (∑ l : Fin d, ∑ j : Fin d,
        partialDeriv j (fun A' ↦ γ A' l m) (A x) *
          liePoissonBracket sc (fun y ↦ A y j) ψ x * partialDeriv l (fun y ↦ A y n) x) -
      (∑ l : Fin d, ∑ j : Fin d,
        partialDeriv j (fun A' ↦ γ A' l n) (A x) *
          liePoissonBracket sc (fun y ↦ A y j) ψ x * partialDeriv l (fun y ↦ A y m) x) +
      (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        γ (A x) l m * liePoissonBivector sc x p q *
          partialDeriv l (partialDeriv p (fun y ↦ A y n)) x * partialDeriv q ψ x) -
      (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        γ (A x) l n * liePoissonBivector sc x p q *
          partialDeriv l (partialDeriv p (fun y ↦ A y m)) x * partialDeriv q ψ x) +
      liePoissonBracket sc (liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y n)) ψ x := by
  have hA_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x :=
    fun i ↦ (hA i).differentiableAt (by norm_num)
  have hγA : ∀ l k : Fin d, DifferentiableAt ℝ (fun y ↦ γ (A y) l k) x :=
    fun l k ↦ (hγ l k).comp x (differentiableAt_pi.mpr hA_diff)
  have hdA : ∀ l k : Fin d, DifferentiableAt ℝ (partialDeriv l (fun y ↦ A y k)) x :=
    fun l k ↦ Dynamics.differentiableAt_partialDeriv (hA k) l
  have hSmn :
      DifferentiableAt ℝ (fun y ↦ ∑ l : Fin d, γ (A y) l m * partialDeriv l (fun z ↦ A z n) y) x :=
    DifferentiableAt.fun_sum fun l _ ↦ (hγA l m).fun_mul (hdA l n)
  have hSnm :
      DifferentiableAt ℝ (fun y ↦ ∑ l : Fin d, γ (A y) l n * partialDeriv l (fun z ↦ A z m) y) x :=
    DifferentiableAt.fun_sum fun l _ ↦ (hγA l n).fun_mul (hdA l m)
  have hpb_diff : DifferentiableAt ℝ (liePoissonBracket sc (fun z ↦ A z m) (fun z ↦ A z n)) x :=
    differentiableAt_liePoissonBracket sc (hA m) (hA n)
  have hsub_pb :
      ∀ (u v : (Fin d → ℝ) → ℝ), DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
        liePoissonBracket sc (fun y ↦ u y - v y) ψ x =
          liePoissonBracket sc u ψ x - liePoissonBracket sc v ψ x := by
    intro u v hu hv
    have hrew : (fun y ↦ u y - v y) = fun y ↦ u y + (-v y) := by ext y; ring
    rw [hrew, liePoissonBracket_add_left sc ψ hu hv.fun_neg, liePoissonBracket_neg_left]
    ring
  have hterm_pb :
      ∀ a' b' : Fin d,
        liePoissonBracket sc
          (fun y ↦ ∑ l : Fin d, γ (A y) l a' * partialDeriv l (fun z ↦ A z b') y) ψ x =
        (∑ l : Fin d, ∑ j : Fin d,
          partialDeriv j (fun A' ↦ γ A' l a') (A x) *
            liePoissonBracket sc (fun y ↦ A y j) ψ x * partialDeriv l (fun y ↦ A y b') x) +
        (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          γ (A x) l a' * liePoissonBivector sc x p q *
            partialDeriv l (partialDeriv p (fun y ↦ A y b')) x * partialDeriv q ψ x) := by
    intro a' b'
    rw [liePoissonBracket_finset_sum_left Finset.univ sc _ ψ
      (fun l _ ↦ (hγA l a').fun_mul (hdA l b')), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [liePoissonBracket_mul_left sc ψ (hγA l a') (hdA l b'),
      liePoissonBracket_comp_left sc (fun A' ↦ γ A' l a') A ψ x (hγ l a') hA_diff,
      Finset.sum_mul]
    congr 1
    rw [liePoissonBracket_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [liePoissonBivector_apply, Dynamics.partialDeriv_comm (hA b') l p]
    ring
  have hfn :
      (fun y ↦ preFieldStrength sc γ A y m n) =
        fun y ↦ ((∑ l : Fin d, γ (A y) l m * partialDeriv l (fun z ↦ A z n) y) -
          (∑ l : Fin d, γ (A y) l n * partialDeriv l (fun z ↦ A z m) y)) +
          liePoissonBracket sc (fun z ↦ A z m) (fun z ↦ A z n) y := rfl
  rw [hfn, liePoissonBracket_add_left sc ψ (hSmn.fun_sub hSnm) hpb_diff,
    hsub_pb _ _ hSmn hSnm, hterm_pb m n, hterm_pb n m]
  ring

end PreFieldStrengthAndPoissonCalculus

end Papers.arxiv_2304_04857
