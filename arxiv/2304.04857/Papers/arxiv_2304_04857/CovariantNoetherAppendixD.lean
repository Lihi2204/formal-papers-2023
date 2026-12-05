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

public import Papers.arxiv_2304_04857.DeformedBianchi
public import Papers.arxiv_2304_04857.NonLagrangianDynamics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Covariant Noether Identity and Appendix D Proof (Proposition 2.4)

This module formalizes Section 2.2.2 (Proposition 2.4, Eq. (2.34),
and Eq. (2.35)) together with Appendix D (Eqs. (D.1)–(D.10)) of V. G. Kupriyanov,
M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`).

## Main declarations

* `Papers.«arxiv-2304.04857».appendixD_commutator_identity`: Appendix D, Eq. (D.2) (line 990),
  $\frac{1}{2}[\mathcal{D}_a, \mathcal{D}_c]\mathcal{F}^{ca} =
  \mathcal{F}_{de} f^{ae}_b \mathcal{D}_a \mathcal{F}^{db}$.
* `Papers.«arxiv-2304.04857».appendixDTermI` through
  `Papers.«arxiv-2304.04857».appendixDTermV`, `Papers.«arxiv-2304.04857».appendixDQ`, and
  `Papers.«arxiv-2304.04857».appendixDQ_eq_zero`: The five remainder contractions (I)–(V) in
  Appendix D, Eq. (D.8), showing `(I) = 0`, `(IV) = 0`, and `(II) + (III) + (V) = 0` by the
  Jacobi identity (1.11), hence $\mathcal{Q} = 0$.
* `Papers.«arxiv-2304.04857».covDeriv_covEOM_eq_half_f_F_covEOM` and
  `Papers.«arxiv-2304.04857».covDeriv_covEOM_eq_half_f_F_covEOM_universal`: Unconditional
  Proposition 2.4 (Eq. (2.34)):
  $\mathcal{D}_a \mathcal{E}_C^a = \frac{1}{2} f^{ab}_c \mathcal{F}_{ab} \mathcal{E}_C^c$ for
  any solution $(\gamma, \rho, \rho^{-1})$ of the master equations on $U \ni A(x)$ with
  $\mathcal{B}_b{}^{de}(A(x)) = f^{de}_b$ and for the universal Poisson gauge model on
  `universalDomain sc`.
* `Papers.«arxiv-2304.04857».covEOM_classical_limit_constraint` and
  `Papers.«arxiv-2304.04857».covEOM_classical_limit_constraint_of_maxwell`: Section 2.2.2,
  Eq. (2.35) (lines 515–520), deriving $\hat{f}^{ab}_c F_{ab} \partial_d F^{dc} = 0$ from
  Proposition 2.4 via $\lambda \to 0$ and verifying it on classical Maxwell shells.

## Source correspondence

* Section 2.2.2, Proposition 2.4 & Eq. (2.34) (lines 502–508):
  `covDeriv_covEOM_eq_half_f_F_covEOM`, `covDeriv_covEOM_eq_half_f_F_covEOM_universal`
* Section 2.2.2, unlabelled classical limit identity Eq. (2.35) (lines 515–520):
  `covEOM_classical_limit_constraint`, `covEOM_classical_limit_constraint_of_maxwell`
* Appendix D, Eqs. (D.1)–(D.10) (lines 975–1043):
  `appendixD_commutator_identity`, `appendixDTermI`–`appendixDTermV`, `appendixDQ`,
  `appendixDTermI_eq_zero`, `appendixDTermIV_eq_zero`,
  `appendixDTermII_add_III_add_V_eq_zero`, `appendixDQ_eq_zero`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open scoped BigOperators Matrix

section AppendixDAndProposition4

variable {d : ℕ}

private lemma sum_comm_23_appD {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_comm_34_appD {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d' : δ, f a b c d') =
      ∑ a : α, ∑ b : β, ∑ d' : δ, ∑ c : γ, f a b c d' :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_comm_45_appD {α β γ δ ε : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (f : α → β → γ → δ → ε → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d' : δ, ∑ e : ε, f a b c d' e) =
      ∑ a : α, ∑ b : β, ∑ c : γ, ∑ e : ε, ∑ d' : δ, f a b c d' e :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_comm_56_appD {α β γ δ ε ζ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (f : α → β → γ → δ → ε → ζ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d' : δ, ∑ e : ε, ∑ z : ζ, f a b c d' e z) =
      ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d' : δ, ∑ z : ζ, ∑ e : ε, f a b c d' e z :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Appendix D, Eq. (D.2) (line 990):
$\frac{1}{2}[\mathcal{D}_a, \mathcal{D}_c]\mathcal{F}^{ca} =
\mathcal{F}_{de} f^{ae}_b \mathcal{D}_a \mathcal{F}^{db}$. -/
theorem appendixD_commutator_identity (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ a b : Fin d, η a b = η b a)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hF_diff : ∀ a b : Fin d, DifferentiableAt ℝ (fun y ↦ covFieldStrength sc γ ρ A y a b) x)
    (hComm : ∀ a b : Fin d,
      covDerivCommutator sc γ ρ A a b (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x =
        liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b)
          (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x +
          (∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x a d' * sc.f d' e b *
              covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) -
          (∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x b d' * sc.f d' e a *
              covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x)) :
    (1 / 2 : ℝ) *
        (∑ a : Fin d, ∑ c : Fin d,
          covDerivCommutator sc γ ρ A a c
            (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a) x) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        covFieldStrength sc γ ρ A x d' e * sc.f a e b *
          covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y d' b) x := by
  have hskew :
      (∑ a : Fin d, ∑ c : Fin d,
        covDerivCommutator sc γ ρ A a c
          (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a) x) =
      -(∑ a : Fin d, ∑ c : Fin d,
        covDerivCommutator sc γ ρ A a c
          (fun y ↦ covFieldStrengthUp sc η γ ρ A y a c) x) := by
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [covDerivCommutator_def, covDerivCommutator_def]
    have hfun :
        (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a) =
          fun y ↦ (-1 : ℝ) * covFieldStrengthUp sc η γ ρ A y a c := by
      ext y; rw [covFieldStrengthUp_skew]; ring
    have hDa :
        covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a) =
          fun y ↦ (-1 : ℝ) *
            covDeriv sc γ ρ A a (fun z ↦ covFieldStrengthUp sc η γ ρ A z a c) y := by
      ext y; rw [hfun, covDeriv_const_mul]
    have hDc :
        covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a) =
          fun y ↦ (-1 : ℝ) *
            covDeriv sc γ ρ A c (fun z ↦ covFieldStrengthUp sc η γ ρ A z a c) y := by
      ext y; rw [hfun, covDeriv_const_mul]
    rw [hDa, hDc, covDeriv_const_mul, covDeriv_const_mul]
    ring
  rw [hskew, sum_covDerivCommutator_covFieldStrengthUp sc η hη γ ρ A x hF_diff hComm]
  have hrelabel :
      -(∑ d' : Fin d, ∑ b : Fin d, ∑ e : Fin d, ∑ a : Fin d,
        covFieldStrength sc γ ρ A x d' e * sc.f e a b *
          covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y d' b) x) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        covFieldStrength sc γ ρ A x d' e * sc.f a e b *
          covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y d' b) x := by
    simp_rw [← Finset.sum_neg_distrib]
    rw [sum_comm_34_appD, sum_comm_23_appD, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [sc.skew e a b]
    ring
  linarith

/-- Term (I) in Appendix D, Eq. (D.8) (line 1025):
$(\mathrm{I}) = -\frac{1}{4}\mathcal{F}_{de} f^{de}_b \mathcal{F}_{cp} f^{cp}_a
\mathcal{F}^{ba}$. -/
noncomputable def appendixDTermI (sc : LieStructureConstants d)
    (F FUp : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  -(1 / 4 : ℝ) *
    ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
      F d' e * sc.f d' e b * F c p * sc.f c p a * FUp b a

lemma appendixDTermI_def (sc : LieStructureConstants d) (F FUp : Matrix (Fin d) (Fin d) ℝ) :
    appendixDTermI sc F FUp =
      -(1 / 4 : ℝ) *
        ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
          F d' e * sc.f d' e b * F c p * sc.f c p a * FUp b a := by
  rw [appendixDTermI]

/-- Term (II) in Appendix D, Eq. (D.8) (line 1026):
$(\mathrm{II}) = +\frac{1}{2}\mathcal{F}_{de} f^{de}_b \mathcal{F}_{cp} f^{bp}_a
\mathcal{F}^{ca}$. -/
noncomputable def appendixDTermII (sc : LieStructureConstants d)
    (F FUp : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
      F d' e * sc.f d' e b * F c p * sc.f b p a * FUp c a

lemma appendixDTermII_def (sc : LieStructureConstants d) (F FUp : Matrix (Fin d) (Fin d) ℝ) :
    appendixDTermII sc F FUp =
      (1 / 2 : ℝ) *
        ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
          F d' e * sc.f d' e b * F c p * sc.f b p a * FUp c a := by
  rw [appendixDTermII]

/-- Term (III) in Appendix D, Eq. (D.8) (line 1027):
$(\mathrm{III}) = +\frac{1}{2} f^{ab}_e \mathcal{F}^{de} \mathcal{F}_{ac} f^{cp}_b
\mathcal{F}_{pd}$. -/
noncomputable def appendixDTermIII (sc : LieStructureConstants d)
    (F FUp : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
      sc.f a b e * FUp d' e * F a c * sc.f c p b * F p d'

lemma appendixDTermIII_def (sc : LieStructureConstants d) (F FUp : Matrix (Fin d) (Fin d) ℝ) :
    appendixDTermIII sc F FUp =
      (1 / 2 : ℝ) *
        ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
          sc.f a b e * FUp d' e * F a c * sc.f c p b * F p d' := by
  rw [appendixDTermIII]

/-- Term (IV) in Appendix D, Eq. (D.8) (line 1028):
$(\mathrm{IV}) = +\frac{1}{2} f^{ab}_e \mathcal{F}^{de} \mathcal{F}_{bc} f^{cp}_d
\mathcal{F}_{pa}$. -/
noncomputable def appendixDTermIV (sc : LieStructureConstants d)
    (F FUp : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
      sc.f a b e * FUp d' e * F b c * sc.f c p d' * F p a

lemma appendixDTermIV_def (sc : LieStructureConstants d) (F FUp : Matrix (Fin d) (Fin d) ℝ) :
    appendixDTermIV sc F FUp =
      (1 / 2 : ℝ) *
        ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
          sc.f a b e * FUp d' e * F b c * sc.f c p d' * F p a := by
  rw [appendixDTermIV]

/-- Term (V) in Appendix D, Eq. (D.8) (line 1029):
$(\mathrm{V}) = +\frac{1}{2} f^{ab}_e \mathcal{F}^{de} \mathcal{F}_{dc} f^{cp}_a
\mathcal{F}_{pb}$. -/
noncomputable def appendixDTermV (sc : LieStructureConstants d)
    (F FUp : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
      sc.f a b e * FUp d' e * F d' c * sc.f c p a * F p b

lemma appendixDTermV_def (sc : LieStructureConstants d) (F FUp : Matrix (Fin d) (Fin d) ℝ) :
    appendixDTermV sc F FUp =
      (1 / 2 : ℝ) *
        ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
          sc.f a b e * FUp d' e * F d' c * sc.f c p a * F p b := by
  rw [appendixDTermV]

/-- The combined remainder $\mathcal{Q} = (\mathrm{I}) + (\mathrm{II}) + (\mathrm{III}) +
(\mathrm{IV}) + (\mathrm{V})$ in Appendix D, Eq. (D.7) (line 1021). -/
noncomputable def appendixDQ (sc : LieStructureConstants d)
    (F FUp : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  appendixDTermI sc F FUp + appendixDTermII sc F FUp + appendixDTermIII sc F FUp +
    appendixDTermIV sc F FUp + appendixDTermV sc F FUp

lemma appendixDQ_def (sc : LieStructureConstants d) (F FUp : Matrix (Fin d) (Fin d) ℝ) :
    appendixDQ sc F FUp =
      appendixDTermI sc F FUp + appendixDTermII sc F FUp + appendixDTermIII sc F FUp +
        appendixDTermIV sc F FUp + appendixDTermV sc F FUp := by
  rw [appendixDQ]

/-- Appendix D, Eq. (D.9) first line (line 1035): $(\mathrm{I}) = 0$ because
$\mathcal{F}_{de} f^{de}_b \mathcal{F}_{cp} f^{cp}_a$ is symmetric in $(a, b)$ while
$\mathcal{F}^{ba}$ is skew-symmetric in $(a, b)$. -/
theorem appendixDTermI_eq_zero (sc : LieStructureConstants d)
    (F FUp : Matrix (Fin d) (Fin d) ℝ)
    (hFUp_skew : ∀ a b : Fin d, FUp a b = -FUp b a) :
    appendixDTermI sc F FUp = 0 := by
  rw [appendixDTermI_def]
  let v : Fin d → ℝ := fun b ↦ ∑ d' : Fin d, ∑ e : Fin d, F d' e * sc.f d' e b
  have hsum :
      (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
        F d' e * sc.f d' e b * F c p * sc.f c p a * FUp b a) =
      ∑ a : Fin d, ∑ b : Fin d, v b * v a * FUp b a := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [v]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum]
  have hneg :
      (∑ a : Fin d, ∑ b : Fin d, v b * v a * FUp b a) =
      -(∑ a : Fin d, ∑ b : Fin d, v b * v a * FUp b a) := by
    nth_rw 1 [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hFUp_skew a b]
    ring
  linarith

/-- Appendix D, Eq. (D.9) second line (line 1036): $(\mathrm{IV}) = 0$ because
$f^{ab}_e \mathcal{F}_{bc} f^{cp}_d \mathcal{F}_{pa}$ is symmetric in $(d, e)$ while
$\mathcal{F}^{de}$ is skew-symmetric in $(d, e)$. -/
theorem appendixDTermIV_eq_zero (sc : LieStructureConstants d)
    (F FUp : Matrix (Fin d) (Fin d) ℝ)
    (hF_skew : ∀ a b : Fin d, F a b = -F b a)
    (hFUp_skew : ∀ a b : Fin d, FUp a b = -FUp b a) :
    appendixDTermIV sc F FUp = 0 := by
  rw [appendixDTermIV_def]
  have hneg :
      (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
        sc.f a b e * FUp d' e * F b c * sc.f c p d' * F p a) =
      -(∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
        sc.f a b e * FUp d' e * F b c * sc.f c p d' * F p a) := by
    change
      (∑ p : Fin d, ∑ c : Fin d, ∑ e : Fin d, ∑ d' : Fin d, ∑ b : Fin d, ∑ a : Fin d,
        sc.f p c d' * FUp e d' * F c b * sc.f b a e * F a p) = _
    simp_rw [← Finset.sum_neg_distrib]
    rw [sum_comm_56_appD, sum_comm_45_appD, sum_comm_34_appD, sum_comm_23_appD, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sum_comm_45_appD, sum_comm_34_appD, sum_comm_23_appD, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [sum_comm_34_appD, sum_comm_23_appD, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [sum_comm_23_appD, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hFUp_skew e d', hF_skew c b, hF_skew a p, sc.skew p c d', sc.skew b a e]
    ring
  linarith

/-- Appendix D, Eq. (D.10) (lines 1040–1042): $(\mathrm{II}) + (\mathrm{III}) + (\mathrm{V}) = 0$
by the Jacobi identity (1.11). -/
theorem appendixDTermII_add_III_add_V_eq_zero (sc : LieStructureConstants d)
    (F FUp : Matrix (Fin d) (Fin d) ℝ)
    (hF_skew : ∀ a b : Fin d, F a b = -F b a) :
    appendixDTermII sc F FUp + appendixDTermIII sc F FUp + appendixDTermV sc F FUp = 0 := by
  have hIII :
      appendixDTermIII sc F FUp =
        (1 / 2 : ℝ) *
          ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
            F d' e * sc.f e p b * F c p * sc.f b d' a * FUp c a := by
    rw [appendixDTermIII_def]
    congr 1
    change
      (∑ d' : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ a : Fin d, ∑ e : Fin d, ∑ p : Fin d,
        sc.f d' b a * FUp c a * F d' e * sc.f e p b * F p c) = _
    rw [sum_comm_34_appD, sum_comm_23_appD, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sc.skew d' b a, hF_skew p c]
    ring
  have hV :
      appendixDTermV sc F FUp =
        (1 / 2 : ℝ) *
          ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
            F d' e * sc.f p d' b * F c p * sc.f b e a * FUp c a := by
    rw [appendixDTermV_def]
    congr 1
    change
      (∑ b : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ a : Fin d, ∑ p : Fin d, ∑ d' : Fin d,
        sc.f b e a * FUp c a * F c p * sc.f p d' b * F d' e) = _
    rw [sum_comm_34_appD, sum_comm_23_appD, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [sum_comm_34_appD, sum_comm_23_appD, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hIII, hV, appendixDTermII_def]
  have hcomb :
      (1 / 2 : ℝ) *
        (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
          F d' e * sc.f d' e b * F c p * sc.f b p a * FUp c a) +
      (1 / 2 : ℝ) *
        (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
          F d' e * sc.f e p b * F c p * sc.f b d' a * FUp c a) +
      (1 / 2 : ℝ) *
        (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
          F d' e * sc.f p d' b * F c p * sc.f b e a * FUp c a) =
      -(1 / 2 : ℝ) *
        ∑ a : Fin d, ∑ d' : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ p : Fin d,
          FUp c a * F d' e * F c p *
            (∑ b : Fin d,
              (sc.f p b a * sc.f d' e b + sc.f d' b a * sc.f e p b +
                sc.f e b a * sc.f p d' b)) := by
    rw [← mul_add, ← mul_add, neg_mul, ← mul_neg]
    congr 1
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [sc.skew b p a, sc.skew b d' a, sc.skew b e a]
    ring
  rw [hcomb]
  simp [sc.jacobi]

/-- Appendix D (lines 1021–1042): $\mathcal{Q} = (\mathrm{I}) + (\mathrm{II}) +
(\mathrm{III}) + (\mathrm{IV}) + (\mathrm{V}) = 0$. -/
theorem appendixDQ_eq_zero (sc : LieStructureConstants d)
    (F FUp : Matrix (Fin d) (Fin d) ℝ)
    (hF_skew : ∀ a b : Fin d, F a b = -F b a)
    (hFUp_skew : ∀ a b : Fin d, FUp a b = -FUp b a) :
    appendixDQ sc F FUp = 0 := by
  rw [appendixDQ_def, appendixDTermI_eq_zero sc F FUp hFUp_skew,
    appendixDTermIV_eq_zero sc F FUp hF_skew hFUp_skew]
  have h := appendixDTermII_add_III_add_V_eq_zero sc F FUp hF_skew
  linarith

private lemma covDeriv_triple_sum_mul (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d)
    (g₁ g₂ : Fin d → Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (c : Fin d → Fin d → Fin d → ℝ)
    (hg₁ : ∀ b d' e, DifferentiableAt ℝ (g₁ b d' e) x)
    (hg₂ : ∀ b d' e, DifferentiableAt ℝ (g₂ b d' e) x) :
    covDeriv sc γ ρ A a
      (fun y ↦ ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        g₁ b d' e y * c b d' e * g₂ b d' e y) x =
    ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
      (covDeriv sc γ ρ A a (g₁ b d' e) x * c b d' e * g₂ b d' e x +
        g₁ b d' e x * c b d' e * covDeriv sc γ ρ A a (g₂ b d' e) x) := by
  rw [covDeriv_sum Finset.univ sc γ ρ A a]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [covDeriv_sum Finset.univ sc γ ρ A a]
    · refine Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [covDeriv_sum Finset.univ sc γ ρ A a]
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hrew :
            (fun y ↦ g₁ b d' e y * c b d' e * g₂ b d' e y) =
            fun y ↦ c b d' e * (g₁ b d' e y * g₂ b d' e y) := by
          ext y; ring
        rw [hrew, covDeriv_const_mul,
          covDeriv_mul sc γ ρ A a (hg₁ b d' e) (hg₂ b d' e)]
        ring
      · intro e _
        exact ((hg₁ b d' e).fun_mul (differentiableAt_const _)).fun_mul (hg₂ b d' e)
    · intro d' _
      refine DifferentiableAt.fun_sum fun e _ ↦ ?_
      exact ((hg₁ b d' e).fun_mul (differentiableAt_const _)).fun_mul (hg₂ b d' e)
  · intro b _
    refine DifferentiableAt.fun_sum fun d' _ ↦ DifferentiableAt.fun_sum fun e _ ↦ ?_
    exact ((hg₁ b d' e).fun_mul (differentiableAt_const _)).fun_mul (hg₂ b d' e)

private lemma covDeriv_covEOM_eq_half_f_F_covEOM_of_identities (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ a b : Fin d, η a b = η b a)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hBianchi : ∀ a b c : Fin d,
      covariantBianchiTerm sc γ ρ A x a b c +
        covariantBianchiTerm sc γ ρ A x b c a +
        covariantBianchiTerm sc γ ρ A x c a b = 0)
    (hComm : ∀ a b : Fin d,
      covDerivCommutator sc γ ρ A a b (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x =
        liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b)
          (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x +
          (∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x a d' * sc.f d' e b *
              covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) -
          (∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x b d' * sc.f d' e a *
              covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x))
    (hF_diff : ∀ a b : Fin d, DifferentiableAt ℝ (fun y ↦ covFieldStrength sc γ ρ A y a b) x)
    (hFUp_diff : ∀ a b : Fin d, DifferentiableAt ℝ (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x)
    (hDFUp_diff : ∀ c a : Fin d,
      DifferentiableAt ℝ
        (covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a)) x) :
    (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ covEOM sc η γ ρ A y a) x) =
      (1 / 2 : ℝ) *
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          sc.f a b c * covFieldStrength sc γ ρ A x a b * covEOM sc η γ ρ A x c := by
  have hStep1 :
      (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ covEOM sc η γ ρ A y a) x) =
      (∑ a : Fin d, ∑ c : Fin d,
        covDeriv sc γ ρ A a
          (covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a)) x) +
      (1 / 2 : ℝ) *
        (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y d' e) x *
            sc.f d' e b * covFieldStrengthUp sc η γ ρ A x a b) +
      (1 / 2 : ℝ) *
        (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x d' e * sc.f d' e b *
            covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) -
      (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y d' e) x *
          sc.f a e b * covFieldStrengthUp sc η γ ρ A x d' b) -
      (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        covFieldStrength sc γ ρ A x d' e * sc.f a e b *
          covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y d' b) x) := by
    have hEach :
        ∀ a : Fin d,
          covDeriv sc γ ρ A a (fun y ↦ covEOM sc η γ ρ A y a) x =
          (∑ c : Fin d,
            covDeriv sc γ ρ A a
              (covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a)) x) +
          ((1 / 2 : ℝ) *
            (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
              covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y d' e) x *
                sc.f d' e b * covFieldStrengthUp sc η γ ρ A x a b) +
          (1 / 2 : ℝ) *
            (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x d' e * sc.f d' e b *
                covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x)) -
          ((∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
            covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y d' e) x *
              sc.f a e b * covFieldStrengthUp sc η γ ρ A x d' b) +
          (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x d' e * sc.f a e b *
              covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y d' b) x)) := by
      intro a
      have hrew_E :
          (fun y ↦ covEOM sc η γ ρ A y a) =
            fun y ↦ (∑ c : Fin d,
                covDeriv sc γ ρ A c (fun z ↦ covFieldStrengthUp sc η γ ρ A z c a) y) +
              (1 / 2 : ℝ) *
                (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
                  covFieldStrength sc γ ρ A y d' e * sc.f d' e b *
                    covFieldStrengthUp sc η γ ρ A y a b) -
              (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
                covFieldStrength sc γ ρ A y d' e * sc.f a e b *
                  covFieldStrengthUp sc η γ ρ A y d' b) := by
        ext y; exact covEOM_def sc η γ ρ A y a
      rw [hrew_E]
      have hd1 :
          DifferentiableAt ℝ
            (fun y ↦ ∑ c : Fin d,
              covDeriv sc γ ρ A c (fun z ↦ covFieldStrengthUp sc η γ ρ A z c a) y) x :=
        DifferentiableAt.fun_sum fun c _ ↦ hDFUp_diff c a
      have hd2 :
          DifferentiableAt ℝ
            (fun y ↦ (1 / 2 : ℝ) *
              ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
                covFieldStrength sc γ ρ A y d' e * sc.f d' e b *
                  covFieldStrengthUp sc η γ ρ A y a b) x := by
        refine (differentiableAt_const (1 / 2 : ℝ)).fun_mul
          (DifferentiableAt.fun_sum fun b _ ↦ DifferentiableAt.fun_sum fun d' _ ↦
            DifferentiableAt.fun_sum fun e _ ↦ ?_)
        exact ((hF_diff d' e).fun_mul (differentiableAt_const _)).fun_mul (hFUp_diff a b)
      have hd3 :
          DifferentiableAt ℝ
            (fun y ↦ ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A y d' e * sc.f a e b *
                covFieldStrengthUp sc η γ ρ A y d' b) x := by
        refine DifferentiableAt.fun_sum fun b _ ↦ DifferentiableAt.fun_sum fun d' _ ↦
          DifferentiableAt.fun_sum fun e _ ↦ ?_
        exact ((hF_diff d' e).fun_mul (differentiableAt_const _)).fun_mul (hFUp_diff d' b)
      rw [covDeriv_sub sc γ ρ A a (hd1.fun_add hd2) hd3,
        covDeriv_add sc γ ρ A a hd1 hd2,
        covDeriv_sum Finset.univ sc γ ρ A a _ x (fun c _ ↦ hDFUp_diff c a),
        covDeriv_const_mul,
        covDeriv_triple_sum_mul sc γ ρ A x a
          (fun _ d' e y ↦ covFieldStrength sc γ ρ A y d' e)
          (fun b _ _ y ↦ covFieldStrengthUp sc η γ ρ A y a b)
          (fun b d' e ↦ sc.f d' e b)
          (fun _ d' e ↦ hF_diff d' e) (fun b _ _ ↦ hFUp_diff a b),
        covDeriv_triple_sum_mul sc γ ρ A x a
          (fun _ d' e y ↦ covFieldStrength sc γ ρ A y d' e)
          (fun b d' _ y ↦ covFieldStrengthUp sc η γ ρ A y d' b)
          (fun b _ e ↦ sc.f a e b)
          (fun _ d' e ↦ hF_diff d' e) (fun b d' _ ↦ hFUp_diff d' b)]
      simp_rw [Finset.sum_add_distrib, mul_add]
    simp_rw [hEach, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hCommHalf :
      (∑ a : Fin d, ∑ c : Fin d,
        covDeriv sc γ ρ A a
          (covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a)) x) =
      (1 / 2 : ℝ) *
        (∑ a : Fin d, ∑ c : Fin d,
          covDerivCommutator sc γ ρ A a c
            (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a) x) := by
    have h := covDeriv_naturalEOM_eq_neg_half_commutator sc η γ ρ A x (fun a b ↦ hDFUp_diff b a)
    have hsum :
        (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ naturalEOM sc η γ ρ A y a) x) =
          ∑ a : Fin d, ∑ c : Fin d,
            covDeriv sc γ ρ A a
              (covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a)) x := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hrew_N :
          (fun y ↦ naturalEOM sc η γ ρ A y a) =
            fun y ↦ ∑ c : Fin d,
              covDeriv sc γ ρ A c (fun z ↦ covFieldStrengthUp sc η γ ρ A z c a) y := by
        ext y; exact naturalEOM_def sc η γ ρ A y a
      rw [hrew_N]
      exact covDeriv_sum Finset.univ sc γ ρ A a _ x (fun c _ ↦ hDFUp_diff c a)
    have hskew :
        (∑ a : Fin d, ∑ c : Fin d,
          covDerivCommutator sc γ ρ A a c
            (fun y ↦ covFieldStrengthUp sc η γ ρ A y a c) x) =
        -(∑ a : Fin d, ∑ c : Fin d,
          covDerivCommutator sc γ ρ A a c
            (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a) x) := by
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [covDerivCommutator_def, covDerivCommutator_def]
      have hfun :
          (fun y ↦ covFieldStrengthUp sc η γ ρ A y a c) =
            fun y ↦ (-1 : ℝ) * covFieldStrengthUp sc η γ ρ A y c a := by
        ext y; rw [covFieldStrengthUp_skew]; ring
      have hDa :
          covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y a c) =
            fun y ↦ (-1 : ℝ) *
              covDeriv sc γ ρ A a (fun z ↦ covFieldStrengthUp sc η γ ρ A z c a) y := by
        ext y; rw [hfun, covDeriv_const_mul]
      have hDc :
          covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y a c) =
            fun y ↦ (-1 : ℝ) *
              covDeriv sc γ ρ A c (fun z ↦ covFieldStrengthUp sc η γ ρ A z c a) y := by
        ext y; rw [hfun, covDeriv_const_mul]
      rw [hDa, hDc, covDeriv_const_mul, covDeriv_const_mul]
      ring
    linarith
  have hD2 := appendixD_commutator_identity sc η hη γ ρ A x hF_diff hComm
  have hStep2 :
      (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ covEOM sc η γ ρ A y a) x) =
      (1 / 2 : ℝ) *
        (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y d' e) x *
            sc.f d' e b * covFieldStrengthUp sc η γ ρ A x a b) +
      (1 / 2 : ℝ) *
        (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x d' e * sc.f d' e b *
            covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) -
      (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y d' e) x *
          sc.f a e b * covFieldStrengthUp sc η γ ρ A x d' b) := by
    linarith
  have hD4 :
      -(∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y d' e) x *
            sc.f a e b * covFieldStrengthUp sc η γ ρ A x d' b) =
      (1 / 2 : ℝ) *
        ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          sc.f a b e * covFieldStrengthUp sc η γ ρ A x d' e *
            (covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y b d') x +
              covDeriv sc γ ρ A b (fun y ↦ covFieldStrength sc γ ρ A y d' a) x) := by
    have hrel1 :
        -(∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
            covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y d' e) x *
              sc.f a e b * covFieldStrengthUp sc η γ ρ A x d' b) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          sc.f a b e * covFieldStrengthUp sc η γ ρ A x d' e *
            covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y b d') x := by
      change
        -(∑ a : Fin d, ∑ e : Fin d, ∑ d' : Fin d, ∑ b : Fin d,
            covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y d' b) x *
              sc.f a b e * covFieldStrengthUp sc η γ ρ A x d' e) = _
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sum_comm_23_appD, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      have hfun :
          (fun y ↦ covFieldStrength sc γ ρ A y d' b) =
            fun y ↦ (-1 : ℝ) * covFieldStrength sc γ ρ A y b d' := by
        ext y; rw [covFieldStrength_skew]; ring
      rw [hfun, covDeriv_const_mul]
      ring
    have hrel2 :
        (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          sc.f a b e * covFieldStrengthUp sc η γ ρ A x d' e *
            covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y b d') x) =
        (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          sc.f a b e * covFieldStrengthUp sc η γ ρ A x d' e *
            covDeriv sc γ ρ A b (fun y ↦ covFieldStrength sc γ ρ A y d' a) x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      have hfun :
          (fun y ↦ covFieldStrength sc γ ρ A y a d') =
            fun y ↦ (-1 : ℝ) * covFieldStrength sc γ ρ A y d' a := by
        ext y; rw [covFieldStrength_skew]; ring
      rw [hfun, covDeriv_const_mul, sc.skew b a e]
      ring
    simp_rw [mul_add, Finset.sum_add_distrib]
    linarith
  have hD5 :
      (1 / 2 : ℝ) *
        (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y d' e) x *
            sc.f d' e b * covFieldStrengthUp sc η γ ρ A x a b) =
      (1 / 2 : ℝ) *
        (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          sc.f a b e * covFieldStrengthUp sc η γ ρ A x d' e *
            covDeriv sc γ ρ A d' (fun y ↦ covFieldStrength sc γ ρ A y a b) x) := by
    congr 1
    change
      (∑ d' : Fin d, ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d,
        covDeriv sc γ ρ A d' (fun y ↦ covFieldStrength sc γ ρ A y a b) x *
          sc.f a b e * covFieldStrengthUp sc η γ ρ A x d' e) = _
    rw [sum_comm_23_appD, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sum_comm_23_appD, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  have hBianchi_sub :
      ∀ a b d' : Fin d,
        covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y b d') x +
          covDeriv sc γ ρ A b (fun y ↦ covFieldStrength sc γ ρ A y d' a) x +
          covDeriv sc γ ρ A d' (fun y ↦ covFieldStrength sc γ ρ A y a b) x =
        (∑ c : Fin d, ∑ p : Fin d,
          covFieldStrength sc γ ρ A x a c * sc.f c p b * covFieldStrength sc γ ρ A x p d') +
        (∑ c : Fin d, ∑ p : Fin d,
          covFieldStrength sc γ ρ A x b c * sc.f c p d' * covFieldStrength sc γ ρ A x p a) +
        (∑ c : Fin d, ∑ p : Fin d,
          covFieldStrength sc γ ρ A x d' c * sc.f c p a * covFieldStrength sc γ ρ A x p b) := by
    intro a b d'
    have hB := hBianchi a b d'
    rw [covariantBianchiTerm_def, covariantBianchiTerm_def, covariantBianchiTerm_def] at hB
    linarith
  have hEC_sub :
      ∀ b : Fin d,
        (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) =
        covEOM sc η γ ρ A x b -
          (1 / 2 : ℝ) *
            (∑ a : Fin d, ∑ c : Fin d, ∑ p : Fin d,
              covFieldStrength sc γ ρ A x c p * sc.f c p a *
                covFieldStrengthUp sc η γ ρ A x b a) +
          (∑ a : Fin d, ∑ c : Fin d, ∑ p : Fin d,
            covFieldStrength sc γ ρ A x c p * sc.f b p a *
              covFieldStrengthUp sc η γ ρ A x c a) := by
    intro b
    rw [covEOM_def]
    linarith
  let F : Matrix (Fin d) (Fin d) ℝ := Matrix.of (covFieldStrength sc γ ρ A x)
  let FUp : Matrix (Fin d) (Fin d) ℝ := Matrix.of (covFieldStrengthUp sc η γ ρ A x)
  have hF_skew : ∀ a b : Fin d, F a b = -F b a := covFieldStrength_skew sc γ ρ A x
  have hFUp_skew : ∀ a b : Fin d, FUp a b = -FUp b a := covFieldStrengthUp_skew sc η γ ρ A x
  have hQ_zero : appendixDQ sc F FUp = 0 := appendixDQ_eq_zero sc F FUp hF_skew hFUp_skew
  have hStep4 :
      (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ covEOM sc η γ ρ A y a) x) =
      (1 / 2 : ℝ) *
        (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          sc.f a b c * covFieldStrength sc γ ρ A x a b * covEOM sc η γ ρ A x c) +
      appendixDQ sc F FUp := by
    have hmid :
        (1 / 2 : ℝ) *
          (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x d' e * sc.f d' e b *
              covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) =
        (1 / 2 : ℝ) *
          (∑ d' : Fin d, ∑ e : Fin d, ∑ b : Fin d,
            sc.f d' e b * covFieldStrength sc γ ρ A x d' e * covEOM sc η γ ρ A x b) +
        appendixDTermI sc F FUp + appendixDTermII sc F FUp := by
      have hfactor :
          (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x d' e * sc.f d' e b *
              covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) =
          ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x d' e * sc.f d' e b *
              (∑ a : Fin d,
                covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ by rw [Finset.mul_sum]
      rw [hfactor]
      simp_rw [hEC_sub, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hre1 :
          (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x d' e * sc.f d' e b * covEOM sc η γ ρ A x b) =
          (∑ d' : Fin d, ∑ e : Fin d, ∑ b : Fin d,
            sc.f d' e b * covFieldStrength sc γ ρ A x d' e * covEOM sc η γ ρ A x b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      have hre2 :
          -(1 / 2 : ℝ) *
            (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x d' e * sc.f d' e b *
                ((1 / 2 : ℝ) *
                  ∑ a : Fin d, ∑ c : Fin d, ∑ p : Fin d,
                    covFieldStrength sc γ ρ A x c p * sc.f c p a *
                      covFieldStrengthUp sc η γ ρ A x b a)) =
          appendixDTermI sc F FUp := by
        rw [appendixDTermI_def]
        dsimp only [F, FUp]
        simp only [Matrix.of_apply]
        simp_rw [Finset.mul_sum]
        rw [sum_comm_34_appD, sum_comm_23_appD, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
      have hre3 :
          (1 / 2 : ℝ) *
            (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x d' e * sc.f d' e b *
                (∑ a : Fin d, ∑ c : Fin d, ∑ p : Fin d,
                  covFieldStrength sc γ ρ A x c p * sc.f b p a *
                    covFieldStrengthUp sc η γ ρ A x c a)) =
          appendixDTermII sc F FUp := by
        rw [appendixDTermII_def]
        dsimp only [F, FUp]
        simp only [Matrix.of_apply]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [sum_comm_34_appD, sum_comm_23_appD, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
      linarith
    have hcyc :
        (1 / 2 : ℝ) *
          (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
            sc.f a b e * covFieldStrengthUp sc η γ ρ A x d' e *
              covDeriv sc γ ρ A d' (fun y ↦ covFieldStrength sc γ ρ A y a b) x) +
        (1 / 2 : ℝ) *
          (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
            sc.f a b e * covFieldStrengthUp sc η γ ρ A x d' e *
              (covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y b d') x +
                covDeriv sc γ ρ A b (fun y ↦ covFieldStrength sc γ ρ A y d' a) x)) =
        appendixDTermIII sc F FUp + appendixDTermIV sc F FUp + appendixDTermV sc F FUp := by
      have hcomb :
          (1 / 2 : ℝ) *
            (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
              sc.f a b e * covFieldStrengthUp sc η γ ρ A x d' e *
                covDeriv sc γ ρ A d' (fun y ↦ covFieldStrength sc γ ρ A y a b) x) +
          (1 / 2 : ℝ) *
            (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
              sc.f a b e * covFieldStrengthUp sc η γ ρ A x d' e *
                (covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y b d') x +
                  covDeriv sc γ ρ A b (fun y ↦ covFieldStrength sc γ ρ A y d' a) x)) =
          (1 / 2 : ℝ) *
            (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
              sc.f a b e * covFieldStrengthUp sc η γ ρ A x d' e *
                (covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y b d') x +
                  covDeriv sc γ ρ A b (fun y ↦ covFieldStrength sc γ ρ A y d' a) x +
                  covDeriv sc γ ρ A d' (fun y ↦ covFieldStrength sc γ ρ A y a b) x)) := by
        rw [← mul_add]
        congr 1
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
      rw [hcomb]
      simp_rw [hBianchi_sub]
      rw [appendixDTermIII_def, appendixDTermIV_def, appendixDTermV_def]
      dsimp only [F, FUp]
      simp only [Matrix.of_apply]
      rw [← mul_add, ← mul_add]
      congr 1
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    rw [appendixDQ_def]
    linarith
  rw [hStep4, hQ_zero, add_zero]

/-- Proposition 2.4 (Eq. (2.34), line 505, proved in Appendix D
lines 975–1043): unconditionally for any $(\gamma, \rho, \rho^{-1})$ solving the
master equations on $U \ni A(x)$ with $\mathcal{B}_b{}^{de}(A(x)) = f^{de}_b$, the covariant
equations of motion (2.33) satisfy the covariant Noether identity
$\mathcal{D}_a \mathcal{E}_C^a = \frac{1}{2} f^{ab}_c \mathcal{F}_{ab} \mathcal{E}_C^c$ for all
non-commutativity of Lie-algebraic type. -/
theorem covDeriv_covEOM_eq_half_f_F_covEOM (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ a b : Fin d, η a b = η b a)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ U)
    (hM : MasterEquationsOn sc U γ ρ)
    (hB : ∀ b d' e : Fin d, bianchiTensorB ρ ρInv (A x) b d' e = sc.f d' e b)
    (h_inv : ρInv (A x) * ρ (A x) = 1)
    (hγ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 3 (fun y ↦ A y i) x) :
    (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ covEOM sc η γ ρ A y a) x) =
      (1 / 2 : ℝ) *
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          sc.f a b c * covFieldStrength sc γ ρ A x a b * covEOM sc η γ ρ A x c := by
  have hγ_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x) :=
    fun r s ↦ (hγ r s).differentiableAt (by simp)
  have hρ_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x) :=
    fun r s ↦ (hρ r s).differentiableAt (by simp)
  have hA_c2 : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x :=
    fun i ↦ (hA i).of_le (by norm_num)
  have hBianchi :
      ∀ a b c : Fin d,
        covariantBianchiTerm sc γ ρ A x a b c +
          covariantBianchiTerm sc γ ρ A x b c a +
          covariantBianchiTerm sc γ ρ A x c a b = 0 :=
    fun a b c ↦ covariantDeformedBianchiIdentityAt_of_masterEquations sc γ ρ ρInv A x hAx
      hM.first hM.second h_inv hB hγ_diff hρ_diff hA_c2 a b c
  have hComm :
      ∀ a b : Fin d,
        covDerivCommutator sc γ ρ A a b (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x =
          liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b)
            (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x +
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x a d' * sc.f d' e b *
                covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) -
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x b d' * sc.f d' e a *
                covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) := by
    intro a b
    have hFUp_c2 : ContDiffAt ℝ 2 (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x :=
      contDiffAt_covFieldStrengthUp sc η γ ρ A x 2 hγ hρ
        (fun i ↦ by simpa [show (2 : WithTop ℕ∞) + 1 = 3 from by norm_num] using hA i) a b
    exact covDerivCommutatorIdentityAt_of_masterEquations sc γ ρ ρInv A
      (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x hAx hM.first hM.second h_inv hB
      hγ_diff hρ_diff hA_c2 hFUp_c2 a b
  have hF_diff : ∀ a b : Fin d, DifferentiableAt ℝ (fun y ↦ covFieldStrength sc γ ρ A y a b) x :=
    fun a b ↦ differentiableAt_covFieldStrength sc γ ρ A x hγ_diff hρ_diff hA_c2 a b
  have hFUp_diff :
      ∀ a b : Fin d, DifferentiableAt ℝ (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x :=
    fun a b ↦ differentiableAt_covFieldStrengthUp sc η γ ρ A x hγ_diff hρ_diff hA_c2 a b
  have hDFUp_diff :
      ∀ c a : Fin d,
        DifferentiableAt ℝ
          (covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a)) x :=
    fun c a ↦ differentiableAt_covDeriv_covFieldStrengthUp sc η γ ρ A x hγ hρ hA c a
  exact covDeriv_covEOM_eq_half_f_F_covEOM_of_identities sc η hη γ ρ A x hBianchi hComm
    hF_diff hFUp_diff hDFUp_diff

/-- Unconditional Proposition 2.4 (Eq. (2.34)) for the
universal Poisson gauge model on `universalDomain sc`. -/
theorem covDeriv_covEOM_eq_half_f_F_covEOM_universal (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ a b : Fin d, η a b = η b a)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ universalDomain sc)
    (hA : ∀ i : Fin d, ContDiffAt ℝ 3 (fun y ↦ A y i) x) :
    (∑ a : Fin d,
        covDeriv sc (universalGamma sc) (universalRho sc) A a
          (fun y ↦ covEOM sc η (universalGamma sc) (universalRho sc) A y a) x) =
      (1 / 2 : ℝ) *
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          sc.f a b c *
            covFieldStrength sc (universalGamma sc) (universalRho sc) A x a b *
            covEOM sc η (universalGamma sc) (universalRho sc) A x c :=
  covDeriv_covEOM_eq_half_f_F_covEOM sc η hη (universalGamma sc) (universalRho sc)
    (universalRhoInv sc (universalGamma sc)) A x hAx
    ((masterEquationsOn_iff sc (universalDomain sc)
        (universalGamma sc) (universalRho sc)).mpr
      ⟨firstMasterEquationOn_universal sc, secondMasterEquationOn_universal sc⟩)
    (universal_bianchiTensorB_eq_structureConstants sc hAx)
    (universalRhoInv_mul_universalRho sc hAx)
    (fun r s ↦ contDiffAt_universalGamma sc hAx 2 r s)
    (fun r s ↦ contDiffAt_universalRho sc (A x) 2 r s)
    hA

private lemma tendsto_finset_sum_d {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (F : Filter ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) F (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Section 2.2.2, Eq. (2.35) (lines 515–520): contracting the covariant equations of motion
(2.33) with $\mathcal{D}_a$ in Proposition 2.4 (Eq.
(2.34)), rescaling $f^{ab}_c = \lambda \hat{f}^{ab}_c$, dividing by
$\frac{1}{2}\lambda$, and taking the commutative limit $\lambda \to 0$ yields the constraint
$\hat{f}^{ab}_c F_{ab} \partial_d F^{dc} = 0$. -/
theorem covEOM_classical_limit_constraint (sc_hat : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ a b : Fin d, η a b = η b a)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (A₀ : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : ∀ lam ≠ (0 : ℝ), A lam x ∈ U)
    (hM : ∀ lam ≠ (0 : ℝ), MasterEquationsOn (sc_hat.smul lam) U (γ lam) (ρ lam))
    (hB : ∀ lam ≠ (0 : ℝ), ∀ b d' e : Fin d,
      bianchiTensorB (ρ lam) (ρInv lam) (A lam x) b d' e = (sc_hat.smul lam).f d' e b)
    (h_inv : ∀ lam ≠ (0 : ℝ), ρInv lam (A lam x) * ρ lam (A lam x) = 1)
    (hγ : ∀ lam ≠ (0 : ℝ), ∀ r s : Fin d,
      ContDiffAt ℝ 2 (fun A' ↦ γ lam A' r s) (A lam x))
    (hρ : ∀ lam ≠ (0 : ℝ), ∀ r s : Fin d,
      ContDiffAt ℝ 2 (fun A' ↦ ρ lam A' r s) (A lam x))
    (hA : ∀ lam ≠ (0 : ℝ), ∀ i : Fin d, ContDiffAt ℝ 3 (fun y ↦ A lam y i) x)
    (h_onShell : ∀ lam ≠ (0 : ℝ),
      (∑ a : Fin d, covDeriv (sc_hat.smul lam) (γ lam) (ρ lam) (A lam) a
        (fun y ↦ covEOM (sc_hat.smul lam) η (γ lam) (ρ lam) (A lam) y a) x) = 0)
    (hlim_F : ∀ a b : Fin d,
      Filter.Tendsto
        (fun lam ↦ covFieldStrength (sc_hat.smul lam) (γ lam) (ρ lam) (A lam) x a b)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (classicalFieldStrength A₀ x a b)))
    (hlim_E : ∀ c : Fin d,
      Filter.Tendsto
        (fun lam ↦ covEOM (sc_hat.smul lam) η (γ lam) (ρ lam) (A lam) x c)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (maxwellEOM η A₀ x c))) :
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      sc_hat.f a b c * classicalFieldStrength A₀ x a b * maxwellEOM η A₀ x c = 0 := by
  let S : ℝ → ℝ := fun lam ↦
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      sc_hat.f a b c *
        covFieldStrength (sc_hat.smul lam) (γ lam) (ρ lam) (A lam) x a b *
        covEOM (sc_hat.smul lam) η (γ lam) (ρ lam) (A lam) x c
  have hS_zero : ∀ lam ≠ (0 : ℝ), S lam = 0 := by
    intro lam hlam
    have hprop := covDeriv_covEOM_eq_half_f_F_covEOM (sc_hat.smul lam) η hη
      (γ lam) (ρ lam) (ρInv lam) (A lam) x (hAx lam hlam) (hM lam hlam) (hB lam hlam)
      (h_inv lam hlam) (hγ lam hlam) (hρ lam hlam) (hA lam hlam)
    rw [h_onShell lam hlam] at hprop
    have hfactor :
        ((1 / 2 : ℝ) *
          ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            (sc_hat.smul lam).f a b c *
              covFieldStrength (sc_hat.smul lam) (γ lam) (ρ lam) (A lam) x a b *
              covEOM (sc_hat.smul lam) η (γ lam) (ρ lam) (A lam) x c) =
        ((1 / 2 : ℝ) * lam) * S lam := by
      dsimp only [S]
      simp only [LieStructureConstants.smul_f]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    have hprod : ((1 / 2 : ℝ) * lam) * S lam = 0 := by
      rw [← hfactor]
      exact hprop.symm
    have hhalf_lam : (1 / 2 : ℝ) * lam ≠ 0 :=
      mul_ne_zero (by norm_num) hlam
    exact (mul_eq_zero.mp hprod).resolve_left hhalf_lam
  have hS_lim :
      Filter.Tendsto S (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          sc_hat.f a b c * classicalFieldStrength A₀ x a b * maxwellEOM η A₀ x c)) := by
    dsimp only [S]
    refine tendsto_finset_sum_d Finset.univ _ _ _ fun a _ ↦ ?_
    refine tendsto_finset_sum_d Finset.univ _ _ _ fun b _ ↦ ?_
    refine tendsto_finset_sum_d Finset.univ _ _ _ fun c _ ↦ ?_
    exact ((hlim_F a b).const_mul (sc_hat.f a b c)).mul (hlim_E c)
  have hS_zero_lim : Filter.Tendsto S (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (hS_zero lam hlam).symm
  exact tendsto_nhds_unique hS_lim hS_zero_lim

/-- Section 2.2.2, Eq. (2.35) (lines 518–520): the classical-limit constraint
$\hat{f}^{ab}_c F_{ab} \partial_d F^{dc} = 0$ is automatically satisfied by every solution of
the classical Maxwell equations $\partial_d F^{dc} = 0$. -/
theorem covEOM_classical_limit_constraint_of_maxwell (sc_hat : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hMaxwell : ∀ c : Fin d, maxwellEOM η A x c = 0) :
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      sc_hat.f a b c * classicalFieldStrength A x a b * maxwellEOM η A x c = 0 := by
  simp [hMaxwell]

end AppendixDAndProposition4

end Papers.arxiv_2304_04857
