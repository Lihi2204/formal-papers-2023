module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "A simple approach to
   nonlinear nonholonomic systems with several examples", arXiv:2305.17136 (v1),
   https://arxiv.org/abs/2305.17136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Nonlinear
public import Papers.arxiv_2305_17136.AmbientMechanics
public import Papers.arxiv_2305_17136.VirtualDisplacements
public import Papers.arxiv_2305_17136.KineticProjection
public import Papers.arxiv_2305_17136.VoronecEquations
public import Papers.arxiv_2305_17136.SpecialForms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Čaplygin's Equations and Decoupling from Dependent Coordinates

Formalizes the Čaplygin specialization in Section 3.2
of Talamucci's paper `arXiv:2305.17136v1`, including the generalized-force independence assumption
`\mathcal{F}_i(q₁, ..., q_m, \dot{q}₁, ..., \dot{q}_n)` and the disentanglement / invariance
theorems showing `\label{capligineq}` depends solely on the independent coordinates
`(q₁, ..., q_m)`.

## Main declarations

- `Papers.arxiv_2305_17136.caplyginLHS_eq`: pointwise reduction of `voronecLHS` to Čaplygin's
  left-hand side.
- `Papers.arxiv_2305_17136.caplyginVelLift`,
  `Papers.arxiv_2305_17136.caplyginRestrictedKE`,
  `Papers.arxiv_2305_17136.caplyginReducedLHS`,
  `Papers.arxiv_2305_17136.caplyginReducedRHS`: reduced Čaplygin operators depending only on
  the independent coordinates `(q₁, ..., q_m)`.
- `Papers.arxiv_2305_17136.caplyginReducedLHS_eq`,
  `Papers.arxiv_2305_17136.caplyginEquations_of_newton`,
  `Papers.arxiv_2305_17136.caplyginEquations_invariant_natAdd`: full Čaplygin equations and
  decoupling / invariance from `(q_{m+1}, ..., q_n)`.

## Source correspondence

`nonolesempi.tex`, Section 3.2 (lines 1392–1416).
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics
open scoped Topology

section CaplyginEquations

variable {D m κ : ℕ}

/-- Reduction of `voronecLHS` to Caplygin's LHS. -/
theorem caplyginLHS_eq
    (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ} (r : Fin m)
    (hαMat : ∀ ν : Fin κ, ∀ j : Fin m,
      DifferentiableAt ℝ (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ αMat ν j p.1 p.2) (q t, t))
    (hα_t : ∀ ν : Fin κ, deriv (fun s ↦ αMat ν r (q t) s) t = 0)
    (hα_indep : ∀ ν : Fin κ, ∀ j : Fin m, ∀ q' : Fin (m + κ) → ℝ,
      projFirst m κ q' = projFirst m κ (q t) → αMat ν j q' t = αMat ν j (q t) t)
    (hT_indep : ∀ q' : Fin (m + κ) → ℝ, ∀ v : Fin (m + κ) → ℝ,
      projFirst m κ q' = projFirst m κ (q t) → T q' v t = T (q t) v t)
    (hq : DifferentiableAt ℝ q t)
    (hconstr : ∀ μ : Fin κ,
      explicitConstraint (explicitLinearAlpha αMat (fun _ _ _ ↦ 0)) μ (q t) (deriv q t) t = 0) :
    let α := explicitLinearAlpha αMat (fun _ _ _ ↦ 0)
    voronecLHS T α r q t =
      deriv (fun s ↦
        partialDeriv r (fun w ↦ restrictedFn T α (q s) w s) (projFirst m κ (deriv q s))) t -
        partialDeriv (Fin.castAdd κ r)
          (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) -
        ∑ ν : Fin κ, ∑ j : Fin m,
          (partialDeriv (Fin.castAdd κ j) (fun q' ↦ αMat ν r q' t) (q t) -
            partialDeriv (Fin.castAdd κ r) (fun q' ↦ αMat ν j q' t) (q t)) *
            deriv q t (Fin.castAdd κ j) * velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t := by
  intro α
  have hTstar_nat : ∀ ν : Fin κ,
      partialDeriv (Fin.natAdd m ν)
        (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) = 0 := by
    refine posPartial_restrictedFn_caplygin_natAdd T α (q t) (projFirst m κ (deriv q t)) t
      hT_indep fun μ q' hq' ↦ ?_
    simp only [α, explicitLinearAlpha_apply, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hα_indep μ j q' hq']
  have hcoeff : ∀ ν : Fin κ,
      voronecCoeff α ν r q t =
        ∑ j : Fin m,
          (partialDeriv (Fin.castAdd κ j) (fun q' ↦ αMat ν r q' t) (q t) -
            partialDeriv (Fin.castAdd κ r) (fun q' ↦ αMat ν j q' t) (q t)) *
            deriv q t (Fin.castAdd κ j) := fun ν ↦ by
    have hc := voronecCoeff_explicitLinearAlpha_eq αMat (fun _ _ _ ↦ 0) ν r (hαMat ν r)
      (fun j ↦ DifferentiableAt.comp (f := fun q' : Fin (m + κ) → ℝ ↦ (q', t)) (q t)
        (hαMat ν j) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) t).differentiableAt)
      (differentiableAt_const (0 : ℝ)) hq hconstr
    simp only [hα_t ν, add_zero, partialDeriv_const, sub_zero, zero_mul, mul_zero,
      Finset.sum_const_zero] at hc
    rw [hc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [linearVoronecCoeff_caplygin αMat ν r j (q t) t
      fun q' hq' ↦ ⟨hα_indep ν r q' hq', hα_indep ν j q' hq'⟩]
  rw [voronecLHS_apply]
  simp only [hTstar_nat, zero_mul, Finset.sum_const_zero, sub_zero, hcoeff, Finset.sum_mul]

/-- Reduced velocity lift `(v₁, ..., v_m) ↦ (v₁, ..., v_m, ∑_j α_{ν,j}(q_m) v_j)` for a
Čaplygin system. -/
def caplyginVelLift (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    (q_m v_m : Fin m → ℝ) : Fin (m + κ) → ℝ :=
  Fin.addCases v_m fun ν ↦ ∑ j : Fin m, αMat_m ν j q_m * v_m j

theorem caplyginVelLift_def (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    (q_m v_m : Fin m → ℝ) :
    caplyginVelLift αMat_m q_m v_m =
      Fin.addCases v_m fun ν ↦ ∑ j : Fin m, αMat_m ν j q_m * v_m j := by rfl

@[simp] theorem caplyginVelLift_castAdd (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    (q_m v_m : Fin m → ℝ) (r : Fin m) :
    caplyginVelLift αMat_m q_m v_m (Fin.castAdd κ r) = v_m r :=
  Fin.addCases_left r

@[simp] theorem caplyginVelLift_natAdd (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    (q_m v_m : Fin m → ℝ) (ν : Fin κ) :
    caplyginVelLift αMat_m q_m v_m (Fin.natAdd m ν) =
      ∑ j : Fin m, αMat_m ν j q_m * v_m j :=
  Fin.addCases_right ν

/-- Reduced Čaplygin restricted kinetic energy `T^*(q₁, ..., q_m, \dot{q}₁, ..., \dot{q}_m)`,
depending solely on the independent coordinates and velocities. -/
def caplyginRestrictedKE (T_m : (Fin m → ℝ) → (Fin (m + κ) → ℝ) → ℝ)
    (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    (q_m v_m : Fin m → ℝ) : ℝ :=
  T_m q_m (caplyginVelLift αMat_m q_m v_m)

theorem caplyginRestrictedKE_def (T_m : (Fin m → ℝ) → (Fin (m + κ) → ℝ) → ℝ)
    (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    (q_m v_m : Fin m → ℝ) :
    caplyginRestrictedKE T_m αMat_m q_m v_m =
      T_m q_m (caplyginVelLift αMat_m q_m v_m) := by rfl

@[simp] theorem caplyginRestrictedKE_apply (T_m : (Fin m → ℝ) → (Fin (m + κ) → ℝ) → ℝ)
    (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    (q_m v_m : Fin m → ℝ) :
    caplyginRestrictedKE T_m αMat_m q_m v_m =
      T_m q_m (caplyginVelLift αMat_m q_m v_m) := by rfl

/-- Reduced Čaplygin left-hand side expressed solely in terms of the
independent coordinate trajectory `q_m : ℝ → Fin m → ℝ`, completely disentangled from the
dependent coordinates `q_{m+1}, ..., q_n`. -/
noncomputable def caplyginReducedLHS (T_m : (Fin m → ℝ) → (Fin (m + κ) → ℝ) → ℝ)
    (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    (q_m : ℝ → Fin m → ℝ) (t : ℝ) (r : Fin m) : ℝ :=
  deriv (fun s ↦ partialDeriv r (fun w ↦ caplyginRestrictedKE T_m αMat_m (q_m s) w)
    (deriv q_m s)) t -
    partialDeriv r (fun w_m ↦ caplyginRestrictedKE T_m αMat_m w_m (deriv q_m t)) (q_m t) -
    ∑ ν : Fin κ, ∑ j : Fin m,
      (partialDeriv j (fun w_m ↦ αMat_m ν r w_m) (q_m t) -
        partialDeriv r (fun w_m ↦ αMat_m ν j w_m) (q_m t)) *
        deriv q_m t j *
        partialDeriv (Fin.natAdd m ν) (T_m (q_m t))
          (caplyginVelLift αMat_m (q_m t) (deriv q_m t))

theorem caplyginReducedLHS_apply (T_m : (Fin m → ℝ) → (Fin (m + κ) → ℝ) → ℝ)
    (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    (q_m : ℝ → Fin m → ℝ) (t : ℝ) (r : Fin m) :
    caplyginReducedLHS T_m αMat_m q_m t r =
      deriv (fun s ↦ partialDeriv r (fun w ↦ caplyginRestrictedKE T_m αMat_m (q_m s) w)
        (deriv q_m s)) t -
        partialDeriv r (fun w_m ↦ caplyginRestrictedKE T_m αMat_m w_m (deriv q_m t)) (q_m t) -
        ∑ ν : Fin κ, ∑ j : Fin m,
          (partialDeriv j (fun w_m ↦ αMat_m ν r w_m) (q_m t) -
            partialDeriv r (fun w_m ↦ αMat_m ν j w_m) (q_m t)) *
            deriv q_m t j *
            partialDeriv (Fin.natAdd m ν) (T_m (q_m t))
              (caplyginVelLift αMat_m (q_m t) (deriv q_m t)) := by rfl

/-- Reduced Čaplygin right-hand side for generalized forces
`\mathcal{F}_i(q₁, ..., q_m, \dot{q}₁, ..., \dot{q}_n)` evaluated along the constrained velocity
lift `caplyginVelLift αMat_m q_m v_m`. -/
def caplyginReducedRHS (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    (calF : Fin (m + κ) → (Fin m → ℝ) → (Fin (m + κ) → ℝ) → ℝ)
    (q_m v_m : Fin m → ℝ) (r : Fin m) : ℝ :=
  calF (Fin.castAdd κ r) q_m (caplyginVelLift αMat_m q_m v_m) +
    ∑ j : Fin κ, αMat_m j r q_m * calF (Fin.natAdd m j) q_m (caplyginVelLift αMat_m q_m v_m)

theorem caplyginReducedRHS_apply (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    (calF : Fin (m + κ) → (Fin m → ℝ) → (Fin (m + κ) → ℝ) → ℝ)
    (q_m v_m : Fin m → ℝ) (r : Fin m) :
    caplyginReducedRHS αMat_m calF q_m v_m r =
      calF (Fin.castAdd κ r) q_m (caplyginVelLift αMat_m q_m v_m) +
        ∑ j : Fin κ, αMat_m j r q_m *
          calF (Fin.natAdd m j) q_m (caplyginVelLift αMat_m q_m v_m) := by rfl

private lemma fin_add_cases {m κ : ℕ} (i : Fin (m + κ)) :
    (∃ r : Fin m, i = Fin.castAdd κ r) ∨ (∃ ν : Fin κ, i = Fin.natAdd m ν) := by
  by_cases hi : i.val < m
  · exact Or.inl ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val - m, by have := i.isLt; omega⟩, Fin.ext (by simp; omega)⟩

private lemma differentiableAt_addCases_left {m κ : ℕ} (z : Fin κ → ℝ) (w₀ : Fin m → ℝ) :
    DifferentiableAt ℝ (fun w : Fin m → ℝ ↦ (Fin.addCases w z : Fin (m + κ) → ℝ)) w₀ := by
  refine differentiableAt_pi.mpr fun i ↦ ?_
  rcases fin_add_cases i with ⟨r, rfl⟩ | ⟨ν, rfl⟩
  · simp only [Fin.addCases_left]
    exact differentiableAt_pi.mp differentiableAt_id r
  · simp only [Fin.addCases_right]
    exact differentiableAt_const _

private lemma projFirst_addCases_right {m κ : ℕ} (w : Fin m → ℝ) (z : Fin κ → ℝ) :
    projFirst m κ (Fin.addCases w z) = w := by
  ext r; simp [projFirst_apply]

private lemma addCases_projFirst_projLast {m κ : ℕ} (q : Fin (m + κ) → ℝ) :
    Fin.addCases (projFirst m κ q) (projLast m κ q) = q := by
  ext i
  rcases fin_add_cases i with ⟨r, rfl⟩ | ⟨ν, rfl⟩ <;> simp [projFirst_apply, projLast_apply]

private lemma deriv_projFirst_eq {q : ℝ → Fin (m + κ) → ℝ} {s : ℝ}
    (hqs : DifferentiableAt ℝ q s) :
    deriv (fun τ ↦ projFirst m κ (q τ)) s = projFirst m κ (deriv q s) := by
  have hpi : DifferentiableAt ℝ (fun τ ↦ projFirst m κ (q τ)) s :=
    differentiableAt_pi.mpr fun r ↦ by
      simpa [projFirst_apply] using differentiableAt_pi.mp hqs (Fin.castAdd κ r)
  ext r
  rw [← deriv_coord_apply hpi r]
  simpa [projFirst_apply] using deriv_coord_apply hqs (Fin.castAdd κ r)

private lemma contDiffAt_explicitLinearAlpha_zero
    {αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ}
    {ν : Fin κ} {q : Fin (m + κ) → ℝ} {v_m : Fin m → ℝ} {t : ℝ}
    (hαMat : ∀ j : Fin m, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ αMat ν j p.1 p.2) (q, t)) :
    ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦
        explicitLinearAlpha αMat (fun _ _ _ ↦ 0) ν p.1 p.2.1 p.2.2) (q, v_m, t) := by
  have hqt : ContDiff ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ (p.1, p.2.2)) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hex : (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦
      explicitLinearAlpha αMat (fun _ _ _ ↦ 0) ν p.1 p.2.1 p.2.2) =
      fun p ↦ ∑ j : Fin m, αMat ν j p.1 p.2.2 * p.2.1 j := by
    ext p; simp [explicitLinearAlpha_apply]
  rw [hex]
  refine ContDiffAt.sum fun j _ ↦ ?_
  have hα' : ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ αMat ν j p.1 p.2.2) (q, v_m, t) :=
    ContDiffAt.comp (f := fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ (p.1, p.2.2))
      (q, v_m, t) (hαMat j) hqt.contDiffAt
  exact hα'.mul
    (((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j).comp
      (contDiff_fst.comp contDiff_snd)).contDiffAt)

/-- Decoupling of Čaplygin's LHS: under `\label{chaplin}`, `voronecLHS` agrees identically with
`caplyginReducedLHS`, which involves only the independent coordinate trajectory
`q_m = projFirst q`. -/
theorem caplyginReducedLHS_eq
    (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (T_m : (Fin m → ℝ) → (Fin (m + κ) → ℝ) → ℝ)
    (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ} (r : Fin m)
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 3 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hαMat : ∀ ν : Fin κ, ∀ j : Fin m,
      ContDiffAt ℝ 2 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ αMat ν j p.1 p.2) (q t, t))
    (hα_chaplin : ∀ ν : Fin κ, ∀ j : Fin m, ∀ q' : Fin (m + κ) → ℝ, ∀ s : ℝ,
      αMat ν j q' s = αMat_m ν j (projFirst m κ q'))
    (hT_chaplin : ∀ q' : Fin (m + κ) → ℝ, ∀ v : Fin (m + κ) → ℝ, ∀ s : ℝ,
      lagrangianKineticEnergy mMass X q' v s = T_m (projFirst m κ q') v)
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hconstr : ∀ ν : Fin κ,
      explicitConstraint (explicitLinearAlpha αMat (fun _ _ _ ↦ 0)) ν (q t) (deriv q t) t = 0) :
    let T := lagrangianKineticEnergy mMass X
    let α := explicitLinearAlpha αMat (fun _ _ _ ↦ 0)
    voronecLHS T α r q t =
      caplyginReducedLHS T_m αMat_m (fun s ↦ projFirst m κ (q s)) t r := by
  intro T α
  let q_m : ℝ → Fin m → ℝ := fun s ↦ projFirst m κ (q s)
  have hα_t : ∀ ν : Fin κ, deriv (fun s ↦ αMat ν r (q t) s) t = 0 := fun ν ↦ by
    simp only [hα_chaplin, deriv_const]
  have hα_indep : ∀ ν : Fin κ, ∀ j : Fin m, ∀ q' : Fin (m + κ) → ℝ,
      projFirst m κ q' = projFirst m κ (q t) → αMat ν j q' t = αMat ν j (q t) t :=
    fun ν j q' hq' ↦ by simp only [hα_chaplin, hq']
  have hT_indep : ∀ q' : Fin (m + κ) → ℝ, ∀ v : Fin (m + κ) → ℝ,
      projFirst m κ q' = projFirst m κ (q t) → T q' v t = T (q t) v t :=
    fun q' v hq' ↦ by simp only [T, hT_chaplin, hq']
  have hcap := caplyginLHS_eq T αMat r (fun ν j ↦ (hαMat ν j).differentiableAt (by norm_num))
    hα_t hα_indep hT_indep hq.self_of_nhds hconstr
  dsimp only at hcap
  rw [hcap, caplyginReducedLHS_apply]
  have hqm_deriv : ∀ s, DifferentiableAt ℝ q s → deriv q_m s = projFirst m κ (deriv q s) :=
    fun s hqs ↦ deriv_projFirst_eq hqs
  have hlift_fn : ∀ q' : Fin (m + κ) → ℝ, ∀ w : Fin m → ℝ, ∀ s : ℝ,
      restrictedFn T α q' w s = caplyginRestrictedKE T_m αMat_m (projFirst m κ q') w := by
    intro q' w s
    dsimp only [T]
    rw [restrictedFn_apply, hT_chaplin, caplyginRestrictedKE_apply]
    congr 1; ext i
    rcases fin_add_cases i with ⟨j, rfl⟩ | ⟨ν, rfl⟩
    · simp
    · simp only [Fin.addCases_right, α, explicitLinearAlpha_apply, add_zero,
        caplyginVelLift_natAdd]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hα_chaplin]
  have hev_deriv : deriv (fun s ↦ partialDeriv r (fun w ↦ restrictedFn T α (q s) w s)
      (projFirst m κ (deriv q s))) t =
      deriv (fun s ↦ partialDeriv r (fun w ↦ caplyginRestrictedKE T_m αMat_m (q_m s) w)
        (deriv q_m s)) t := by
    refine Filter.EventuallyEq.deriv_eq (hq.mono fun s hqs ↦ ?_)
    simp only [hqm_deriv s hqs, q_m]
    congr 1; ext w; exact hlift_fn (q s) w s
  have hdq_eq : deriv q t = caplyginVelLift αMat_m (q_m t) (deriv q_m t) := by
    ext i
    rcases fin_add_cases i with ⟨j, rfl⟩ | ⟨ν, rfl⟩
    · rw [caplyginVelLift_castAdd, hqm_deriv t hq.self_of_nhds, projFirst_apply]
    · have hν := sub_eq_zero.mp (explicitConstraint_apply α ν (q t) (deriv q t) t ▸ hconstr ν)
      rw [hν, caplyginVelLift_natAdd, hqm_deriv t hq.self_of_nhds]
      simp only [α, explicitLinearAlpha_apply, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hα_chaplin]
  have hT2 := contDiffAt_lagrangianKineticEnergy mMass X hX
  have hTstar_diff : DifferentiableAt ℝ (fun q' ↦ restrictedFn T α q'
      (projFirst m κ (deriv q t)) t) (q t) := by
    have hα_c2 : ∀ ν : Fin κ, ContDiffAt ℝ 2
        (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
        (q t, projFirst m κ (deriv q t), t) :=
      fun ν ↦ contDiffAt_explicitLinearAlpha_zero (hαMat ν)
    have hαq : ∀ ν : Fin κ, DifferentiableAt ℝ (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t)
        (q t) := fun ν ↦ by
      have ha := (hα_c2 ν).differentiableAt (by norm_num)
      have hc : DifferentiableAt ℝ
          (fun q' : Fin (m + κ) → ℝ ↦ (q', (projFirst m κ (deriv q t), t))) (q t) :=
        differentiableAt_id.prodMk (differentiableAt_const _)
      exact ha.comp (q t) hc
    have hmap : DifferentiableAt ℝ (fun q' : Fin (m + κ) → ℝ ↦
        (q', (Fin.addCases (projFirst m κ (deriv q t))
          (fun ν ↦ α ν q' (projFirst m κ (deriv q t)) t) : Fin (m + κ) → ℝ), t)) (q t) := by
      refine differentiableAt_id.prodMk ((differentiableAt_pi.mpr fun i ↦ ?_).prodMk
        (differentiableAt_const _))
      rcases fin_add_cases i with ⟨j, rfl⟩ | ⟨ν, rfl⟩
      · simp only [Fin.addCases_left]; exact differentiableAt_const _
      · simp only [Fin.addCases_right]; exact hαq ν
    have heq_map : (q t, (Fin.addCases (projFirst m κ (deriv q t))
        (fun ν ↦ α ν (q t) (projFirst m κ (deriv q t)) t) : Fin (m + κ) → ℝ), t) =
        (q t, deriv q t, t) := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      conv_rhs => rw [hdq_eq]
      ext i
      rcases fin_add_cases i with ⟨j, rfl⟩ | ⟨ν, rfl⟩
      · simp [hqm_deriv t hq.self_of_nhds]
      · simp only [Fin.addCases_right, caplyginVelLift_natAdd, hqm_deriv t hq.self_of_nhds,
          α, explicitLinearAlpha_apply, add_zero]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hα_chaplin]
    have hT2_at : DifferentiableAt ℝ
        (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) × ℝ ↦
          lagrangianKineticEnergy mMass X p.1 p.2.1 p.2.2)
        (q t, (Fin.addCases (projFirst m κ (deriv q t))
          (fun ν ↦ α ν (q t) (projFirst m κ (deriv q t)) t) : Fin (m + κ) → ℝ), t) := by
      rw [heq_map]; exact hT2.differentiableAt (by norm_num)
    have hTdiff := hT2_at.comp (q t) hmap
    have hfn : (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) =
        (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) × ℝ ↦
          lagrangianKineticEnergy mMass X p.1 p.2.1 p.2.2) ∘
          fun q' : Fin (m + κ) → ℝ ↦
            (q', (Fin.addCases (projFirst m κ (deriv q t))
              (fun ν ↦ α ν q' (projFirst m κ (deriv q t)) t) : Fin (m + κ) → ℝ), t) := by
      ext q'; simp [T, restrictedFn_apply]
    rw [hfn]; exact hTdiff
  have hTstar_m_diff : DifferentiableAt ℝ
      (fun w_m ↦ caplyginRestrictedKE T_m αMat_m w_m (deriv q_m t)) (q_m t) := by
    have heq : (fun w_m ↦ caplyginRestrictedKE T_m αMat_m w_m (deriv q_m t)) =
        fun w_m ↦ restrictedFn T α (Fin.addCases w_m (projLast m κ (q t)))
          (projFirst m κ (deriv q t)) t := by
      ext w_m; rw [hlift_fn, projFirst_addCases_right, hqm_deriv t hq.self_of_nhds]
    rw [heq]
    have hTstar_at : DifferentiableAt ℝ
        (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t)
        (Fin.addCases (q_m t) (projLast m κ (q t))) := by
      rwa [addCases_projFirst_projLast (q t)]
    exact hTstar_at.comp (q_m t) (differentiableAt_addCases_left (projLast m κ (q t)) (q_m t))
  have hpd_Tstar : partialDeriv (Fin.castAdd κ r) (fun q' ↦ restrictedFn T α q'
      (projFirst m κ (deriv q t)) t) (q t) =
      partialDeriv r (fun w_m ↦ caplyginRestrictedKE T_m αMat_m w_m (deriv q_m t)) (q_m t) := by
    have hfn : (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) =
        fun q' ↦ caplyginRestrictedKE T_m αMat_m (projFirst m κ q') (deriv q_m t) := by
      ext q'; rw [hlift_fn, hqm_deriv t hq.self_of_nhds]
    rw [hfn]
    exact partialDeriv_projFirst_castAdd
      (fun w_m ↦ caplyginRestrictedKE T_m αMat_m w_m (deriv q_m t)) (q t) hTstar_m_diff r
  have hα_m_diff : ∀ ν : Fin κ, ∀ j : Fin m,
      DifferentiableAt ℝ (fun w_m ↦ αMat_m ν j w_m) (q_m t) := fun ν j ↦ by
    have heq : (fun w_m ↦ αMat_m ν j w_m) =
        fun w_m ↦ αMat ν j (Fin.addCases w_m (projLast m κ (q t))) t := by
      ext w_m; rw [hα_chaplin, projFirst_addCases_right]
    rw [heq]
    have ha : DifferentiableAt ℝ
        ((fun p : (Fin (m + κ) → ℝ) × ℝ ↦ αMat ν j p.1 p.2) ∘ fun q' ↦ (q', t)) (q t) :=
      ((hαMat ν j).differentiableAt (by norm_num)).comp (q t)
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) t).differentiableAt
    have ha' : DifferentiableAt ℝ (fun q' ↦ αMat ν j q' t)
        (Fin.addCases (q_m t) (projLast m κ (q t))) := by
      rwa [addCases_projFirst_projLast (q t)]
    exact ha'.comp (q_m t) (differentiableAt_addCases_left (projLast m κ (q t)) (q_m t))
  have hpd_α : ∀ ν : Fin κ, ∀ j i : Fin m,
      partialDeriv (Fin.castAdd κ i) (fun q' ↦ αMat ν j q' t) (q t) =
        partialDeriv i (fun w_m ↦ αMat_m ν j w_m) (q_m t) := fun ν j i ↦ by
    have hfn : (fun q' ↦ αMat ν j q' t) = fun q' ↦ αMat_m ν j (projFirst m κ q') :=
      funext fun q' ↦ hα_chaplin ν j q' t
    rw [hfn]
    exact partialDeriv_projFirst_castAdd (fun w_m ↦ αMat_m ν j w_m) (q t) (hα_m_diff ν j) i
  have hvp : ∀ ν : Fin κ, velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t =
      partialDeriv (Fin.natAdd m ν) (T_m (q_m t)) (caplyginVelLift αMat_m (q_m t) (deriv q_m t)) :=
    fun ν ↦ by
      rw [velPartial_apply, hdq_eq]
      congr 1; ext v'; exact hT_chaplin (q t) v' t
  rw [hev_deriv, hpd_Tstar]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hpd_α ν r j, hpd_α ν j r, hvp ν]
  have hd_j : deriv (fun s ↦ projFirst m κ (q s)) t j = deriv q t (Fin.castAdd κ j) := by
    change deriv q_m t j = _
    rw [hqm_deriv t hq.self_of_nhds, projFirst_apply]
  rw [hd_j]

/-- **Caplygin's equations**: under `\label{chaplin}`
(stationarity and independence of `αMat`, `T`, and generalized forces `\mathcal{F}_i` from the
dependent coordinates `q_{m+1}, ..., q_n`), proves both the pointwise Čaplygin equation and the
completely decoupled `(q₁, ..., q_m)` system `caplyginReducedLHS = caplyginReducedRHS`
(`nonolesempi.tex:1415`). -/
theorem caplyginEquations_of_newton
    (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (T_m : (Fin m → ℝ) → (Fin (m + κ) → ℝ) → ℝ)
    (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    (calF : Fin (m + κ) → (Fin m → ℝ) → (Fin (m + κ) → ℝ) → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F Φ : ℝ → Fin D → ℝ) (t : ℝ) (r : Fin m)
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 3 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hαMat : ∀ ν : Fin κ, ∀ j : Fin m,
      ContDiffAt ℝ 2 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ αMat ν j p.1 p.2) (q t, t))
    (hα_chaplin : ∀ ν : Fin κ, ∀ j : Fin m, ∀ q' : Fin (m + κ) → ℝ, ∀ s : ℝ,
      αMat ν j q' s = αMat_m ν j (projFirst m κ q'))
    (hT_chaplin : ∀ q' : Fin (m + κ) → ℝ, ∀ v : Fin (m + κ) → ℝ, ∀ s : ℝ,
      lagrangianKineticEnergy mMass X q' v s = T_m (projFirst m κ q') v)
    (hF_chaplin : ∀ i : Fin (m + κ),
      generalizedForce (F t) X (q t) t i = calF i (projFirst m κ (q t)) (deriv q t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ,
      explicitConstraint (explicitLinearAlpha αMat (fun _ _ _ ↦ 0)) ν (q s) (deriv q s) s = 0)
    (hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t)
    (hideal : ∀ w : Fin m → ℝ, dotProduct (Φ t) (lncVirtualDisp X αMat (q t) t w) = 0) :
    let T := lagrangianKineticEnergy mMass X
    let α := explicitLinearAlpha αMat (fun _ _ _ ↦ 0)
    (deriv (fun s ↦
      partialDeriv r (fun w ↦ restrictedFn T α (q s) w s) (projFirst m κ (deriv q s))) t -
      partialDeriv (Fin.castAdd κ r)
        (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) -
      ∑ ν : Fin κ, ∑ j : Fin m,
        (partialDeriv (Fin.castAdd κ j) (fun q' ↦ αMat ν r q' t) (q t) -
          partialDeriv (Fin.castAdd κ r) (fun q' ↦ αMat ν j q' t) (q t)) *
          deriv q t (Fin.castAdd κ j) * velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t =
      generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
        ∑ j : Fin κ, αMat j r (q t) t * generalizedForce (F t) X (q t) t (Fin.natAdd m j)) ∧
    caplyginReducedLHS T_m αMat_m (fun s ↦ projFirst m κ (q s)) t r =
      caplyginReducedRHS αMat_m calF (projFirst m κ (q t))
        (deriv (fun s ↦ projFirst m κ (q s)) t) r := by
  intro T α
  have hα_t : ∀ ν : Fin κ, deriv (fun s ↦ αMat ν r (q t) s) t = 0 := fun ν ↦ by
    simp only [hα_chaplin, deriv_const]
  have hα_indep : ∀ ν : Fin κ, ∀ j : Fin m, ∀ q' : Fin (m + κ) → ℝ,
      projFirst m κ q' = projFirst m κ (q t) → αMat ν j q' t = αMat ν j (q t) t :=
    fun ν j q' hq' ↦ by simp only [hα_chaplin, hq']
  have hT_indep : ∀ q' : Fin (m + κ) → ℝ, ∀ v : Fin (m + κ) → ℝ,
      projFirst m κ q' = projFirst m κ (q t) → T q' v t = T (q t) v t :=
    fun q' v hq' ↦ by simp only [T, hT_chaplin, hq']
  have hα_c2 : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t) :=
    fun ν ↦ contDiffAt_explicitLinearAlpha_zero (hαMat ν)
  have hideal_nnc : ∀ w : Fin m → ℝ,
      dotProduct (Φ t) (nncVirtualDisp X α (q t) (projFirst m κ (deriv q t)) t w) = 0 :=
    fun w ↦ by rw [nncVirtualDisp_explicitLinearAlpha]; exact hideal w
  have hv := voronecEquations_of_newton mMass X α q F Φ t hX hα_c2 hq hdq hconstr hnewton
    hideal_nnc r
  have hcap := caplyginLHS_eq T αMat r (fun ν j ↦ (hαMat ν j).differentiableAt (by norm_num))
    hα_t hα_indep hT_indep hq.self_of_nhds hconstr.self_of_nhds
  have hvel : ∀ j : Fin κ,
      partialDeriv r (fun w ↦ α j (q t) w t) (projFirst m κ (deriv q t)) = αMat j r (q t) t :=
    fun j ↦ partialDeriv_vel_explicitLinearAlpha αMat (fun _ _ _ ↦ 0) j r (q t)
      (projFirst m κ (deriv q t)) t
  simp only [hvel] at hv
  have hpt : deriv (fun s ↦ partialDeriv r (fun w ↦ restrictedFn T α (q s) w s)
      (projFirst m κ (deriv q s))) t -
      partialDeriv (Fin.castAdd κ r)
        (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) -
      ∑ ν : Fin κ, ∑ j : Fin m,
        (partialDeriv (Fin.castAdd κ j) (fun q' ↦ αMat ν r q' t) (q t) -
          partialDeriv (Fin.castAdd κ r) (fun q' ↦ αMat ν j q' t) (q t)) *
          deriv q t (Fin.castAdd κ j) * velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t =
      generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
        ∑ j : Fin κ, αMat j r (q t) t * generalizedForce (F t) X (q t) t (Fin.natAdd m j) := by
    rw [← hcap]; exact hv
  refine ⟨hpt, ?_⟩
  have hlhs := caplyginReducedLHS_eq mMass X αMat T_m αMat_m r hX hαMat hα_chaplin hT_chaplin
    hq hconstr.self_of_nhds
  rw [← hlhs, hv, caplyginReducedRHS_apply]
  have hqm_deriv : deriv (fun s ↦ projFirst m κ (q s)) t = projFirst m κ (deriv q t) :=
    deriv_projFirst_eq hq.self_of_nhds
  have hdq_eq : deriv q t = caplyginVelLift αMat_m (projFirst m κ (q t))
      (deriv (fun s ↦ projFirst m κ (q s)) t) := by
    ext i
    rcases fin_add_cases i with ⟨j, rfl⟩ | ⟨ν, rfl⟩
    · simp [hqm_deriv, projFirst_apply]
    · have hν := sub_eq_zero.mp (explicitConstraint_apply α ν (q t) (deriv q t) t ▸
        hconstr.self_of_nhds ν)
      rw [hν, caplyginVelLift_natAdd, hqm_deriv]
      simp only [α, explicitLinearAlpha_apply, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hα_chaplin]
  rw [hF_chaplin (Fin.castAdd κ r), ← hdq_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hα_chaplin, hF_chaplin (Fin.natAdd m j)]

/-- Invariance / disentanglement of Čaplygin's equations (`nonolesempi.tex:1415`): any two
trajectories sharing the independent coordinates `(q₁, ..., q_m)` on a neighborhood of `t` yield
identical left- and right-hand sides in `\label{capligineq}`, completely independent of the
dependent coordinates `(q_{m+1}, ..., q_n)`. -/
theorem caplyginEquations_invariant_natAdd
    (T_m : (Fin m → ℝ) → (Fin (m + κ) → ℝ) → ℝ)
    (αMat_m : Fin κ → Fin m → (Fin m → ℝ) → ℝ)
    (calF : Fin (m + κ) → (Fin m → ℝ) → (Fin (m + κ) → ℝ) → ℝ)
    (q₁ q₂ : ℝ → Fin (m + κ) → ℝ) (t : ℝ) (r : Fin m)
    (hq_eq : ∀ᶠ s in 𝓝 t, projFirst m κ (q₁ s) = projFirst m κ (q₂ s)) :
    caplyginReducedLHS T_m αMat_m (fun s ↦ projFirst m κ (q₁ s)) t r =
      caplyginReducedLHS T_m αMat_m (fun s ↦ projFirst m κ (q₂ s)) t r ∧
    caplyginReducedRHS αMat_m calF (projFirst m κ (q₁ t))
      (deriv (fun s ↦ projFirst m κ (q₁ s)) t) r =
      caplyginReducedRHS αMat_m calF (projFirst m κ (q₂ t))
        (deriv (fun s ↦ projFirst m κ (q₂ s)) t) r := by
  have hev : (fun s ↦ projFirst m κ (q₁ s)) =ᶠ[𝓝 t] fun s ↦ projFirst m κ (q₂ s) := hq_eq
  have hq0 : projFirst m κ (q₁ t) = projFirst m κ (q₂ t) := hev.self_of_nhds
  have hd0 : deriv (fun s ↦ projFirst m κ (q₁ s)) t =
      deriv (fun s ↦ projFirst m κ (q₂ s)) t :=
    hev.deriv_eq
  have hev_deriv : (fun s ↦ partialDeriv r (fun w ↦ caplyginRestrictedKE T_m αMat_m
      (projFirst m κ (q₁ s)) w) (deriv (fun τ ↦ projFirst m κ (q₁ τ)) s)) =ᶠ[𝓝 t]
      fun s ↦ partialDeriv r (fun w ↦ caplyginRestrictedKE T_m αMat_m
        (projFirst m κ (q₂ s)) w) (deriv (fun τ ↦ projFirst m κ (q₂ τ)) s) := by
    refine (eventually_eventually_nhds.mpr hq_eq).and hq_eq |>.mono fun s ⟨hs_d, hs_q⟩ ↦ ?_
    have hs_eq : (fun τ ↦ projFirst m κ (q₁ τ)) =ᶠ[𝓝 s] fun τ ↦ projFirst m κ (q₂ τ) := hs_d
    dsimp only
    rw [hs_q, hs_eq.deriv_eq]
  refine ⟨?_, by rw [hq0, hd0]⟩
  simp only [caplyginReducedLHS_apply, hev_deriv.deriv_eq, hq0, hd0]

end CaplyginEquations

end Papers.arxiv_2305_17136
