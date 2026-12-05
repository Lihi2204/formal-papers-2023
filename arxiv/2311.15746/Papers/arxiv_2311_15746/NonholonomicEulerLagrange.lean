module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15746.NonholonomicMechanics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Generalized Euler--Lagrange Equations and Hamel Correction

Coordinate-based formalization of the restricted Lagrangian $L_{\mathcal{D}}$, generalized
Euler--Lagrange equations, Hamel curvature correction, and repaired equivalences under
$\partial L / \partial \dot{q}^{m+j} = 0$.

## Main declarations

- `restrictedLagrangian`, `hasFDerivAt_distVelocity`, `partialDeriv_restrictedLagrangian`,
  `IsGeneralizedEulerLagrangeOn`, `IsRestrictedEulerLagrangeOn`,
  `hasDerivAt_momentumForm_frameVector_of_lagrangeDalembert`,
  `isLagrangeDalembertSolvedOn_iff_hamelEulerLagrange`,
  `isLagrangeDalembertSolvedOn_iff_eqEulerLagrange`,
  `isLagrangeDalembertSolvedOn_iff_eqRestrictedEulerLagrange`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`,
Section `\label{SecToHamilton}`):
- `\eqref{EqEulerLagrange}`: `IsGeneralizedEulerLagrangeOn`, `IsRestrictedEulerLagrangeOn`,
  repaired in `isLagrangeDalembertSolvedOn_iff_eqEulerLagrange` and
  `isLagrangeDalembertSolvedOn_iff_hamelEulerLagrange`.

## Formalization Notes

In `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 2), the
generalized Euler--Lagrange equivalence (`\eqref{EqEulerLagrange}`) omits the hypothesis that $L$
is independent of the dependent velocities $\dot{q}^{m+j}$
(i.e. $\partial L / \partial \dot{q}^{m+j} = 0$). Differentiating $P\langle X_i \rangle$ along
a trajectory introduces the Hamel curvature term involving
$\partial L / \partial \dot{q}^{m+j}$ and derivatives of $f^j_i$. The equivalence holds once
$\forall x\, v\, t\, j,\; \partial L / \partial \dot{q}^{m+j} = 0$ is included
(`isLagrangeDalembertSolvedOn_iff_eqEulerLagrange`,
`isLagrangeDalembertSolvedOn_iff_eqRestrictedEulerLagrange`), and a Hamel correction holds
unconditionally (`isLagrangeDalembertSolvedOn_iff_hamelEulerLagrange`).
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

namespace Nonholonomic

open scoped Matrix Topology

/-! ### Generalized Euler--Lagrange equations and Hamel repair -/

section GeneralizedEulerLagrange

/-- Restriction of `L` to $\mathcal{D}$:
$L_{\mathcal{D}}(q, v_{\mathcal{D}}, t) = L(q, \sum_{i=1}^m v_{\mathcal{D}}^i X_i(q), t)$. -/
def restrictedLagrangian {m k : ℕ} (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : Fin (m + k) → ℝ) (vD : Fin m → ℝ)
    (t : ℝ) : ℝ := L q (distVelocity f q vD) t

theorem restrictedLagrangian_def {m k : ℕ} (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : Fin (m + k) → ℝ) (vD : Fin m → ℝ)
    (t : ℝ) : restrictedLagrangian L f q vD t = L q (distVelocity f q vD) t := rfl

@[simp, grind =] theorem restrictedLagrangian_apply {m k : ℕ}
    (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : Fin (m + k) → ℝ) (vD : Fin m → ℝ)
    (t : ℝ) : restrictedLagrangian L f q vD t = L q (distVelocity f q vD) t := rfl

/-- Fréchet derivative of `distVelocity f q` with respect to independent velocity components. -/
theorem hasFDerivAt_distVelocity {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : Fin (m + k) → ℝ) (vD : Fin m → ℝ) :
    HasFDerivAt (distVelocity f q)
      (∑ i : Fin m, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (frameVector f i q)) vD := by
  let T : (Fin m → ℝ) →L[ℝ] Fin (m + k) → ℝ :=
    ∑ i : Fin m, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (frameVector f i q)
  have hT : distVelocity f q = T := funext fun w ↦ by
    simp [T, distVelocity_def, sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [hT]; exact T.hasFDerivAt

/-- Chain rule for velocity derivatives of `restrictedLagrangian`:
$\frac{\partial L_{\mathcal{D}}}{\partial v_{\mathcal{D}}^i} = P\langle X_i \rangle$. -/
theorem partialDeriv_restrictedLagrangian {m k : ℕ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {q : Fin (m + k) → ℝ} {vD : Fin m → ℝ}
    {t : ℝ} (hL : DifferentiableAt ℝ (fun u ↦ L q u t) (distVelocity f q vD)) (i : Fin m) :
    Dynamics.partialDeriv i (fun w ↦ restrictedLagrangian L f q w t) vD =
      momentumForm L q (distVelocity f q vD) t (frameVector f i q) := by
  have hcomp := (hL.hasFDerivAt.comp vD (hasFDerivAt_distVelocity f q vD)).fderiv
  rw [Dynamics.partialDeriv_apply]
  simpa [Function.comp_def, restrictedLagrangian_def, ContinuousLinearMap.comp_apply,
    sum_apply, ContinuousLinearMap.smulRight_apply, Pi.single_apply, eq_comm,
    momentumForm_eq_fderiv] using congrArg (fun M ↦ M (Pi.single i (1 : ℝ))) hcomp

/-- Unqualified generalized Euler--Lagrange equations (`\eqref{EqEulerLagrange}`), with $X_i L$
evaluated at fixed full velocity `deriv q t`. -/
def IsGeneralizedEulerLagrangeOn {m k : ℕ} (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : ℝ → Fin (m + k) → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ q t ∧ IsConstrainedVelocity f (q t) (deriv q t) ∧
    ∀ i : Fin m, HasDerivAt (fun τ ↦ momentumForm L (q τ) (deriv q τ) τ (frameVector f i (q τ)))
      (frameDeriv f (fun x ↦ L x (deriv q t) t) (q t) i) t

theorem isGeneralizedEulerLagrangeOn_def {m k : ℕ}
    (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : ℝ → Fin (m + k) → ℝ) (s : Set ℝ) :
    IsGeneralizedEulerLagrangeOn L f q s =
      (∀ t ∈ s, DifferentiableAt ℝ q t ∧ IsConstrainedVelocity f (q t) (deriv q t) ∧
        ∀ i : Fin m, HasDerivAt (fun τ ↦ momentumForm L (q τ) (deriv q τ) τ (frameVector f i (q τ)))
          (frameDeriv f (fun x ↦ L x (deriv q t) t) (q t) i) t) := rfl

@[simp, grind =] theorem isGeneralizedEulerLagrangeOn_iff {m k : ℕ}
    (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : ℝ → Fin (m + k) → ℝ) (s : Set ℝ) :
    IsGeneralizedEulerLagrangeOn L f q s ↔
      ∀ t ∈ s, DifferentiableAt ℝ q t ∧ IsConstrainedVelocity f (q t) (deriv q t) ∧
        ∀ i : Fin m, HasDerivAt (fun τ ↦ momentumForm L (q τ) (deriv q τ) τ (frameVector f i (q τ)))
          (frameDeriv f (fun x ↦ L x (deriv q t) t) (q t) i) t := Iff.rfl

/-- Restricted-Lagrangian reading of `\eqref{EqEulerLagrange}`, with $X_i (L|_{\mathcal{D}})$
evaluated at fixed independent velocities `deriv q t ∘ Fin.castAdd k`. -/
def IsRestrictedEulerLagrangeOn {m k : ℕ} (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : ℝ → Fin (m + k) → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ q t ∧ IsConstrainedVelocity f (q t) (deriv q t) ∧
    ∀ i : Fin m, HasDerivAt (fun τ ↦ momentumForm L (q τ) (deriv q τ) τ (frameVector f i (q τ)))
      (frameDeriv f (fun x ↦
        restrictedLagrangian L f x (fun r ↦ deriv q t (Fin.castAdd k r)) t) (q t) i) t

theorem isRestrictedEulerLagrangeOn_def {m k : ℕ}
    (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : ℝ → Fin (m + k) → ℝ) (s : Set ℝ) :
    IsRestrictedEulerLagrangeOn L f q s =
      (∀ t ∈ s, DifferentiableAt ℝ q t ∧ IsConstrainedVelocity f (q t) (deriv q t) ∧
        ∀ i : Fin m, HasDerivAt (fun τ ↦ momentumForm L (q τ) (deriv q τ) τ (frameVector f i (q τ)))
          (frameDeriv f (fun x ↦
            restrictedLagrangian L f x (fun r ↦ deriv q t (Fin.castAdd k r)) t) (q t) i) t) :=
  rfl

@[simp, grind =] theorem isRestrictedEulerLagrangeOn_iff {m k : ℕ}
    (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : ℝ → Fin (m + k) → ℝ) (s : Set ℝ) :
    IsRestrictedEulerLagrangeOn L f q s ↔
      ∀ t ∈ s, DifferentiableAt ℝ q t ∧ IsConstrainedVelocity f (q t) (deriv q t) ∧
        ∀ i : Fin m, HasDerivAt (fun τ ↦ momentumForm L (q τ) (deriv q τ) τ (frameVector f i (q τ)))
          (frameDeriv f (fun x ↦
            restrictedLagrangian L f x (fun r ↦ deriv q t (Fin.castAdd k r)) t) (q t) i) t :=
  Iff.rfl

private lemma hasDerivAt_f_dep_sum {m k : ℕ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {lam : ℝ → Fin k → ℝ}
    {q : ℝ → Fin (m + k) → ℝ} {t : ℝ} (hqt : DifferentiableAt ℝ q t)
    (hf : ∀ j : Fin k, ∀ i : Fin m, DifferentiableAt ℝ (fun x ↦ f x j i) (q t))
    (hj : ∀ j : Fin k, HasDerivAt
      (fun τ ↦ Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q τ) u τ) (deriv q τ))
      (Dynamics.partialDeriv (Fin.natAdd m j) (fun x ↦ L x (deriv q t) t) (q t) + lam t j) t)
    (i : Fin m) : HasDerivAt
      (fun τ ↦ ∑ j : Fin k, f (q τ) j i *
        Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q τ) u τ) (deriv q τ))
      (∑ j : Fin k, (fderiv ℝ (fun x ↦ f x j i) (q t) (deriv q t) *
          Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q t) u t) (deriv q t) +
        f (q t) j i * (Dynamics.partialDeriv (Fin.natAdd m j) (fun x ↦ L x (deriv q t) t) (q t) +
          lam t j))) t :=
  HasDerivAt.fun_sum fun j _ ↦
    ((hf j i).hasFDerivAt.comp_hasDerivAt t hqt.hasDerivAt).fun_mul (hj j)

private lemma hamel_sum_cancel {m k : ℕ} {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {q : ℝ → Fin (m + k) → ℝ} {lam : ℝ → Fin k → ℝ} {t : ℝ} {i : Fin m} :
    (Dynamics.partialDeriv (Fin.castAdd k i) (fun x ↦ L x (deriv q t) t) (q t) -
        ∑ j : Fin k, lam t j * f (q t) j i) +
      ∑ j : Fin k, (fderiv ℝ (fun x ↦ f x j i) (q t) (deriv q t) *
          Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q t) u t) (deriv q t) +
        f (q t) j i * (Dynamics.partialDeriv (Fin.natAdd m j) (fun x ↦ L x (deriv q t) t) (q t) +
          lam t j)) =
      frameDeriv f (fun x ↦ L x (deriv q t) t) (q t) i +
        ∑ j : Fin k, fderiv ℝ (fun x ↦ f x j i) (q t) (deriv q t) *
          Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q t) u t) (deriv q t) := by
  rw [frameDeriv_eq_partialDeriv_add_sum]
  simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  have hcomm : (∑ j : Fin k, f (q t) j i * lam t j) = ∑ j : Fin k, lam t j * f (q t) j i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm]; ring

/-- Exact Hamel-corrected time derivative of $P\langle X_i \rangle$ along a Lagrange--d'Alembert
trajectory, isolating $\sum_j (df^j_i(\dot{q})) \partial L/\partial \dot{q}^{m+j}$. -/
theorem hasDerivAt_momentumForm_frameVector_of_lagrangeDalembert {m k : ℕ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {lam : ℝ → Fin k → ℝ}
    {q : ℝ → Fin (m + k) → ℝ} {s : Set ℝ} {t : ℝ}
    (hq : IsLagrangeDalembertSolvedOn L f lam q s) (ht : t ∈ s)
    (hf : ∀ j : Fin k, ∀ i : Fin m, DifferentiableAt ℝ (fun x ↦ f x j i) (q t)) (i : Fin m) :
    HasDerivAt (fun τ ↦ momentumForm L (q τ) (deriv q τ) τ (frameVector f i (q τ)))
      (frameDeriv f (fun x ↦ L x (deriv q t) t) (q t) i +
        ∑ j : Fin k, fderiv ℝ (fun x ↦ f x j i) (q t) (deriv q t) *
          Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q t) u t) (deriv q t)) t := by
  obtain ⟨hqt, _, hi, hj⟩ := (isLagrangeDalembertSolvedOn_iff L f lam q s).mp hq t ht
  have htot := (hi i).fun_add (hasDerivAt_f_dep_sum hqt hf hj i)
  have hfn : (fun τ ↦ Dynamics.partialDeriv (Fin.castAdd k i) (fun u ↦ L (q τ) u τ) (deriv q τ) +
        ∑ j : Fin k, f (q τ) j i *
          Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q τ) u τ) (deriv q τ)) =
      fun τ ↦ momentumForm L (q τ) (deriv q τ) τ (frameVector f i (q τ)) := funext fun τ ↦
    (momentumForm_frameVector L f (q τ) (deriv q τ) τ i).symm
  rwa [hfn, hamel_sum_cancel] at htot

/-- General Hamel-corrected equivalence between solved Lagrange--d'Alembert trajectories and
the corrected generalized Euler--Lagrange equations. -/
theorem isLagrangeDalembertSolvedOn_iff_hamelEulerLagrange {m k : ℕ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {s : Set ℝ}
    (hf : ∀ t ∈ s, ∀ j : Fin k, ∀ i : Fin m, DifferentiableAt ℝ (fun x ↦ f x j i) (q t))
    (hdep : ∀ t ∈ s, ∀ j : Fin k, DifferentiableAt ℝ
      (fun τ ↦ Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q τ) u τ) (deriv q τ)) t) :
    (∃ lam, IsLagrangeDalembertSolvedOn L f lam q s) ↔
      ∀ t ∈ s, DifferentiableAt ℝ q t ∧ IsConstrainedVelocity f (q t) (deriv q t) ∧
        ∀ i : Fin m, HasDerivAt
          (fun τ ↦ momentumForm L (q τ) (deriv q τ) τ (frameVector f i (q τ)))
          (frameDeriv f (fun x ↦ L x (deriv q t) t) (q t) i +
            ∑ j : Fin k, fderiv ℝ (fun x ↦ f x j i) (q t) (deriv q t) *
              Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q t) u t) (deriv q t)) t := by
  constructor
  · rintro ⟨lam, hq⟩ t ht
    obtain ⟨hqt, hcon, _⟩ := (isLagrangeDalembertSolvedOn_iff L f lam q s).mp hq t ht
    exact ⟨hqt, hcon, fun i ↦
      hasDerivAt_momentumForm_frameVector_of_lagrangeDalembert hq ht (hf t ht) i⟩
  · intro hEL
    let lam : ℝ → Fin k → ℝ := fun t j ↦ deriv (fun τ ↦
        Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q τ) u τ) (deriv q τ)) t -
      Dynamics.partialDeriv (Fin.natAdd m j) (fun x ↦ L x (deriv q t) t) (q t)
    refine ⟨lam, (isLagrangeDalembertSolvedOn_iff L f lam q s).mpr fun t ht ↦ ?_⟩
    obtain ⟨hqt, hcon, hframe⟩ := hEL t ht
    have hj : ∀ j : Fin k, HasDerivAt
        (fun τ ↦ Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q τ) u τ) (deriv q τ))
        (Dynamics.partialDeriv (Fin.natAdd m j) (fun x ↦ L x (deriv q t) t) (q t) + lam t j)
        t := fun j ↦ by
      have heq : Dynamics.partialDeriv (Fin.natAdd m j) (fun x ↦ L x (deriv q t) t) (q t) +
          lam t j = deriv (fun τ ↦
            Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q τ) u τ) (deriv q τ)) t := by
        dsimp [lam]; ring
      rw [heq]; exact (hdep t ht j).hasDerivAt
    refine ⟨hqt, hcon, fun i ↦ ?_, hj⟩
    have hdiff := (hframe i).fun_sub (hasDerivAt_f_dep_sum hqt (hf t ht) hj i)
    have hfn : (fun τ ↦ momentumForm L (q τ) (deriv q τ) τ (frameVector f i (q τ)) -
        ∑ j : Fin k, f (q τ) j i *
          Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q τ) u τ) (deriv q τ)) =
        fun τ ↦ Dynamics.partialDeriv (Fin.castAdd k i) (fun u ↦ L (q τ) u τ) (deriv q τ) :=
      funext fun τ ↦ by rw [momentumForm_frameVector]; ring
    have hrhs : (frameDeriv f (fun x ↦ L x (deriv q t) t) (q t) i +
        ∑ j : Fin k, fderiv ℝ (fun x ↦ f x j i) (q t) (deriv q t) *
          Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q t) u t) (deriv q t)) -
        ∑ j : Fin k, (fderiv ℝ (fun x ↦ f x j i) (q t) (deriv q t) *
            Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q t) u t) (deriv q t) +
          f (q t) j i * (Dynamics.partialDeriv (Fin.natAdd m j) (fun x ↦ L x (deriv q t) t) (q t) +
            lam t j)) = Dynamics.partialDeriv (Fin.castAdd k i) (fun x ↦ L x (deriv q t) t) (q t) -
          ∑ j : Fin k, lam t j * f (q t) j i := by rw [← hamel_sum_cancel (lam := lam)]; ring
    rwa [hfn, hrhs] at hdiff

/-- Repaired generalized Euler--Lagrange equivalence (`\eqref{EqEulerLagrange}`): when
$\partial L / \partial \dot{q}^{m+j} = 0$, solved Lagrange--d'Alembert equations are equivalent to
`IsGeneralizedEulerLagrangeOn`. -/
theorem isLagrangeDalembertSolvedOn_iff_eqEulerLagrange {m k : ℕ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {s : Set ℝ}
    (hdep : ∀ x v t (j : Fin k),
      Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L x u t) v = 0) :
    (∃ lam, IsLagrangeDalembertSolvedOn L f lam q s) ↔ IsGeneralizedEulerLagrangeOn L f q s := by
  have hmom : ∀ (x v : Fin (m + k) → ℝ) (t : ℝ) (i : Fin m),
      momentumForm L x v t (frameVector f i x) =
        Dynamics.partialDeriv (Fin.castAdd k i) (fun u ↦ L x u t) v := fun x v t i ↦ by
    simp only [momentumForm_frameVector, hdep, mul_zero, Finset.sum_const_zero, add_zero]
  constructor
  · rintro ⟨lam, hq⟩ t ht
    obtain ⟨hqt, hcon, hi, hj⟩ := (isLagrangeDalembertSolvedOn_iff L f lam q s).mp hq t ht
    refine ⟨hqt, hcon, fun i ↦ ?_⟩
    have hlam : ∀ j : Fin k,
        lam t j = -Dynamics.partialDeriv (Fin.natAdd m j) (fun x ↦ L x (deriv q t) t) (q t) :=
      fun j ↦ by
        have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
        have hj' := hj j; simp only [hdep] at hj'; linarith [hzero.unique hj']
    have hhi : HasDerivAt (fun τ ↦ momentumForm L (q τ) (deriv q τ) τ (frameVector f i (q τ)))
        (Dynamics.partialDeriv (Fin.castAdd k i) (fun x ↦ L x (deriv q t) t) (q t) -
          ∑ j : Fin k, lam t j * f (q t) j i) t := by simpa only [hmom] using hi i
    have hrhs : Dynamics.partialDeriv (Fin.castAdd k i) (fun x ↦ L x (deriv q t) t) (q t) -
        ∑ j : Fin k, lam t j * f (q t) j i = frameDeriv f (fun x ↦ L x (deriv q t) t) (q t) i := by
      rw [frameDeriv_eq_partialDeriv_add_sum]; simp [hlam, Finset.sum_neg_distrib, mul_comm]
    rwa [hrhs] at hhi
  · intro hEL
    let lam : ℝ → Fin k → ℝ := fun t j ↦
      -Dynamics.partialDeriv (Fin.natAdd m j) (fun x ↦ L x (deriv q t) t) (q t)
    refine ⟨lam, (isLagrangeDalembertSolvedOn_iff L f lam q s).mpr fun t ht ↦ ?_⟩
    obtain ⟨hqt, hcon, hframe⟩ := hEL t ht
    refine ⟨hqt, hcon, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi' : HasDerivAt
          (fun τ ↦ Dynamics.partialDeriv (Fin.castAdd k i) (fun u ↦ L (q τ) u τ) (deriv q τ))
          (frameDeriv f (fun x ↦ L x (deriv q t) t) (q t) i) t := by
        simpa only [hmom] using hframe i
      have hrhs : frameDeriv f (fun x ↦ L x (deriv q t) t) (q t) i =
          Dynamics.partialDeriv (Fin.castAdd k i) (fun x ↦ L x (deriv q t) t) (q t) -
            ∑ j : Fin k, lam t j * f (q t) j i := by
        rw [frameDeriv_eq_partialDeriv_add_sum]; simp [lam, Finset.sum_neg_distrib, mul_comm]
      rwa [hrhs] at hi'
    · simp only [hdep, lam, add_neg_cancel]; exact hasDerivAt_const t 0

private lemma eq_of_agree_castAdd_of_partialDeriv_natAdd_zero {m k : ℕ}
    {g : (Fin (m + k) → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (hdep : ∀ v (j : Fin k), Dynamics.partialDeriv (Fin.natAdd m j) g v = 0)
    {u w : Fin (m + k) → ℝ} (hagree : ∀ i : Fin m, u (Fin.castAdd k i) = w (Fin.castAdd k i)) :
    g u = g w := by
  let φ : ℝ → ℝ := fun s ↦ g (u + s • (w - u))
  have hφ : Differentiable ℝ φ :=
    hg.comp ((differentiable_const u).add (differentiable_id.smul_const (w - u)))
  have hderiv : ∀ s : ℝ, deriv φ s = 0 := fun s ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ u + τ • (w - u)) (w - u) s := by
      simpa using ((hasDerivAt_id s).smul_const (w - u)).const_add u
    have hc : HasDerivAt φ (fderiv ℝ g (u + s • (w - u)) (w - u)) s :=
      (hg (u + s • (w - u))).hasFDerivAt.comp_hasDerivAt s hline
    rw [hc.deriv, Dynamics.fderiv_apply_eq_dotProduct_grad, dotProduct, Fin.sum_univ_add]
    have h1 : (∑ i : Fin m,
        Dynamics.grad g (u + s • (w - u)) (Fin.castAdd k i) * (w - u) (Fin.castAdd k i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hagree i]
    have h2 : (∑ j : Fin k,
        Dynamics.grad g (u + s • (w - u)) (Fin.natAdd m j) * (w - u) (Fin.natAdd m j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp only [Dynamics.grad_apply, hdep, zero_mul]
    rw [h1, h2, add_zero]
  simpa [φ] using is_const_of_deriv_eq_zero hφ hderiv 0 1

/-- Equivalence between `IsLagrangeDalembertSolvedOn` and `IsRestrictedEulerLagrangeOn` when
`L` is differentiable in velocities and independent of $\dot{q}^{m+j}$. -/
theorem isLagrangeDalembertSolvedOn_iff_eqRestrictedEulerLagrange {m k : ℕ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {s : Set ℝ}
    (hdep : ∀ x v t (j : Fin k),
      Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L x u t) v = 0)
    (hLdiff : ∀ x t, Differentiable ℝ (fun u ↦ L x u t)) :
    (∃ lam, IsLagrangeDalembertSolvedOn L f lam q s) ↔ IsRestrictedEulerLagrangeOn L f q s := by
  rw [isLagrangeDalembertSolvedOn_iff_eqEulerLagrange hdep]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun i ↦ ?_
  have hfn : (fun x ↦ restrictedLagrangian L f x (fun r ↦ deriv q t (Fin.castAdd k r)) t) =
      fun x ↦ L x (deriv q t) t := funext fun x ↦
    eq_of_agree_castAdd_of_partialDeriv_natAdd_zero (hLdiff x t) (fun v j ↦ hdep x v t j)
      fun r ↦ by simp
  rw [hfn]

end GeneralizedEulerLagrange

end Nonholonomic

end Papers.arxiv_2311_15746
