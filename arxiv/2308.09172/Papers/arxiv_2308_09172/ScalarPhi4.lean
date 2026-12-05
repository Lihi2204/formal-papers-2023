module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stepien, Krzysztof Pomorski,
   "Bogomolny approach in description of superconducting structures", arXiv:2308.09172 (v1),
   https://arxiv.org/abs/2308.09172v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Scalar $\phi^4$ Bogomolny Formalization

Formalization of the classical Bogomolny approach for the one-dimensional scalar $\phi^4$ model
with spontaneous symmetry breaking from Stępień and Pomorski, *Bogomolny approach in description
of superconducting structures* (`arXiv:2308.09172v1`).

## Main Results

- `phi4EnergyDensity`, `phi4IntervalEnergy`, `phi4TotalEnergy`, `phi4Superpotential`, and
  `phi4TopologicalCharge`: static energy functional, superpotential, and topological charge
  for the 1D scalar $\phi^4$ field theory.
- `phi4EulerLagrange_iff_eulerLagrange1D`: equivalence of the second-order scalar $\phi^4$
  field equation with `TauCeti.eulerLagrange1D` vanishing.
- `bogomolny_sq_identity_add`, `bogomolny_sq_identity_sub`,
  `phi4IntervalEnergy_eq_bogomolny_add`, `phi4TotalEnergy_eq_bogomolny_add`,
  `phi4TotalEnergy_eq_bogomolny_kink_sector`, and `phi4TotalEnergy_ge_bogomolny_bound`:
  Bogomolny completion of the square on finite intervals and on $\mathbb{R}$, yielding the
  topological energy lower bound $E \ge \frac{2\sqrt{\lambda}}{3}\gamma^2 |Q|$.
- `phi4EulerLagrange_of_isPhi4Bogomolny`: every differentiable solution of the first-order
  Bogomolny equation $\phi'(x) = \sqrt{\lambda}(\gamma^2 - \phi(x)^2)$ solves the
  second-order Euler–Lagrange equation.
- `contDiff_phi4Kink`, `isPhi4Bogomolny_phi4Kink`, `phi4EulerLagrange_phi4Kink`,
  `tendsto_phi4Kink_atTop`, `tendsto_phi4Kink_atBot`, `phi4EnergyDensity_phi4Kink`, and
  `phi4TotalEnergy_phi4Kink`: smoothness, Bogomolny and Euler–Lagrange satisfaction,
  boundary asymptotics, kinetic-potential equipartition, and saturation of the Bogomolny
  energy bound for the explicit kink $\phi(x) = \gamma \tanh(\gamma\sqrt{\lambda}(x - x_0))$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2308_09172

open Filter MeasureTheory Set intervalIntegral
open scoped Topology Interval ContDiff

/-! ### Energy Functional, Superpotential, and Topological Charge -/

/-- Static energy density $\frac{1}{2}(\phi'(x))^2 + \frac{\lambda}{2}(\phi(x)^2 - \gamma^2)^2$
of the 1D scalar $\phi^4$ model. -/
noncomputable def phi4EnergyDensity (lam gamma : ℝ) (phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * (deriv phi x) ^ 2 + (lam / 2) * (phi x ^ 2 - gamma ^ 2) ^ 2

/-- Definitional unfolding lemma for `phi4EnergyDensity`. -/
theorem phi4EnergyDensity_def (lam gamma : ℝ) (phi : ℝ → ℝ) (x : ℝ) :
    phi4EnergyDensity lam gamma phi x =
      (1 / 2) * (deriv phi x) ^ 2 + (lam / 2) * (phi x ^ 2 - gamma ^ 2) ^ 2 := by
  unfold phi4EnergyDensity
  rfl

/-- Evaluation simp lemma for `phi4EnergyDensity`. -/
@[simp]
theorem phi4EnergyDensity_apply (lam gamma : ℝ) (phi : ℝ → ℝ) (x : ℝ) :
    phi4EnergyDensity lam gamma phi x =
      2⁻¹ * deriv phi x ^ 2 + lam / 2 * (phi x ^ 2 - gamma ^ 2) ^ 2 := by
  simp [phi4EnergyDensity_def]

/-- Pointwise nonnegativity of the $\phi^4$ energy density for $\lambda \ge 0$. -/
theorem phi4EnergyDensity_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (gamma : ℝ) (phi : ℝ → ℝ) (x : ℝ) :
    0 ≤ phi4EnergyDensity lam gamma phi x := by
  rw [phi4EnergyDensity_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * (deriv phi x) ^ 2 := by positivity
  have h2 : 0 ≤ (lam / 2) * (phi x ^ 2 - gamma ^ 2) ^ 2 := by positivity
  linarith

/-- Static energy of a 1D scalar $\phi^4$ field on a finite interval $[a, b]$. -/
noncomputable def phi4IntervalEnergy (lam gamma : ℝ) (phi : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, phi4EnergyDensity lam gamma phi x

/-- Definitional unfolding lemma for `phi4IntervalEnergy`. -/
theorem phi4IntervalEnergy_def (lam gamma : ℝ) (phi : ℝ → ℝ) (a b : ℝ) :
    phi4IntervalEnergy lam gamma phi a b = ∫ x in a..b, phi4EnergyDensity lam gamma phi x := by
  unfold phi4IntervalEnergy
  rfl

/-- Evaluation simp lemma for `phi4IntervalEnergy`. -/
@[simp]
theorem phi4IntervalEnergy_apply (lam gamma : ℝ) (phi : ℝ → ℝ) (a b : ℝ) :
    phi4IntervalEnergy lam gamma phi a b = ∫ x in a..b, phi4EnergyDensity lam gamma phi x :=
  phi4IntervalEnergy_def lam gamma phi a b

/-- Total static energy $\int_{-\infty}^{\infty} \mathcal{E}[\phi](x)\,dx$ on $\mathbb{R}$. -/
noncomputable def phi4TotalEnergy (lam gamma : ℝ) (phi : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, phi4EnergyDensity lam gamma phi x

/-- Definitional unfolding lemma for `phi4TotalEnergy`. -/
theorem phi4TotalEnergy_def (lam gamma : ℝ) (phi : ℝ → ℝ) :
    phi4TotalEnergy lam gamma phi = ∫ x : ℝ, phi4EnergyDensity lam gamma phi x := by
  unfold phi4TotalEnergy
  rfl

/-- Evaluation simp lemma for `phi4TotalEnergy`. -/
@[simp]
theorem phi4TotalEnergy_apply (lam gamma : ℝ) (phi : ℝ → ℝ) :
    phi4TotalEnergy lam gamma phi = ∫ x : ℝ, phi4EnergyDensity lam gamma phi x :=
  phi4TotalEnergy_def lam gamma phi

/-- Nonnegativity of the total static energy for $\lambda \ge 0$. -/
theorem phi4TotalEnergy_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (gamma : ℝ) (phi : ℝ → ℝ) :
    0 ≤ phi4TotalEnergy lam gamma phi := by
  rw [phi4TotalEnergy_def]
  exact integral_nonneg (phi4EnergyDensity_nonneg hlam gamma phi)

/-- Superpotential $W(q) = \sqrt{\lambda}\left(\frac{1}{3}q^3 - \gamma^2 q\right)$ whose
pullback derivative gives the topological boundary term $\sqrt{\lambda}\phi'(\phi^2-\gamma^2)$. -/
noncomputable def phi4Superpotential (lam gamma q : ℝ) : ℝ :=
  Real.sqrt lam * ((1 / 3 : ℝ) * q ^ 3 - gamma ^ 2 * q)

/-- Definitional unfolding lemma for `phi4Superpotential`. -/
theorem phi4Superpotential_def (lam gamma q : ℝ) :
    phi4Superpotential lam gamma q = Real.sqrt lam * ((1 / 3 : ℝ) * q ^ 3 - gamma ^ 2 * q) := by
  unfold phi4Superpotential
  rfl

/-- Evaluation simp lemma for `phi4Superpotential`. -/
@[simp]
theorem phi4Superpotential_apply (lam gamma q : ℝ) :
    phi4Superpotential lam gamma q = Real.sqrt lam * (3⁻¹ * q ^ 3 - gamma ^ 2 * q) := by
  simp [phi4Superpotential_def]

/-- Oddness of the $\phi^4$ superpotential in the field variable. -/
theorem phi4Superpotential_neg (lam gamma q : ℝ) :
    phi4Superpotential lam gamma (-q) = -phi4Superpotential lam gamma q := by
  rw [phi4Superpotential_def, phi4Superpotential_def]
  ring

/-- Value of the $\phi^4$ superpotential at the positive vacuum $q = \gamma$. -/
theorem phi4Superpotential_at_gamma (lam gamma : ℝ) :
    phi4Superpotential lam gamma gamma = -(2 * Real.sqrt lam / 3) * gamma ^ 3 := by
  rw [phi4Superpotential_def]
  ring

/-- Value of the $\phi^4$ superpotential at the negative vacuum $q = -\gamma$. -/
theorem phi4Superpotential_at_neg_gamma (lam gamma : ℝ) :
    phi4Superpotential lam gamma (-gamma) = (2 * Real.sqrt lam / 3) * gamma ^ 3 := by
  rw [phi4Superpotential_neg, phi4Superpotential_at_gamma]
  ring

/-- Topological charge $Q = \phi(+\infty) - \phi(-\infty)$ determined by the asymptotic
boundary values of a 1D scalar configuration. -/
def phi4TopologicalCharge (phiMinus phiPlus : ℝ) : ℝ :=
  phiPlus - phiMinus

/-- Definitional unfolding lemma for `phi4TopologicalCharge`. -/
theorem phi4TopologicalCharge_def (phiMinus phiPlus : ℝ) :
    phi4TopologicalCharge phiMinus phiPlus = phiPlus - phiMinus := by
  unfold phi4TopologicalCharge
  rfl

/-- Evaluation simp lemma for `phi4TopologicalCharge`. -/
@[simp]
theorem phi4TopologicalCharge_apply (phiMinus phiPlus : ℝ) :
    phi4TopologicalCharge phiMinus phiPlus = phiPlus - phiMinus :=
  phi4TopologicalCharge_def phiMinus phiPlus

/-! ### Second-Order Euler–Lagrange Equation -/

/-- Second-order Euler–Lagrange equation $\phi''(x) = 2\lambda\phi(x)(\phi(x)^2 - \gamma^2)$
of the 1D scalar $\phi^4$ model. -/
noncomputable def phi4EulerLagrange (lam gamma : ℝ) (phi : ℝ → ℝ) (x : ℝ) : Prop :=
  deriv (deriv phi) x = 2 * lam * phi x * (phi x ^ 2 - gamma ^ 2)

/-- Definitional unfolding lemma for `phi4EulerLagrange`. -/
theorem phi4EulerLagrange_def (lam gamma : ℝ) (phi : ℝ → ℝ) (x : ℝ) :
    phi4EulerLagrange lam gamma phi x ↔
      deriv (deriv phi) x = 2 * lam * phi x * (phi x ^ 2 - gamma ^ 2) := by
  unfold phi4EulerLagrange
  rfl

/-- Simplification equivalence for `phi4EulerLagrange`. -/
@[simp]
theorem phi4EulerLagrange_iff (lam gamma : ℝ) (phi : ℝ → ℝ) (x : ℝ) :
    phi4EulerLagrange lam gamma phi x ↔
      deriv (deriv phi) x = 2 * lam * phi x * (phi x ^ 2 - gamma ^ 2) :=
  phi4EulerLagrange_def lam gamma phi x

private lemma lagrangianVelDeriv_phi4 (lam gamma v q t : ℝ) :
    TauCeti.lagrangianVelDeriv
      (fun (w, y, _) ↦ (1 / 2) * w ^ 2 + (lam / 2) * (y ^ 2 - gamma ^ 2) ^ 2) v q t = v := by
  rw [TauCeti.lagrangianVelDeriv_def]
  have hd : HasDerivAt
      (fun w : ℝ ↦ (1 / 2) * w ^ 2 + (lam / 2) * (q ^ 2 - gamma ^ 2) ^ 2) v v := by
    have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (h1.const_mul (1 / 2 : ℝ)).add_const ((lam / 2) * (q ^ 2 - gamma ^ 2) ^ 2)
  exact hd.deriv

private lemma lagrangianPosDeriv_phi4 (lam gamma v q t : ℝ) :
    TauCeti.lagrangianPosDeriv
      (fun (w, y, _) ↦ (1 / 2) * w ^ 2 + (lam / 2) * (y ^ 2 - gamma ^ 2) ^ 2) v q t =
      2 * lam * q * (q ^ 2 - gamma ^ 2) := by
  rw [TauCeti.lagrangianPosDeriv_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - gamma ^ 2) (2 * q) q := by
    simpa using (hasDerivAt_pow 2 q).sub_const (gamma ^ 2)
  have h2 : HasDerivAt (fun y : ℝ ↦ (y ^ 2 - gamma ^ 2) ^ 2)
      (2 * (q ^ 2 - gamma ^ 2) * (2 * q)) q := by
    simpa [pow_one] using h1.fun_pow 2
  have h3 : HasDerivAt (fun y : ℝ ↦ (1 / 2) * v ^ 2 + (lam / 2) * (y ^ 2 - gamma ^ 2) ^ 2)
      (2 * lam * q * (q ^ 2 - gamma ^ 2)) q := by
    convert ((h2.const_mul (lam / 2)).const_add ((1 / 2) * v ^ 2)) using 1
    ring
  exact h3.deriv

/-- Equivalence between `phi4EulerLagrange` and the general 1D variational Euler–Lagrange
operator `TauCeti.eulerLagrange1D` applied to the $\phi^4$ energy density. -/
theorem phi4EulerLagrange_iff_eulerLagrange1D (lam gamma : ℝ) {phi : ℝ → ℝ} {x : ℝ} :
    phi4EulerLagrange lam gamma phi x ↔
      TauCeti.eulerLagrange1D
        (fun (v, q, _) ↦ (1 / 2) * v ^ 2 + (lam / 2) * (q ^ 2 - gamma ^ 2) ^ 2) phi x = 0 := by
  rw [phi4EulerLagrange_def, TauCeti.eulerLagrange1D_def]
  have hmom :
      TauCeti.lagrangianMomentum
        (fun (v, q, _) ↦ (1 / 2) * v ^ 2 + (lam / 2) * (q ^ 2 - gamma ^ 2) ^ 2) phi =
        deriv phi := by
    ext s
    rw [TauCeti.lagrangianMomentum_def, lagrangianVelDeriv_phi4]
  rw [hmom, lagrangianPosDeriv_phi4, sub_eq_zero]

/-! ### Pointwise Bogomolny Completion of the Square -/

/-- Pointwise Bogomolny completion of the square (positive sign) for $\lambda \ge 0$. -/
theorem bogomolny_sq_identity_add {lam : ℝ} (hlam : 0 ≤ lam) (gamma v q : ℝ) :
    (1 / 2) * v ^ 2 + (lam / 2) * (q ^ 2 - gamma ^ 2) ^ 2 =
      (1 / 2) * (v + Real.sqrt lam * (q ^ 2 - gamma ^ 2)) ^ 2 -
        Real.sqrt lam * v * (q ^ 2 - gamma ^ 2) := by
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam
  calc
    (1 / 2) * v ^ 2 + (lam / 2) * (q ^ 2 - gamma ^ 2) ^ 2
        = (1 / 2) * v ^ 2 + (Real.sqrt lam ^ 2 / 2) * (q ^ 2 - gamma ^ 2) ^ 2 := by rw [hsq]
    _ = (1 / 2) * (v + Real.sqrt lam * (q ^ 2 - gamma ^ 2)) ^ 2 -
          Real.sqrt lam * v * (q ^ 2 - gamma ^ 2) := by ring

/-- Pointwise Bogomolny completion of the square (negative sign) for $\lambda \ge 0$. -/
theorem bogomolny_sq_identity_sub {lam : ℝ} (hlam : 0 ≤ lam) (gamma v q : ℝ) :
    (1 / 2) * v ^ 2 + (lam / 2) * (q ^ 2 - gamma ^ 2) ^ 2 =
      (1 / 2) * (v - Real.sqrt lam * (q ^ 2 - gamma ^ 2)) ^ 2 +
        Real.sqrt lam * v * (q ^ 2 - gamma ^ 2) := by
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam
  calc
    (1 / 2) * v ^ 2 + (lam / 2) * (q ^ 2 - gamma ^ 2) ^ 2
        = (1 / 2) * v ^ 2 + (Real.sqrt lam ^ 2 / 2) * (q ^ 2 - gamma ^ 2) ^ 2 := by rw [hsq]
    _ = (1 / 2) * (v - Real.sqrt lam * (q ^ 2 - gamma ^ 2)) ^ 2 +
          Real.sqrt lam * v * (q ^ 2 - gamma ^ 2) := by ring

/-- Pointwise Bogomolny decomposition of `phi4EnergyDensity` (kink sign). -/
theorem phi4EnergyDensity_eq_bogomolny_add {lam : ℝ} (hlam : 0 ≤ lam) (gamma : ℝ)
    (phi : ℝ → ℝ) (x : ℝ) :
    phi4EnergyDensity lam gamma phi x =
      (1 / 2) * (deriv phi x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2 -
        Real.sqrt lam * deriv phi x * (phi x ^ 2 - gamma ^ 2) := by
  rw [phi4EnergyDensity_def]
  exact bogomolny_sq_identity_add hlam gamma (deriv phi x) (phi x)

/-- Pointwise Bogomolny decomposition of `phi4EnergyDensity` (antikink sign). -/
theorem phi4EnergyDensity_eq_bogomolny_sub {lam : ℝ} (hlam : 0 ≤ lam) (gamma : ℝ)
    (phi : ℝ → ℝ) (x : ℝ) :
    phi4EnergyDensity lam gamma phi x =
      (1 / 2) * (deriv phi x - Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2 +
        Real.sqrt lam * deriv phi x * (phi x ^ 2 - gamma ^ 2) := by
  rw [phi4EnergyDensity_def]
  exact bogomolny_sq_identity_sub hlam gamma (deriv phi x) (phi x)

/-- Derivative of the superpotential $W(q)$ in the field variable $q$. -/
theorem hasDerivAt_phi4Superpotential (lam gamma q : ℝ) :
    HasDerivAt (phi4Superpotential lam gamma) (Real.sqrt lam * (q ^ 2 - gamma ^ 2)) q := by
  have hq3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * q ^ 2) q := by
    simpa using (hasDerivAt_pow 3 q)
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 3 : ℝ) * y ^ 3 - gamma ^ 2 * y)
      (q ^ 2 - gamma ^ 2) q := by
    have hmul : HasDerivAt (fun y : ℝ ↦ (1 / 3 : ℝ) * y ^ 3) ((1 / 3 : ℝ) * (3 * q ^ 2)) q :=
      hq3.const_mul (1 / 3 : ℝ)
    have hlin : HasDerivAt (fun y : ℝ ↦ gamma ^ 2 * y) (gamma ^ 2 * 1) q :=
      (hasDerivAt_id q).const_mul (gamma ^ 2)
    convert hmul.sub hlin using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt lam * ((1 / 3 : ℝ) * y ^ 3 - gamma ^ 2 * y))
      (Real.sqrt lam * (q ^ 2 - gamma ^ 2)) q :=
    h1.const_mul (Real.sqrt lam)
  have hfun : phi4Superpotential lam gamma =
      fun y : ℝ ↦ Real.sqrt lam * ((1 / 3 : ℝ) * y ^ 3 - gamma ^ 2 * y) := by
    ext y
    exact phi4Superpotential_def lam gamma y
  simpa [hfun] using h2

/-- Chain rule for $x \mapsto W(\phi(x))$, yielding $\sqrt{\lambda}\phi'(x)(\phi(x)^2-\gamma^2)$. -/
theorem hasDerivAt_phi4Superpotential_comp (lam gamma : ℝ) {phi : ℝ → ℝ} {phi' x : ℝ}
    (hphi : HasDerivAt phi phi' x) :
    HasDerivAt (fun y ↦ phi4Superpotential lam gamma (phi y))
      (Real.sqrt lam * phi' * (phi x ^ 2 - gamma ^ 2)) x := by
  have hc : HasDerivAt (fun y ↦ phi4Superpotential lam gamma (phi y))
      ((Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) * phi') x :=
    (hasDerivAt_phi4Superpotential lam gamma (phi x)).comp x hphi
  convert hc using 1
  ring

/-! ### Finite-Interval and Infinite-Line Bogomolny Decomposition & Topological Bound -/

/-- Bogomolny energy decomposition on a compact interval $[a, b]$ for $C^1$ fields. -/
theorem phi4IntervalEnergy_eq_bogomolny_add {lam : ℝ} (hlam : 0 ≤ lam) (gamma : ℝ)
    {phi : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hphi : ContDiffOn ℝ 1 phi (Set.uIcc a b)) :
    phi4IntervalEnergy lam gamma phi a b =
      (1 / 2) * (∫ x in a..b, (deriv phi x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2) -
        (phi4Superpotential lam gamma (phi b) - phi4Superpotential lam gamma (phi a)) := by
  have hp_cont : ContinuousOn phi (Set.uIcc a b) := hphi.continuousOn
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hdw_cont : ContinuousOn (derivWithin phi (Set.Icc a b)) (Set.Icc a b) := by
    rw [Set.uIcc_of_le hab] at hphi
    exact hphi.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hp_icc : ContinuousOn phi (Set.Icc a b) := by
    rw [← Set.uIcc_of_le hab]
    exact hp_cont
  have hint1 : IntervalIntegrable
      (fun x ↦ (1 / 2) * (deriv phi x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2)
      volume a b := by
    have hc : ContinuousOn
        (fun x ↦ (1 / 2) *
          (derivWithin phi (Set.Icc a b) x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2)
        (Set.Icc a b) := by
      fun_prop
    refine (hc.intervalIntegrable_of_Icc hab).congr_ae ?_
    simp only [hab, Set.uIoc_of_le]
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  have hint2 : IntervalIntegrable
      (fun x ↦ Real.sqrt lam * deriv phi x * (phi x ^ 2 - gamma ^ 2)) volume a b := by
    have hc : ContinuousOn
        (fun x ↦ Real.sqrt lam * derivWithin phi (Set.Icc a b) x * (phi x ^ 2 - gamma ^ 2))
        (Set.Icc a b) := by
      fun_prop
    refine (hc.intervalIntegrable_of_Icc hab).congr_ae ?_
    simp only [hab, Set.uIoc_of_le]
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  have hcongr : phi4IntervalEnergy lam gamma phi a b =
      ∫ x in a..b,
        ((1 / 2) * (deriv phi x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2 -
          Real.sqrt lam * deriv phi x * (phi x ^ 2 - gamma ^ 2)) := by
    rw [phi4IntervalEnergy_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    exact phi4EnergyDensity_eq_bogomolny_add hlam gamma phi x
  have hW_cont : Continuous (phi4Superpotential lam gamma) :=
    continuous_iff_continuousAt.mpr fun q ↦ (hasDerivAt_phi4Superpotential lam gamma q).continuousAt
  have hftc :
      ∫ x in a..b, Real.sqrt lam * deriv phi x * (phi x ^ 2 - gamma ^ 2) =
        phi4Superpotential lam gamma (phi b) - phi4Superpotential lam gamma (phi a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (f := fun y ↦ phi4Superpotential lam gamma (phi y)) ?_ ?_ hint2
    · rw [← Set.uIcc_of_le hab]
      exact hW_cont.comp_continuousOn hp_cont
    · intro x hx
      have hdiff_open : DifferentiableOn ℝ phi (Set.Ioo a b) := by
        rw [Set.uIcc_of_le hab] at hphi
        exact (hphi.mono Set.Ioo_subset_Icc_self).differentiableOn one_ne_zero
      have hx_diff : DifferentiableAt ℝ phi x :=
        hdiff_open.differentiableAt (isOpen_Ioo.mem_nhds hx)
      exact hasDerivAt_phi4Superpotential_comp lam gamma hx_diff.hasDerivAt
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul, hftc]

/-- Bogomolny energy decomposition on $\mathbb{R}$ for differentiable finite-energy fields
with asymptotic limits $\phi(-\infty) = \phi_-$ and $\phi(+\infty) = \phi_+$. -/
theorem phi4TotalEnergy_eq_bogomolny_add {lam : ℝ} (hlam : 0 ≤ lam) (gamma : ℝ)
    {phi : ℝ → ℝ} {phiMinus phiPlus : ℝ} (hphi : Differentiable ℝ phi)
    (hbot : Tendsto phi atBot (nhds phiMinus)) (htop : Tendsto phi atTop (nhds phiPlus))
    (hint_bog : Integrable (fun x ↦ (deriv phi x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2))
    (hint_top : Integrable (fun x ↦ Real.sqrt lam * deriv phi x * (phi x ^ 2 - gamma ^ 2))) :
    phi4TotalEnergy lam gamma phi =
      (1 / 2) * (∫ x : ℝ, (deriv phi x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2) -
        (phi4Superpotential lam gamma phiPlus - phi4Superpotential lam gamma phiMinus) := by
  have hint1 : Integrable
      (fun x ↦ (1 / 2) * (deriv phi x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2) :=
    hint_bog.const_mul (1 / 2)
  have hcongr : phi4TotalEnergy lam gamma phi =
      ∫ x : ℝ,
        ((1 / 2) * (deriv phi x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2 -
          Real.sqrt lam * deriv phi x * (phi x ^ 2 - gamma ^ 2)) := by
    rw [phi4TotalEnergy_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact phi4EnergyDensity_eq_bogomolny_add hlam gamma phi x
  have hW_cont : Continuous (phi4Superpotential lam gamma) :=
    continuous_iff_continuousAt.mpr fun q ↦ (hasDerivAt_phi4Superpotential lam gamma q).continuousAt
  have hftc :
      ∫ x : ℝ, Real.sqrt lam * deriv phi x * (phi x ^ 2 - gamma ^ 2) =
        phi4Superpotential lam gamma phiPlus - phi4Superpotential lam gamma phiMinus := by
    refine integral_of_hasDerivAt_of_tendsto
      (fun x ↦ hasDerivAt_phi4Superpotential_comp lam gamma (hphi x).hasDerivAt) hint_top ?_ ?_
    · exact (hW_cont.tendsto phiMinus).comp hbot
    · exact (hW_cont.tendsto phiPlus).comp htop
  rw [hcongr, integral_sub hint1 hint_top, MeasureTheory.integral_const_mul, hftc]

/-- Topological boundary identity relating the superpotential jump between $-\gamma$ and
$+\gamma$ to the topological charge $Q = \gamma - (-\gamma) = 2\gamma$ for $\gamma \ge 0$. -/
theorem neg_sub_phi4Superpotential_kink_sector (lam : ℝ) {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    -(phi4Superpotential lam gamma gamma - phi4Superpotential lam gamma (-gamma)) =
      (2 * Real.sqrt lam / 3) * gamma ^ 2 * |phi4TopologicalCharge (-gamma) gamma| := by
  rw [phi4Superpotential_at_gamma, phi4Superpotential_at_neg_gamma, phi4TopologicalCharge_def]
  have habs : |gamma - -gamma| = 2 * gamma := by
    have hnn : 0 ≤ gamma - -gamma := by linarith
    rw [abs_of_nonneg hnn]
    ring
  rw [habs]
  ring

/-- Bogomolny energy identity in the kink topological sector $\phi(\pm\infty) = \pm\gamma$
($\gamma \ge 0$), expressing the total energy as the Bogomolny square integral plus
$\frac{2\sqrt{\lambda}}{3}\gamma^2 |Q|$. -/
theorem phi4TotalEnergy_eq_bogomolny_kink_sector {lam gamma : ℝ} (hlam : 0 ≤ lam)
    (hgamma : 0 ≤ gamma) {phi : ℝ → ℝ} (hphi : Differentiable ℝ phi)
    (hbot : Tendsto phi atBot (nhds (-gamma))) (htop : Tendsto phi atTop (nhds gamma))
    (hint_bog : Integrable (fun x ↦ (deriv phi x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2))
    (hint_top : Integrable (fun x ↦ Real.sqrt lam * deriv phi x * (phi x ^ 2 - gamma ^ 2))) :
    phi4TotalEnergy lam gamma phi =
      (1 / 2) * (∫ x : ℝ, (deriv phi x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2) +
        (2 * Real.sqrt lam / 3) * gamma ^ 2 * |phi4TopologicalCharge (-gamma) gamma| := by
  rw [phi4TotalEnergy_eq_bogomolny_add hlam gamma hphi hbot htop hint_bog hint_top,
    sub_eq_add_neg, neg_sub_phi4Superpotential_kink_sector lam hgamma]

/-- Topological Bogomolny lower bound $E[\phi] \ge \frac{2\sqrt{\lambda}}{3}\gamma^2 |Q|$
for finite-energy configurations in the kink sector $\phi(\pm\infty) = \pm\gamma$. -/
theorem phi4TotalEnergy_ge_bogomolny_bound {lam gamma : ℝ} (hlam : 0 ≤ lam)
    (hgamma : 0 ≤ gamma) {phi : ℝ → ℝ} (hphi : Differentiable ℝ phi)
    (hbot : Tendsto phi atBot (nhds (-gamma))) (htop : Tendsto phi atTop (nhds gamma))
    (hint_bog : Integrable (fun x ↦ (deriv phi x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2))
    (hint_top : Integrable (fun x ↦ Real.sqrt lam * deriv phi x * (phi x ^ 2 - gamma ^ 2))) :
    phi4TotalEnergy lam gamma phi ≥
      (2 * Real.sqrt lam / 3) * gamma ^ 2 * |phi4TopologicalCharge (-gamma) gamma| := by
  rw [phi4TotalEnergy_eq_bogomolny_kink_sector hlam hgamma hphi hbot htop hint_bog hint_top]
  have hsq : 0 ≤ (1 / 2 : ℝ) *
      (∫ x : ℝ, (deriv phi x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2) := by
    have hi : 0 ≤ ∫ x : ℝ, (deriv phi x + Real.sqrt lam * (phi x ^ 2 - gamma ^ 2)) ^ 2 :=
      integral_nonneg fun x ↦ sq_nonneg _
    linarith
  linarith

/-! ### First-Order Bogomolny Equation Implies Second-Order Euler–Lagrange -/

/-- First-order Bogomolny (BPS) equation $\phi'(x) = \sqrt{\lambda}(\gamma^2 - \phi(x)^2)$
for the 1D scalar $\phi^4$ theory. -/
noncomputable def IsPhi4Bogomolny (lam gamma : ℝ) (phi : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, deriv phi x = Real.sqrt lam * (gamma ^ 2 - phi x ^ 2)

/-- Definitional unfolding lemma for `IsPhi4Bogomolny`. -/
theorem isPhi4Bogomolny_def (lam gamma : ℝ) (phi : ℝ → ℝ) :
    IsPhi4Bogomolny lam gamma phi ↔
      ∀ x : ℝ, deriv phi x = Real.sqrt lam * (gamma ^ 2 - phi x ^ 2) := by
  unfold IsPhi4Bogomolny
  rfl

/-- Simplification equivalence for `IsPhi4Bogomolny`. -/
@[simp]
theorem isPhi4Bogomolny_iff (lam gamma : ℝ) (phi : ℝ → ℝ) :
    IsPhi4Bogomolny lam gamma phi ↔
      ∀ x : ℝ, deriv phi x = Real.sqrt lam * (gamma ^ 2 - phi x ^ 2) :=
  isPhi4Bogomolny_def lam gamma phi

/-- Every differentiable solution of the first-order Bogomolny equation satisfies the
second-order Euler–Lagrange equation for $\lambda \ge 0$. -/
theorem phi4EulerLagrange_of_isPhi4Bogomolny {lam : ℝ} (hlam : 0 ≤ lam) (gamma : ℝ)
    {phi : ℝ → ℝ} (hphi : Differentiable ℝ phi) (hbog : IsPhi4Bogomolny lam gamma phi)
    (x : ℝ) :
    phi4EulerLagrange lam gamma phi x := by
  rw [phi4EulerLagrange_def]
  have hfun : deriv phi = fun y ↦ Real.sqrt lam * (gamma ^ 2 - phi y ^ 2) := funext hbog
  have hd1 : HasDerivAt (fun y ↦ Real.sqrt lam * (gamma ^ 2 - phi y ^ 2))
      (Real.sqrt lam * (-(2 * phi x * deriv phi x))) x := by
    have hp2 : HasDerivAt (fun y : ℝ ↦ phi y ^ 2) (2 * phi x * deriv phi x) x := by
      simpa [pow_one] using (hphi x).hasDerivAt.fun_pow 2
    exact (hp2.const_sub (gamma ^ 2)).const_mul (Real.sqrt lam)
  rw [hfun, hd1.deriv, hbog x]
  have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
  calc
    Real.sqrt lam * -(2 * phi x * (Real.sqrt lam * (gamma ^ 2 - phi x ^ 2)))
        = 2 * (Real.sqrt lam * Real.sqrt lam) * phi x * (phi x ^ 2 - gamma ^ 2) := by ring
    _ = 2 * lam * phi x * (phi x ^ 2 - gamma ^ 2) := by rw [hsq]

/-! ### Explicit Kink Solution -/

/-- Explicit 1D scalar $\phi^4$ kink configuration
$\phi(x) = \gamma \tanh(\gamma \sqrt{\lambda}(x - x_0))$ centered at $x_0$. -/
noncomputable def phi4Kink (lam gamma x0 x : ℝ) : ℝ :=
  gamma * Real.tanh (gamma * Real.sqrt lam * (x - x0))

/-- Definitional unfolding lemma for `phi4Kink`. -/
theorem phi4Kink_def (lam gamma x0 x : ℝ) :
    phi4Kink lam gamma x0 x = gamma * Real.tanh (gamma * Real.sqrt lam * (x - x0)) := by
  unfold phi4Kink
  rfl

/-- Evaluation simp lemma for `phi4Kink`. -/
@[simp]
theorem phi4Kink_apply (lam gamma x0 x : ℝ) :
    phi4Kink lam gamma x0 x = gamma * Real.tanh (gamma * Real.sqrt lam * (x - x0)) :=
  phi4Kink_def lam gamma x0 x

/-- Real-analytic smoothness ($C^\omega$, i.e. `ContDiff ℝ ⊤`) of the $\phi^4$ kink. -/
theorem contDiff_phi4Kink (lam gamma x0 : ℝ) :
    ContDiff ℝ ⊤ (phi4Kink lam gamma x0) := by
  have hfun : phi4Kink lam gamma x0 =
      fun x : ℝ ↦ gamma * Real.tanh (gamma * Real.sqrt lam * (x - x0)) := by
    ext x
    exact phi4Kink_def lam gamma x0 x
  rw [hfun]
  have haff : ContDiff ℝ ⊤ (fun x : ℝ ↦ gamma * Real.sqrt lam * (x - x0)) := by
    fun_prop
  exact contDiff_const.mul (Real.contDiff_tanh.comp haff)

/-- Pointwise derivative of the $\phi^4$ kink via $\tanh' = \mathrm{sech}^2$. -/
theorem hasDerivAt_phi4Kink (lam gamma x0 x : ℝ) :
    HasDerivAt (phi4Kink lam gamma x0)
      (gamma ^ 2 * Real.sqrt lam / Real.cosh (gamma * Real.sqrt lam * (x - x0)) ^ 2) x := by
  have hfun : phi4Kink lam gamma x0 =
      fun y : ℝ ↦ gamma * Real.tanh (gamma * Real.sqrt lam * (y - x0)) := by
    ext y
    exact phi4Kink_def lam gamma x0 y
  rw [hfun]
  have harg : HasDerivAt (fun y : ℝ ↦ gamma * Real.sqrt lam * (y - x0))
      (gamma * Real.sqrt lam) x := by
    simpa using ((hasDerivAt_id x).sub_const x0).const_mul (gamma * Real.sqrt lam)
  have htanh : HasDerivAt (Real.tanh ∘ fun y : ℝ ↦ gamma * Real.sqrt lam * (y - x0))
      ((1 / Real.cosh (gamma * Real.sqrt lam * (x - x0)) ^ 2) * (gamma * Real.sqrt lam)) x :=
    (Real.hasDerivAt_tanh (gamma * Real.sqrt lam * (x - x0))).comp x harg
  dsimp only [Function.comp_def] at htanh
  have hmul : HasDerivAt (fun y : ℝ ↦ gamma * Real.tanh (gamma * Real.sqrt lam * (y - x0)))
      (gamma * ((1 / Real.cosh (gamma * Real.sqrt lam * (x - x0)) ^ 2) *
        (gamma * Real.sqrt lam))) x :=
    htanh.const_mul gamma
  convert hmul using 1
  ring

/-- The explicit kink $\phi(x) = \gamma \tanh(\gamma\sqrt{\lambda}(x - x_0))$ solves the
first-order Bogomolny equation $\phi'(x) = \sqrt{\lambda}(\gamma^2 - \phi(x)^2)$. -/
theorem isPhi4Bogomolny_phi4Kink (lam gamma x0 : ℝ) :
    IsPhi4Bogomolny lam gamma (phi4Kink lam gamma x0) := by
  intro x
  rw [(hasDerivAt_phi4Kink lam gamma x0 x).deriv, phi4Kink_def]
  have hsech : 1 / Real.cosh (gamma * Real.sqrt lam * (x - x0)) ^ 2 =
      1 - Real.tanh (gamma * Real.sqrt lam * (x - x0)) ^ 2 :=
    (Real.one_sub_tanh_sq (gamma * Real.sqrt lam * (x - x0))).symm
  calc
    gamma ^ 2 * Real.sqrt lam / Real.cosh (gamma * Real.sqrt lam * (x - x0)) ^ 2
        = gamma ^ 2 * Real.sqrt lam *
            (1 / Real.cosh (gamma * Real.sqrt lam * (x - x0)) ^ 2) := by ring
    _ = gamma ^ 2 * Real.sqrt lam *
          (1 - Real.tanh (gamma * Real.sqrt lam * (x - x0)) ^ 2) := by rw [hsech]
    _ = Real.sqrt lam *
          (gamma ^ 2 - (gamma * Real.tanh (gamma * Real.sqrt lam * (x - x0))) ^ 2) := by ring

/-- The explicit kink solves the second-order scalar $\phi^4$ Euler–Lagrange equation. -/
theorem phi4EulerLagrange_phi4Kink {lam : ℝ} (hlam : 0 ≤ lam) (gamma x0 x : ℝ) :
    phi4EulerLagrange lam gamma (phi4Kink lam gamma x0) x :=
  phi4EulerLagrange_of_isPhi4Bogomolny hlam gamma
    ((contDiff_phi4Kink lam gamma x0).differentiable (by simp))
    (isPhi4Bogomolny_phi4Kink lam gamma x0) x

private lemma tendsto_kink_arg_atTop {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma)
    (x0 : ℝ) :
    Tendsto (fun x : ℝ ↦ gamma * Real.sqrt lam * (x - x0)) atTop atTop := by
  have hc : 0 < gamma * Real.sqrt lam := mul_pos hgamma (Real.sqrt_pos.mpr hlam)
  exact (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hc

private lemma tendsto_kink_arg_atBot {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma)
    (x0 : ℝ) :
    Tendsto (fun x : ℝ ↦ gamma * Real.sqrt lam * (x - x0)) atBot atBot := by
  have hc : 0 < gamma * Real.sqrt lam := mul_pos hgamma (Real.sqrt_pos.mpr hlam)
  exact (tendsto_id.atBot_add tendsto_const_nhds).const_mul_atBot hc

/-- Right asymptotic vacuum limit $\lim_{x \to +\infty} \phi_{\mathrm{kink}}(x) = \gamma$. -/
theorem tendsto_phi4Kink_atTop {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma) (x0 : ℝ) :
    Tendsto (phi4Kink lam gamma x0) atTop (nhds gamma) := by
  have hfun : phi4Kink lam gamma x0 =
      fun x : ℝ ↦ gamma * Real.tanh (gamma * Real.sqrt lam * (x - x0)) := by
    ext x
    exact phi4Kink_def lam gamma x0 x
  rw [hfun]
  have h1 : Tendsto (fun x : ℝ ↦ Real.tanh (gamma * Real.sqrt lam * (x - x0))) atTop (nhds 1) :=
    Real.tendsto_tanh_atTop.comp (tendsto_kink_arg_atTop hlam hgamma x0)
  have hmul : Tendsto (fun x : ℝ ↦ gamma * Real.tanh (gamma * Real.sqrt lam * (x - x0)))
      atTop (nhds (gamma * 1)) := h1.const_mul gamma
  rw [mul_one] at hmul
  exact hmul

/-- Left asymptotic vacuum limit $\lim_{x \to -\infty} \phi_{\mathrm{kink}}(x) = -\gamma$. -/
theorem tendsto_phi4Kink_atBot {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma) (x0 : ℝ) :
    Tendsto (phi4Kink lam gamma x0) atBot (nhds (-gamma)) := by
  have hfun : phi4Kink lam gamma x0 =
      fun x : ℝ ↦ gamma * Real.tanh (gamma * Real.sqrt lam * (x - x0)) := by
    ext x
    exact phi4Kink_def lam gamma x0 x
  rw [hfun]
  have h1 : Tendsto (fun x : ℝ ↦ Real.tanh (gamma * Real.sqrt lam * (x - x0))) atBot (nhds (-1)) :=
    Real.tendsto_tanh_atBot.comp (tendsto_kink_arg_atBot hlam hgamma x0)
  have hmul : Tendsto (fun x : ℝ ↦ gamma * Real.tanh (gamma * Real.sqrt lam * (x - x0)))
      atBot (nhds (gamma * -1)) := h1.const_mul gamma
  rw [mul_neg_one] at hmul
  exact hmul

/-- Equipartition of kinetic and potential energy densities along the $\phi^4$ kink:
$\mathcal{E}[\phi_{\mathrm{kink}}](x) = (\phi_{\mathrm{kink}}'(x))^2$. -/
theorem phi4EnergyDensity_phi4Kink {lam : ℝ} (hlam : 0 ≤ lam) (gamma x0 x : ℝ) :
    phi4EnergyDensity lam gamma (phi4Kink lam gamma x0) x =
      (deriv (phi4Kink lam gamma x0) x) ^ 2 := by
  rw [phi4EnergyDensity_def, isPhi4Bogomolny_phi4Kink lam gamma x0 x]
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam
  calc
    (1 / 2) * (Real.sqrt lam * (gamma ^ 2 - phi4Kink lam gamma x0 x ^ 2)) ^ 2 +
        (lam / 2) * (phi4Kink lam gamma x0 x ^ 2 - gamma ^ 2) ^ 2
        = (1 / 2) * (Real.sqrt lam ^ 2 * (gamma ^ 2 - phi4Kink lam gamma x0 x ^ 2) ^ 2) +
            (lam / 2) * (phi4Kink lam gamma x0 x ^ 2 - gamma ^ 2) ^ 2 := by ring
    _ = (1 / 2) * (lam * (gamma ^ 2 - phi4Kink lam gamma x0 x ^ 2) ^ 2) +
          (lam / 2) * (phi4Kink lam gamma x0 x ^ 2 - gamma ^ 2) ^ 2 := by rw [hsq]
    _ = Real.sqrt lam ^ 2 * (gamma ^ 2 - phi4Kink lam gamma x0 x ^ 2) ^ 2 := by
          rw [hsq]; ring
    _ = (Real.sqrt lam * (gamma ^ 2 - phi4Kink lam gamma x0 x ^ 2)) ^ 2 := by ring

private lemma phi4EnergyDensity_phi4Kink_eq_neg_mul {lam : ℝ} (hlam : 0 ≤ lam) (gamma x0 x : ℝ) :
    phi4EnergyDensity lam gamma (phi4Kink lam gamma x0) x =
      -(Real.sqrt lam * deriv (phi4Kink lam gamma x0) x *
        (phi4Kink lam gamma x0 x ^ 2 - gamma ^ 2)) := by
  have h1 : phi4EnergyDensity lam gamma (phi4Kink lam gamma x0) x =
      Real.sqrt lam ^ 2 * (gamma ^ 2 - phi4Kink lam gamma x0 x ^ 2) ^ 2 := by
    rw [phi4EnergyDensity_eq_bogomolny_add hlam gamma (phi4Kink lam gamma x0) x,
      isPhi4Bogomolny_phi4Kink lam gamma x0 x]
    ring
  have h2 : -(Real.sqrt lam * deriv (phi4Kink lam gamma x0) x *
      (phi4Kink lam gamma x0 x ^ 2 - gamma ^ 2)) =
      Real.sqrt lam ^ 2 * (gamma ^ 2 - phi4Kink lam gamma x0 x ^ 2) ^ 2 := by
    rw [isPhi4Bogomolny_phi4Kink lam gamma x0 x]
    ring
  exact h1.trans h2.symm

private lemma integrable_of_hasDerivAt_nonneg_of_tendsto {F F' : ℝ → ℝ} {m n : ℝ}
    (hF : ∀ x : ℝ, HasDerivAt F (F' x) x) (hF'_cont : Continuous F')
    (hF'_nonneg : ∀ x : ℝ, 0 ≤ F' x) (hbot : Tendsto F atBot (nhds m))
    (htop : Tendsto F atTop (nhds n)) :
    Integrable F' := by
  refine integrable_of_intervalIntegral_norm_tendsto (n - m)
    (fun R : ℝ ↦ hF'_cont.integrableOn_Ioc)
    tendsto_neg_atTop_atBot tendsto_id ?_
  have heq : ∀ R : ℝ, ∫ x in (-R)..R, ‖F' x‖ = F R - F (-R) := by
    intro R
    have hnorm : ∫ x in (-R)..R, ‖F' x‖ = ∫ x in (-R)..R, F' x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      exact Real.norm_of_nonneg (hF'_nonneg x)
    rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      (hF'_cont.intervalIntegrable _ _)]
  exact (htop.sub (hbot.comp tendsto_neg_atTop_atBot)).congr (fun R ↦ (heq R).symm)

/-- Integrability of the $\phi^4$ kink energy density on $\mathbb{R}$. -/
theorem integrable_phi4EnergyDensity_phi4Kink {lam gamma : ℝ} (hlam : 0 < lam)
    (hgamma : 0 < gamma) (x0 : ℝ) :
    Integrable (phi4EnergyDensity lam gamma (phi4Kink lam gamma x0)) := by
  have hdiff : Differentiable ℝ (phi4Kink lam gamma x0) :=
    (contDiff_phi4Kink lam gamma x0).differentiable (by simp)
  have hW_cont : Continuous (phi4Superpotential lam gamma) :=
    continuous_iff_continuousAt.mpr fun q ↦ (hasDerivAt_phi4Superpotential lam gamma q).continuousAt
  refine integrable_of_hasDerivAt_nonneg_of_tendsto
    (F := fun x ↦ -phi4Superpotential lam gamma (phi4Kink lam gamma x0 x))
    (m := -phi4Superpotential lam gamma (-gamma))
    (n := -phi4Superpotential lam gamma gamma) ?_ ?_
    (phi4EnergyDensity_nonneg hlam.le gamma _)
    ((hW_cont.neg.tendsto (-gamma)).comp (tendsto_phi4Kink_atBot hlam hgamma x0))
    ((hW_cont.neg.tendsto gamma).comp (tendsto_phi4Kink_atTop hlam hgamma x0))
  · intro x
    have hd : HasDerivAt (fun y ↦ -phi4Superpotential lam gamma (phi4Kink lam gamma x0 y))
        (-(Real.sqrt lam * deriv (phi4Kink lam gamma x0) x *
          (phi4Kink lam gamma x0 x ^ 2 - gamma ^ 2))) x :=
      (hasDerivAt_phi4Superpotential_comp lam gamma (hdiff x).hasDerivAt).neg
    rwa [← phi4EnergyDensity_phi4Kink_eq_neg_mul hlam.le gamma x0 x] at hd
  · have hcongr : phi4EnergyDensity lam gamma (phi4Kink lam gamma x0) =
        fun x ↦ (gamma ^ 2 * Real.sqrt lam /
          Real.cosh (gamma * Real.sqrt lam * (x - x0)) ^ 2) ^ 2 := by
      ext x
      rw [phi4EnergyDensity_phi4Kink hlam.le, (hasDerivAt_phi4Kink lam gamma x0 x).deriv]
    rw [hcongr]
    refine Continuous.pow ?_ 2
    refine Continuous.div continuous_const ?_ fun x ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'
    fun_prop

/-- Exact total energy $E[\phi_{\mathrm{kink}}] = \frac{4\sqrt{\lambda}}{3}\gamma^3$
of the 1D scalar $\phi^4$ kink solution. -/
theorem phi4TotalEnergy_phi4Kink {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma)
    (x0 : ℝ) :
    phi4TotalEnergy lam gamma (phi4Kink lam gamma x0) = (4 * Real.sqrt lam / 3) * gamma ^ 3 := by
  have hdiff : Differentiable ℝ (phi4Kink lam gamma x0) :=
    (contDiff_phi4Kink lam gamma x0).differentiable (by simp)
  have hW_cont : Continuous (phi4Superpotential lam gamma) :=
    continuous_iff_continuousAt.mpr fun q ↦ (hasDerivAt_phi4Superpotential lam gamma q).continuousAt
  have hcongr : phi4TotalEnergy lam gamma (phi4Kink lam gamma x0) =
      ∫ x : ℝ, -(Real.sqrt lam * deriv (phi4Kink lam gamma x0) x *
        (phi4Kink lam gamma x0 x ^ 2 - gamma ^ 2)) := by
    rw [phi4TotalEnergy_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact phi4EnergyDensity_phi4Kink_eq_neg_mul hlam.le gamma x0 x
  rw [hcongr]
  have hint_top :
      Integrable (fun x : ℝ ↦ -(Real.sqrt lam * deriv (phi4Kink lam gamma x0) x *
        (phi4Kink lam gamma x0 x ^ 2 - gamma ^ 2))) := by
    convert integrable_phi4EnergyDensity_phi4Kink hlam hgamma x0 using 1
    ext x
    exact (phi4EnergyDensity_phi4Kink_eq_neg_mul hlam.le gamma x0 x).symm
  have hftc := integral_of_hasDerivAt_of_tendsto
    (f := fun x ↦ -phi4Superpotential lam gamma (phi4Kink lam gamma x0 x))
    (fun x ↦ (hasDerivAt_phi4Superpotential_comp lam gamma (hdiff x).hasDerivAt).neg)
    hint_top
    ((hW_cont.neg.tendsto (-gamma)).comp (tendsto_phi4Kink_atBot hlam hgamma x0))
    ((hW_cont.neg.tendsto gamma).comp (tendsto_phi4Kink_atTop hlam hgamma x0))
  simp only [Pi.neg_apply] at hftc
  rw [hftc, phi4Superpotential_at_gamma, phi4Superpotential_at_neg_gamma]
  ring

/-- Saturation of the Bogomolny topological lower bound by the explicit kink solution:
$E[\phi_{\mathrm{kink}}] = \frac{2\sqrt{\lambda}}{3}\gamma^2 |Q|$. -/
theorem phi4TotalEnergy_phi4Kink_eq_bogomolny_bound {lam gamma : ℝ} (hlam : 0 < lam)
    (hgamma : 0 < gamma) (x0 : ℝ) :
    phi4TotalEnergy lam gamma (phi4Kink lam gamma x0) =
      (2 * Real.sqrt lam / 3) * gamma ^ 2 * |phi4TopologicalCharge (-gamma) gamma| := by
  rw [phi4TotalEnergy_phi4Kink hlam hgamma x0,
    ← neg_sub_phi4Superpotential_kink_sector lam hgamma.le,
    phi4Superpotential_at_gamma, phi4Superpotential_at_neg_gamma]
  ring

end Papers.arxiv_2308_09172

end
