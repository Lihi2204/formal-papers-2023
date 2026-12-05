module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "New classical integrable systems from generalized $T\bar{T}$-deformations",
   arXiv:2311.06369 (v1), https://arxiv.org/abs/2311.06369v1, DOI:
   https://doi.org/10.1103/PhysRevLett.132.251602. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Dynamics.Hamiltonian.ActionAngle
public import TauCeti.Geometry.Symplectic.Cotangent.GeneratingFunction.Legendre
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# Core Definitions for Semiclassical Bethe Systems and Generalized $T\bar{T}$-Deformations

Canonical definitions for the $N$-particle semiclassical Bethe systems introduced in
Doyon, Hübner, and Yoshimura (`arXiv:2311.06369v1`, compiled in `main.tex`), built on
`EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)` and `TauCeti.stdSymplecticForm`.

## Main declarations

- `PhaseSpace`, `posCoord`, `momCoord`, `freeHamiltonian`: canonical $N$-particle phase space,
  coordinate projections, and free-particle Hamiltonian (`main.tex` line 200).
- `IsSymmetricKernel`, `HasShortRangeDecay`: kernel symmetry $\psi(-x, -\theta) = \psi(x, \theta)$
  and spatial decay $|x|\partial_x\psi(x, \theta) \to 0$ (`main.tex` line 202).
- `generatingFunction`, `asymptoticPosMap`, `physicalMomMap`, `IsCanonicalRelated`:
  generating function $\Phi^{[\psi]}(\bm{x}, \bm{\theta})$
  and canonical transformation equations.
- `deformedHamiltonian`, `quasiPotential`, `conservedCharge`, `chargeQuasiPotential`:
  deformed Hamiltonian $H^{[\psi]}(\bm{x}, \bm{p})$ and conserved charges $Q_a$.
- `twoBodyShift`, `factorisedScatteringShift`, `effectiveSpaceFactor`: two-body scattering shift
  $\varphi(\theta)$, factorised shift $\omega_i(\bm{\theta})$, and metric factor $K_i$.
- `ttbarDeformedKernel`, `finiteVolumeTBAOperator`, `infiniteVolumeTBAOperator`,
  `dressedMomentum`, `physicalMomentumDensity`, `ghdEffectiveVelocityOperator`, `IsGHDSolution`:
  generalized $T\bar{T}$-deformed kernel, finite/infinite-volume TBA operators, dressed momentum,
  and generalized hydrodynamics operators.

## Source correspondence

- `main.tex` lines 200–305.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06369

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

/-- Real sign function $\mathrm{sgn}(x) \in \{-1, 0, 1\}$. -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

lemma realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 :=
  rfl

@[simp]
lemma realSign_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign, hx]

@[simp]
lemma realSign_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  have hnot : ¬ (0 < x) := not_lt.mpr hx.le
  simp [realSign, hnot, hx]

@[simp]
lemma realSign_zero : realSign 0 = 0 := by
  simp [realSign]

@[simp]
lemma realSign_neg_arg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    simp [realSign_neg hx, realSign_pos hpos]
  · simp
  · have hneg : -x < 0 := neg_lt_zero.mpr hx
    simp [realSign_pos hx, realSign_neg hneg]

/-- The $N$-particle classical phase space $\mathbb{R}^{2N}$ realized as
$\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ N) \times
\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ N)$. -/
abbrev PhaseSpace (N : ℕ) :=
  EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)

/-- The canonical symplectic form $\sum_{i=1}^N \mathrm{d}q_i \wedge \mathrm{d}p_i$ on the
$N$-particle phase space. -/
def phaseSymplecticForm (N : ℕ) : TauCeti.SymplecticForm (PhaseSpace N) :=
  TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))

lemma phaseSymplecticForm_def (N : ℕ) :
    phaseSymplecticForm N = TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N)) :=
  rfl

@[simp]
lemma phaseSymplecticForm_apply {N : ℕ} (u w : PhaseSpace N) :
    phaseSymplecticForm N u w = ⟪u.1, w.2⟫_ℝ - ⟪u.2, w.1⟫_ℝ :=
  TauCeti.stdSymplecticForm_apply u w

/-- The $i$-th position coordinate $q_i$ on phase space. -/
def posCoord {N : ℕ} (i : Fin N) (z : PhaseSpace N) : ℝ :=
  z.1.ofLp i

lemma posCoord_def {N : ℕ} (i : Fin N) (z : PhaseSpace N) :
    posCoord i z = z.1.ofLp i :=
  rfl

@[simp]
lemma posCoord_mk {N : ℕ} (i : Fin N) (q p : EuclideanSpace ℝ (Fin N)) :
    posCoord i (q, p) = q.ofLp i :=
  rfl

/-- The $i$-th momentum coordinate $p_i$ on phase space. -/
def momCoord {N : ℕ} (i : Fin N) (z : PhaseSpace N) : ℝ :=
  z.2.ofLp i

lemma momCoord_def {N : ℕ} (i : Fin N) (z : PhaseSpace N) :
    momCoord i z = z.2.ofLp i :=
  rfl

@[simp]
lemma momCoord_mk {N : ℕ} (i : Fin N) (q p : EuclideanSpace ℝ (Fin N)) :
    momCoord i (q, p) = p.ofLp i :=
  rfl

/-- The free-particle Hamiltonian $H(\bm{y}, \bm{\theta}) = \sum_{i=1}^N \theta_i^2 / 2$. -/
def freeHamiltonian {N : ℕ} (z : PhaseSpace N) : ℝ :=
  ∑ i : Fin N, (z.2.ofLp i) ^ 2 / 2

lemma freeHamiltonian_def {N : ℕ} (z : PhaseSpace N) :
    freeHamiltonian z = ∑ i : Fin N, (z.2.ofLp i) ^ 2 / 2 :=
  rfl

@[simp]
lemma freeHamiltonian_mk {N : ℕ} (y θ : EuclideanSpace ℝ (Fin N)) :
    freeHamiltonian (y, θ) = ∑ i : Fin N, (θ.ofLp i) ^ 2 / 2 :=
  rfl

/-- Connection between `freeHamiltonian` and `Dynamics.integrableHamiltonian` of
`Dynamics.kineticHamiltonian`. -/
theorem freeHamiltonian_eq_integrableHamiltonian {N : ℕ} (z : PhaseSpace N) :
    freeHamiltonian z =
      Dynamics.integrableHamiltonian
        (Dynamics.kineticHamiltonian (V := EuclideanSpace ℝ (Fin N))) z := by
  rw [freeHamiltonian_def, Dynamics.integrableHamiltonian_def, Dynamics.kineticHamiltonian_def,
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Partial derivative $\partial_x \psi(x, \theta)$ of a two-variable kernel with respect to its
first argument. -/
def partialX (ψ : ℝ × ℝ → ℝ) (x θ : ℝ) : ℝ :=
  deriv (fun u ↦ ψ (u, θ)) x

lemma partialX_def (ψ : ℝ × ℝ → ℝ) (x θ : ℝ) :
    partialX ψ x θ = deriv (fun u ↦ ψ (u, θ)) x :=
  rfl

/-- Partial derivative $\partial_\theta \psi(x, \theta)$ of a two-variable kernel with respect to
its second argument. -/
def partialTheta (ψ : ℝ × ℝ → ℝ) (x θ : ℝ) : ℝ :=
  deriv (fun v ↦ ψ (x, v)) θ

lemma partialTheta_def (ψ : ℝ × ℝ → ℝ) (x θ : ℝ) :
    partialTheta ψ x θ = deriv (fun v ↦ ψ (x, v)) θ :=
  rfl

/-- Mixed partial derivative $\partial_\theta \partial_x \psi(x, \theta)$. -/
def mixedPartial (ψ : ℝ × ℝ → ℝ) (x θ : ℝ) : ℝ :=
  partialTheta (Function.uncurry (partialX ψ)) x θ

lemma mixedPartial_def (ψ : ℝ × ℝ → ℝ) (x θ : ℝ) :
    mixedPartial ψ x θ = partialTheta (Function.uncurry (partialX ψ)) x θ :=
  rfl

/-- Inversion symmetry $\psi(-x, -\theta) = \psi(x, \theta)$ of the interaction kernel. -/
def IsSymmetricKernel (ψ : ℝ × ℝ → ℝ) : Prop :=
  ∀ x θ : ℝ, ψ (-x, -θ) = ψ (x, θ)

lemma isSymmetricKernel_def (ψ : ℝ × ℝ → ℝ) :
    IsSymmetricKernel ψ = ∀ x θ : ℝ, ψ (-x, -θ) = ψ (x, θ) :=
  rfl

@[simp]
lemma isSymmetricKernel_iff {ψ : ℝ × ℝ → ℝ} :
    IsSymmetricKernel ψ ↔ ∀ x θ : ℝ, ψ (-x, -θ) = ψ (x, θ) :=
  Iff.rfl

/-- Spatial decay condition $|x|\,\partial_x \psi(x, \theta) \to 0$ as $|x| \to \infty$. -/
def HasShortRangeDecay (ψ : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ : ℝ,
    Tendsto (fun x : ℝ ↦ |x| * partialX ψ x θ) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ |x| * partialX ψ x θ) atBot (𝓝 0)

lemma hasShortRangeDecay_def (ψ : ℝ × ℝ → ℝ) :
    HasShortRangeDecay ψ =
      ∀ θ : ℝ,
        Tendsto (fun x : ℝ ↦ |x| * partialX ψ x θ) atTop (𝓝 0) ∧
        Tendsto (fun x : ℝ ↦ |x| * partialX ψ x θ) atBot (𝓝 0) :=
  rfl

@[simp]
lemma hasShortRangeDecay_iff {ψ : ℝ × ℝ → ℝ} :
    HasShortRangeDecay ψ ↔
      ∀ θ : ℝ,
        Tendsto (fun x : ℝ ↦ |x| * partialX ψ x θ) atTop (𝓝 0) ∧
        Tendsto (fun x : ℝ ↦ |x| * partialX ψ x θ) atBot (𝓝 0) :=
  Iff.rfl

/-- The generating function
$\Phi^{[\psi]}(\bm{x}, \bm{\theta}) = \sum_i x_i \theta_i + \frac{1}{2}\sum_{i,j}
\psi(x_i - x_j, \theta_i - \theta_j)$ of the canonical transformation. -/
def generatingFunction {N : ℕ} (ψ : ℝ × ℝ → ℝ)
    (x θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∑ i : Fin N, x.ofLp i * θ.ofLp i) +
    (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ψ (x.ofLp i - x.ofLp j, θ.ofLp i - θ.ofLp j)

lemma generatingFunction_def {N : ℕ} (ψ : ℝ × ℝ → ℝ)
    (x θ : EuclideanSpace ℝ (Fin N)) :
    generatingFunction ψ x θ =
      (∑ i : Fin N, x.ofLp i * θ.ofLp i) +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ψ (x.ofLp i - x.ofLp j, θ.ofLp i - θ.ofLp j) :=
  rfl

/-- The asymptotic position map
$y_i(\bm{x}, \bm{\theta}) = x_i + \sum_{j \neq i} \partial_\theta \psi(x_i - x_j,
\theta_i - \theta_j)$. -/
def asymptoticPosMap {N : ℕ} (ψ : ℝ × ℝ → ℝ)
    (x θ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦
    x.ofLp i +
      ∑ j ∈ Finset.univ.erase i, partialTheta ψ (x.ofLp i - x.ofLp j) (θ.ofLp i - θ.ofLp j)

lemma asymptoticPosMap_def {N : ℕ} (ψ : ℝ × ℝ → ℝ)
    (x θ : EuclideanSpace ℝ (Fin N)) :
    asymptoticPosMap ψ x θ =
      WithLp.toLp 2 fun i : Fin N ↦
        x.ofLp i +
          ∑ j ∈ Finset.univ.erase i, partialTheta ψ (x.ofLp i - x.ofLp j) (θ.ofLp i - θ.ofLp j) :=
  rfl

@[simp]
lemma asymptoticPosMap_ofLp {N : ℕ} (ψ : ℝ × ℝ → ℝ)
    (x θ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (asymptoticPosMap ψ x θ).ofLp i =
      x.ofLp i +
        ∑ j ∈ Finset.univ.erase i, partialTheta ψ (x.ofLp i - x.ofLp j) (θ.ofLp i - θ.ofLp j) :=
  rfl

/-- The physical momentum map
$p_i(\bm{x}, \bm{\theta}) = \theta_i + \sum_{j \neq i} \partial_x \psi(x_i - x_j,
\theta_i - \theta_j)$. -/
def physicalMomMap {N : ℕ} (ψ : ℝ × ℝ → ℝ)
    (x θ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦
    θ.ofLp i +
      ∑ j ∈ Finset.univ.erase i, partialX ψ (x.ofLp i - x.ofLp j) (θ.ofLp i - θ.ofLp j)

lemma physicalMomMap_def {N : ℕ} (ψ : ℝ × ℝ → ℝ)
    (x θ : EuclideanSpace ℝ (Fin N)) :
    physicalMomMap ψ x θ =
      WithLp.toLp 2 fun i : Fin N ↦
        θ.ofLp i +
          ∑ j ∈ Finset.univ.erase i, partialX ψ (x.ofLp i - x.ofLp j) (θ.ofLp i - θ.ofLp j) :=
  rfl

@[simp]
lemma physicalMomMap_ofLp {N : ℕ} (ψ : ℝ × ℝ → ℝ)
    (x θ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (physicalMomMap ψ x θ).ofLp i =
      θ.ofLp i +
        ∑ j ∈ Finset.univ.erase i, partialX ψ (x.ofLp i - x.ofLp j) (θ.ofLp i - θ.ofLp j) :=
  rfl

/-- Relation between physical coordinates $(\bm{x}, \bm{p})$ and asymptotic coordinates
$(\bm{y}, \bm{\theta})$ induced by $\Phi^{[\psi]}$. -/
def IsCanonicalRelated {N : ℕ} (ψ : ℝ × ℝ → ℝ) (xp yθ : PhaseSpace N) : Prop :=
  yθ.1 = asymptoticPosMap ψ xp.1 yθ.2 ∧ xp.2 = physicalMomMap ψ xp.1 yθ.2

lemma isCanonicalRelated_def {N : ℕ} (ψ : ℝ × ℝ → ℝ) (xp yθ : PhaseSpace N) :
    IsCanonicalRelated ψ xp yθ =
      (yθ.1 = asymptoticPosMap ψ xp.1 yθ.2 ∧ xp.2 = physicalMomMap ψ xp.1 yθ.2) :=
  rfl

@[simp]
lemma isCanonicalRelated_iff {N : ℕ} {ψ : ℝ × ℝ → ℝ} {xp yθ : PhaseSpace N} :
    IsCanonicalRelated ψ xp yθ ↔
      yθ.1 = asymptoticPosMap ψ xp.1 yθ.2 ∧ xp.2 = physicalMomMap ψ xp.1 yθ.2 :=
  Iff.rfl

/-- The deformed Hamiltonian
$H^{[\psi]}(\bm{x}, \bm{p}) = \sum_{i=1}^N \theta_i(\bm{x}, \bm{p})^2 / 2$
expressed in terms of an inverse asymptotic momentum map $\bm{\theta}(\bm{x}, \bm{p})$. -/
def deformedHamiltonian {N : ℕ}
    (θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)) (xp : PhaseSpace N) : ℝ :=
  ∑ i : Fin N, ((θMap xp).ofLp i) ^ 2 / 2

lemma deformedHamiltonian_def {N : ℕ}
    (θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)) (xp : PhaseSpace N) :
    deformedHamiltonian θMap xp = ∑ i : Fin N, ((θMap xp).ofLp i) ^ 2 / 2 :=
  rfl

/-- The quasi-potential
$V^{[\psi]}(\bm{x}, \bm{p}) = H^{[\psi]}(\bm{x}, \bm{p}) - \sum_{i=1}^N p_i^2 / 2$. -/
def quasiPotential {N : ℕ}
    (θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)) (xp : PhaseSpace N) : ℝ :=
  deformedHamiltonian θMap xp - ∑ i : Fin N, (xp.2.ofLp i) ^ 2 / 2

lemma quasiPotential_def {N : ℕ}
    (θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)) (xp : PhaseSpace N) :
    quasiPotential θMap xp =
      deformedHamiltonian θMap xp - ∑ i : Fin N, (xp.2.ofLp i) ^ 2 / 2 :=
  rfl

@[simp]
theorem deformedHamiltonian_eq_kinetic_add_quasiPotential {N : ℕ}
    (θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)) (xp : PhaseSpace N) :
    deformedHamiltonian θMap xp =
      (∑ i : Fin N, (xp.2.ofLp i) ^ 2 / 2) + quasiPotential θMap xp := by
  rw [quasiPotential_def]
  ring

/-- The $a$-th conserved charge $Q_a(\bm{x}, \bm{p}) = \sum_{i=1}^N \theta_i(\bm{x}, \bm{p})^a$. -/
def conservedCharge {N : ℕ}
    (θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)) (a : ℕ) (xp : PhaseSpace N) : ℝ :=
  ∑ i : Fin N, ((θMap xp).ofLp i) ^ a

lemma conservedCharge_def {N : ℕ}
    (θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)) (a : ℕ) (xp : PhaseSpace N) :
    conservedCharge θMap a xp = ∑ i : Fin N, ((θMap xp).ofLp i) ^ a :=
  rfl

/-- The $a$-th charge quasi-potential
$V_a^{[\psi]}(\bm{x}, \bm{p}) = Q_a(\bm{x}, \bm{p}) - \sum_{i=1}^N p_i^a$. -/
def chargeQuasiPotential {N : ℕ}
    (θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)) (a : ℕ) (xp : PhaseSpace N) : ℝ :=
  conservedCharge θMap a xp - ∑ i : Fin N, (xp.2.ofLp i) ^ a

lemma chargeQuasiPotential_def {N : ℕ}
    (θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)) (a : ℕ) (xp : PhaseSpace N) :
    chargeQuasiPotential θMap a xp =
      conservedCharge θMap a xp - ∑ i : Fin N, (xp.2.ofLp i) ^ a :=
  rfl

/-- The two-body scattering shift
$\varphi(\theta) = \lim_{x \to \infty} (\partial_\theta \psi(x, \theta) -
\partial_\theta \psi(-x, \theta))$. -/
def twoBodyShift (ψ : ℝ × ℝ → ℝ) (θ : ℝ) : ℝ :=
  limUnder atTop (fun x : ℝ ↦ partialTheta ψ x θ - partialTheta ψ (-x) θ)

lemma twoBodyShift_def (ψ : ℝ × ℝ → ℝ) (θ : ℝ) :
    twoBodyShift ψ θ = limUnder atTop (fun x : ℝ ↦ partialTheta ψ x θ - partialTheta ψ (-x) θ) :=
  rfl

/-- Factorised many-body scattering displacement
$\omega_i(\bm{\theta}) = \sum_{j \neq i} \mathrm{sgn}(\theta_j - \theta_i)
\varphi(\theta_i - \theta_j)$. -/
def factorisedScatteringShift {N : ℕ} (φ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, realSign (θ.ofLp j - θ.ofLp i) * φ (θ.ofLp i - θ.ofLp j)

lemma factorisedScatteringShift_def {N : ℕ} (φ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    factorisedScatteringShift φ θ i =
      ∑ j ∈ Finset.univ.erase i, realSign (θ.ofLp j - θ.ofLp i) * φ (θ.ofLp i - θ.ofLp j) :=
  rfl

/-- Effective space metric factor
$K_i(\bm{x}, \bm{\theta}) = 1 + \sum_{j \neq i} \partial_\theta \partial_x
\psi(x_i - x_j, \theta_i - \theta_j)$. -/
def effectiveSpaceFactor {N : ℕ} (ψ : ℝ × ℝ → ℝ)
    (x θ : EuclideanSpace ℝ (Fin N)) (i : Fin N) : ℝ :=
  1 + ∑ j ∈ Finset.univ.erase i, mixedPartial ψ (x.ofLp i - x.ofLp j) (θ.ofLp i - θ.ofLp j)

lemma effectiveSpaceFactor_def {N : ℕ} (ψ : ℝ × ℝ → ℝ)
    (x θ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    effectiveSpaceFactor ψ x θ i =
      1 + ∑ j ∈ Finset.univ.erase i, mixedPartial ψ (x.ofLp i - x.ofLp j) (θ.ofLp i - θ.ofLp j) :=
  rfl

/-- Generalized $T\bar{T}$-deformed kernel
$\psi^\lambda(x, \theta) = \lambda \int_{-\infty}^\infty \mathrm{d}x'\,
\mathrm{sgn}(x - x') w(x', \theta)$. -/
def ttbarDeformedKernel (w : ℝ × ℝ → ℝ) (lam x θ : ℝ) : ℝ :=
  lam * ∫ x' : ℝ, realSign (x - x') * w (x', θ)

lemma ttbarDeformedKernel_def (w : ℝ × ℝ → ℝ) (lam x θ : ℝ) :
    ttbarDeformedKernel w lam x θ = lam * ∫ x' : ℝ, realSign (x - x') * w (x', θ) :=
  rfl

/-- Finite-volume thermodynamic Bethe ansatz integral operator on $\mathbb{R} \times \mathbb{R}$. -/
def finiteVolumeTBAOperator (ψ : ℝ × ℝ → ℝ) (β : ℝ → ℝ → ℝ) (L : ℝ)
    (ε : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  β (z.1 / L) z.2 -
    ∫ z' : ℝ × ℝ, (1 / (2 * Real.pi)) * mixedPartial ψ (z.1 - z'.1) (z.2 - z'.2) *
      Real.exp (-ε z')

lemma finiteVolumeTBAOperator_def (ψ : ℝ × ℝ → ℝ) (β : ℝ → ℝ → ℝ) (L : ℝ)
    (ε : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    finiteVolumeTBAOperator ψ β L ε z =
      β (z.1 / L) z.2 -
        ∫ z' : ℝ × ℝ, (1 / (2 * Real.pi)) * mixedPartial ψ (z.1 - z'.1) (z.2 - z'.2) *
          Real.exp (-ε z') :=
  rfl

/-- Predicate that $\varepsilon_L$ solves the finite-volume TBA equation. -/
def IsFiniteVolumePseudoEnergy (ψ : ℝ × ℝ → ℝ) (β : ℝ → ℝ → ℝ) (L : ℝ)
    (ε : ℝ × ℝ → ℝ) : Prop :=
  ∀ z : ℝ × ℝ, ε z = finiteVolumeTBAOperator ψ β L ε z

lemma isFiniteVolumePseudoEnergy_def (ψ : ℝ × ℝ → ℝ) (β : ℝ → ℝ → ℝ) (L : ℝ)
    (ε : ℝ × ℝ → ℝ) :
    IsFiniteVolumePseudoEnergy ψ β L ε = ∀ z : ℝ × ℝ, ε z = finiteVolumeTBAOperator ψ β L ε z :=
  rfl

@[simp]
lemma isFiniteVolumePseudoEnergy_iff {ψ : ℝ × ℝ → ℝ} {β : ℝ → ℝ → ℝ} {L : ℝ}
    {ε : ℝ × ℝ → ℝ} :
    IsFiniteVolumePseudoEnergy ψ β L ε ↔ ∀ z : ℝ × ℝ, ε z = finiteVolumeTBAOperator ψ β L ε z :=
  Iff.rfl

/-- Finite-volume free energy density
$f_L = -(2\pi L)^{-1} \int \mathrm{d}x\,\mathrm{d}\theta\, e^{-\varepsilon_L(x, \theta)}$. -/
def finiteVolumeFreeEnergyDensity (L : ℝ) (ε : ℝ × ℝ → ℝ) : ℝ :=
  -(1 / (2 * Real.pi * L)) * ∫ z : ℝ × ℝ, Real.exp (-ε z)

lemma finiteVolumeFreeEnergyDensity_def (L : ℝ) (ε : ℝ × ℝ → ℝ) :
    finiteVolumeFreeEnergyDensity L ε = -(1 / (2 * Real.pi * L)) * ∫ z : ℝ × ℝ, Real.exp (-ε z) :=
  rfl

/-- Grand-canonical partition function
$Z_L = \sum_{N=0}^\infty \frac{1}{N! (2\pi)^N} \int_{\mathbb{R}^{2N}}
e^{-\sum_{i=1}^N \beta(x_i/L, \theta_i(\bm{x}, \bm{p}))}\,\mathrm{d}^N\bm{x}\,\mathrm{d}^N\bm{p}$
(`main.tex` `\label{fLsummary}`, with $(2\pi)^{-N}$ phase-space normalization). -/
def grandCanonicalPartitionFn (β : ℝ → ℝ → ℝ)
    (θMap : ∀ N : ℕ, PhaseSpace N → EuclideanSpace ℝ (Fin N)) (L : ℝ) : ℝ :=
  ∑' N : ℕ, (1 / ((Nat.factorial N : ℝ) * (2 * Real.pi) ^ N)) *
    ∫ xp : PhaseSpace N,
      Real.exp (-∑ i : Fin N, β (xp.1.ofLp i / L) ((θMap N xp).ofLp i))

lemma grandCanonicalPartitionFn_def (β : ℝ → ℝ → ℝ)
    (θMap : ∀ N : ℕ, PhaseSpace N → EuclideanSpace ℝ (Fin N)) (L : ℝ) :
    grandCanonicalPartitionFn β θMap L =
      ∑' N : ℕ, (1 / ((Nat.factorial N : ℝ) * (2 * Real.pi) ^ N)) *
        ∫ xp : PhaseSpace N,
          Real.exp (-∑ i : Fin N, β (xp.1.ofLp i / L) ((θMap N xp).ofLp i)) :=
  rfl

/-- Grand-canonical free energy density $f_L = -L^{-1} \log Z_L$
(`main.tex` `\label{fLsummary}`, line 263). -/
def grandCanonicalFreeEnergyDensity (β : ℝ → ℝ → ℝ)
    (θMap : ∀ N : ℕ, PhaseSpace N → EuclideanSpace ℝ (Fin N)) (L : ℝ) : ℝ :=
  -(1 / L) * Real.log (grandCanonicalPartitionFn β θMap L)

lemma grandCanonicalFreeEnergyDensity_def (β : ℝ → ℝ → ℝ)
    (θMap : ∀ N : ℕ, PhaseSpace N → EuclideanSpace ℝ (Fin N)) (L : ℝ) :
    grandCanonicalFreeEnergyDensity β θMap L =
      -(1 / L) * Real.log (grandCanonicalPartitionFn β θMap L) :=
  rfl

/-- Infinite-volume thermodynamic Bethe ansatz operator at macroscopic position $\bar{x}$. -/
def infiniteVolumeTBAOperator (φ : ℝ → ℝ) (β : ℝ → ℝ → ℝ) (xbar : ℝ)
    (ε : ℝ → ℝ) (θ : ℝ) : ℝ :=
  β xbar θ - ∫ θ' : ℝ, (1 / (2 * Real.pi)) * φ (θ - θ') * Real.exp (-ε θ')

lemma infiniteVolumeTBAOperator_def (φ : ℝ → ℝ) (β : ℝ → ℝ → ℝ) (xbar : ℝ)
    (ε : ℝ → ℝ) (θ : ℝ) :
    infiniteVolumeTBAOperator φ β xbar ε θ =
      β xbar θ - ∫ θ' : ℝ, (1 / (2 * Real.pi)) * φ (θ - θ') * Real.exp (-ε θ') :=
  rfl

/-- Predicate that $\varepsilon$ solves the infinite-volume TBA equation at $\bar{x}$. -/
def IsInfiniteVolumePseudoEnergy (φ : ℝ → ℝ) (β : ℝ → ℝ → ℝ) (xbar : ℝ)
    (ε : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, ε θ = infiniteVolumeTBAOperator φ β xbar ε θ

lemma isInfiniteVolumePseudoEnergy_def (φ : ℝ → ℝ) (β : ℝ → ℝ → ℝ) (xbar : ℝ)
    (ε : ℝ → ℝ) :
    IsInfiniteVolumePseudoEnergy φ β xbar ε =
      ∀ θ : ℝ, ε θ = infiniteVolumeTBAOperator φ β xbar ε θ :=
  rfl

@[simp]
lemma isInfiniteVolumePseudoEnergy_iff {φ : ℝ → ℝ} {β : ℝ → ℝ → ℝ} {xbar : ℝ}
    {ε : ℝ → ℝ} :
    IsInfiniteVolumePseudoEnergy φ β xbar ε ↔
      ∀ θ : ℝ, ε θ = infiniteVolumeTBAOperator φ β xbar ε θ :=
  Iff.rfl

/-- Dressed momentum
$p^{\mathrm{Dr}}(\theta) = \theta + \int \mathrm{d}\theta'\,\rho_{\mathrm{p}}(\theta')
\phi(\theta - \theta')$. -/
def dressedMomentum (φInt : ℝ → ℝ) (ρp : ℝ → ℝ) (θ : ℝ) : ℝ :=
  θ + ∫ θ' : ℝ, ρp θ' * φInt (θ - θ')

lemma dressedMomentum_def (φInt : ℝ → ℝ) (ρp : ℝ → ℝ) (θ : ℝ) :
    dressedMomentum φInt ρp θ = θ + ∫ θ' : ℝ, ρp θ' * φInt (θ - θ') :=
  rfl

/-- Physical momentum density $\rho_{\mathrm{phys}}(p) = n(\theta(p)) / (2\pi)$. -/
def physicalMomentumDensity (n : ℝ → ℝ) (θOfP : ℝ → ℝ) (p : ℝ) : ℝ :=
  n (θOfP p) / (2 * Real.pi)

lemma physicalMomentumDensity_def (n : ℝ → ℝ) (θOfP : ℝ → ℝ) (p : ℝ) :
    physicalMomentumDensity n θOfP p = n (θOfP p) / (2 * Real.pi) :=
  rfl

/-- Generalized hydrodynamics effective velocity integral operator. -/
def ghdEffectiveVelocityOperator (φ : ℝ → ℝ) (ρ : ℝ → ℝ)
    (v : ℝ → ℝ) (θ : ℝ) : ℝ :=
  θ - ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (v θ - v θ')

lemma ghdEffectiveVelocityOperator_def (φ : ℝ → ℝ) (ρ : ℝ → ℝ)
    (v : ℝ → ℝ) (θ : ℝ) :
    ghdEffectiveVelocityOperator φ ρ v θ =
      θ - ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (v θ - v θ') :=
  rfl

/-- Predicate that $v^{\mathrm{eff}}_{[\rho]}$ solves the GHD effective velocity equation. -/
def IsGHDEffectiveVelocity (φ : ℝ → ℝ) (ρ : ℝ → ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, v θ = ghdEffectiveVelocityOperator φ ρ v θ

lemma isGHDEffectiveVelocity_def (φ : ℝ → ℝ) (ρ : ℝ → ℝ) (v : ℝ → ℝ) :
    IsGHDEffectiveVelocity φ ρ v = ∀ θ : ℝ, v θ = ghdEffectiveVelocityOperator φ ρ v θ :=
  rfl

@[simp]
lemma isGHDEffectiveVelocity_iff {φ : ℝ → ℝ} {ρ : ℝ → ℝ} {v : ℝ → ℝ} :
    IsGHDEffectiveVelocity φ ρ v ↔ ∀ θ : ℝ, v θ = ghdEffectiveVelocityOperator φ ρ v θ :=
  Iff.rfl

/-- Predicate that a time-dependent rapidity density $\rho_{\mathrm{p}}(\theta, \bar{x}, \bar{t})$
solves the Euler-scale GHD continuity equation
$\partial_{\bar{t}}\rho_{\mathrm{p}} + \partial_{\bar{x}}(v^{\mathrm{eff}}_{[\rho_{\mathrm{p}}]}
\rho_{\mathrm{p}}) = 0$. -/
def IsGHDSolution (vEff : (ℝ → ℝ) → ℝ → ℝ)
    (ρp : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ θ xbar tbar : ℝ,
    deriv (fun s ↦ ρp θ xbar s) tbar +
      deriv (fun y ↦ vEff (fun θ' ↦ ρp θ' y tbar) θ * ρp θ y tbar) xbar = 0

lemma isGHDSolution_def (vEff : (ℝ → ℝ) → ℝ → ℝ)
    (ρp : ℝ → ℝ → ℝ → ℝ) :
    IsGHDSolution vEff ρp =
      ∀ θ xbar tbar : ℝ,
        deriv (fun s ↦ ρp θ xbar s) tbar +
          deriv (fun y ↦ vEff (fun θ' ↦ ρp θ' y tbar) θ * ρp θ y tbar) xbar = 0 :=
  rfl

@[simp]
lemma isGHDSolution_iff {vEff : (ℝ → ℝ) → ℝ → ℝ}
    {ρp : ℝ → ℝ → ℝ → ℝ} :
    IsGHDSolution vEff ρp ↔
      ∀ θ xbar tbar : ℝ,
        deriv (fun s ↦ ρp θ xbar s) tbar +
          deriv (fun y ↦ vEff (fun θ' ↦ ρp θ' y tbar) θ * ρp θ y tbar) xbar = 0 :=
  Iff.rfl

end

end Papers.arxiv_2311_06369
