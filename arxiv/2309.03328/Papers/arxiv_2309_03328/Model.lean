module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rotor Chain Model with Next-Nearest-Neighbor Interactions

Core definitions and finite-dimensional algebraic and matrix identities for the `N`-site
rotor chain model with harmonic on-site pinning, anharmonic trigonometric pair interactions,
stochastic thermal reservoirs, and Girsanov change-of-measure terms from `arXiv:2309.03328v1`.
-/

namespace Papers.arxiv_2309_03328

open scoped Matrix

public section

/-! ### Phase Space and Coordinates -/

/-- Phase space of an `N`-site chain with positions in the left block and momenta in the right. -/
abbrev PhaseSpace (N : ℕ) := EuclideanSpace ℝ (Fin N ⊕ Fin N)

/-- Position coordinate `q_j` of site `j` in a phase-space vector. -/
def posCoord {N : ℕ} (φ : PhaseSpace N) (j : Fin N) : ℝ := φ.ofLp (Sum.inl j)
theorem posCoord_def {N : ℕ} : (@posCoord N) = fun φ j ↦ φ.ofLp (Sum.inl j) := by rfl
@[simp] theorem posCoord_apply {N : ℕ} (φ : PhaseSpace N) (j : Fin N) :
    posCoord φ j = φ.ofLp (Sum.inl j) := by rfl

/-- Momentum coordinate `p_j` of site `j` in a phase-space vector. -/
def momCoord {N : ℕ} (φ : PhaseSpace N) (j : Fin N) : ℝ := φ.ofLp (Sum.inr j)
theorem momCoord_def {N : ℕ} : (@momCoord N) = fun φ j ↦ φ.ofLp (Sum.inr j) := by rfl
@[simp] theorem momCoord_apply {N : ℕ} (φ : PhaseSpace N) (j : Fin N) :
    momCoord φ j = φ.ofLp (Sum.inr j) := by rfl

/-- Construct a phase-space vector from position and momentum profiles `(q, p)`. -/
def ofPosMom {N : ℕ} (q p : Fin N → ℝ) : PhaseSpace N := WithLp.toLp 2 (Sum.elim q p)
theorem ofPosMom_def {N : ℕ} : (@ofPosMom N) = fun q p ↦ WithLp.toLp 2 (Sum.elim q p) := by rfl
theorem ofPosMom_apply {N : ℕ} (q p : Fin N → ℝ) :
    ofPosMom q p = WithLp.toLp 2 (Sum.elim q p) := by rfl
@[simp] theorem ofPosMom_ofLp {N : ℕ} (q p : Fin N → ℝ) :
    (ofPosMom q p).ofLp = Sum.elim q p := by rfl

theorem posCoord_ofPosMom {N : ℕ} (q p : Fin N → ℝ) (j : Fin N) :
    posCoord (ofPosMom q p) j = q j := by simp

theorem momCoord_ofPosMom {N : ℕ} (q p : Fin N → ℝ) (j : Fin N) :
    momCoord (ofPosMom q p) j = p j := by simp

@[simp] theorem ofPosMom_posCoord_momCoord {N : ℕ} (φ : PhaseSpace N) :
    ofPosMom (posCoord φ) (momCoord φ) = φ := by
  apply WithLp.ofLp_injective; ext x; cases x <;> simp

/-- Extensionality of phase-space vectors in terms of position and momentum coordinates. -/
theorem phaseSpace_ext {N : ℕ} {φ ψ : PhaseSpace N}
    (hq : posCoord φ = posCoord ψ) (hp : momCoord φ = momCoord ψ) : φ = ψ := by
  rw [← ofPosMom_posCoord_momCoord φ, ← ofPosMom_posCoord_momCoord ψ, hq, hp]

/-! ### Potentials, Hamiltonian, and Site Energy -/

/-- Anharmonic cosine interparticle pair potential between sites `j` and `l`. -/
noncomputable def pairPotential {N : ℕ} (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (j l : Fin N) (r : ℝ) : ℝ :=
  lam j l * (1 - Real.cos (κ * r))
theorem pairPotential_def {N : ℕ} :
    (@pairPotential N) = fun lam κ j l r ↦ lam j l * (1 - Real.cos (κ * r)) := by rfl
@[simp] theorem pairPotential_apply {N : ℕ} (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (j l : Fin N) (r : ℝ) :
    pairPotential lam κ j l r = lam j l * (1 - Real.cos (κ * r)) := by rfl

/-- Parity of the interparticle pair potential under negation of displacement. -/
theorem pairPotential_neg {N : ℕ} (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (j l : Fin N) (r : ℝ) :
    pairPotential lam κ j l (-r) = pairPotential lam κ j l r := by
  simp [pairPotential_apply, mul_neg, Real.cos_neg]

/-- Symmetry of the pair potential when the coupling matrix is symmetric. -/
theorem pairPotential_symm {N : ℕ} {lam : Fin N → Fin N → ℝ} {j l : Fin N}
    (hlam : lam j l = lam l j) (κ r : ℝ) :
    pairPotential lam κ j l (-r) = pairPotential lam κ l j r := by
  rw [pairPotential_neg, pairPotential_apply, pairPotential_apply, hlam]

/-- Symmetry of the pair potential on position differences. -/
theorem pairPotential_sub_symm {N : ℕ} {lam : Fin N → Fin N → ℝ} {j l : Fin N}
    (hlam : lam j l = lam l j) (κ : ℝ) (q : Fin N → ℝ) :
    pairPotential lam κ j l (q j - q l) = pairPotential lam κ l j (q l - q j) := by
  rw [← neg_sub (q l) (q j)]
  exact pairPotential_symm hlam κ (q l - q j)

/-- Derivative of the pair potential with respect to the first coordinate. -/
noncomputable def pairForce {N : ℕ} (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (j l : Fin N) (r : ℝ) : ℝ :=
  lam j l * κ * Real.sin (κ * r)
theorem pairForce_def {N : ℕ} :
    (@pairForce N) = fun lam κ j l r ↦ lam j l * κ * Real.sin (κ * r) := by rfl
@[simp] theorem pairForce_apply {N : ℕ} (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (j l : Fin N) (r : ℝ) :
    pairForce lam κ j l r = lam j l * κ * Real.sin (κ * r) := by rfl

/-- Odd parity of the pair force under negation of displacement. -/
theorem pairForce_neg {N : ℕ} (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (j l : Fin N) (r : ℝ) :
    pairForce lam κ j l (-r) = -pairForce lam κ j l r := by
  simp [pairForce_apply, mul_neg, Real.sin_neg]

/-- Antisymmetry of the pair force under index exchange for symmetric couplings. -/
theorem pairForce_symm {N : ℕ} {lam : Fin N → Fin N → ℝ} {j l : Fin N}
    (hlam : lam j l = lam l j) (κ r : ℝ) :
    pairForce lam κ j l (-r) = -pairForce lam κ l j r := by
  rw [pairForce_neg, pairForce_apply, pairForce_apply, hlam]

/-- Antisymmetry of the pair force on position differences. -/
theorem pairForce_sub_symm {N : ℕ} {lam : Fin N → Fin N → ℝ} {j l : Fin N}
    (hlam : lam j l = lam l j) (κ : ℝ) (q : Fin N → ℝ) :
    pairForce lam κ j l (q j - q l) = -pairForce lam κ l j (q l - q j) := by
  rw [← neg_sub (q l) (q j)]
  exact pairForce_symm hlam κ (q l - q j)

/-- Uniform bound on the magnitude of a pair force. -/
theorem abs_pairForce_le {N : ℕ} (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (j l : Fin N) (r : ℝ) :
    |pairForce lam κ j l r| ≤ |lam j l * κ| := by
  rw [pairForce_apply, abs_mul]
  calc
    |lam j l * κ| * |Real.sin (κ * r)| ≤ |lam j l * κ| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
    _ = |lam j l * κ| := mul_one _

/-- Total Hamiltonian of the `N`-site rotor chain. -/
noncomputable def hamiltonian {N : ℕ} (m M : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (q p : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, (p j ^ 2 / (2 * m j) + M j * q j ^ 2 / 2 +
    (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j, pairPotential lam κ j l (q j - q l))
theorem hamiltonian_def {N : ℕ} :
    (@hamiltonian N) = fun m M lam κ q p ↦ ∑ j : Fin N,
      (p j ^ 2 / (2 * m j) + M j * q j ^ 2 / 2 +
        (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j, pairPotential lam κ j l (q j - q l)) := by rfl
@[simp] theorem hamiltonian_apply {N : ℕ} (m M : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (q p : Fin N → ℝ) :
    hamiltonian m M lam κ q p = ∑ j : Fin N, (p j ^ 2 / (2 * m j) + M j * q j ^ 2 / 2 +
      (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j, pairPotential lam κ j l (q j - q l)) := by rfl

/-- Symmetric local energy assigned to site `j`. -/
noncomputable def siteEnergy {N : ℕ} (m M : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (q p : Fin N → ℝ) (j : Fin N) : ℝ :=
  p j ^ 2 / (2 * m j) + (1 / 2 : ℝ) * M j * q j ^ 2 +
    (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j, pairPotential lam κ j l (q j - q l)
theorem siteEnergy_def {N : ℕ} :
    (@siteEnergy N) = fun m M lam κ q p j ↦
      p j ^ 2 / (2 * m j) + (1 / 2 : ℝ) * M j * q j ^ 2 +
        (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j, pairPotential lam κ j l (q j - q l) := by rfl
@[simp] theorem siteEnergy_apply {N : ℕ} (m M : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (q p : Fin N → ℝ) (j : Fin N) :
    siteEnergy m M lam κ q p j = p j ^ 2 / (2 * m j) + (1 / 2 : ℝ) * M j * q j ^ 2 +
      (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j, pairPotential lam κ j l (q j - q l) := by rfl

/-- The site energies sum unconditionally to the total Hamiltonian. -/
theorem sum_siteEnergy_eq_hamiltonian {N : ℕ} (m M : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (q p : Fin N → ℝ) :
    ∑ j : Fin N, siteEnergy m M lam κ q p j = hamiltonian m M lam κ q p := by
  simp only [siteEnergy_apply, hamiltonian_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Reservoir Exchange, Heat Fluxes, and Drift Force -/

/-- Instantaneous energy exchange rate between site `j` and its thermal reservoir. -/
noncomputable def bathExchange {N : ℕ} (m ζ T p : Fin N → ℝ) (j : Fin N) : ℝ :=
  ζ j * (T j - p j ^ 2 / m j)
theorem bathExchange_def {N : ℕ} :
    (@bathExchange N) = fun m ζ T p j ↦ ζ j * (T j - p j ^ 2 / m j) := by rfl
@[simp] theorem bathExchange_apply {N : ℕ} (m ζ T p : Fin N → ℝ) (j : Fin N) :
    bathExchange m ζ T p j = ζ j * (T j - p j ^ 2 / m j) := by rfl

/-- Heat flux entering site `j` from sites strictly to its left (`l < j`). -/
noncomputable def leftHeatFlux {N : ℕ} (m : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (q p : Fin N → ℝ) (j : Fin N) : ℝ :=
  (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.filter (· < j),
    pairForce lam κ l j (q l - q j) * (p j / m j + p l / m l)
theorem leftHeatFlux_def {N : ℕ} :
    (@leftHeatFlux N) = fun m lam κ q p j ↦ (1 / 2 : ℝ) *
      ∑ l ∈ Finset.univ.filter (· < j),
        pairForce lam κ l j (q l - q j) * (p j / m j + p l / m l) := by rfl
@[simp] theorem leftHeatFlux_apply {N : ℕ} (m : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (q p : Fin N → ℝ) (j : Fin N) :
    leftHeatFlux m lam κ q p j = (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.filter (· < j),
      pairForce lam κ l j (q l - q j) * (p j / m j + p l / m l) := by rfl

/-- Heat flux leaving site `j` toward sites strictly to its right (`j < l`). -/
noncomputable def rightHeatFlux {N : ℕ} (m : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (q p : Fin N → ℝ) (j : Fin N) : ℝ :=
  (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.filter (j < ·),
    pairForce lam κ j l (q j - q l) * (p j / m j + p l / m l)
theorem rightHeatFlux_def {N : ℕ} :
    (@rightHeatFlux N) = fun m lam κ q p j ↦ (1 / 2 : ℝ) *
      ∑ l ∈ Finset.univ.filter (j < ·),
        pairForce lam κ j l (q j - q l) * (p j / m j + p l / m l) := by rfl
@[simp] theorem rightHeatFlux_apply {N : ℕ} (m : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (q p : Fin N → ℝ) (j : Fin N) :
    rightHeatFlux m lam κ q p j = (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.filter (j < ·),
      pairForce lam κ j l (q j - q l) * (p j / m j + p l / m l) := by rfl

/-- Heat-flux observable at bulk site `α` evaluated on a phase-space vector. -/
noncomputable def bulkObservableOmega {N : ℕ} (m : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) (φ : PhaseSpace N) : ℝ :=
  rightHeatFlux m lam κ (posCoord φ) (momCoord φ) α
theorem bulkObservableOmega_def {N : ℕ} :
    (@bulkObservableOmega N) = fun m lam κ α φ ↦
      rightHeatFlux m lam κ (posCoord φ) (momCoord φ) α := by rfl
@[simp] theorem bulkObservableOmega_apply {N : ℕ} (m : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) (φ : PhaseSpace N) :
    bulkObservableOmega m lam κ α φ =
      rightHeatFlux m lam κ (posCoord φ) (momCoord φ) α := by rfl

/-- Nonlinear interparticle force vector in phase space (supported on momentum blocks). -/
noncomputable def nonlinearForceVec {N : ℕ} (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (φ : PhaseSpace N) : PhaseSpace N :=
  ofPosMom 0 (fun j ↦ ∑ l ∈ Finset.univ.erase j,
    pairForce lam κ j l (posCoord φ j - posCoord φ l))
theorem nonlinearForceVec_def {N : ℕ} :
    (@nonlinearForceVec N) = fun lam κ φ ↦ ofPosMom 0 (fun j ↦
      ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord φ j - posCoord φ l)) := by rfl
@[simp] theorem nonlinearForceVec_apply {N : ℕ} (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (φ : PhaseSpace N) :
    nonlinearForceVec lam κ φ = ofPosMom 0 (fun j ↦
      ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord φ j - posCoord φ l)) := by rfl

theorem posCoord_nonlinearForceVec {N : ℕ} (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (φ : PhaseSpace N) (j : Fin N) :
    posCoord (nonlinearForceVec lam κ φ) j = 0 := by simp

theorem momCoord_nonlinearForceVec {N : ℕ} (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (φ : PhaseSpace N) (j : Fin N) :
    momCoord (nonlinearForceVec lam κ φ) j =
      ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord φ j - posCoord φ l) := by simp

/-! ### Phase-Space Ornstein-Uhlenbeck Matrices -/

/-- Block drift matrix `A` for the uncoupled linear Ornstein-Uhlenbeck phase-space dynamics. -/
noncomputable def driftMatrix {N : ℕ} (m M ζ : Fin N → ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 (-Matrix.diagonal fun j ↦ (m j)⁻¹)
    (Matrix.diagonal M) (Matrix.diagonal ζ)
theorem driftMatrix_def {N : ℕ} :
    (@driftMatrix N) = fun m M ζ ↦ Matrix.fromBlocks 0
      (-Matrix.diagonal fun j ↦ (m j)⁻¹) (Matrix.diagonal M) (Matrix.diagonal ζ) := by rfl
@[simp] theorem driftMatrix_apply {N : ℕ} (m M ζ : Fin N → ℝ) :
    driftMatrix m M ζ = Matrix.fromBlocks 0 (-Matrix.diagonal fun j ↦ (m j)⁻¹)
      (Matrix.diagonal M) (Matrix.diagonal ζ) := by rfl

/-- Block diffusion matrix `σ` for the thermal noise acting on momentum coordinates. -/
noncomputable def diffusionMatrix {N : ℕ} (m ζ T : Fin N → ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 0 0 (Matrix.diagonal fun j ↦ Real.sqrt (2 * m j * ζ j * T j))
theorem diffusionMatrix_def {N : ℕ} :
    (@diffusionMatrix N) = fun m ζ T ↦ Matrix.fromBlocks 0 0 0
      (Matrix.diagonal fun j ↦ Real.sqrt (2 * m j * ζ j * T j)) := by rfl
@[simp] theorem diffusionMatrix_apply {N : ℕ} (m ζ T : Fin N → ℝ) :
    diffusionMatrix m ζ T = Matrix.fromBlocks 0 0 0
      (Matrix.diagonal fun j ↦ Real.sqrt (2 * m j * ζ j * T j)) := by rfl

/-- Stationary covariance matrix `C` of the uncoupled linear Ornstein-Uhlenbeck process. -/
noncomputable def stationaryCov {N : ℕ} (m M T : Fin N → ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun j ↦ T j / M j) 0 0
    (Matrix.diagonal fun j ↦ m j * T j)
theorem stationaryCov_def {N : ℕ} :
    (@stationaryCov N) = fun m M T ↦ Matrix.fromBlocks
      (Matrix.diagonal fun j ↦ T j / M j) 0 0 (Matrix.diagonal fun j ↦ m j * T j) := by rfl
@[simp] theorem stationaryCov_apply {N : ℕ} (m M T : Fin N → ℝ) :
    stationaryCov m M T = Matrix.fromBlocks (Matrix.diagonal fun j ↦ T j / M j) 0 0
      (Matrix.diagonal fun j ↦ m j * T j) := by rfl

/-- Single-site `2 × 2` drift matrix `A_{(j)}`. -/
noncomputable def siteBlockA (m M ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -m⁻¹], ![M, ζ]]
theorem siteBlockA_def : siteBlockA = fun m M ζ ↦ Matrix.of ![![0, -m⁻¹], ![M, ζ]] := by rfl
@[simp] theorem siteBlockA_apply (m M ζ : ℝ) :
    siteBlockA m M ζ = Matrix.of ![![0, -m⁻¹], ![M, ζ]] := by rfl

/-- Single-site `2 × 2` traceless matrix `B_{(j)}` appearing in `exp (-t A_{(j)})`. -/
noncomputable def siteBlockB (m M ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![ζ / 2, m⁻¹], ![-M, -ζ / 2]]
theorem siteBlockB_def :
    siteBlockB = fun m M ζ ↦ Matrix.of ![![ζ / 2, m⁻¹], ![-M, -ζ / 2]] := by rfl
@[simp] theorem siteBlockB_apply (m M ζ : ℝ) :
    siteBlockB m M ζ = Matrix.of ![![ζ / 2, m⁻¹], ![-M, -ζ / 2]] := by rfl

/-- Single-site `2 × 2` diffusion matrix `σ_{(j)}`. -/
noncomputable def siteBlockSigma (m ζ T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![0, Real.sqrt (2 * m * ζ * T)]]
theorem siteBlockSigma_def :
    siteBlockSigma = fun m ζ T ↦ Matrix.of ![![0, 0], ![0, Real.sqrt (2 * m * ζ * T)]] := by rfl
@[simp] theorem siteBlockSigma_apply (m ζ T : ℝ) :
    siteBlockSigma m ζ T = Matrix.of ![![0, 0], ![0, Real.sqrt (2 * m * ζ * T)]] := by rfl

/-- Single-site `2 × 2` stationary covariance matrix `C_{(j)}`. -/
noncomputable def siteStationaryCov (m M T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![T / M, 0], ![0, m * T]]
theorem siteStationaryCov_def :
    siteStationaryCov = fun m M T ↦ Matrix.of ![![T / M, 0], ![0, m * T]] := by rfl
@[simp] theorem siteStationaryCov_apply (m M T : ℝ) :
    siteStationaryCov m M T = Matrix.of ![![T / M, 0], ![0, m * T]] := by rfl

/-- Squared damping discriminant `(ζ / 2)^2 - M / m` of a single oscillator site. -/
noncomputable def siteDampingDisc (m M ζ : ℝ) : ℝ := (ζ / 2) ^ 2 - M / m
theorem siteDampingDisc_def : siteDampingDisc = fun m M ζ ↦ (ζ / 2) ^ 2 - M / m := by rfl
@[simp] theorem siteDampingDisc_apply (m M ζ : ℝ) :
    siteDampingDisc m M ζ = (ζ / 2) ^ 2 - M / m := by rfl

/-- Continuous Lyapunov / fluctuation-dissipation identity `A C + C Aᵀ = σ σᵀ`. -/
theorem driftMatrix_mul_stationaryCov_add {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, m j ≠ 0) (hM : ∀ j, M j ≠ 0)
    (h_nonneg : ∀ j, 0 ≤ 2 * m j * ζ j * T j) :
    driftMatrix m M ζ * stationaryCov m M T +
        stationaryCov m M T * (driftMatrix m M ζ)ᵀ =
      diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ := by
  simp only [driftMatrix_apply, stationaryCov_apply, diffusionMatrix_apply,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    Matrix.transpose_zero, Matrix.transpose_neg, Matrix.diagonal_transpose,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul, Matrix.mul_neg,
    zero_add, add_zero, neg_zero, Matrix.diagonal_mul_diagonal]
  rw [Matrix.fromBlocks_inj]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq,
        Matrix.zero_apply]; field_simp [hm i, hM i]; ring
    · simp [hij]
  · ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq,
        Matrix.zero_apply]; field_simp [hm i, hM i]; ring
    · simp [hij]
  · ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
      rw [Real.mul_self_sqrt (h_nonneg i)]; ring
    · simp [hij]

/-- Single-site fluctuation-dissipation identity
`A_{(j)} C_{(j)} + C_{(j)} A_{(j)}ᵀ = σ_{(j)} σ_{(j)}ᵀ`. -/
theorem siteBlockA_mul_siteStationaryCov_add {m M ζ T : ℝ}
    (hm : m ≠ 0) (hM : M ≠ 0) (h_nonneg : 0 ≤ 2 * m * ζ * T) :
    siteBlockA m M ζ * siteStationaryCov m M T +
        siteStationaryCov m M T * (siteBlockA m M ζ)ᵀ =
      siteBlockSigma m ζ T * (siteBlockSigma m ζ T)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [siteBlockA_apply, siteStationaryCov_apply, siteBlockSigma_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · ring
  · field_simp [hm, hM]; ring
  · field_simp [hm, hM]; ring
  · rw [Real.mul_self_sqrt h_nonneg]; ring

/-- Decomposition `-A_{(j)} = -(ζ/2) I + B_{(j)}`. -/
theorem neg_siteBlockA_eq (m M ζ : ℝ) :
    -siteBlockA m M ζ = -(ζ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + siteBlockB m M ζ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [siteBlockA_apply, siteBlockB_apply]
  ring

/-- Minimal-polynomial relation `B_{(j)}^2 = ρ_j^2 I`. -/
theorem siteBlockB_sq (m M ζ : ℝ) :
    siteBlockB m M ζ * siteBlockB m M ζ =
      siteDampingDisc m M ζ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [siteBlockB_apply, siteDampingDisc_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The uncoupled stationary covariance matrix `C` is positive semidefinite. -/
theorem stationaryCov_posSemidef {N : ℕ} {m M T : Fin N → ℝ}
    (hM : ∀ j, 0 < M j) (hm : ∀ j, 0 ≤ m j) (hT : ∀ j, 0 ≤ T j) :
    (stationaryCov m M T).PosSemidef := by
  rw [stationaryCov_apply, Matrix.fromBlocks_diagonal]
  refine Matrix.PosSemidef.diagonal fun x ↦ ?_
  cases x with
  | inl j => exact div_nonneg (hT j) (hM j).le
  | inr j => exact mul_nonneg (hm j) (hT j)

/-! ### Girsanov Decomposition Functions and Perturbative Denominator -/

/-- Momentum-component Girsanov drift vector `u_{j+N}(φ)` (with corrected minus sign). -/
noncomputable def girsanovDriftVec {N : ℕ} (m ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ : PhaseSpace N) (j : Fin N) : ℝ :=
  -(Real.sqrt (2 * m j * ζ j * T j))⁻¹ *
    ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord φ j - posCoord φ l)
theorem girsanovDriftVec_def {N : ℕ} :
    (@girsanovDriftVec N) = fun m ζ T lam κ φ j ↦ -(Real.sqrt (2 * m j * ζ j * T j))⁻¹ *
      ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord φ j - posCoord φ l) := by rfl
@[simp] theorem girsanovDriftVec_apply {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (φ : PhaseSpace N) (j : Fin N) :
    girsanovDriftVec m ζ T lam κ φ j = -(Real.sqrt (2 * m j * ζ j * T j))⁻¹ *
      ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord φ j - posCoord φ l) := by rfl

/-- Boundary potential `F(φ)` from Itô integration by parts in the Girsanov exponent. -/
noncomputable def girsanovBoundaryF {N : ℕ} (m ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ : PhaseSpace N) : ℝ :=
  ∑ j : Fin N, (1 / (2 * ζ j * m j * T j)) *
    (∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord φ j - posCoord φ l)) *
    momCoord φ j
theorem girsanovBoundaryF_def {N : ℕ} :
    (@girsanovBoundaryF N) = fun m ζ T lam κ φ ↦ ∑ j : Fin N, (1 / (2 * ζ j * m j * T j)) *
      (∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord φ j - posCoord φ l)) *
      momCoord φ j := by rfl
@[simp] theorem girsanovBoundaryF_apply {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (φ : PhaseSpace N) :
    girsanovBoundaryF m ζ T lam κ φ = ∑ j : Fin N, (1 / (2 * ζ j * m j * T j)) *
      (∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord φ j - posCoord φ l)) *
      momCoord φ j := by rfl

/-- First Girsanov time-integral drift term `W₁(φ)`. -/
noncomputable def girsanovW1 {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ : PhaseSpace N) : ℝ :=
  ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam j l * κ * M j * posCoord φ j / (2 * ζ j * m j * T j)) *
      Real.sin (κ * (posCoord φ j - posCoord φ l))
theorem girsanovW1_def {N : ℕ} :
    (@girsanovW1 N) = fun m M ζ T lam κ φ ↦ ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam j l * κ * M j * posCoord φ j / (2 * ζ j * m j * T j)) *
        Real.sin (κ * (posCoord φ j - posCoord φ l)) := by rfl
@[simp] theorem girsanovW1_apply {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (φ : PhaseSpace N) :
    girsanovW1 m M ζ T lam κ φ = ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam j l * κ * M j * posCoord φ j / (2 * ζ j * m j * T j)) *
        Real.sin (κ * (posCoord φ j - posCoord φ l)) := by rfl

/-- Second Girsanov time-integral drift term `W₂(φ)`. -/
noncomputable def girsanovW2 {N : ℕ} (m ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ : PhaseSpace N) : ℝ :=
  ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam j l * κ * ζ j * momCoord φ j / (2 * ζ j * m j * T j)) *
      Real.sin (κ * (posCoord φ j - posCoord φ l))
theorem girsanovW2_def {N : ℕ} :
    (@girsanovW2 N) = fun m ζ T lam κ φ ↦ ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam j l * κ * ζ j * momCoord φ j / (2 * ζ j * m j * T j)) *
        Real.sin (κ * (posCoord φ j - posCoord φ l)) := by rfl
@[simp] theorem girsanovW2_apply {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (φ : PhaseSpace N) :
    girsanovW2 m ζ T lam κ φ = ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam j l * κ * ζ j * momCoord φ j / (2 * ζ j * m j * T j)) *
        Real.sin (κ * (posCoord φ j - posCoord φ l)) := by rfl

/-- Third Girsanov time-integral drift term `W₃(φ)`. -/
noncomputable def girsanovW3 {N : ℕ} (m ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ : PhaseSpace N) : ℝ :=
  -∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam j l * κ ^ 2 * momCoord φ j / (2 * ζ j * m j * T j)) *
      Real.cos (κ * (posCoord φ j - posCoord φ l)) *
      (momCoord φ j / m j - momCoord φ l / m l)
theorem girsanovW3_def {N : ℕ} :
    (@girsanovW3 N) = fun m ζ T lam κ φ ↦ -∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam j l * κ ^ 2 * momCoord φ j / (2 * ζ j * m j * T j)) *
        Real.cos (κ * (posCoord φ j - posCoord φ l)) *
        (momCoord φ j / m j - momCoord φ l / m l) := by rfl
@[simp] theorem girsanovW3_apply {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (φ : PhaseSpace N) :
    girsanovW3 m ζ T lam κ φ = -∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam j l * κ ^ 2 * momCoord φ j / (2 * ζ j * m j * T j)) *
        Real.cos (κ * (posCoord φ j - posCoord φ l)) *
        (momCoord φ j / m j - momCoord φ l / m l) := by rfl

/-- Fourth Girsanov time-integral quadratic term `W₄(φ)`. -/
noncomputable def girsanovW4 {N : ℕ} (m ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ : PhaseSpace N) : ℝ :=
  ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, ∑ l' ∈ Finset.univ.erase j,
    (lam j l * lam j l' * κ ^ 2 / (4 * ζ j * m j * T j)) *
      Real.sin (κ * (posCoord φ j - posCoord φ l)) *
      Real.sin (κ * (posCoord φ j - posCoord φ l'))
theorem girsanovW4_def {N : ℕ} :
    (@girsanovW4 N) = fun m ζ T lam κ φ ↦
      ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, ∑ l' ∈ Finset.univ.erase j,
        (lam j l * lam j l' * κ ^ 2 / (4 * ζ j * m j * T j)) *
          Real.sin (κ * (posCoord φ j - posCoord φ l)) *
          Real.sin (κ * (posCoord φ j - posCoord φ l')) := by rfl
@[simp] theorem girsanovW4_apply {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (φ : PhaseSpace N) :
    girsanovW4 m ζ T lam κ φ =
      ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, ∑ l' ∈ Finset.univ.erase j,
        (lam j l * lam j l' * κ ^ 2 / (4 * ζ j * m j * T j)) *
          Real.sin (κ * (posCoord φ j - posCoord φ l)) *
          Real.sin (κ * (posCoord φ j - posCoord φ l')) := by rfl

/-- Total Girsanov time-integral integrand `W = W₁ + W₂ + W₃ + W₄`. -/
noncomputable def girsanovTotalW {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (φ : PhaseSpace N) : ℝ :=
  girsanovW1 m M ζ T lam κ φ + girsanovW2 m ζ T lam κ φ +
    girsanovW3 m ζ T lam κ φ + girsanovW4 m ζ T lam κ φ
theorem girsanovTotalW_def {N : ℕ} :
    (@girsanovTotalW N) = fun m M ζ T lam κ φ ↦
      girsanovW1 m M ζ T lam κ φ + girsanovW2 m ζ T lam κ φ +
        girsanovW3 m ζ T lam κ φ + girsanovW4 m ζ T lam κ φ := by rfl
@[simp] theorem girsanovTotalW_apply {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (φ : PhaseSpace N) :
    girsanovTotalW m M ζ T lam κ φ =
      girsanovW1 m M ζ T lam κ φ + girsanovW2 m ζ T lam κ φ +
        girsanovW3 m ζ T lam κ φ + girsanovW4 m ζ T lam κ φ := by rfl

/-- Identification of `W₄(φ)` with `(1 / 2) ∑ j u_{j+N}(φ)^2`. -/
theorem girsanovW4_eq_half_sum_sq_driftVec {N : ℕ} {m ζ T : Fin N → ℝ}
    (h_nonneg : ∀ j, 0 ≤ 2 * m j * ζ j * T j) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (φ : PhaseSpace N) :
    girsanovW4 m ζ T lam κ φ =
      (1 / 2 : ℝ) * ∑ j : Fin N, girsanovDriftVec m ζ T lam κ φ j ^ 2 := by
  rw [Finset.mul_sum, girsanovW4_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [girsanovDriftVec_apply, mul_pow, neg_sq, inv_pow, Real.sq_sqrt (h_nonneg j)]
  simp only [sq, Finset.sum_mul, Finset.mul_sum, pairForce_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
  ring

/-- Perturbative denominator `D_{a,b}` for two-site time-integral covariances. -/
noncomputable def denomD {N : ℕ} (m M ζ : Fin N → ℝ) (a b : Fin N) : ℝ :=
  (ζ a + ζ b) * (ζ b * (M a / m a) + ζ a * (M b / m b)) + (M a / m a - M b / m b) ^ 2
theorem denomD_def {N : ℕ} :
    (@denomD N) = fun m M ζ a b ↦ (ζ a + ζ b) * (ζ b * (M a / m a) + ζ a * (M b / m b)) +
      (M a / m a - M b / m b) ^ 2 := by rfl
@[simp] theorem denomD_apply {N : ℕ} (m M ζ : Fin N → ℝ) (a b : Fin N) :
    denomD m M ζ a b = (ζ a + ζ b) * (ζ b * (M a / m a) + ζ a * (M b / m b)) +
      (M a / m a - M b / m b) ^ 2 := by rfl

/-- Strict positivity of `D_{a,b}` under positive masses, pinning constants, and dampings. -/
theorem denomD_pos {N : ℕ} {m M ζ : Fin N → ℝ} {a b : Fin N}
    (hma : 0 < m a) (hmb : 0 < m b) (hMa : 0 < M a) (hMb : 0 < M b)
    (hζa : 0 < ζ a) (hζb : 0 < ζ b) :
    0 < denomD m M ζ a b := by
  rw [denomD_apply]; positivity

/-- Uniform `φ`-independent bound on each Girsanov drift component `|u_{j+N}(φ)|`. -/
theorem abs_girsanovDriftVec_le {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (φ : PhaseSpace N) (j : Fin N) :
    |girsanovDriftVec m ζ T lam κ φ j| ≤
      (Real.sqrt (2 * m j * ζ j * T j))⁻¹ * ∑ l ∈ Finset.univ.erase j, |lam j l * κ| := by
  rw [girsanovDriftVec_apply, abs_mul, abs_neg,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun l _ ↦ abs_pairForce_le lam κ j l _

end

end Papers.arxiv_2309_03328
