module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind S. Krishnaswami, T. R. Vishnu,
   "Screwon spectral statistics and dispersion relation in the quantum Rajeev-Ranken model",
   arXiv:2312.13122 (v1), https://arxiv.org/abs/2312.13122, DOI:
   https://doi.org/10.1016/j.physd.2024.134170. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Screwon Ansatz and Radial Quantum Rajeev–Ranken Hamiltonian

Formalizes Section 1 (`s:Introduction`, Eqs. 1–9) of Krishnaswami and Vishnu (`arXiv:2312.13122v1`):
1. The $\mathfrak{su}(2)$ matrix realization via Pauli matrices `TauCeti.pauli`, its commutator
   isomorphism with $\mathbb{R}^3$ cross product, and coordinate extraction
   $R_a = i \mathrm{tr}(R \sigma_a)$.
2. The screw-type traveling-wave ansatz $\phi(x, t) = e^{K x} R(t) e^{-K x} + m K x$ and its exact
   reduction from the $1+1$-dimensional $\mathfrak{su}(2)$ nonlinear field equation
   $\ddot{\phi} = \phi'' + \lambda [\dot{\phi}, \phi']$ to the Lax-type ODE system
   $\dot{L} = [K, S]$, $\dot{S} = \lambda [S, L]$, together with the Casimir $L_3 = -m k$.
3. Algebraic equivalence between the mechanical Rajeev–Ranken Hamiltonian in $(R, P)$ variables
   and the 3D cylindrically symmetric quartic oscillator Hamiltonian with rotational coupling, plus
   its energy lower bound $H \ge k^2 m^2 / 2 \ge 0$.
4. Cylindrical separation of variables $\psi(r, \theta, z) = r^{-1/2} \varrho(r) e^{i l \theta}
   e^{i p_z z / \hbar}$ on the physical domain $r > 0$ (whereas Eq. 7 writes $r \ge 0$),
   reducing the 3D Schrödinger eigenvalue problem to the 1D radial equation.

## Main declarations
- `su2OfVec`, `vecOfSu2`: isomorphism between $\mathbb{R}^3$ and traceless skew-Hermitian
  $2 \times 2$ complex matrices.
- `screwonK`, `screwonAnsatz`, `laxL`, `laxS`: screwon wave ansatz and Lax pair variables.
- `screwon_pde_iff_lax_ode`: equivalence between
  $\ddot{\phi} = \phi'' + \lambda [\dot{\phi}, \phi']$ and
  $\dot{L} = [K, S]$, $\dot{S} = \lambda [S, L]$.
- `rrHamiltonianMech`, `rrHamiltonianCartesian`, `rrHamiltonianMech_eq_cartesian`,
  `rrHamiltonianCartesian_ge`: canonical Hamiltonian equivalence and energy positivity.
- `alphaCoeff`, `betaCoeff`, `radialPotential`, `radialOp`, `cylindrical_separation_iff`: radial
  eigenvalue reduction.

## Source correspondence
- `Screwon-Spectrum.tex` (`s:Introduction`, lines 158–214, Eqs. 1–9).

## Formalization notes
- None in Section 1 (note that Eq. 7 states $r \ge 0$, while $r^{-1/2}$ requires $r > 0$).
-/

namespace Papers.arxiv_2312_13122

open scoped Matrix
open Complex

public noncomputable section

/-- Embed a real 3-vector `v = (v₁, v₂, v₃)` into $\mathfrak{su}(2) \subset M_2(\mathbb{C})$ as
`-(i/2) ∑_a v_a σ_a`, matching `v_a = i tr(R σ_a)` in Eq. (2) of `Screwon-Spectrum.tex`. -/
def su2OfVec (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(I / 2)) • TauCeti.pauli v

/-- Extract the 3 real coordinates `R_a = i tr(R σ_a)` of an $\mathfrak{su}(2)$ matrix `R`. -/
def vecOfSu2 (R : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) : ℝ :=
  (I * (R * TauCeti.pauli (Pi.single a 1)).trace).re

/-- The fixed generator `K = i k σ_3 / 2` in the screwon ansatz (Eq. 2). -/
def screwonK (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2OfVec ![0, 0, -k]

/-- The screw-type wave ansatz `φ(x, t) = exp(x K) R(t) exp(-x K) + m x K` (Eq. 2). -/
def screwonAnsatz (k m : ℝ) (R : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (x • screwonK k) * R t * NormedSpace.exp ((-x) • screwonK k) +
    (m * x) • screwonK k

/-- The Lax matrix `L = [K, R] + m K` (Eq. 3). -/
def laxL (k m : ℝ) (R : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  screwonK k * R - R * screwonK k + m • screwonK k

/-- The Lax matrix `S = dR/dt + K / λ` (Eq. 3). -/
def laxS (k lam : ℝ) (Rdot : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Rdot + lam⁻¹ • screwonK k

theorem screwonK_def (k : ℝ) : screwonK k = su2OfVec ![0, 0, -k] := by
  dsimp only [screwonK]

theorem laxL_def (k m : ℝ) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    laxL k m R = screwonK k * R - R * screwonK k + m • screwonK k := by
  dsimp only [laxL]

theorem laxS_def (k lam : ℝ) (Rdot : Matrix (Fin 2) (Fin 2) ℂ) :
    laxS k lam Rdot = Rdot + lam⁻¹ • screwonK k := by
  dsimp only [laxS]

@[simp]
theorem su2OfVec_zero : su2OfVec 0 = 0 := by
  simp [su2OfVec]

theorem su2OfVec_add (u v : Fin 3 → ℝ) : su2OfVec (u + v) = su2OfVec u + su2OfVec v := by
  simp [su2OfVec, map_add, smul_add]

theorem su2OfVec_smul (c : ℝ) (v : Fin 3 → ℝ) : su2OfVec (c • v) = c • su2OfVec v := by
  simp only [su2OfVec, map_smul]
  rw [smul_comm]

/-- `su2OfVec v` is skew-Hermitian (`Rᴴ = -R`). -/
theorem su2OfVec_conjTranspose (v : Fin 3 → ℝ) : (su2OfVec v)ᴴ = -su2OfVec v := by
  have hstar : star (-(I / 2)) = I / 2 := by
    apply Complex.ext <;> simp; norm_num
  simp only [su2OfVec, Matrix.conjTranspose_smul, hstar]
  rw [(TauCeti.isHermitian_pauli v).eq]
  module

/-- `su2OfVec v` is traceless (`tr R = 0`). -/
theorem trace_su2OfVec (v : Fin 3 → ℝ) : (su2OfVec v).trace = 0 := by
  simp [su2OfVec, Matrix.trace_smul, TauCeti.trace_pauli]

/-- Coordinate recovery `i tr(su2OfVec v * σ_a) = v a`. -/
@[simp]
theorem vecOfSu2_su2OfVec (v : Fin 3 → ℝ) (a : Fin 3) : vecOfSu2 (su2OfVec v) a = v a := by
  simp only [vecOfSu2, su2OfVec, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    TauCeti.trace_pauli_mul_pauli]
  have hmul : I * (-(I / 2) * (2 * ((v ⬝ᵥ Pi.single a (1 : ℝ) : ℝ) : ℂ))) =
      ((v ⬝ᵥ Pi.single a (1 : ℝ) : ℝ) : ℂ) := by
    calc
      I * (-(I / 2) * (2 * ((v ⬝ᵥ Pi.single a (1 : ℝ) : ℝ) : ℂ)))
          = -(I * I) * ((v ⬝ᵥ Pi.single a (1 : ℝ) : ℝ) : ℂ) := by ring
      _ = ((v ⬝ᵥ Pi.single a (1 : ℝ) : ℝ) : ℂ) := by rw [I_mul_I]; ring
  rw [hmul, ofReal_re]
  simp [dotProduct, Pi.single_apply]

/-- Matrix commutator on `su2OfVec` corresponds to the $\mathbb{R}^3$ cross product. -/
theorem su2OfVec_comm (u v : Fin 3 → ℝ) :
    su2OfVec u * su2OfVec v - su2OfVec v * su2OfVec u = su2OfVec (u ⨯₃ v) := by
  have h1 : su2OfVec u * su2OfVec v - su2OfVec v * su2OfVec u =
      (-(I / 2)) ^ 2 • (TauCeti.pauli u * TauCeti.pauli v - TauCeti.pauli v * TauCeti.pauli u) := by
    simp only [su2OfVec, Matrix.smul_mul, Matrix.mul_smul, sq]
    module
  rw [h1, TauCeti.pauli_mul_sub_mul_pauli, smul_smul, su2OfVec]
  congr 1
  calc
    (-(I / 2)) ^ 2 * (2 * I) = (I * I) * (I / 2) := by ring
    _ = -(I / 2) := by rw [I_mul_I]; ring

/-- `screwonK k` equals `(i k / 2) • σ_3`. -/
theorem screwonK_eq (k : ℝ) : screwonK k = ((I * k) / 2) • TauCeti.pauli ![0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [screwonK, su2OfVec, TauCeti.pauli_apply] <;> ring

/-- Component form of `L = [K, R] + m K`: `L₁ = k R₂`, `L₂ = -k R₁`, and Casimir `L₃ = -m k`. -/
theorem laxL_su2OfVec (k m : ℝ) (r : Fin 3 → ℝ) :
    laxL k m (su2OfVec r) = su2OfVec ![k * r 1, -(k * r 0), -(m * k)] := by
  simp only [laxL, screwonK]
  rw [su2OfVec_comm, ← su2OfVec_smul, ← su2OfVec_add]
  congr 1
  ext i; fin_cases i <;> simp [crossProduct]

/-- Casimir invariant `L₃ = -m k` (line 178). -/
theorem laxL_third_coord (k m : ℝ) (r : Fin 3 → ℝ) :
    vecOfSu2 (laxL k m (su2OfVec r)) 2 = -(m * k) := by
  rw [laxL_su2OfVec, vecOfSu2_su2OfVec]
  rfl

/-- Third-component evolution `dR₃/dt = S₃ + k / λ` (line 178). -/
theorem rdot_third_coord (k lam : ℝ) (rdot : Fin 3 → ℝ) :
    rdot 2 = vecOfSu2 (laxS k lam (su2OfVec rdot)) 2 + k / lam := by
  have hS : laxS k lam (su2OfVec rdot) = su2OfVec (rdot + lam⁻¹ • ![0, 0, -k]) := by
    simp only [laxS, screwonK, su2OfVec_smul, su2OfVec_add]
  rw [hS, vecOfSu2_su2OfVec]
  simp [div_eq_mul_inv, mul_comm]

private lemma exp_smul_comm_self (A : Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) :
    Commute (NormedSpace.exp (x • A)) A :=
  (Commute.refl A).smul_left x |>.exp_left

private lemma exp_smul_neg_mul (A : Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) :
    NormedSpace.exp (x • A) * NormedSpace.exp ((-x) • A) = 1 := by
  have hcomm : Commute (x • A) ((-x) • A) := ((Commute.refl A).smul_left x).smul_right (-x)
  have hexp := open scoped Matrix.Norms.Operator in (NormedSpace.exp_add_of_commute hcomm).symm
  rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero] at hexp
  exact hexp

private lemma exp_neg_smul_mul (A : Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) :
    NormedSpace.exp ((-x) • A) * NormedSpace.exp (x • A) = 1 := by
  have hcomm : Commute ((-x) • A) (x • A) := ((Commute.refl A).smul_left (-x)).smul_right x
  have hexp := open scoped Matrix.Norms.Operator in (NormedSpace.exp_add_of_commute hcomm).symm
  rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero] at hexp
  exact hexp

private lemma conj_exp_add_diag (K M : Matrix (Fin 2) (Fin 2) ℂ) (x c : ℝ) :
    NormedSpace.exp (x • K) * (M + c • K) * NormedSpace.exp ((-x) • K) =
      NormedSpace.exp (x • K) * M * NormedSpace.exp ((-x) • K) + c • K := by
  have hc : NormedSpace.exp (x • K) * (c • K) = (c • K) * NormedSpace.exp (x • K) :=
    ((exp_smul_comm_self K x).smul_right c).eq
  rw [mul_add, add_mul, hc, mul_assoc (c • K), exp_smul_neg_mul, mul_one]

private lemma matrix_hasDerivAt_iff {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {F' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' i j) t := by
  constructor
  · intro h i j
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp h i)) j
  · intro h
    exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j

section MatrixExpDeriv

open scoped Matrix.Norms.Operator

private lemma toProductTop_hasDerivAt {f : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {f' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) :
    @HasDerivAt ℝ _ (Matrix (Fin 2) (Fin 2) ℂ) Matrix.addCommGroup Matrix.module
      instTopologicalSpaceMatrix _ f f' t := by
  have hentry : ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
    intro i j
    let proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact proj.hasFDerivAt.comp_hasDerivAt t h
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hentry i j

private lemma matrix_hasDerivAt_exp_smul (K : Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) :
    @HasDerivAt ℝ _ (Matrix (Fin 2) (Fin 2) ℂ) Matrix.addCommGroup Matrix.module
      instTopologicalSpaceMatrix _ (fun u : ℝ ↦ NormedSpace.exp (u • K))
      (NormedSpace.exp (x • K) * K) x :=
  toProductTop_hasDerivAt (hasDerivAt_exp_smul_const K x)

private lemma matrix_hasDerivAt_exp_neg_smul (K : Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) :
    @HasDerivAt ℝ _ (Matrix (Fin 2) (Fin 2) ℂ) Matrix.addCommGroup Matrix.module
      instTopologicalSpaceMatrix _ (fun u : ℝ ↦ NormedSpace.exp ((-u) • K))
      ((-1 : ℝ) • (K * NormedSpace.exp ((-x) • K))) x := by
  have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1 : ℝ) x := by
    simpa using hasDerivAt_neg x
  exact toProductTop_hasDerivAt ((hasDerivAt_exp_smul_const' K (-x)).scomp x hneg)

end MatrixExpDeriv

private lemma matrix_hasDerivAt_add {A B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' B' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s + B s) (A' + B') t := by
  rw [matrix_hasDerivAt_iff] at hA hB ⊢
  intro i j
  exact (hA i j).add (hB i j)

private lemma matrix_hasDerivAt_sub {A B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' B' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s - B s) (A' - B') t := by
  rw [matrix_hasDerivAt_iff] at hA hB ⊢
  intro i j
  exact (hA i j).sub (hB i j)

private lemma matrix_hasDerivAt_mul {A B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' B' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  rw [matrix_hasDerivAt_iff] at hA hB ⊢
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two]
  convert ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j)) using 1
  ring

private lemma matrix_hasDerivAt_const_mul (C : Matrix (Fin 2) (Fin 2) ℂ)
    {B : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {B' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ C * B s) (C * B') t := by
  rw [matrix_hasDerivAt_iff] at hB ⊢
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hB 0 j).const_mul (C i 0)).add ((hB 1 j).const_mul (C i 1))

private lemma matrix_hasDerivAt_mul_const {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' : Matrix (Fin 2) (Fin 2) ℂ} (C : Matrix (Fin 2) (Fin 2) ℂ) {t : ℝ}
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ A s * C) (A' * C) t := by
  rw [matrix_hasDerivAt_iff] at hA ⊢
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA i 0).mul_const (C 0 j)).add ((hA i 1).mul_const (C 1 j))

private lemma matrix_hasDerivAt_add_const {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' : Matrix (Fin 2) (Fin 2) ℂ} (C : Matrix (Fin 2) (Fin 2) ℂ) {t : ℝ}
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ A s + C) A' t := by
  rw [matrix_hasDerivAt_iff] at hA ⊢
  intro i j
  simpa using (hA i j).add_const (C i j)

private lemma matrix_hasDerivAt_unique {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {F₁ F₂ : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (h₁ : HasDerivAt F F₁ t) (h₂ : HasDerivAt F F₂ t) : F₁ = F₂ := by
  rw [matrix_hasDerivAt_iff] at h₁ h₂
  ext i j
  exact (h₁ i j).unique (h₂ i j)

private lemma matrix_hasDerivAt_smul_const {f : ℝ → ℝ} {f' : ℝ}
    (C : Matrix (Fin 2) (Fin 2) ℂ) {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ f s • C) (f' • C) t := by
  rw [matrix_hasDerivAt_iff]
  intro i j
  simp only [Matrix.smul_apply, Complex.real_smul]
  simpa using (hf.ofReal_comp).mul_const (C i j)

/-- First spatial derivative `∂_x φ(x, t) = exp(x K) L(t) exp(-x K)` (Eqs. 2–3). -/
theorem hasDerivAt_screwonAnsatz_x (k m : ℝ) (R : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ) :
    HasDerivAt (fun u ↦ screwonAnsatz k m R u t)
      (NormedSpace.exp (x • screwonK k) * laxL k m (R t) *
        NormedSpace.exp ((-x) • screwonK k)) x := by
  set K := screwonK k
  have h1 := matrix_hasDerivAt_exp_smul K x
  have h2 := matrix_hasDerivAt_exp_neg_smul K x
  have h1R : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • K) * R t)
      (NormedSpace.exp (x • K) * K * R t) x :=
    matrix_hasDerivAt_mul_const (R t) h1
  have hprod : HasDerivAt
      (fun u : ℝ ↦ NormedSpace.exp (u • K) * R t * NormedSpace.exp ((-u) • K))
      ((NormedSpace.exp (x • K) * K * R t) * NormedSpace.exp ((-x) • K) +
        (NormedSpace.exp (x • K) * R t) * ((-1 : ℝ) • (K * NormedSpace.exp ((-x) • K)))) x :=
    matrix_hasDerivAt_mul h1R h2
  have hlin : HasDerivAt (fun u : ℝ ↦ (m * u) • K) (m • K) x := by
    have hmu : HasDerivAt (fun u : ℝ ↦ m * u) m x := by
      simpa using (hasDerivAt_id x).const_mul m
    exact matrix_hasDerivAt_smul_const K hmu
  unfold screwonAnsatz
  convert matrix_hasDerivAt_add hprod hlin using 1
  have hmul : (NormedSpace.exp (x • K) * K * R t) * NormedSpace.exp ((-x) • K) +
      (NormedSpace.exp (x • K) * R t) * ((-1 : ℝ) • (K * NormedSpace.exp ((-x) • K))) =
      NormedSpace.exp (x • K) * (K * R t - R t * K) * NormedSpace.exp ((-x) • K) := by
    simp only [neg_smul, one_smul, mul_neg]
    noncomm_ring
  rw [hmul, laxL]
  simpa [K, sub_eq_add_neg] using conj_exp_add_diag K (K * R t - R t * K) x m

/-- Second spatial derivative `∂_x² φ(x, t) = exp(x K) [K, L(t)] exp(-x K)`. -/
theorem hasDerivAt_screwonAnsatz_xx (k m : ℝ) (R : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ) :
    HasDerivAt (fun u ↦ NormedSpace.exp (u • screwonK k) * laxL k m (R t) *
        NormedSpace.exp ((-u) • screwonK k))
      (NormedSpace.exp (x • screwonK k) *
        (screwonK k * laxL k m (R t) - laxL k m (R t) * screwonK k) *
        NormedSpace.exp ((-x) • screwonK k)) x := by
  have h0 := hasDerivAt_screwonAnsatz_x k 0 (fun _ ↦ laxL k m (R t)) x t
  simpa [screwonAnsatz, laxL] using h0

/-- First time derivative `∂_t φ(x, t) = exp(x K) R'(t) exp(-x K)`. -/
theorem hasDerivAt_screwonAnsatz_t (k m : ℝ) {R : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {Rdot : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hR : ∀ t, HasDerivAt R (Rdot t) t) (x t : ℝ) :
    HasDerivAt (fun s ↦ screwonAnsatz k m R x s)
      (NormedSpace.exp (x • screwonK k) * Rdot t * NormedSpace.exp ((-x) • screwonK k)) t := by
  have h1 := matrix_hasDerivAt_const_mul (NormedSpace.exp (x • screwonK k)) (hR t)
  have h2 := matrix_hasDerivAt_mul_const (NormedSpace.exp ((-x) • screwonK k)) h1
  simpa [screwonAnsatz] using matrix_hasDerivAt_add_const ((m * x) • screwonK k) h2

/-- **Screwon PDE-to-ODE reduction** (Eqs. 1–3): for `λ ≠ 0`, the screwon wave
`φ(x, t) = exp(x K) R(t) exp(-x K) + m x K` solves `∂_t² φ = ∂_x² φ + λ [∂_t φ, ∂_x φ]`
if and only if `L = [K, R] + m K` and `S = dR/dt + K / λ` satisfy `dL/dt = [K, S]` and
`dS/dt = λ [S, L]`. -/
theorem screwon_pde_iff_lax_ode {k m lam : ℝ} (hlam : lam ≠ 0)
    {R Rdot Rddot : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hR : ∀ t, HasDerivAt R (Rdot t) t) (hRdot : ∀ t, HasDerivAt Rdot (Rddot t) t) :
    (∀ x t : ℝ,
      let phit := NormedSpace.exp (x • screwonK k) * Rdot t * NormedSpace.exp ((-x) • screwonK k)
      let phix := NormedSpace.exp (x • screwonK k) * laxL k m (R t) *
        NormedSpace.exp ((-x) • screwonK k)
      let phitt := NormedSpace.exp (x • screwonK k) * Rddot t *
        NormedSpace.exp ((-x) • screwonK k)
      let phixx := NormedSpace.exp (x • screwonK k) *
        (screwonK k * laxL k m (R t) - laxL k m (R t) * screwonK k) *
        NormedSpace.exp ((-x) • screwonK k)
      phitt = phixx + lam • (phit * phix - phix * phit)) ↔
    (∀ t : ℝ,
      HasDerivAt (fun s ↦ laxL k m (R s))
        (screwonK k * laxS k lam (Rdot t) - laxS k lam (Rdot t) * screwonK k) t ∧
      HasDerivAt (fun s ↦ laxS k lam (Rdot s))
        (lam • (laxS k lam (Rdot t) * laxL k m (R t) -
          laxL k m (R t) * laxS k lam (Rdot t))) t) := by
  set K := screwonK k
  have hL_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ laxL k m (R s))
      (K * laxS k lam (Rdot t) - laxS k lam (Rdot t) * K) t := by
    intro t
    have hd : HasDerivAt (fun s ↦ K * R s - R s * K + m • K)
        (K * Rdot t - Rdot t * K) t :=
      matrix_hasDerivAt_add_const (m • K)
        (matrix_hasDerivAt_sub
          (matrix_hasDerivAt_const_mul K (hR t))
          (matrix_hasDerivAt_mul_const K (hR t)))
    unfold laxL
    convert hd using 1
    simp only [laxS, K, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    abel
  have hS_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ laxS k lam (Rdot s)) (Rddot t) t := by
    intro t
    exact matrix_hasDerivAt_add_const (lam⁻¹ • K) (hRdot t)
  have h_alg : ∀ t : ℝ,
      (K * laxL k m (R t) - laxL k m (R t) * K) +
        lam • (Rdot t * laxL k m (R t) - laxL k m (R t) * Rdot t) =
      lam • (laxS k lam (Rdot t) * laxL k m (R t) - laxL k m (R t) * laxS k lam (Rdot t)) := by
    intro t
    set L := laxL k m (R t)
    simp only [laxS, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
      smul_smul, mul_inv_cancel₀ hlam, one_smul]
    abel
  constructor
  · intro hpde t
    refine ⟨hL_deriv t, ?_⟩
    have h0 := hpde (0 : ℝ) t
    simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one] at h0
    rw [← h_alg t, ← h0]
    exact hS_deriv t
  · intro hode x t
    have hS_eq : Rddot t = lam • (laxS k lam (Rdot t) * laxL k m (R t) -
        laxL k m (R t) * laxS k lam (Rdot t)) :=
      matrix_hasDerivAt_unique (hS_deriv t) (hode t).2
    dsimp only
    set E := NormedSpace.exp (x • K)
    set Ei := NormedSpace.exp ((-x) • K)
    set L := laxL k m (R t)
    have hEiE : Ei * E = 1 := exp_neg_smul_mul K x
    have hcomm_part : (E * Rdot t * Ei) * (E * L * Ei) - (E * L * Ei) * (E * Rdot t * Ei) =
        E * (Rdot t * L - L * Rdot t) * Ei := by
      calc
        (E * Rdot t * Ei) * (E * L * Ei) - (E * L * Ei) * (E * Rdot t * Ei)
            = E * Rdot t * (Ei * E) * L * Ei - E * L * (Ei * E) * Rdot t * Ei := by
              simp only [mul_assoc]
        _ = E * Rdot t * L * Ei - E * L * Rdot t * Ei := by rw [hEiE, mul_one, mul_one]
        _ = E * (Rdot t * L - L * Rdot t) * Ei := by noncomm_ring
    rw [hcomm_part, hS_eq, mul_smul_comm, smul_mul_assoc]
    calc
      lam • (E * (laxS k lam (Rdot t) * laxL k m (R t) -
          laxL k m (R t) * laxS k lam (Rdot t)) * Ei)
          = E * (lam • (laxS k lam (Rdot t) * laxL k m (R t) -
              laxL k m (R t) * laxS k lam (Rdot t))) * Ei := by
            rw [mul_smul_comm, smul_mul_assoc]
      _ = E * ((K * laxL k m (R t) - laxL k m (R t) * K) +
            lam • (Rdot t * laxL k m (R t) - laxL k m (R t) * Rdot t)) * Ei := by
            rw [← h_alg t]
      _ = E * (K * laxL k m (R t) - laxL k m (R t) * K) * Ei +
            lam • (E * (Rdot t * laxL k m (R t) - laxL k m (R t) * Rdot t) * Ei) := by
            rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

/-- Mechanical Rajeev–Ranken Hamiltonian in canonical `(R, P)` coordinates (Eq. 5). -/
def rrHamiltonianMech (k m lam R1 R2 P1 P2 P3 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((k * P1 - lam * k * m * R2 / 2) ^ 2 +
    (k * P2 + lam * k * m * R1 / 2) ^ 2 +
    (k * P3 - lam * k * (R1 ^ 2 + R2 ^ 2) / 2) ^ 2) +
  (k ^ 2 / 2) * (R1 ^ 2 + R2 ^ 2 + m ^ 2)

/-- Cartesian 3D cylindrically symmetric quartic oscillator Hamiltonian with rotational energy
proportional to `L_z = x p_y - y p_x` (Eq. 6). -/
def rrHamiltonianCartesian (mu k m lam x y px py pz : ℝ) : ℝ :=
  (px ^ 2 + py ^ 2 + pz ^ 2) / (2 * mu) +
  lam * k * m * (x * py - y * px) / (2 * mu) +
  (lam ^ 2 * k ^ 2 * m ^ 2 / (8 * mu) - lam * k * pz / (2 * mu) + k ^ 2 / 2) * (x ^ 2 + y ^ 2) +
  (lam ^ 2 * k ^ 2 / (8 * mu)) * (x ^ 2 + y ^ 2) ^ 2 +
  k ^ 2 * m ^ 2 / 2

theorem rrHamiltonianCartesian_def (mu k m lam x y px py pz : ℝ) :
    rrHamiltonianCartesian mu k m lam x y px py pz =
      (px ^ 2 + py ^ 2 + pz ^ 2) / (2 * mu) +
      lam * k * m * (x * py - y * px) / (2 * mu) +
      (lam ^ 2 * k ^ 2 * m ^ 2 / (8 * mu) - lam * k * pz / (2 * mu) + k ^ 2 / 2) *
        (x ^ 2 + y ^ 2) +
      (lam ^ 2 * k ^ 2 / (8 * mu)) * (x ^ 2 + y ^ 2) ^ 2 +
      k ^ 2 * m ^ 2 / 2 := by
  dsimp only [rrHamiltonianCartesian]

@[simp]
theorem rrHamiltonianCartesian_apply (mu k m lam x y px py pz : ℝ) :
    rrHamiltonianCartesian mu k m lam x y px py pz =
      (px ^ 2 + py ^ 2 + pz ^ 2) / (2 * mu) +
      lam * k * m * (x * py - y * px) / (2 * mu) +
      (lam ^ 2 * k ^ 2 * m ^ 2 / (8 * mu) - lam * k * pz / (2 * mu) + k ^ 2 / 2) *
        (x ^ 2 + y ^ 2) +
      (lam ^ 2 * k ^ 2 / (8 * mu)) * (x ^ 2 + y ^ 2) ^ 2 +
      k ^ 2 * m ^ 2 / 2 := by
  dsimp only [rrHamiltonianCartesian]

/-- **Canonical Hamiltonian equivalence** (Eqs. 5–6): setting `μ = 1`, `(x, y) = (R₁, R₂)`, and
`(p_x, p_y, p_z) = (k P₁, k P₂, k P₃)` identifies the mechanical RR Hamiltonian with the 3D
cylindrically symmetric quartic oscillator Hamiltonian. -/
theorem rrHamiltonianMech_eq_cartesian (k m lam R1 R2 P1 P2 P3 : ℝ) :
    rrHamiltonianMech k m lam R1 R2 P1 P2 P3 =
      rrHamiltonianCartesian 1 k m lam R1 R2 (k * P1) (k * P2) (k * P3) := by
  unfold rrHamiltonianMech rrHamiltonianCartesian
  ring

/-- General-mass sum-of-squares form of the Cartesian RR Hamiltonian, establishing the exact
energy lower bound `H ≥ k² m² / 2 ≥ 0` for `μ > 0` (line 213). -/
theorem rrHamiltonianCartesian_eq_sum_squares {mu : ℝ} (hmu : mu ≠ 0)
    (k m lam x y px py pz : ℝ) :
    rrHamiltonianCartesian mu k m lam x y px py pz =
      ((px - lam * k * m * y / 2) ^ 2 +
        (py + lam * k * m * x / 2) ^ 2 +
        (pz - lam * k * (x ^ 2 + y ^ 2) / 2) ^ 2) / (2 * mu) +
      (k ^ 2 / 2) * (x ^ 2 + y ^ 2 + m ^ 2) := by
  unfold rrHamiltonianCartesian
  field_simp [hmu]
  ring

/-- Energy positivity `H ≥ k² m² / 2 ≥ 0` for `μ > 0` (line 213). -/
theorem rrHamiltonianCartesian_ge {mu : ℝ} (hmu : 0 < mu) (k m lam x y px py pz : ℝ) :
    k ^ 2 * m ^ 2 / 2 ≤ rrHamiltonianCartesian mu k m lam x y px py pz := by
  rw [rrHamiltonianCartesian_eq_sum_squares hmu.ne']
  have hsq : 0 ≤ ((px - lam * k * m * y / 2) ^ 2 +
      (py + lam * k * m * x / 2) ^ 2 +
      (pz - lam * k * (x ^ 2 + y ^ 2) / 2) ^ 2) / (2 * mu) := by
    positivity
  have hpot : 0 ≤ (k ^ 2 / 2) * (x ^ 2 + y ^ 2) := by positivity
  linarith

/-- Quadratic radial potential coefficient `α` (Eq. 9). -/
def alphaCoeff (mu k m lam pz : ℝ) : ℝ :=
  lam ^ 2 * k ^ 2 * m ^ 2 / (8 * mu) - lam * k * pz / (2 * mu) + k ^ 2 / 2

/-- Quartic radial potential coefficient `β` (Eq. 9). -/
def betaCoeff (mu k lam : ℝ) : ℝ :=
  lam ^ 2 * k ^ 2 / (8 * mu)

/-- Anharmonic radial potential `U(r) = α r² + β r⁴` (Eq. 9). -/
def radialPotential (mu k m lam pz r : ℝ) : ℝ :=
  alphaCoeff mu k m lam pz * r ^ 2 + betaCoeff mu k lam * r ^ 4

/-- Action of the 1D radial Schrödinger operator (left-hand side of Eq. 8) on a radial function
`ϱ` with derivatives `ϱ'`, `ϱ''` at radius `r > 0`. -/
def radialOp (hbar mu k m lam pz : ℝ) (l : ℤ) (r rho rho'' : ℝ) : ℝ :=
  -(hbar ^ 2 / (2 * mu)) * rho'' +
    (radialPotential mu k m lam pz r +
      (hbar ^ 2 / (2 * mu * r ^ 2)) * ((l : ℝ) ^ 2 - 1 / 4) +
      hbar * (l : ℝ) * lam * k * m / (2 * mu) +
      pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * rho

theorem alphaCoeff_def (mu k m lam pz : ℝ) :
    alphaCoeff mu k m lam pz =
      lam ^ 2 * k ^ 2 * m ^ 2 / (8 * mu) - lam * k * pz / (2 * mu) + k ^ 2 / 2 := by
  dsimp only [alphaCoeff]

@[simp]
theorem alphaCoeff_apply (mu k m lam pz : ℝ) :
    alphaCoeff mu k m lam pz =
      lam ^ 2 * k ^ 2 * m ^ 2 / (8 * mu) - lam * k * pz / (2 * mu) + k ^ 2 / 2 := by
  dsimp only [alphaCoeff]

theorem betaCoeff_def (mu k lam : ℝ) :
    betaCoeff mu k lam = lam ^ 2 * k ^ 2 / (8 * mu) := by
  dsimp only [betaCoeff]

@[simp]
theorem betaCoeff_apply (mu k lam : ℝ) :
    betaCoeff mu k lam = lam ^ 2 * k ^ 2 / (8 * mu) := by
  dsimp only [betaCoeff]

theorem radialPotential_def (mu k m lam pz r : ℝ) :
    radialPotential mu k m lam pz r =
      alphaCoeff mu k m lam pz * r ^ 2 + betaCoeff mu k lam * r ^ 4 := by
  dsimp only [radialPotential]

@[simp]
theorem radialPotential_apply (mu k m lam pz r : ℝ) :
    radialPotential mu k m lam pz r =
      alphaCoeff mu k m lam pz * r ^ 2 + betaCoeff mu k lam * r ^ 4 := by
  dsimp only [radialPotential]

theorem radialOp_def (hbar mu k m lam pz : ℝ) (l : ℤ) (r rho rho'' : ℝ) :
    radialOp hbar mu k m lam pz l r rho rho'' =
      -(hbar ^ 2 / (2 * mu)) * rho'' +
        (radialPotential mu k m lam pz r +
          (hbar ^ 2 / (2 * mu * r ^ 2)) * ((l : ℝ) ^ 2 - 1 / 4) +
          hbar * (l : ℝ) * lam * k * m / (2 * mu) +
          pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * rho := by
  dsimp only [radialOp]

@[simp]
theorem radialOp_apply (hbar mu k m lam pz : ℝ) (l : ℤ) (r rho rho'' : ℝ) :
    radialOp hbar mu k m lam pz l r rho rho'' =
      -(hbar ^ 2 / (2 * mu)) * rho'' +
        (radialPotential mu k m lam pz r +
          (hbar ^ 2 / (2 * mu * r ^ 2)) * ((l : ℝ) ^ 2 - 1 / 4) +
          hbar * (l : ℝ) * lam * k * m / (2 * mu) +
          pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * rho := by
  dsimp only [radialOp]

/-- Action of the cylindrical 3D Schrödinger operator on a separated mode
`ψ(r, θ, z) = r^(-1/2) ϱ(r) exp(i l θ) exp(i p_z z / ℏ)` (Eqs. 6–7). -/
def cylindricalSchrodingerAction (hbar mu k m lam pz : ℝ) (l : ℤ)
    (rho rho' rho'' r theta z : ℝ) : ℂ :=
  let phase : ℂ := exp (I * (l : ℂ) * (theta : ℂ)) * exp (I * (pz : ℂ) * (z : ℂ) / (hbar : ℂ))
  let rhalf : ℂ := ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let psi : ℂ := rhalf * (rho : ℂ) * phase
  let dpsi_dr : ℂ :=
    (((-(1 / 2 : ℝ)) * r ^ (-(3 / 2 : ℝ)) * rho + r ^ (-(1 / 2 : ℝ)) * rho' : ℝ) : ℂ) * phase
  let d2psi_dr2 : ℂ :=
    (((3 / 4 : ℝ) * r ^ (-(5 / 2 : ℝ)) * rho - r ^ (-(3 / 2 : ℝ)) * rho' +
      r ^ (-(1 / 2 : ℝ)) * rho'' : ℝ) : ℂ) * phase
  let laplacian_psi : ℂ :=
    d2psi_dr2 + ((1 / r : ℝ) : ℂ) * dpsi_dr -
      (((l : ℝ) ^ 2 / r ^ 2 + pz ^ 2 / hbar ^ 2 : ℝ) : ℂ) * psi
  (-((hbar ^ 2 / (2 * mu) : ℝ) : ℂ)) * laplacian_psi +
    (((hbar * (l : ℝ) * lam * k * m / (2 * mu) + radialPotential mu k m lam pz r +
      k ^ 2 * m ^ 2 / 2 : ℝ) : ℂ)) * psi

/-- **Cylindrical separation of variables** (Eqs. 7–8): for `r > 0`, `ℏ ≠ 0`, `μ ≠ 0`, the 3D
Schrödinger eigenvalue equation `H ψ = E ψ` for `ψ(r, θ, z) = r^(-1/2) ϱ(r) e^{i l θ} e^{i p_z z/ℏ}`
is equivalent to the 1D radial eigenvalue equation `radialOp ... r ϱ ϱ'' = E ϱ`. -/
theorem cylindrical_separation_iff {hbar mu r : ℝ} (hhbar : hbar ≠ 0) (hmu : mu ≠ 0)
    (hr : 0 < r) (k m lam pz E : ℝ) (l : ℤ) (rho rho' rho'' theta z : ℝ) :
    cylindricalSchrodingerAction hbar mu k m lam pz l rho rho' rho'' r theta z =
      (E : ℂ) * (((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (rho : ℂ) *
        (exp (I * (l : ℂ) * (theta : ℂ)) * exp (I * (pz : ℂ) * (z : ℂ) / (hbar : ℂ)))) ↔
    radialOp hbar mu k m lam pz l r rho rho'' = E * rho := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hpow1 : r ^ (-(3 / 2 : ℝ)) = r ^ (-(1 / 2 : ℝ)) * r⁻¹ := by
    have heq : (-(3 / 2 : ℝ)) = -(1 / 2 : ℝ) + (-1 : ℝ) := by norm_num
    rw [heq, Real.rpow_add hr, Real.rpow_neg_one]
  have hpow2 : r ^ (-(5 / 2 : ℝ)) = r ^ (-(1 / 2 : ℝ)) * (r ^ 2)⁻¹ := by
    have heq : (-(5 / 2 : ℝ)) = -(1 / 2 : ℝ) + (-2 : ℝ) := by norm_num
    rw [heq, Real.rpow_add hr, Real.rpow_neg hr.le 2, Real.rpow_two r]
  have hphase_ne : exp (I * (l : ℂ) * (theta : ℂ)) *
      exp (I * (pz : ℂ) * (z : ℂ) / (hbar : ℂ)) ≠ 0 :=
    mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
  have hrhalf_ne : ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
  have hlhs : cylindricalSchrodingerAction hbar mu k m lam pz l rho rho' rho'' r theta z =
      (((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (exp (I * (l : ℂ) * (theta : ℂ)) * exp (I * (pz : ℂ) * (z : ℂ) / (hbar : ℂ)))) *
      ((radialOp hbar mu k m lam pz l r rho rho'' : ℝ) : ℂ) := by
    simp only [cylindricalSchrodingerAction, radialOp, hpow1, hpow2]
    push_cast
    field_simp [hhbar, hmu, hr_ne]
    ring
  rw [hlhs]
  have hrhs : (E : ℂ) * (((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (rho : ℂ) *
      (exp (I * (l : ℂ) * (theta : ℂ)) * exp (I * (pz : ℂ) * (z : ℂ) / (hbar : ℂ)))) =
      (((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (exp (I * (l : ℂ) * (theta : ℂ)) * exp (I * (pz : ℂ) * (z : ℂ) / (hbar : ℂ)))) *
      ((E * rho : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrhs, mul_right_inj' (mul_ne_zero hrhalf_ne hphase_ne), ofReal_inj]

end

end Papers.arxiv_2312_13122
