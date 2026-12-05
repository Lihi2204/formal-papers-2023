module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charbel Bou Chaaya, Mohamad Assaad, Tijani
   Chahed, "Initial Access Optimization for RIS-assisted Millimeter Wave Wireless Networks",
   arXiv:2301.09096 (v1), https://arxiv.org/abs/2301.09096. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# System Model and Initial Access Problem Formulation for RIS-Assisted mmWave Networks

This module formalizes the downlink millimeter-wave (mmWave) wireless system model with a
reconfigurable intelligent surface (RIS), the line-of-sight (LoS) array steering vectors and
channel models, and the single-timeslot initial access optimization problem in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2301.09096».IsBinaryVal`, `Papers.«arxiv-2301.09096».IsBinaryVec`:
  Binary $\{0, 1\}$ value and vector predicates for zone coverage indicators $r_q$ and beam
  selection indicators $y_n$, together with algebraic characterization $x^2 = x \leftrightarrow
  x \in \{0, 1\}$.
* `Papers.«arxiv-2301.09096».IsValidPhaseShift`, `Papers.«arxiv-2301.09096».risPhaseVec`,
  `Papers.«arxiv-2301.09096».risMatrix`:
  Phase-shift constraint $\bm{\theta} \in [0, 2\pi]^M$, unit-modulus phase vector
  $[e^{j\theta_1}, \dots, e^{j\theta_M}]^T$, and diagonal reflection matrix
  $\bm{\Theta} = \mathrm{diag}([e^{j\theta_1}, \dots, e^{j\theta_M}])$ with unitarity identities
  $\bm{\Theta}^H \bm{\Theta} = \bm{I}$ and $\bm{\Theta} \bm{\Theta}^H = \bm{I}$.
* `Papers.«arxiv-2301.09096».effectiveChannelConj`,
  `Papers.«arxiv-2301.09096».channelBeamResponse`, `Papers.«arxiv-2301.09096».zoneSNR`,
  `Papers.«arxiv-2301.09096».IsZoneActivated`:
  Composite downlink channel $\bm{h}_q^H = \bm{h}_{r,q}^H \bm{\Theta} \bm{G} + \bm{h}_{d,q}^H$,
  beam response $\bm{h}_q^H \bm{b}_n$, average received signal-to-noise ratio $\mathrm{SNR}_q$,
  and threshold activation constraint $\mathrm{SNR}_q \ge \tau r_q$.
* `Papers.«arxiv-2301.09096».steeringVec`, `Papers.«arxiv-2301.09096».modTwoPhase`:
  Uniform linear array steering vector $\bm{a}(\phi, N) = \frac{1}{\sqrt{N}} [1, e^{j\pi\phi},
  \dots, e^{j\pi(N-1)\phi}]^T$, its $2$-periodicity $\bm{a}(\phi + 2, N) = \bm{a}(\phi, N)$,
  modulo-$2$ phase reduction $\phi - 2\lfloor\phi/2\rfloor \in [0, 2)$, and unit $\ell_2$-norm
  $\bm{a}(\phi, N)^H \bm{a}(\phi, N) = 1$.
* `Papers.«arxiv-2301.09096».pathLoss`, `Papers.«arxiv-2301.09096».losBeam`,
  `Papers.«arxiv-2301.09096».losDirectChannel`, `Papers.«arxiv-2301.09096».losDirectChannelConj`,
  `Papers.«arxiv-2301.09096».losRISZoneChannel`,
  `Papers.«arxiv-2301.09096».losRISZoneChannelConj`, `Papers.«arxiv-2301.09096».losBSRISMatrix`:
  Distance-dependent path loss $L(d) = C_0 (d / D_0)^{-\alpha}$ and line-of-sight (LoS) beam and
  channel models $\bm{b}_n, \bm{h}_{d,q}^H, \bm{h}_{r,q}^H, \bm{G}$.
* `Papers.«arxiv-2301.09096».p1Objective`, `Papers.«arxiv-2301.09096».IsP1Feasible`,
  `Papers.«arxiv-2301.09096».IsP1FixedThetaOptimal`, `Papers.«arxiv-2301.09096».IsP1Optimal`:
  Weighted covered-zone objective $\sum_{q=1}^Q r_q w_q$, feasibility predicate (requiring at least
  one active beam $\sum_{n=1}^N y_n > 0$ so the $\mathrm{SNR}_q$ denominator is nonzero),
  fixed-$\bm{\theta}$ optimality predicate, and joint optimality predicate for the single-timeslot
  initial access optimization problem.

## Source correspondence

* Section II-A (`\label{sec:2}`, lines 102–136):
  - Eq. (1) (lines 107–112): `effectiveChannelConj`, `channelBeamResponse`, `zoneSNR`,
    `IsZoneActivated`, `isZoneActivated_iff_cleared_denom`, `risPhaseVec`, `risMatrix`.
  - Eq. (2) (lines 121–125): `steeringVec`, `modTwoPhase`, `steeringVec_add_two`,
    `steeringVec_modTwoPhase`, `modTwoPhase_mem_Ico`, `sum_norm_sq_steeringVec`,
    `star_steeringVec_dotProduct_self`.
  - Eq. (3) (lines 126–129): `pathLoss`, `pathLoss_at_ref`, `pathLoss_pos`, `pathLoss_antitone`.
  - Eqs. (4)–(7) (lines 130–136): `losBeam`, `losDirectChannel`, `losDirectChannelConj`,
    `losRISZoneChannel`, `losRISZoneChannelConj`, `losBSRISMatrix`.
* Section II-B (`\label{P1}`, lines 138–149):
  - Problem (P1) (lines 140–148): `p1Objective`, `IsP1Feasible`, `IsP1FixedThetaOptimal`,
    `IsP1Optimal`, `isP1Feasible_zero_zones`, `isP1Feasible_all_beams_zero_zones`,
    `p1Objective_nonneg_of_isBinaryVec`, `p1Objective_le_sum_of_isBinaryVec`.
-/

public section

open Matrix Complex
open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2301_09096

/-! ### Binary Indicator Constraints and RIS Phase-Shift Bounds -/

/-- Binary $\{0, 1\}$ value constraint for a real scalar $x \in \{0, 1\}$. -/
def IsBinaryVal (x : ℝ) : Prop :=
  x = 0 ∨ x = 1

/-- Binary $\{0, 1\}^k$ vector constraint requiring every entry $x_i \in \{0, 1\}$. -/
def IsBinaryVec {k : ℕ} (x : Fin k → ℝ) : Prop :=
  ∀ i : Fin k, x i = 0 ∨ x i = 1

@[simp, grind =]
theorem isBinaryVal_iff (x : ℝ) : IsBinaryVal x ↔ x = 0 ∨ x = 1 :=
  Iff.rfl

theorem isBinaryVec_iff {k : ℕ} (x : Fin k → ℝ) :
    IsBinaryVec x ↔ ∀ i : Fin k, x i = 0 ∨ x i = 1 :=
  Iff.rfl

theorem isBinaryVec_iff_forall_isBinaryVal {k : ℕ} (x : Fin k → ℝ) :
    IsBinaryVec x ↔ ∀ i : Fin k, IsBinaryVal (x i) :=
  Iff.rfl

theorem isBinaryVal_zero : IsBinaryVal 0 :=
  Or.inl rfl

theorem isBinaryVal_one : IsBinaryVal 1 :=
  Or.inr rfl

@[simp]
theorem isBinaryVec_zero {k : ℕ} : IsBinaryVec (0 : Fin k → ℝ) :=
  fun _ => Or.inl rfl

@[simp]
theorem isBinaryVec_one {k : ℕ} : IsBinaryVec (1 : Fin k → ℝ) :=
  fun _ => Or.inr rfl

/-- Any binary scalar $x \in \{0, 1\}$ is idempotent: $x^2 = x$. -/
theorem sq_eq_self_of_isBinaryVal {x : ℝ} (hx : IsBinaryVal x) : x ^ 2 = x := by
  rcases hx with rfl | rfl <;> norm_num

/-- Every component of a binary vector $x \in \{0, 1\}^k$ satisfies $x_i^2 = x_i$. -/
theorem sq_eq_self_of_isBinaryVec {k : ℕ} {x : Fin k → ℝ} (hx : IsBinaryVec x) (i : Fin k) :
    x i ^ 2 = x i :=
  sq_eq_self_of_isBinaryVal (hx i)

/-- A real scalar satisfies $x^2 = x$ if and only if $x \in \{0, 1\}$. -/
theorem sq_eq_self_iff_isBinaryVal (x : ℝ) : x ^ 2 = x ↔ IsBinaryVal x := by
  constructor
  · intro h
    rw [isBinaryVal_iff]
    have hmul : x * (x - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · exact sq_eq_self_of_isBinaryVal

/-- A real scalar satisfies $x^2 - x = 0$ if and only if $x \in \{0, 1\}$. -/
theorem sub_self_eq_zero_iff_isBinaryVal (x : ℝ) : x ^ 2 - x = 0 ↔ IsBinaryVal x := by
  rw [sub_eq_zero, sq_eq_self_iff_isBinaryVal]

/-- Any binary scalar $x \in \{0, 1\}$ is nonnegative. -/
theorem nonneg_of_isBinaryVal {x : ℝ} (hx : IsBinaryVal x) : 0 ≤ x := by
  rcases hx with rfl | rfl <;> norm_num

/-- Any binary scalar $x \in \{0, 1\}$ is at most $1$. -/
theorem le_one_of_isBinaryVal {x : ℝ} (hx : IsBinaryVal x) : x ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

/-- Every entry of a binary vector $x \in \{0, 1\}^k$ is nonnegative. -/
theorem nonneg_of_isBinaryVec {k : ℕ} {x : Fin k → ℝ} (hx : IsBinaryVec x) (i : Fin k) :
    0 ≤ x i :=
  nonneg_of_isBinaryVal (hx i)

/-- Every entry of a binary vector $x \in \{0, 1\}^k$ is at most $1$. -/
theorem le_one_of_isBinaryVec {k : ℕ} {x : Fin k → ℝ} (hx : IsBinaryVec x) (i : Fin k) :
    x i ≤ 1 :=
  le_one_of_isBinaryVal (hx i)

/-- A binary vector $x \in \{0, 1\}^k$ has strictly positive entry sum if and only if at least one
entry equals $1$. -/
theorem sum_pos_iff_exists_eq_one_of_isBinaryVec {k : ℕ} {x : Fin k → ℝ} (hx : IsBinaryVec x) :
    (0 < ∑ i : Fin k, x i) ↔ ∃ i : Fin k, x i = 1 := by
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hzero : ∀ i : Fin k, x i = 0 := fun i => (hx i).resolve_right (hno i)
    have hsum : (∑ i : Fin k, x i) = 0 := Finset.sum_eq_zero fun i _ => hzero i
    linarith
  · rintro ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ => nonneg_of_isBinaryVec hx i)
      ⟨i₀, Finset.mem_univ i₀, by linarith⟩

/-- For a binary vector $x \in \{0, 1\}^k$, having entry sum at least $1$ is equivalent to having
strictly positive entry sum. -/
theorem one_le_sum_iff_sum_pos_of_isBinaryVec {k : ℕ} {x : Fin k → ℝ} (hx : IsBinaryVec x) :
    (1 ≤ ∑ i : Fin k, x i) ↔ 0 < ∑ i : Fin k, x i := by
  constructor
  · intro h; linarith
  · intro hpos
    rcases (sum_pos_iff_exists_eq_one_of_isBinaryVec hx).mp hpos with ⟨i₀, hi₀⟩
    calc
      (1 : ℝ) = x i₀ := hi₀.symm
      _ ≤ ∑ i : Fin k, x i :=
        Finset.single_le_sum (fun i _ => nonneg_of_isBinaryVec hx i) (Finset.mem_univ i₀)

/-- Phase-shift domain constraint $\bm{\theta} \in [0, 2\pi]^M$ for an $M$-element RIS. -/
def IsValidPhaseShift {M : ℕ} (θ : Fin M → ℝ) : Prop :=
  ∀ i : Fin M, 0 ≤ θ i ∧ θ i ≤ 2 * Real.pi

theorem isValidPhaseShift_iff {M : ℕ} (θ : Fin M → ℝ) :
    IsValidPhaseShift θ ↔ ∀ i : Fin M, 0 ≤ θ i ∧ θ i ≤ 2 * Real.pi :=
  Iff.rfl

/-- The zero phase-shift vector $\bm{\theta} = \bm{0}$ lies in $[0, 2\pi]^M$. -/
@[simp]
theorem isValidPhaseShift_zero {M : ℕ} : IsValidPhaseShift (0 : Fin M → ℝ) := by
  intro _
  exact ⟨le_rfl, by positivity⟩

/-! ### RIS Reflection Vector and Diagonal Reflection Matrix -/

/-- Unit-modulus RIS reflection phase vector $\bm{t}(\bm{\theta}) = [e^{j\theta_1}, \dots,
e^{j\theta_M}]^T \in \mathbb{C}^M$. -/
noncomputable def risPhaseVec {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) : ℂ :=
  Complex.exp (Complex.I * (θ m : ℂ))

/-- Diagonal RIS reflection matrix $\bm{\Theta} = \mathrm{diag}([e^{j\theta_1}, \dots,
e^{j\theta_M}]) \in \mathbb{C}^{M \times M}$. -/
noncomputable def risMatrix {M : ℕ} (θ : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (risPhaseVec θ)

theorem risPhaseVec_def {M : ℕ} (θ : Fin M → ℝ) :
    risPhaseVec θ = fun m => Complex.exp (Complex.I * (θ m : ℂ)) := by
  rfl

theorem risMatrix_def {M : ℕ} (θ : Fin M → ℝ) :
    risMatrix θ = Matrix.diagonal (risPhaseVec θ) := by
  rfl

@[simp, grind =]
theorem risPhaseVec_apply {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    risPhaseVec θ m = Complex.exp (Complex.I * (θ m : ℂ)) := by
  rfl

/-- Each RIS reflection coefficient $e^{j\theta_m}$ has unit modulus $|e^{j\theta_m}| = 1$. -/
theorem norm_risPhaseVec {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    ‖risPhaseVec θ m‖ = 1 := by
  rw [risPhaseVec_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (θ m)

/-- The complex conjugate of the $m$-th RIS phase coefficient is $e^{-j\theta_m}$. -/
theorem star_risPhaseVec {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    star (risPhaseVec θ m) = Complex.exp (-Complex.I * (θ m : ℂ)) := by
  rw [risPhaseVec_apply, Complex.star_def, ← Complex.exp_conj]
  simp

/-- Conjugate product identity $\overline{e^{j\theta_m}} e^{j\theta_m} = 1$. -/
theorem star_mul_risPhaseVec {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    star (risPhaseVec θ m) * risPhaseVec θ m = 1 := by
  rw [star_risPhaseVec, risPhaseVec_apply, ← Complex.exp_add]
  ring_nf
  exact Complex.exp_zero

/-- Product identity $e^{j\theta_m} \overline{e^{j\theta_m}} = 1$. -/
theorem risPhaseVec_mul_star {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    risPhaseVec θ m * star (risPhaseVec θ m) = 1 := by
  rw [mul_comm, star_mul_risPhaseVec]

@[simp]
theorem risMatrix_apply_same {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    risMatrix θ m m = risPhaseVec θ m := by
  simp [risMatrix]

theorem risMatrix_apply_ne {M : ℕ} (θ : Fin M → ℝ) {m₁ m₂ : Fin M} (h : m₁ ≠ m₂) :
    risMatrix θ m₁ m₂ = 0 := by
  simp [risMatrix, h]

/-- Unitarity of the RIS reflection matrix: $\bm{\Theta}^H \bm{\Theta} = \bm{I}_M$. -/
theorem risMatrix_conjTranspose_mul_self {M : ℕ} (θ : Fin M → ℝ) :
    (risMatrix θ).conjTranspose * risMatrix θ = 1 := by
  rw [risMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, star_mul_risPhaseVec]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Unitarity of the RIS reflection matrix: $\bm{\Theta} \bm{\Theta}^H = \bm{I}_M$. -/
theorem risMatrix_mul_conjTranspose_self {M : ℕ} (θ : Fin M → ℝ) :
    risMatrix θ * (risMatrix θ).conjTranspose = 1 := by
  rw [risMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, risPhaseVec_mul_star]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-! ### Composite Downlink Channel and Zone SNR Activation -/

/-- Conjugate-transposed composite BS-to-zone-$q$ downlink channel row vector
$\bm{h}_q^H = \bm{h}_{r,q}^H \bm{\Theta} \bm{G} + \bm{h}_{d,q}^H \in \mathbb{C}^{1 \times N_a}$. -/
noncomputable def effectiveChannelConj {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) : Fin N_a → ℂ :=
  ((star h_rq ᵥ* risMatrix θ) ᵥ* G) + star h_dq

theorem effectiveChannelConj_def {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) :
    effectiveChannelConj h_rq θ G h_dq = ((star h_rq ᵥ* risMatrix θ) ᵥ* G) + star h_dq := by
  rfl

@[simp, grind =]
theorem effectiveChannelConj_apply {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (k : Fin N_a) :
    effectiveChannelConj h_rq θ G h_dq k =
      ((star h_rq ᵥ* risMatrix θ) ᵥ* G) k + star (h_dq k) := by
  rfl

/-- Complex baseband response $(\bm{h}_{r,q}^H \bm{\Theta} \bm{G} + \bm{h}_{d,q}^H) \bm{b}_n$
of zone $q$ under transmit beam $\bm{b}_n$. -/
noncomputable def channelBeamResponse {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b_n : Fin N_a → ℂ) : ℂ :=
  effectiveChannelConj h_rq θ G h_dq ⬝ᵥ b_n

theorem channelBeamResponse_def {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b_n : Fin N_a → ℂ) :
    channelBeamResponse h_rq θ G h_dq b_n = effectiveChannelConj h_rq θ G h_dq ⬝ᵥ b_n := by
  rfl

/-- Average received signal-to-noise ratio of zone $q$:
$$\mathrm{SNR}_q = \frac{\sum_{n=1}^N |(\bm{h}_{r,q}^H \bm{\Theta} \bm{G} + \bm{h}_{d,q}^H)
\bm{b}_n|^2 y_n}{\sigma^2 \sum_{n=1}^N y_n}.$$ -/
noncomputable def zoneSNR {M N_a N : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ : ℝ) (y : Fin N → ℝ) : ℝ :=
  (∑ n : Fin N, ‖channelBeamResponse h_rq θ G h_dq (b n)‖ ^ 2 * y n) /
    (σ ^ 2 * ∑ n : Fin N, y n)

theorem zoneSNR_def {M N_a N : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ : ℝ) (y : Fin N → ℝ) :
    zoneSNR h_rq θ G h_dq b σ y =
      (∑ n : Fin N, ‖channelBeamResponse h_rq θ G h_dq (b n)‖ ^ 2 * y n) /
        (σ ^ 2 * ∑ n : Fin N, y n) := by
  rfl

/-- Zone $q$ activation threshold condition $\mathrm{SNR}_q \ge \tau r_q$. -/
def IsZoneActivated {M N_a N : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (y : Fin N → ℝ) (r_q : ℝ) : Prop :=
  τ * r_q ≤ zoneSNR h_rq θ G h_dq b σ y

theorem isZoneActivated_iff {M N_a N : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (y : Fin N → ℝ) (r_q : ℝ) :
    IsZoneActivated h_rq θ G h_dq b σ τ y r_q ↔ τ * r_q ≤ zoneSNR h_rq θ G h_dq b σ y :=
  Iff.rfl

/-- Whenever the beam selection weights $y_n$ are nonnegative, the zone SNR is nonnegative. -/
theorem zoneSNR_nonneg {M N_a N : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ : ℝ)
    {y : Fin N → ℝ} (hy : ∀ n : Fin N, 0 ≤ y n) :
    0 ≤ zoneSNR h_rq θ G h_dq b σ y := by
  rw [zoneSNR_def]
  apply div_nonneg
  · exact Finset.sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (hy n)
  · exact mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun n _ => hy n)

/-- Setting $r_q = 0$ (zone $q$ not marked covered) always satisfies the activation condition
when beam weights $y_n$ are nonnegative. -/
theorem isZoneActivated_zero_zone {M N_a N : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    {y : Fin N → ℝ} (hy : ∀ n : Fin N, 0 ≤ y n) :
    IsZoneActivated h_rq θ G h_dq b σ τ y 0 := by
  rw [isZoneActivated_iff, mul_zero]
  exact zoneSNR_nonneg h_rq θ G h_dq b σ hy

/-- For nonzero noise standard deviation $\sigma \ne 0$ and at least one active beam
($\sum_{n=1}^N y_n > 0$), the zone activation inequality $\mathrm{SNR}_q \ge \tau r_q$ is
equivalent to the cleared-denominator form
$\tau \sigma^2 r_q \sum_{n=1}^N y_n \le \sum_{n=1}^N |\bm{h}_q^H \bm{b}_n|^2 y_n$. -/
theorem isZoneActivated_iff_cleared_denom {M N_a N : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ)
    {y : Fin N → ℝ} (hy : 0 < ∑ n : Fin N, y n) (r_q : ℝ) :
    IsZoneActivated h_rq θ G h_dq b σ τ y r_q ↔
      τ * σ ^ 2 * r_q * (∑ n : Fin N, y n) ≤
        ∑ n : Fin N, ‖channelBeamResponse h_rq θ G h_dq (b n)‖ ^ 2 * y n := by
  rw [isZoneActivated_iff, zoneSNR_def]
  have hdenom : 0 < σ ^ 2 * ∑ n : Fin N, y n := mul_pos (sq_pos_of_ne_zero hσ) hy
  rw [le_div_iff₀ hdenom]
  constructor <;> intro h <;> linarith

/-! ### Uniform Linear Array Steering Vector and 2-Periodicity -/

/-- Array steering vector $\bm{a}(\phi, N) = \frac{1}{\sqrt{N}} [1, e^{j\pi\phi}, \dots,
e^{j\pi(N-1)\phi}]^T \in \mathbb{C}^N$. -/
noncomputable def steeringVec (φ : ℝ) (N : ℕ) (k : Fin N) : ℂ :=
  (1 / (Real.sqrt (N : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (Real.pi : ℂ) * (k.val : ℂ) * (φ : ℂ))

/-- Modulo-$2$ phase reduction $\phi - 2\lfloor\phi/2\rfloor \in [0, 2)$. -/
noncomputable def modTwoPhase (φ : ℝ) : ℝ :=
  φ - 2 * (⌊φ / 2⌋ : ℝ)

theorem steeringVec_def (φ : ℝ) (N : ℕ) :
    steeringVec φ N = fun k : Fin N =>
      (1 / (Real.sqrt (N : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (k.val : ℂ) * (φ : ℂ)) := by
  rfl

@[simp, grind =]
theorem steeringVec_apply (φ : ℝ) (N : ℕ) (k : Fin N) :
    steeringVec φ N k =
      (1 / (Real.sqrt (N : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (k.val : ℂ) * (φ : ℂ)) := by
  rfl

theorem modTwoPhase_def (φ : ℝ) :
    modTwoPhase φ = φ - 2 * (⌊φ / 2⌋ : ℝ) := by
  rfl

/-- The initial entry ($k = 0$) of the steering vector $\bm{a}(\phi, N)$ equals $1/\sqrt{N}$. -/
theorem steeringVec_zero {N : ℕ} [NeZero N] (φ : ℝ) :
    steeringVec φ N 0 = 1 / (Real.sqrt (N : ℝ) : ℂ) := by
  simp [steeringVec]

/-- The steering vector function $\bm{a}(\phi, N)$ is $2$-periodic in $\phi$:
$\bm{a}(\phi + 2, N) = \bm{a}(\phi, N)$. -/
theorem steeringVec_add_two (φ : ℝ) (N : ℕ) :
    steeringVec (φ + 2) N = steeringVec φ N := by
  ext k
  simp only [steeringVec_apply, Complex.ofReal_add, Complex.ofReal_ofNat]
  have hexp :
      Complex.I * (Real.pi : ℂ) * (k.val : ℂ) * ((φ : ℂ) + 2) =
        Complex.I * (Real.pi : ℂ) * (k.val : ℂ) * (φ : ℂ) +
          (k.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- The steering vector function $\bm{a}(\phi, N)$ is invariant under integer multiples of $2$:
$\bm{a}(\phi + 2z, N) = \bm{a}(\phi, N)$ for all $z \in \mathbb{Z}$. -/
theorem steeringVec_add_two_mul_int (φ : ℝ) (N : ℕ) (z : ℤ) :
    steeringVec (φ + 2 * (z : ℝ)) N = steeringVec φ N := by
  ext k
  simp only [steeringVec_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast]
  have hexp :
      Complex.I * (Real.pi : ℂ) * (k.val : ℂ) * ((φ : ℂ) + 2 * (z : ℂ)) =
        Complex.I * (Real.pi : ℂ) * (k.val : ℂ) * (φ : ℂ) +
          ((k.val : ℤ) * z : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The modulo-$2$ reduced phase $\phi - 2\lfloor\phi/2\rfloor$ is nonnegative. -/
theorem modTwoPhase_nonneg (φ : ℝ) : 0 ≤ modTwoPhase φ := by
  rw [modTwoPhase_def]
  have h := Int.floor_le (φ / 2)
  linarith

/-- The modulo-$2$ reduced phase $\phi - 2\lfloor\phi/2\rfloor$ is strictly less than $2$. -/
theorem modTwoPhase_lt_two (φ : ℝ) : modTwoPhase φ < 2 := by
  rw [modTwoPhase_def]
  have h := Int.lt_floor_add_one (φ / 2)
  linarith

/-- The modulo-$2$ reduced phase $\phi - 2\lfloor\phi/2\rfloor$ lies in $[0, 2)$. -/
theorem modTwoPhase_mem_Ico (φ : ℝ) : modTwoPhase φ ∈ Set.Ico 0 2 :=
  ⟨modTwoPhase_nonneg φ, modTwoPhase_lt_two φ⟩

/-- Replacing $\phi$ by its modulo-$2$ reduction $\phi - 2\lfloor\phi/2\rfloor \in [0, 2)$ leaves
the steering vector $\bm{a}(\phi, N)$ unchanged. -/
theorem steeringVec_modTwoPhase (φ : ℝ) (N : ℕ) :
    steeringVec (modTwoPhase φ) N = steeringVec φ N := by
  have h : modTwoPhase φ = φ + 2 * ((-⌊φ / 2⌋ : ℤ) : ℝ) := by
    rw [modTwoPhase_def]
    push_cast
    ring
  rw [h, steeringVec_add_two_mul_int]

/-- Every component of the steering vector $\bm{a}(\phi, N)$ has modulus $1 / \sqrt{N}$. -/
theorem norm_steeringVec_apply (φ : ℝ) {N : ℕ} (k : Fin N) :
    ‖steeringVec φ N k‖ = 1 / Real.sqrt (N : ℝ) := by
  rw [steeringVec_apply, norm_mul]
  have hexp :
      Complex.I * (Real.pi : ℂ) * (k.val : ℂ) * (φ : ℂ) =
        ((Real.pi * (k.val : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The squared Euclidean norm of the steering vector $\bm{a}(\phi, N)$ equals $1$ for $N > 0$. -/
theorem sum_norm_sq_steeringVec (φ : ℝ) {N : ℕ} (hN : 0 < N) :
    ∑ k : Fin N, ‖steeringVec φ N k‖ ^ 2 = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsq : ∀ k : Fin N, ‖steeringVec φ N k‖ ^ 2 = 1 / (N : ℝ) := by
    intro k
    rw [norm_steeringVec_apply, div_pow, one_pow, Real.sq_sqrt (le_of_lt hN_pos)]
  simp_rw [hsq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel (ne_of_gt hN_pos)]

/-- The steering vector is unit-normalized: $\bm{a}(\phi, N)^H \bm{a}(\phi, N) = 1$ for $N > 0$. -/
theorem star_steeringVec_dotProduct_self (φ : ℝ) {N : ℕ} (hN : 0 < N) :
    star (steeringVec φ N) ⬝ᵥ steeringVec φ N = 1 := by
  rw [dotProduct]
  have hterm : ∀ k : Fin N,
      star (steeringVec φ N) k * steeringVec φ N k = (‖steeringVec φ N k‖ ^ 2 : ℝ) := by
    intro k
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, sum_norm_sq_steeringVec φ hN, Complex.ofReal_one]

/-! ### Distance-Dependent Path Loss and LoS Beams and Channels -/

/-- Distance-dependent path loss $L(d) = C_0 (d / D_0)^{-\alpha}$. -/
noncomputable def pathLoss (C₀ D₀ α d : ℝ) : ℝ :=
  C₀ * (d / D₀) ^ (-α)

theorem pathLoss_def (C₀ D₀ α d : ℝ) :
    pathLoss C₀ D₀ α d = C₀ * (d / D₀) ^ (-α) := by
  rfl

/-- At the reference distance $d = D_0 > 0$, the path loss equals the reference loss $C_0$. -/
theorem pathLoss_at_ref (C₀ : ℝ) {D₀ : ℝ} (hD₀ : 0 < D₀) (α : ℝ) :
    pathLoss C₀ D₀ α D₀ = C₀ := by
  rw [pathLoss_def, div_self (ne_of_gt hD₀), Real.one_rpow, mul_one]

/-- Path loss $L(d)$ is strictly positive for $C_0 > 0$, $D_0 > 0$, and $d > 0$. -/
theorem pathLoss_pos {C₀ D₀ : ℝ} (hC₀ : 0 < C₀) (hD₀ : 0 < D₀) (α : ℝ) {d : ℝ} (hd : 0 < d) :
    0 < pathLoss C₀ D₀ α d := by
  rw [pathLoss_def]
  exact mul_pos hC₀ (Real.rpow_pos_of_pos (div_pos hd hD₀) (-α))

/-- Path loss $L(d)$ is nonnegative for $C_0 \ge 0$, $D_0 > 0$, and $d \ge 0$. -/
theorem pathLoss_nonneg {C₀ D₀ : ℝ} (hC₀ : 0 ≤ C₀) (hD₀ : 0 < D₀) (α : ℝ) {d : ℝ}
    (hd : 0 ≤ d) : 0 ≤ pathLoss C₀ D₀ α d := by
  rw [pathLoss_def]
  exact mul_nonneg hC₀ (Real.rpow_nonneg (div_nonneg hd (le_of_lt hD₀)) (-α))

/-- Path loss $L(d)$ is monotone non-increasing (antitone) in distance $d > 0$ when $C_0 \ge 0$,
$D_0 > 0$, and the path-loss decay exponent satisfies $\alpha \ge 0$. -/
theorem pathLoss_antitone {C₀ D₀ α d₁ d₂ : ℝ}
    (hC₀ : 0 ≤ C₀) (hD₀ : 0 < D₀) (hα : 0 ≤ α) (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    pathLoss C₀ D₀ α d₂ ≤ pathLoss C₀ D₀ α d₁ := by
  rw [pathLoss_def, pathLoss_def]
  apply mul_le_mul_of_nonneg_left _ hC₀
  have hdiv₁ : 0 < d₁ / D₀ := div_pos hd₁ hD₀
  have hdiv : d₁ / D₀ ≤ d₂ / D₀ := div_le_div_of_nonneg_right hd (le_of_lt hD₀)
  exact Real.rpow_le_rpow_of_nonpos hdiv₁ hdiv (neg_nonpos.mpr hα)

/-- BS transmit beam vector $\bm{b}_n = \sqrt{P_t}\, \bm{a}(2 \frac{d_a}{\lambda} \cos(\varphi_n),
N_a) \in \mathbb{C}^{N_a}$. -/
noncomputable def losBeam (P_t d_a lam φ_n : ℝ) (N_a : ℕ) (k : Fin N_a) : ℂ :=
  (Real.sqrt P_t : ℂ) * steeringVec (2 * (d_a / lam) * Real.cos φ_n) N_a k

theorem losBeam_def (P_t d_a lam φ_n : ℝ) (N_a : ℕ) :
    losBeam P_t d_a lam φ_n N_a =
      fun k => (Real.sqrt P_t : ℂ) * steeringVec (2 * (d_a / lam) * Real.cos φ_n) N_a k := by
  rfl

@[simp, grind =]
theorem losBeam_apply (P_t d_a lam φ_n : ℝ) (N_a : ℕ) (k : Fin N_a) :
    losBeam P_t d_a lam φ_n N_a k =
      (Real.sqrt P_t : ℂ) * steeringVec (2 * (d_a / lam) * Real.cos φ_n) N_a k := by
  rfl

/-- Under half-wavelength BS antenna spacing $d_a = \lambda / 2$ ($\lambda \ne 0$), the beam
vector simplifies to $\bm{b}_n = \sqrt{P_t}\, \bm{a}(\cos(\varphi_n), N_a)$. -/
theorem losBeam_half_wavelength (P_t : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (φ_n : ℝ) (N_a : ℕ)
    (k : Fin N_a) :
    losBeam P_t (lam / 2) lam φ_n N_a k =
      (Real.sqrt P_t : ℂ) * steeringVec (Real.cos φ_n) N_a k := by
  rw [losBeam_apply]
  have hsp : 2 * (lam / 2 / lam) * Real.cos φ_n = Real.cos φ_n := by
    field_simp [hlam]
  rw [hsp]

/-- Direct BS-to-zone-$q$ LoS channel vector $\bm{h}_{d,q} = \sqrt{N_a L(d_q)}\,
\bm{a}(2 \frac{d_a}{\lambda} \cos(\vartheta_q), N_a) \in \mathbb{C}^{N_a}$. -/
noncomputable def losDirectChannel (C₀ D₀ α d_q d_a lam ϑ_q : ℝ) (N_a : ℕ) (k : Fin N_a) : ℂ :=
  (Real.sqrt ((N_a : ℝ) * pathLoss C₀ D₀ α d_q) : ℂ) *
    steeringVec (2 * (d_a / lam) * Real.cos ϑ_q) N_a k

/-- Conjugate-transposed direct BS-to-zone-$q$ LoS channel row vector
$\bm{h}_{d,q}^H = \sqrt{N_a L(d_q)}\, \bm{a}^H(2 \frac{d_a}{\lambda} \cos(\vartheta_q), N_a)$. -/
noncomputable def losDirectChannelConj (C₀ D₀ α d_q d_a lam ϑ_q : ℝ) (N_a : ℕ) (k : Fin N_a) : ℂ :=
  star (losDirectChannel C₀ D₀ α d_q d_a lam ϑ_q N_a k)

theorem losDirectChannel_def (C₀ D₀ α d_q d_a lam ϑ_q : ℝ) (N_a : ℕ) :
    losDirectChannel C₀ D₀ α d_q d_a lam ϑ_q N_a =
      fun k => (Real.sqrt ((N_a : ℝ) * pathLoss C₀ D₀ α d_q) : ℂ) *
        steeringVec (2 * (d_a / lam) * Real.cos ϑ_q) N_a k := by
  rfl

@[simp, grind =]
theorem losDirectChannel_apply (C₀ D₀ α d_q d_a lam ϑ_q : ℝ) (N_a : ℕ) (k : Fin N_a) :
    losDirectChannel C₀ D₀ α d_q d_a lam ϑ_q N_a k =
      (Real.sqrt ((N_a : ℝ) * pathLoss C₀ D₀ α d_q) : ℂ) *
        steeringVec (2 * (d_a / lam) * Real.cos ϑ_q) N_a k := by
  rfl

theorem losDirectChannelConj_def (C₀ D₀ α d_q d_a lam ϑ_q : ℝ) (N_a : ℕ) :
    losDirectChannelConj C₀ D₀ α d_q d_a lam ϑ_q N_a =
      star (losDirectChannel C₀ D₀ α d_q d_a lam ϑ_q N_a) := by
  rfl

theorem losDirectChannelConj_apply (C₀ D₀ α d_q d_a lam ϑ_q : ℝ) (N_a : ℕ) (k : Fin N_a) :
    losDirectChannelConj C₀ D₀ α d_q d_a lam ϑ_q N_a k =
      (Real.sqrt ((N_a : ℝ) * pathLoss C₀ D₀ α d_q) : ℂ) *
        star (steeringVec (2 * (d_a / lam) * Real.cos ϑ_q) N_a k) := by
  simp [losDirectChannelConj, losDirectChannel]

/-- Under half-wavelength BS antenna spacing $d_a = \lambda / 2$ ($\lambda \ne 0$), the direct
LoS channel vector simplifies to $\sqrt{N_a L(d_q)}\, \bm{a}(\cos(\vartheta_q), N_a)$. -/
theorem losDirectChannel_half_wavelength (C₀ D₀ α d_q : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (ϑ_q : ℝ) (N_a : ℕ) (k : Fin N_a) :
    losDirectChannel C₀ D₀ α d_q (lam / 2) lam ϑ_q N_a k =
      (Real.sqrt ((N_a : ℝ) * pathLoss C₀ D₀ α d_q) : ℂ) *
        steeringVec (Real.cos ϑ_q) N_a k := by
  rw [losDirectChannel_apply]
  have hsp : 2 * (lam / 2 / lam) * Real.cos ϑ_q = Real.cos ϑ_q := by
    field_simp [hlam]
  rw [hsp]

/-- Under half-wavelength BS antenna spacing $d_a = \lambda / 2$ ($\lambda \ne 0$), the
conjugate-transposed direct LoS channel row vector simplifies to
$\sqrt{N_a L(d_q)}\, \bm{a}^H(\cos(\vartheta_q), N_a)$. -/
theorem losDirectChannelConj_half_wavelength (C₀ D₀ α d_q : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (ϑ_q : ℝ) (N_a : ℕ) (k : Fin N_a) :
    losDirectChannelConj C₀ D₀ α d_q (lam / 2) lam ϑ_q N_a k =
      (Real.sqrt ((N_a : ℝ) * pathLoss C₀ D₀ α d_q) : ℂ) *
        star (steeringVec (Real.cos ϑ_q) N_a k) := by
  rw [losDirectChannelConj_apply]
  have hsp : 2 * (lam / 2 / lam) * Real.cos ϑ_q = Real.cos ϑ_q := by
    field_simp [hlam]
  rw [hsp]

/-- RIS-to-zone-$q$ LoS channel vector $\bm{h}_{r,q} = \sqrt{M L(d_{r,q})}\,
\bm{a}(2 \frac{d_m}{\lambda} \cos(\phi_{r,q}), M) \in \mathbb{C}^M$. -/
noncomputable def losRISZoneChannel (C₀ D₀ α d_rq d_m lam φ_rq : ℝ) (M : ℕ) (m : Fin M) : ℂ :=
  (Real.sqrt ((M : ℝ) * pathLoss C₀ D₀ α d_rq) : ℂ) *
    steeringVec (2 * (d_m / lam) * Real.cos φ_rq) M m

/-- Conjugate-transposed RIS-to-zone-$q$ LoS channel row vector
$\bm{h}_{r,q}^H = \sqrt{M L(d_{r,q})}\, \bm{a}^H(2 \frac{d_m}{\lambda} \cos(\phi_{r,q}), M)$. -/
noncomputable def losRISZoneChannelConj (C₀ D₀ α d_rq d_m lam φ_rq : ℝ) (M : ℕ) (m : Fin M) : ℂ :=
  star (losRISZoneChannel C₀ D₀ α d_rq d_m lam φ_rq M m)

theorem losRISZoneChannel_def (C₀ D₀ α d_rq d_m lam φ_rq : ℝ) (M : ℕ) :
    losRISZoneChannel C₀ D₀ α d_rq d_m lam φ_rq M =
      fun m => (Real.sqrt ((M : ℝ) * pathLoss C₀ D₀ α d_rq) : ℂ) *
        steeringVec (2 * (d_m / lam) * Real.cos φ_rq) M m := by
  rfl

@[simp, grind =]
theorem losRISZoneChannel_apply (C₀ D₀ α d_rq d_m lam φ_rq : ℝ) (M : ℕ) (m : Fin M) :
    losRISZoneChannel C₀ D₀ α d_rq d_m lam φ_rq M m =
      (Real.sqrt ((M : ℝ) * pathLoss C₀ D₀ α d_rq) : ℂ) *
        steeringVec (2 * (d_m / lam) * Real.cos φ_rq) M m := by
  rfl

theorem losRISZoneChannelConj_def (C₀ D₀ α d_rq d_m lam φ_rq : ℝ) (M : ℕ) :
    losRISZoneChannelConj C₀ D₀ α d_rq d_m lam φ_rq M =
      star (losRISZoneChannel C₀ D₀ α d_rq d_m lam φ_rq M) := by
  rfl

theorem losRISZoneChannelConj_apply (C₀ D₀ α d_rq d_m lam φ_rq : ℝ) (M : ℕ) (m : Fin M) :
    losRISZoneChannelConj C₀ D₀ α d_rq d_m lam φ_rq M m =
      (Real.sqrt ((M : ℝ) * pathLoss C₀ D₀ α d_rq) : ℂ) *
        star (steeringVec (2 * (d_m / lam) * Real.cos φ_rq) M m) := by
  simp [losRISZoneChannelConj, losRISZoneChannel]

/-- Under half-wavelength RIS element spacing $d_m = \lambda / 2$ ($\lambda \ne 0$), the
RIS-to-zone LoS channel vector simplifies to $\sqrt{M L(d_{r,q})}\, \bm{a}(\cos(\phi_{r,q}), M)$. -/
theorem losRISZoneChannel_half_wavelength (C₀ D₀ α d_rq : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (φ_rq : ℝ) (M : ℕ) (m : Fin M) :
    losRISZoneChannel C₀ D₀ α d_rq (lam / 2) lam φ_rq M m =
      (Real.sqrt ((M : ℝ) * pathLoss C₀ D₀ α d_rq) : ℂ) *
        steeringVec (Real.cos φ_rq) M m := by
  rw [losRISZoneChannel_apply]
  have hsp : 2 * (lam / 2 / lam) * Real.cos φ_rq = Real.cos φ_rq := by
    field_simp [hlam]
  rw [hsp]

/-- Under half-wavelength RIS element spacing $d_m = \lambda / 2$ ($\lambda \ne 0$), the
conjugate-transposed RIS-to-zone LoS channel row vector simplifies to
$\sqrt{M L(d_{r,q})}\, \bm{a}^H(\cos(\phi_{r,q}), M)$. -/
theorem losRISZoneChannelConj_half_wavelength (C₀ D₀ α d_rq : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (φ_rq : ℝ) (M : ℕ) (m : Fin M) :
    losRISZoneChannelConj C₀ D₀ α d_rq (lam / 2) lam φ_rq M m =
      (Real.sqrt ((M : ℝ) * pathLoss C₀ D₀ α d_rq) : ℂ) *
        star (steeringVec (Real.cos φ_rq) M m) := by
  rw [losRISZoneChannelConj_apply]
  have hsp : 2 * (lam / 2 / lam) * Real.cos φ_rq = Real.cos φ_rq := by
    field_simp [hlam]
  rw [hsp]

/-- BS-to-RIS rank-one LoS channel matrix
$$\bm{G} = \sqrt{M N_a L(d_0)}\, \bm{a}\!\left(2\frac{d_m}{\lambda}\cos(\phi_i), M\right)
\bm{a}^H\!\left(2\frac{d_a}{\lambda}\cos(\vartheta_0), N_a\right) \in \mathbb{C}^{M \times N_a}.$$
-/
noncomputable def losBSRISMatrix (C₀ D₀ α d₀ d_m d_a lam φ_i ϑ₀ : ℝ) (M N_a : ℕ) :
    Matrix (Fin M) (Fin N_a) ℂ :=
  (Real.sqrt ((M : ℝ) * (N_a : ℝ) * pathLoss C₀ D₀ α d₀) : ℂ) •
    Matrix.vecMulVec (steeringVec (2 * (d_m / lam) * Real.cos φ_i) M)
      (star (steeringVec (2 * (d_a / lam) * Real.cos ϑ₀) N_a))

theorem losBSRISMatrix_def (C₀ D₀ α d₀ d_m d_a lam φ_i ϑ₀ : ℝ) (M N_a : ℕ) :
    losBSRISMatrix C₀ D₀ α d₀ d_m d_a lam φ_i ϑ₀ M N_a =
      (Real.sqrt ((M : ℝ) * (N_a : ℝ) * pathLoss C₀ D₀ α d₀) : ℂ) •
        Matrix.vecMulVec (steeringVec (2 * (d_m / lam) * Real.cos φ_i) M)
          (star (steeringVec (2 * (d_a / lam) * Real.cos ϑ₀) N_a)) := by
  rfl

@[simp, grind =]
theorem losBSRISMatrix_apply (C₀ D₀ α d₀ d_m d_a lam φ_i ϑ₀ : ℝ) (M N_a : ℕ)
    (m : Fin M) (k : Fin N_a) :
    losBSRISMatrix C₀ D₀ α d₀ d_m d_a lam φ_i ϑ₀ M N_a m k =
      (Real.sqrt ((M : ℝ) * (N_a : ℝ) * pathLoss C₀ D₀ α d₀) : ℂ) *
        (steeringVec (2 * (d_m / lam) * Real.cos φ_i) M m *
          star (steeringVec (2 * (d_a / lam) * Real.cos ϑ₀) N_a k)) := by
  simp [losBSRISMatrix, Matrix.vecMulVec_apply]

/-- Under half-wavelength spacing $d_m = d_a = \lambda / 2$ ($\lambda \ne 0$), the BS-to-RIS LoS
channel matrix simplifies to $\sqrt{M N_a L(d_0)}\, \bm{a}(\cos(\phi_i), M)
\bm{a}^H(\cos(\vartheta_0), N_a)$. -/
theorem losBSRISMatrix_half_wavelength (C₀ D₀ α d₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (φ_i ϑ₀ : ℝ) (M N_a : ℕ) :
    losBSRISMatrix C₀ D₀ α d₀ (lam / 2) (lam / 2) lam φ_i ϑ₀ M N_a =
      (Real.sqrt ((M : ℝ) * (N_a : ℝ) * pathLoss C₀ D₀ α d₀) : ℂ) •
        Matrix.vecMulVec (steeringVec (Real.cos φ_i) M)
          (star (steeringVec (Real.cos ϑ₀) N_a)) := by
  rw [losBSRISMatrix_def]
  have hsp₁ : 2 * (lam / 2 / lam) * Real.cos φ_i = Real.cos φ_i := by
    field_simp [hlam]
  have hsp₂ : 2 * (lam / 2 / lam) * Real.cos ϑ₀ = Real.cos ϑ₀ := by
    field_simp [hlam]
  rw [hsp₁, hsp₂]

/-! ### Single-Timeslot Initial Access Optimization Problem -/

/-- Weighted covered-zone objective function $\sum_{q=1}^Q r_q w_q$ of the single-timeslot initial
access optimization problem. -/
def p1Objective {Q : ℕ} (w r : Fin Q → ℝ) : ℝ :=
  ∑ q : Fin Q, r q * w q

theorem p1Objective_def {Q : ℕ} (w r : Fin Q → ℝ) :
    p1Objective w r = ∑ q : Fin Q, r q * w q := by
  rfl

/-- Feasibility predicate for the single-timeslot initial access optimization problem:
- $\mathrm{SNR}_q \ge \tau r_q$ for all $q \in \{1, \dots, Q\}$,
- $0 \le \theta_i \le 2\pi$ for all $i \in \{1, \dots, M\}$,
- $r_q \in \{0, 1\}$ for all $q \in \{1, \dots, Q\}$,
- $y_n \in \{0, 1\}$ for all $n \in \{1, \dots, N\}$,
- $\sum_{n=1}^N y_n > 0$ (at least one active beam, ensuring a nonzero normalization denominator
  $\sigma^2 \sum_{n=1}^N y_n$ in $\mathrm{SNR}_q$). -/
def IsP1Feasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (y : Fin N → ℝ) (r : Fin Q → ℝ) (θ : Fin M → ℝ) : Prop :=
  (∀ q : Fin Q, IsZoneActivated (h_r q) θ G (h_d q) b σ τ y (r q)) ∧
    IsValidPhaseShift θ ∧ IsBinaryVec r ∧ IsBinaryVec y ∧ 0 < ∑ n : Fin N, y n

theorem isP1Feasible_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (y : Fin N → ℝ) (r : Fin Q → ℝ) (θ : Fin M → ℝ) :
    IsP1Feasible h_r G h_d b σ τ y r θ ↔
      (∀ q : Fin Q, IsZoneActivated (h_r q) θ G (h_d q) b σ τ y (r q)) ∧
        IsValidPhaseShift θ ∧ IsBinaryVec r ∧ IsBinaryVec y ∧ 0 < ∑ n : Fin N, y n :=
  Iff.rfl

/-- Fixed-$\bm{\theta}$ optimality predicate for the first sub-problem of the single-timeslot
initial access problem: $(\bm{y}, \bm{r}, \bm{\theta})$ is feasible and achieves the maximum
objective value $\sum_{q=1}^Q r_q w_q$ among all pairs $(\bm{y}', \bm{r}')$ feasible at the same
RIS phase-shift vector $\bm{\theta}$. -/
def IsP1FixedThetaOptimal {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (w : Fin Q → ℝ) (y : Fin N → ℝ) (r : Fin Q → ℝ) (θ : Fin M → ℝ) : Prop :=
  IsP1Feasible h_r G h_d b σ τ y r θ ∧
    ∀ (y' : Fin N → ℝ) (r' : Fin Q → ℝ),
      IsP1Feasible h_r G h_d b σ τ y' r' θ → p1Objective w r' ≤ p1Objective w r

theorem isP1FixedThetaOptimal_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (w : Fin Q → ℝ) (y : Fin N → ℝ) (r : Fin Q → ℝ) (θ : Fin M → ℝ) :
    IsP1FixedThetaOptimal h_r G h_d b σ τ w y r θ ↔
      IsP1Feasible h_r G h_d b σ τ y r θ ∧
        ∀ (y' : Fin N → ℝ) (r' : Fin Q → ℝ),
          IsP1Feasible h_r G h_d b σ τ y' r' θ → p1Objective w r' ≤ p1Objective w r :=
  Iff.rfl

/-- Optimality predicate for the single-timeslot initial access optimization problem:
$(y, r, \theta)$ is feasible and achieves the maximum objective value $\sum_{q=1}^Q r_q w_q$ among
all feasible triples $(y', r', \theta')$. -/
def IsP1Optimal {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (w : Fin Q → ℝ) (y : Fin N → ℝ) (r : Fin Q → ℝ) (θ : Fin M → ℝ) : Prop :=
  IsP1Feasible h_r G h_d b σ τ y r θ ∧
    ∀ (y' : Fin N → ℝ) (r' : Fin Q → ℝ) (θ' : Fin M → ℝ),
      IsP1Feasible h_r G h_d b σ τ y' r' θ' → p1Objective w r' ≤ p1Objective w r

theorem isP1Optimal_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (w : Fin Q → ℝ) (y : Fin N → ℝ) (r : Fin Q → ℝ) (θ : Fin M → ℝ) :
    IsP1Optimal h_r G h_d b σ τ w y r θ ↔
      IsP1Feasible h_r G h_d b σ τ y r θ ∧
        ∀ (y' : Fin N → ℝ) (r' : Fin Q → ℝ) (θ' : Fin M → ℝ),
          IsP1Feasible h_r G h_d b σ τ y' r' θ' → p1Objective w r' ≤ p1Objective w r :=
  Iff.rfl

/-- For any valid phase-shift vector $\bm{\theta} \in [0, 2\pi]^M$ and binary beam vector
$\bm{y} \in \{0, 1\}^N$ with at least one active beam ($\sum_{n=1}^N y_n > 0$), the zero
zone-coverage vector $\bm{r} = \bm{0}$ is feasible for the single-timeslot initial access
optimization problem. -/
theorem isP1Feasible_zero_zones {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    {y : Fin N → ℝ} (hy : IsBinaryVec y) (hy_pos : 0 < ∑ n : Fin N, y n)
    {θ : Fin M → ℝ} (hθ : IsValidPhaseShift θ) :
    IsP1Feasible h_r G h_d b σ τ y 0 θ :=
  ⟨fun q => isZoneActivated_zero_zone (h_r q) θ G (h_d q) b σ τ (nonneg_of_isBinaryVec hy),
    hθ, isBinaryVec_zero, hy, hy_pos⟩

/-- Whenever the base station has at least one candidate beam ($N > 0$), activating all beams
($\bm{y} = \bm{1}$) with zero covered zones ($\bm{r} = \bm{0}$) is feasible for any valid RIS
phase-shift vector $\bm{\theta} \in [0, 2\pi]^M$. -/
theorem isP1Feasible_all_beams_zero_zones {M N_a N Q : ℕ} (hN : 0 < N)
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    {θ : Fin M → ℝ} (hθ : IsValidPhaseShift θ) :
    IsP1Feasible h_r G h_d b σ τ 1 0 θ := by
  have hpos : (0 : ℝ) < ∑ _ : Fin N, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr hN
  exact isP1Feasible_zero_zones h_r G h_d b σ τ isBinaryVec_one hpos hθ

/-- When zone user weights $w_q \ge 0$ are nonnegative and $\bm{r} \in \{0, 1\}^Q$ is binary,
the objective $\sum_{q=1}^Q r_q w_q$ is nonnegative. -/
theorem p1Objective_nonneg_of_isBinaryVec {Q : ℕ}
    {w r : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q) (hr : IsBinaryVec r) :
    0 ≤ p1Objective w r := by
  rw [p1Objective_def]
  exact Finset.sum_nonneg fun q _ => mul_nonneg (nonneg_of_isBinaryVec hr q) (hw q)

/-- When zone user weights $w_q \ge 0$ are nonnegative and $\bm{r} \in \{0, 1\}^Q$ is binary,
the objective $\sum_{q=1}^Q r_q w_q$ is bounded above by the total cell weight
$\sum_{q=1}^Q w_q$. -/
theorem p1Objective_le_sum_of_isBinaryVec {Q : ℕ}
    {w r : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q) (hr : IsBinaryVec r) :
    p1Objective w r ≤ ∑ q : Fin Q, w q := by
  rw [p1Objective_def]
  apply Finset.sum_le_sum
  intro q _
  calc
    r q * w q ≤ 1 * w q := mul_le_mul_of_nonneg_right (le_one_of_isBinaryVec hr q) (hw q)
    _ = w q := one_mul (w q)

end Papers.arxiv_2301_09096
