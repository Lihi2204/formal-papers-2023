module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "A method for finding a
   solution to the nonsmooth differential inclusion of a special structure", arXiv:2305.01781,
   https://arxiv.org/abs/2305.01781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2305_01781.TrajectorySpace

/-!
# Differential Inclusion Boundary-Value Problems and Penalty Functionals

Differential inclusion boundary-value problems (`\label{1}`–`\label{7}`) and variational penalty
functionals for
Sections 3, 4, and 6 of `arXiv:2305.01781v1`.

## Main declarations

* `Papers.arxiv_2305_01781.rhsSpecialCoordSet`, `Papers.arxiv_2305_01781.rhsSpecialSet`,
  `Papers.arxiv_2305_01781.rhsSpecialCoordSet_eq_gain_product`: special differential inclusion
  sets and gain-factor interval identity.
* `Papers.arxiv_2305_01781.slidingInputMatrix`, `Papers.arxiv_2305_01781.slidingControlSet`:
  sliding-mode control matrix and convexified discontinuity control sets.
* `Papers.arxiv_2305_01781.generalSupportCoord`, `Papers.arxiv_2305_01781.rhsGeneralCoordSet`,
  `Papers.arxiv_2305_01781.rhsGeneralSet`: general Section 6 support function and convex compact
  right-hand side sets.
* `Papers.arxiv_2305_01781.oneSidedDeriv`, `Papers.arxiv_2305_01781.IsPiecewiseC1Traj`,
  `Papers.arxiv_2305_01781.IsSpecialBVPSolution`,
  `Papers.arxiv_2305_01781.IsGeneralBVPSolution`: trajectories and BVP solutions.
* `Papers.arxiv_2305_01781.upsilonFunctional`, `Papers.arxiv_2305_01781.phiSpecial`,
  `Papers.arxiv_2305_01781.phiGeneral`, `Papers.arxiv_2305_01781.chiFunctional`,
  `Papers.arxiv_2305_01781.omegaFunctional`, `Papers.arxiv_2305_01781.totalSpecial`,
  `Papers.arxiv_2305_01781.totalGeneral`, `Papers.arxiv_2305_01781.specialBranchFun`:
  variational functionals and specialization bridges from Section 6 to Section 3.

## Source correspondence

* `template.tex:135–225` (`\label{1}`–`\label{7}`): problem statement and sliding-mode motivation.
* `template.tex:262–334` (`\label{3.11''}`–`\label{3.16}`) and `template.tex:448–458`: penalty
  functionals and finite-maximum support functions.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781

/-- Coordinate right-hand side set $F_i(x) = A_i x + [-\overline a_i, \overline a_i] |x|$ of the
special differential inclusion. -/
def rhsSpecialCoordSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (i : Fin n) (x : PhaseVec n) : Set ℝ :=
  {y : ℝ | ∃ u ∈ Icc (-aBar i) (aBar i), y = matrixRowDot A i x + u * phaseL1Norm x}

theorem rhsSpecialCoordSet_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (i : Fin n) (x : PhaseVec n) :
    rhsSpecialCoordSet A aBar i x =
      {y : ℝ | ∃ u ∈ Icc (-aBar i) (aBar i), y = matrixRowDot A i x + u * phaseL1Norm x} := by rfl

/-- Set-valued right-hand side $F(x) \subset \mathbb{R}^n$ of the special differential inclusion. -/
def rhsSpecialSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (x : PhaseVec n) : Set (PhaseVec n) :=
  {v : PhaseVec n | ∀ i : Fin n, v i ∈ rhsSpecialCoordSet A aBar i x}

theorem rhsSpecialSet_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (x : PhaseVec n) :
    rhsSpecialSet A aBar x =
      {v : PhaseVec n | ∀ i : Fin n, v i ∈ rhsSpecialCoordSet A aBar i x} := by rfl

/-- Equality of the two interval expressions in:
$A_i x + [\underline a_i, \overline a_i] |x| [-1, 1] = A_i x + [-\overline a_i, \overline a_i] |x|$
whenever $0 \le \underline a_i \le \overline a_i$. -/
theorem rhsSpecialCoordSet_eq_gain_product {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (aLow aBar : Fin n → ℝ) (i : Fin n) (ha₀ : 0 ≤ aLow i) (ha : aLow i ≤ aBar i)
    (x : PhaseVec n) :
    {y : ℝ | ∃ α ∈ Icc (aLow i) (aBar i), ∃ σ ∈ Icc (-1 : ℝ) 1,
      y = matrixRowDot A i x + α * phaseL1Norm x * σ} =
    rhsSpecialCoordSet A aBar i x := by
  ext y
  constructor
  · rintro ⟨α, ⟨hα₁, hα₂⟩, σ, ⟨hσ₁, hσ₂⟩, rfl⟩
    refine ⟨α * σ, ⟨?_, ?_⟩, by ring⟩
    · nlinarith
    · nlinarith
  · rintro ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
    by_cases hbar : aBar i = 0
    · refine ⟨0, ⟨by linarith, by linarith⟩, 0, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hu0 : u = 0 := by linarith
      simp [hu0]
    · have hpos : 0 < aBar i := lt_of_le_of_ne (ha₀.trans ha) (Ne.symm hbar)
      refine ⟨aBar i, ⟨ha, le_rfl⟩, u / aBar i, ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hpos]; linarith
      · rw [div_le_iff₀ hpos]; linarith
      · field_simp [hpos.ne']

/-- Sliding-mode input block $B = [E_m, \mathbf{O}_{n-m, m}]^T \in \mathbb{R}^{n \times m}$
(`template.tex:173–220`). -/
def slidingInputMatrix (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

@[simp]
theorem slidingInputMatrix_apply (n m : ℕ) (i : Fin n) (j : Fin m) :
    slidingInputMatrix n m i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl

/-- Filippov–Aizerman–Pyatnitskii convexified control set
$U_i(x) = \mathrm{co}\{-\overline a_i |x|, \overline a_i |x|\}$ (`template.tex:217`). -/
noncomputable def slidingControlSet {n m : ℕ} (aBar : Fin m → ℝ) (i : Fin m)
    (x : PhaseVec n) : Set ℝ :=
  convexHull ℝ {-aBar i * phaseL1Norm x, aBar i * phaseL1Norm x}

theorem slidingControlSet_def {n m : ℕ} (aBar : Fin m → ℝ) (i : Fin m) (x : PhaseVec n) :
    slidingControlSet aBar i x =
      convexHull ℝ {-aBar i * phaseL1Norm x, aBar i * phaseL1Norm x} := by rfl

/-- General coordinate support function from Section 6 (`template.tex:450`):
$c(F_i(x), \psi_i) = \psi_i A_i x + \sum_{j=1}^r \overline a_{ij}
\max_{1 \le p \le k(j)} (f_{i, j_p}(x) \psi_i)$. -/
noncomputable def generalSupportCoord {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (x : PhaseVec n) (ψ : ℝ) : ℝ :=
  ψ * matrixRowDot A i x +
    ∑ j : Fin r, aBar i j *
      Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ f i j p x * ψ

theorem generalSupportCoord_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (x : PhaseVec n) (ψ : ℝ) :
    generalSupportCoord A k aBar f i x ψ =
      ψ * matrixRowDot A i x +
        ∑ j : Fin r, aBar i j *
          Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ f i j p x * ψ := by rfl

/-- Coordinate convex compact set $F_i(x) \subset \mathbb{R}$ determined by `generalSupportCoord`
(`template.tex:450–454`). -/
def rhsGeneralCoordSet {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (x : PhaseVec n) : Set ℝ :=
  {y : ℝ | ∀ ψ ∈ Metric.sphere (0 : ℝ) 1, y * ψ ≤ generalSupportCoord A k aBar f i x ψ}

theorem rhsGeneralCoordSet_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (x : PhaseVec n) :
    rhsGeneralCoordSet A k aBar f i x =
      {y : ℝ | ∀ ψ ∈ Metric.sphere (0 : ℝ) 1, y * ψ ≤ generalSupportCoord A k aBar f i x ψ} := by
  rfl

/-- Product set $F(x) = F_1(x) \times \dots \times F_n(x) \subset \mathbb{R}^n$ in the general
Section 6 setting. -/
def rhsGeneralSet {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x : PhaseVec n) : Set (PhaseVec n) :=
  {v : PhaseVec n | ∀ i : Fin n, v i ∈ rhsGeneralCoordSet A k aBar f i x}

theorem rhsGeneralSet_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x : PhaseVec n) :
    rhsGeneralSet A k aBar f x =
      {v : PhaseVec n | ∀ i : Fin n, v i ∈ rhsGeneralCoordSet A k aBar f i x} := by rfl

/-- Section-2 trajectory derivative convention (`template.tex:58`): right-hand derivative at
$t \in [0, T)$ and left-hand derivative at $t = T$. -/
noncomputable def oneSidedDeriv {n : ℕ} (T : ℝ) (x : ℝ → PhaseVec n) (t : ℝ) : PhaseVec n :=
  if t < T then derivWithin x (Ici t) t else derivWithin x (Iic T) T

theorem oneSidedDeriv_def {n : ℕ} (T : ℝ) (x : ℝ → PhaseVec n) (t : ℝ) :
    oneSidedDeriv T x t =
      if t < T then derivWithin x (Ici t) t else derivWithin x (Iic T) T := by rfl

/-- Piecewise continuously differentiable trajectory on $[0, T]$ (`template.tex:58`): continuous on
$[0, T]$, possessing right-hand derivatives on $[0, T)$ and a left-hand derivative at $T$, with
`oneSidedDeriv T x` in $P_n[0, T]$ reconstructing $x$ via. -/
def IsPiecewiseC1Traj {n : ℕ} (T : ℝ) (x : ℝ → PhaseVec n) : Prop :=
  ContinuousOn x (Icc 0 T) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt x (oneSidedDeriv T x t) (Ici t) t) ∧
    HasDerivWithinAt x (oneSidedDeriv T x T) (Iic T) T ∧
    IsPiecewiseContinuousOn (oneSidedDeriv T x) 0 T ∧
    ∀ t ∈ Icc 0 T, x t = x 0 + ∫ τ in (0 : ℝ)..t, oneSidedDeriv T x τ

theorem isPiecewiseC1Traj_def {n : ℕ} (T : ℝ) (x : ℝ → PhaseVec n) :
    IsPiecewiseC1Traj T x ↔
      ContinuousOn x (Icc 0 T) ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt x (oneSidedDeriv T x t) (Ici t) t) ∧
        HasDerivWithinAt x (oneSidedDeriv T x T) (Iic T) T ∧
        IsPiecewiseContinuousOn (oneSidedDeriv T x) 0 T ∧
        ∀ t ∈ Icc 0 T, x t = x 0 + ∫ τ in (0 : ℝ)..t, oneSidedDeriv T x τ := by rfl

/-- Solution of the special differential inclusion BVP
(`template.tex:136–170`, `\label{1}`–`\label{5}`). -/
def IsSpecialBVPSolution {n m : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x : ℝ → PhaseVec n) : Prop :=
  IsPiecewiseC1Traj T x ∧
    x 0 = x₀ ∧
    (∀ j ∈ J, x T j = xT j) ∧
    (∀ t ∈ Icc 0 T, s (x t) = 0) ∧
    ∀ t ∈ Icc 0 T, oneSidedDeriv T x t ∈ rhsSpecialSet A aBar (x t)

theorem isSpecialBVPSolution_def {n m : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x : ℝ → PhaseVec n) :
    IsSpecialBVPSolution T A aBar x₀ J xT s x ↔
      IsPiecewiseC1Traj T x ∧
        x 0 = x₀ ∧
        (∀ j ∈ J, x T j = xT j) ∧
        (∀ t ∈ Icc 0 T, s (x t) = 0) ∧
        ∀ t ∈ Icc 0 T, oneSidedDeriv T x t ∈ rhsSpecialSet A aBar (x t) := by rfl

/-- Solution of the general Section 6 differential inclusion BVP (`template.tex:448–454`). -/
def IsGeneralBVPSolution {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x : ℝ → PhaseVec n) : Prop :=
  IsPiecewiseC1Traj T x ∧
    x 0 = x₀ ∧
    (∀ j ∈ J, x T j = xT j) ∧
    (∀ t ∈ Icc 0 T, s (x t) = 0) ∧
    ∀ t ∈ Icc 0 T, oneSidedDeriv T x t ∈ rhsGeneralSet A k aBar f (x t)

theorem isGeneralBVPSolution_def {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x : ℝ → PhaseVec n) :
    IsGeneralBVPSolution T A k aBar f x₀ J xT s x ↔
      IsPiecewiseC1Traj T x ∧
        x 0 = x₀ ∧
        (∀ j ∈ J, x T j = xT j) ∧
        (∀ t ∈ Icc 0 T, s (x t) = 0) ∧
        ∀ t ∈ Icc 0 T, oneSidedDeriv T x t ∈ rhsGeneralSet A k aBar f (x t) := by rfl

/-- Pointwise directional excess $\ell_i(\psi_i, x, z) = z_i \psi_i - c(F_i(x), \psi_i)$ in the
special Section 3–4 setting (`template.tex:279`). -/
noncomputable def ellSpecial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (i : Fin n) (ψ : ℝ) (x z : PhaseVec n) : ℝ :=
  z i * ψ - (ψ * matrixRowDot A i x + aBar i * phaseL1Norm x * |ψ|)

theorem ellSpecial_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (i : Fin n) (ψ : ℝ) (x z : PhaseVec n) :
    ellSpecial A aBar i ψ x z =
      z i * ψ - (ψ * matrixRowDot A i x + aBar i * phaseL1Norm x * |ψ|) := by rfl

/-- Pointwise coordinate violation
$h_i(x, z) = \max_{\psi_i \in S_1} \max\{0, \ell_i(\psi_i, x, z)\}$
in the special Section 3–4 setting (`template.tex:283`). -/
noncomputable def hSpecialCoord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (i : Fin n) (x z : PhaseVec n) : ℝ :=
  max 0 (max (ellSpecial A aBar i 1 x z) (ellSpecial A aBar i (-1) x z))

theorem hSpecialCoord_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (i : Fin n) (x z : PhaseVec n) :
    hSpecialCoord A aBar i x z =
      max 0 (max (ellSpecial A aBar i 1 x z) (ellSpecial A aBar i (-1) x z)) := by rfl

/-- Vector violation $h(x, z) = (h_1(x, z), \dots, h_n(x, z))'$ in the special setting
(`template.tex:286`). -/
noncomputable def hSpecialVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (x z : PhaseVec n) : PhaseVec n :=
  WithLp.toLp 2 fun i ↦ hSpecialCoord A aBar i x z

theorem hSpecialVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (x z : PhaseVec n) :
    hSpecialVec A aBar x z = WithLp.toLp 2 fun i ↦ hSpecialCoord A aBar i x z := by rfl

@[simp]
theorem hSpecialVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (x z : PhaseVec n) (i : Fin n) :
    hSpecialVec A aBar x z i = hSpecialCoord A aBar i x z := by rfl

/-- Pointwise directional excess $\ell_i(\psi_i, x, z) = z_i \psi_i - c(F_i(x), \psi_i)$ in the
general Section 6 setting (`template.tex:450`). -/
noncomputable def ellGeneral {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (ψ : ℝ) (x z : PhaseVec n) : ℝ :=
  z i * ψ - generalSupportCoord A k aBar f i x ψ

theorem ellGeneral_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (ψ : ℝ) (x z : PhaseVec n) :
    ellGeneral A k aBar f i ψ x z = z i * ψ - generalSupportCoord A k aBar f i x ψ := by rfl

/-- Pointwise coordinate violation
$h_i(x, z) = \max_{\psi_i \in S_1} \max\{0, \ell_i(\psi_i, x, z)\}$
in the general Section 6 setting (`template.tex:283`, `template.tex:450`). -/
noncomputable def hGeneralCoord {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (x z : PhaseVec n) : ℝ :=
  max 0 (max (ellGeneral A k aBar f i 1 x z) (ellGeneral A k aBar f i (-1) x z))

theorem hGeneralCoord_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (x z : PhaseVec n) :
    hGeneralCoord A k aBar f i x z =
      max 0 (max (ellGeneral A k aBar f i 1 x z) (ellGeneral A k aBar f i (-1) x z)) := by rfl

/-- Vector violation $h(x, z) = (h_1(x, z), \dots, h_n(x, z))'$ in the general setting. -/
noncomputable def hGeneralVec {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x z : PhaseVec n) : PhaseVec n :=
  WithLp.toLp 2 fun i ↦ hGeneralCoord A k aBar f i x z

theorem hGeneralVec_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x z : PhaseVec n) :
    hGeneralVec A k aBar f x z = WithLp.toLp 2 fun i ↦ hGeneralCoord A k aBar f i x z := by rfl

@[simp]
theorem hGeneralVec_apply {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x z : PhaseVec n) (i : Fin n) :
    hGeneralVec A k aBar f x z i = hGeneralCoord A k aBar f i x z := by rfl

/-- Integral coupling penalty
$\upsilon(x, z) = \frac{1}{2} \int_0^T \|x(t) - x_0 - \int_0^t z(\tau)\,d\tau\|^2\,dt$. -/
noncomputable def upsilonFunctional {n : ℕ} (T : ℝ) (x₀ : PhaseVec n)
    (x z : ℝ → PhaseVec n) : ℝ :=
  2⁻¹ * ∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2

/-- Differential inclusion penalty $\varphi(x, z) = \frac{1}{2} \int_0^T \|h(x(t), z(t))\|^2\,dt$
in the special Section 3–4 setting. -/
noncomputable def phiSpecial {n : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (x z : ℝ → PhaseVec n) : ℝ :=
  2⁻¹ * ∫ t in (0 : ℝ)..T, ‖hSpecialVec A aBar (x t) (z t)‖ ^ 2

/-- Differential inclusion penalty $\varphi(x, z) = \frac{1}{2} \int_0^T \|h(x(t), z(t))\|^2\,dt$
in the general Section 6 setting. -/
noncomputable def phiGeneral {n r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x z : ℝ → PhaseVec n) : ℝ :=
  2⁻¹ * ∫ t in (0 : ℝ)..T, ‖hGeneralVec A k aBar f (x t) (z t)‖ ^ 2

/-- Right-endpoint penalty
$\chi(z) = \frac{1}{2} \sum_{j \in J} (x_{0,j} + \int_0^T z_j(t)\,dt - x_{T,j})^2$. -/
noncomputable def chiFunctional {n : ℕ} (T : ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) (z : ℝ → PhaseVec n) : ℝ :=
  2⁻¹ * ∑ j ∈ J, (x₀ j + (∫ t in (0 : ℝ)..T, z t j) - xT j) ^ 2

/-- Surface constraint penalty $\omega(x) = \frac{1}{2} \int_0^T \|s(x(t))\|^2\,dt$. -/
noncomputable def omegaFunctional {n m : ℕ} (T : ℝ) (s : PhaseVec n → PhaseVec m)
    (x : ℝ → PhaseVec n) : ℝ :=
  2⁻¹ * ∫ t in (0 : ℝ)..T, ‖s (x t)‖ ^ 2

/-- Total variational functional $I(x, z) = \varphi(x, z) + \chi(z) + \omega(x) + \upsilon(x, z)$
in the special Section 3–4 setting. -/
noncomputable def totalSpecial {n m : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) : ℝ :=
  phiSpecial T A aBar x z + chiFunctional T x₀ J xT z +
    omegaFunctional T s x + upsilonFunctional T x₀ x z

/-- Total variational functional $I(x, z) = \varphi(x, z) + \chi(z) + \omega(x) + \upsilon(x, z)$
in the general Section 6 setting. -/
noncomputable def totalGeneral {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) : ℝ :=
  phiGeneral T A k aBar f x z + chiFunctional T x₀ J xT z +
    omegaFunctional T s x + upsilonFunctional T x₀ x z

theorem upsilonFunctional_def {n : ℕ} (T : ℝ) (x₀ : PhaseVec n) (x z : ℝ → PhaseVec n) :
    upsilonFunctional T x₀ x z =
      2⁻¹ * ∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2 := by rfl

theorem phiSpecial_def {n : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (x z : ℝ → PhaseVec n) :
    phiSpecial T A aBar x z = 2⁻¹ * ∫ t in (0 : ℝ)..T, ‖hSpecialVec A aBar (x t) (z t)‖ ^ 2 := by
  rfl

theorem phiGeneral_def {n r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x z : ℝ → PhaseVec n) :
    phiGeneral T A k aBar f x z =
      2⁻¹ * ∫ t in (0 : ℝ)..T, ‖hGeneralVec A k aBar f (x t) (z t)‖ ^ 2 := by rfl

theorem chiFunctional_def {n : ℕ} (T : ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) (z : ℝ → PhaseVec n) :
    chiFunctional T x₀ J xT z =
      2⁻¹ * ∑ j ∈ J, (x₀ j + (∫ t in (0 : ℝ)..T, z t j) - xT j) ^ 2 := by rfl

theorem omegaFunctional_def {n m : ℕ} (T : ℝ) (s : PhaseVec n → PhaseVec m) (x : ℝ → PhaseVec n) :
    omegaFunctional T s x = 2⁻¹ * ∫ t in (0 : ℝ)..T, ‖s (x t)‖ ^ 2 := by rfl

theorem totalSpecial_def {n m : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) :
    totalSpecial T A aBar x₀ J xT s x z =
      phiSpecial T A aBar x z + chiFunctional T x₀ J xT z +
        omegaFunctional T s x + upsilonFunctional T x₀ x z := by rfl

theorem totalGeneral_def {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) :
    totalGeneral T A k aBar f x₀ J xT s x z =
      phiGeneral T A k aBar f x z + chiFunctional T x₀ J xT z +
        omegaFunctional T s x + upsilonFunctional T x₀ x z := by rfl

/-- Embedding of the special Section 3–4 inclusion into the general Section 6 framework via
$|x_j| |\psi_i| = \max\{x_j \psi_i, -x_j \psi_i\}$ (`template.tex:455`): setting $r = n$,
$k(j) = 2$, $\overline a_{ij} = \overline a_i$, and $f_{j, 0}(x) = x_j$,
$f_{j, 1}(x) = -x_j$. -/
def specialBranchFun (n : ℕ) (j : Fin n) (p : Fin 2) (x : PhaseVec n) : ℝ :=
  if p = 0 then x j else -x j

theorem specialBranchFun_def (n : ℕ) (j : Fin n) (p : Fin 2) :
    specialBranchFun n j p = if p = 0 then (fun x ↦ x j) else (fun x ↦ -x j) := by
  ext x; dsimp [specialBranchFun]; split_ifs <;> rfl

theorem specialBranchFun_apply (n : ℕ) (j : Fin n) (p : Fin 2) (x : PhaseVec n) :
    specialBranchFun n j p x = if p = 0 then x j else -x j := by rfl

theorem generalSupportCoord_specialBranchFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (i : Fin n) (x : PhaseVec n) (ψ : ℝ) :
    generalSupportCoord A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i)
        (fun _ ↦ specialBranchFun n) i x ψ =
      ψ * matrixRowDot A i x + aBar i * phaseL1Norm x * |ψ| := by
  rw [generalSupportCoord_def, phaseL1Norm_def, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 2 ↦ specialBranchFun n j p x * ψ) =
        max (x j * ψ) (-x j * ψ) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro p _
      fin_cases p
      · exact le_max_left _ _
      · simp [specialBranchFun]
    · refine max_le ?_ ?_
      · exact Finset.le_sup' (f := fun p : Fin 2 ↦ specialBranchFun n j p x * ψ)
          (Finset.mem_univ (0 : Fin 2))
      · have h1 := Finset.le_sup' (f := fun p : Fin 2 ↦ specialBranchFun n j p x * ψ)
          (Finset.mem_univ (1 : Fin 2))
        simp only [specialBranchFun, one_ne_zero, ↓reduceIte] at h1
        exact h1
  rw [hsup, neg_mul, ← abs_eq_max_neg, abs_mul]

@[simp]
theorem ellGeneral_specialBranchFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (i : Fin n) (ψ : ℝ) (x z : PhaseVec n) :
    ellGeneral A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i) (fun _ ↦ specialBranchFun n) i ψ x z =
      ellSpecial A aBar i ψ x z := by
  simp [ellGeneral, ellSpecial, generalSupportCoord_specialBranchFun]

@[simp]
theorem hGeneralCoord_specialBranchFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (i : Fin n) (x z : PhaseVec n) :
    hGeneralCoord A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i) (fun _ ↦ specialBranchFun n) i x z =
      hSpecialCoord A aBar i x z := by
  simp [hGeneralCoord, hSpecialCoord]

@[simp]
theorem hGeneralVec_specialBranchFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x z : PhaseVec n) :
    hGeneralVec A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i) (fun _ ↦ specialBranchFun n) x z =
      hSpecialVec A aBar x z := by
  simp [hGeneralVec, hSpecialVec]

@[simp]
theorem phiGeneral_specialBranchFun {n : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x z : ℝ → PhaseVec n) :
    phiGeneral T A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i) (fun _ ↦ specialBranchFun n) x z =
      phiSpecial T A aBar x z := by
  simp [phiGeneral, phiSpecial]

@[simp]
theorem totalGeneral_specialBranchFun {n m : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) :
    totalGeneral T A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i)
        (fun _ ↦ specialBranchFun n) x₀ J xT s x z =
      totalSpecial T A aBar x₀ J xT s x z := by
  simp [totalGeneral, totalSpecial]

end Papers.arxiv_2305_01781
