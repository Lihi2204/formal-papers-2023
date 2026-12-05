module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valérie Berthé, Karma Dajani, Charlene
   Kalle, Ela Krawczyk, Hamide Suluyer (H. Kuru), Andrea Thevis, "Rational approximations,
   multidimensional continued fractions and lattice reduction", arXiv:2303.07777,
   https://arxiv.org/abs/2303.07777. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.NumberTheory.Real.Irrational
public import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap
public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure
public import PaperLib.Algebra.GeneralisedGaussKuzmin.KhinchinLaw
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Shared Definitions for Berthé–Dajani–Kalle–Krawczyk–Kuru–Thevis (arXiv:2303.07777)

Core definitions for the formalization of *Rational approximations, multidimensional continued
fractions and lattice reduction* (arXiv:2303.07777):
- Section 2: Gauss matrix cocycle `gaussCocycle`.
- Section 3: LLL approximation lattice matrix `approxLatticeMatrix`, weak/strong/exponential
  convergence of matrix products, shift map on `GL(d, ℤ)^ℕ`, and exterior-power compound
  operators `exteriorPowerMatrix` / `exteriorPowerCLM` for Lyapunov exponents.
- Section 4: Best rational approximations (`IsBestApproximation`, `IsBestApproximationSeq`),
  unimodular continued fraction maps (`UnimodularCFMap`), and Lochs's digit-determination
  function `lochsCount`.
- Section 5: Homogeneous diagonal flow `diagonalFlow`.
- Section 7: The `d`-dimensional nearest integer Jacobi–Perron (NIJP) map `nijpMap` and its
  2D specialization `nijpMap2`, linear form `nijpLinearMap` and transition matrix `nijpMatrix`,
  cylinder partition `nijpCylinder` / `nijpCylinder2`, and the 20-element Markov partition
  `markovAtomSet` bounded by the ten lines of Theorem 7.1.
-/

namespace Papers.arxiv_2303_07777

public section

open scoped Matrix Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter Function

/-! ### Section 2: Gauss map matrix cocycle -/

/-- The `2 × 2` matrix cocycle `A_G(α) = [[0, 1], [1, ⌊1/α⌋]]` associated with the Gauss map
(eq. (2.1), `Wine.tex:447-453`). -/
noncomputable def gaussCocycle (α : ℝ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; 1, GenContFract.gaussDigit α]

lemma gaussCocycle_def (α : ℝ) :
    gaussCocycle α = !![0, 1; 1, GenContFract.gaussDigit α] := by rfl

@[simp] lemma gaussCocycle_apply_00 (α : ℝ) : gaussCocycle α 0 0 = 0 := by rfl
@[simp] lemma gaussCocycle_apply_01 (α : ℝ) : gaussCocycle α 0 1 = 1 := by rfl
@[simp] lemma gaussCocycle_apply_10 (α : ℝ) : gaussCocycle α 1 0 = 1 := by rfl
@[simp] lemma gaussCocycle_apply_11 (α : ℝ) :
    gaussCocycle α 1 1 = GenContFract.gaussDigit α := by rfl

/-! ### Section 3: Simultaneous approximation lattices, convergence, and exterior powers -/

/-- The `(d + 1) × (d + 1)` generator matrix `M_t` of the lattice `Λ_t` attached to
`α ∈ ℝ^d` and parameter `t > 0` (`Wine.tex:624-630`, `Wine.tex:1498-1504`). -/
def approxLatticeMatrix {d : ℕ} (α : Fin d → ℝ) (t : ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j =>
    if j.1 < d then
      if i = j then 1 else 0
    else if hi : i.1 < d then
      -α ⟨i.1, hi⟩
    else
      t

lemma approxLatticeMatrix_def {d : ℕ} (α : Fin d → ℝ) (t : ℝ) :
    approxLatticeMatrix α t =
      Matrix.of fun i j =>
        if j.1 < d then
          if i = j then 1 else 0
        else if hi : i.1 < d then
          -α ⟨i.1, hi⟩
        else
          t := by rfl

@[simp] lemma approxLatticeMatrix_castSucc_castSucc {d : ℕ} (α : Fin d → ℝ) (t : ℝ)
    (i j : Fin d) :
    approxLatticeMatrix α t i.castSucc j.castSucc = if i = j then 1 else 0 := by
  simp [approxLatticeMatrix]

@[simp] lemma approxLatticeMatrix_last_castSucc {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (j : Fin d) :
    approxLatticeMatrix α t (Fin.last d) j.castSucc = 0 := by
  simp [approxLatticeMatrix, Fin.ext_iff, Nat.ne_of_gt j.isLt]

@[simp] lemma approxLatticeMatrix_castSucc_last {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (i : Fin d) :
    approxLatticeMatrix α t i.castSucc (Fin.last d) = -α i := by
  simp [approxLatticeMatrix]

@[simp] lemma approxLatticeMatrix_last_last {d : ℕ} (α : Fin d → ℝ) (t : ℝ) :
    approxLatticeMatrix α t (Fin.last d) (Fin.last d) = t := by
  simp [approxLatticeMatrix]

/-- Ordered left-to-right product `M_0 * M_1 * ⋯ * M_{n-1}` of a sequence of matrices
(`Wine.tex:709-728`). -/
def matSeqProd {d : ℕ} {R : Type*} [CommRing R] (M : ℕ → Matrix (Fin d) (Fin d) R) :
    ℕ → Matrix (Fin d) (Fin d) R
  | 0 => 1
  | n + 1 => matSeqProd M n * M n

@[simp] lemma matSeqProd_zero {d : ℕ} {R : Type*} [CommRing R]
    (M : ℕ → Matrix (Fin d) (Fin d) R) :
    matSeqProd M 0 = 1 := by rfl

@[simp] lemma matSeqProd_succ {d : ℕ} {R : Type*} [CommRing R]
    (M : ℕ → Matrix (Fin d) (Fin d) R) (n : ℕ) :
    matSeqProd M (n + 1) = matSeqProd M n * M n := by rfl

/-- Ordered product `M_j * M_{j+1} * ⋯ * M_{k-1}` over `[j, k)` (`Wine.tex:725`). -/
def matRangeProd {d : ℕ} {R : Type*} [CommRing R] (M : ℕ → Matrix (Fin d) (Fin d) R)
    (j k : ℕ) : Matrix (Fin d) (Fin d) R :=
  matSeqProd (fun r => M (j + r)) (k - j)

lemma matRangeProd_def {d : ℕ} {R : Type*} [CommRing R] (M : ℕ → Matrix (Fin d) (Fin d) R)
    (j k : ℕ) :
    matRangeProd M j k = matSeqProd (fun r => M (j + r)) (k - j) := by rfl

/-- The positive orthant `ℝ₊^d = {v : Fin d → ℝ | ∀ i, 0 ≤ v i}` (`Wine.tex:727`). -/
def posOrthant (d : ℕ) : Set (Fin d → ℝ) :=
  {v | ∀ i, 0 ≤ v i}

lemma posOrthant_def (d : ℕ) : posOrthant d = {v | ∀ i, 0 ≤ v i} := by rfl

@[simp] lemma mem_posOrthant {d : ℕ} {v : Fin d → ℝ} :
    v ∈ posOrthant d ↔ ∀ i, 0 ≤ v i := by rfl

/-- Distance from a vector `v ∈ EuclideanSpace ℝ (Fin d)` to the line `ℝ · l`
(`Wine.tex:707-718`). -/
noncomputable def distToLine {d : ℕ} (v l : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Metric.infDist v (Submodule.span ℝ ({l} : Set (EuclideanSpace ℝ (Fin d))) : Set _)

lemma distToLine_def {d : ℕ} (v l : EuclideanSpace ℝ (Fin d)) :
    distToLine v l =
      Metric.infDist v (Submodule.span ℝ ({l} : Set (EuclideanSpace ℝ (Fin d))) : Set _) := by
  rfl

/-- Weak convergence of a sequence of `d × d` matrices to a direction `l` (`Wine.tex:708-710`). -/
def IsWeaklyConvergent {d : ℕ} (M : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (l : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d,
    Tendsto (fun n =>
      let v : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (matSeqProd M n *ᵥ Pi.single i 1)
      distToLine (‖v‖⁻¹ • v) l) atTop (𝓝 0)

/-- Strong convergence of a sequence of `d × d` matrices to a line `ℝ · l`
(`Wine.tex:711-713`). -/
def IsStronglyConvergent {d : ℕ} (M : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (l : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d,
    Tendsto (fun n =>
      distToLine (WithLp.toLp 2 (matSeqProd M n *ᵥ Pi.single i 1)) l) atTop (𝓝 0)

/-- Exponential convergence of a sequence of `d × d` matrices to a line `ℝ · l`
(`Wine.tex:714-718`, with the standard `e^{-γ n}` decay factor). -/
def IsExponentiallyConvergent {d : ℕ} (M : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (l : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ C > 0, ∃ γ > 0, ∀ n : ℕ, ∀ i : Fin d,
    distToLine (WithLp.toLp 2 (matSeqProd M n *ᵥ Pi.single i 1)) l < C * Real.exp (-γ * n)

/-- Left shift on one-sided sequences `S(M)_n = M_{n+1}` (`Wine.tex:769-770`). -/
def leftShift {α : Type*} (x : ℕ → α) : ℕ → α :=
  fun n => x (n + 1)

@[simp] lemma leftShift_apply {α : Type*} (x : ℕ → α) (n : ℕ) :
    leftShift x n = x (n + 1) := by rfl

@[simp] lemma leftShift_iterate_apply {α : Type*} (x : ℕ → α) (m n : ℕ) :
    leftShift^[m] x n = x (n + m) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, leftShift_apply]
    ring_nf

/-- Matrix representation of the `k`-th exterior power `⋀^k M` of a real `d × d` matrix `M`
with respect to the canonical exterior basis `(Pi.basisFun ℝ (Fin d)).exteriorPower k`
(`Wine.tex:736-740`, `Wine.tex:786-791`). -/
noncomputable def exteriorPowerMatrix (d k : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (powersetCard (Fin d) k) (powersetCard (Fin d) k) ℝ :=
  LinearMap.toMatrix
    ((Pi.basisFun ℝ (Fin d)).exteriorPower k)
    ((Pi.basisFun ℝ (Fin d)).exteriorPower k)
    (exteriorPower.map k (Matrix.toLin' M))

lemma exteriorPowerMatrix_def (d k : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    exteriorPowerMatrix d k M =
      LinearMap.toMatrix
        ((Pi.basisFun ℝ (Fin d)).exteriorPower k)
        ((Pi.basisFun ℝ (Fin d)).exteriorPower k)
        (exteriorPower.map k (Matrix.toLin' M)) := by rfl

/-- The `k`-th exterior power `⋀^k M` as a continuous linear operator on the finite-dimensional
coordinate space indexed by `k`-element subsets of `Fin d` (equipped with the sup norm, so
`‖exteriorPowerCLM d k M‖` is submultiplicative and equals `1` on `M = 1`). -/
noncomputable def exteriorPowerCLM (d k : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (powersetCard (Fin d) k → ℝ) →L[ℝ] (powersetCard (Fin d) k → ℝ) :=
  (Matrix.toLin' (exteriorPowerMatrix d k M)).toContinuousLinearMap

lemma exteriorPowerCLM_def (d k : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    exteriorPowerCLM d k M =
      (Matrix.toLin' (exteriorPowerMatrix d k M)).toContinuousLinearMap := by rfl

/-- Entrywise supremum norm `‖M‖_∞ = sup_{i, j} |M_{i, j}|` on real `d × d` matrices
(`Wine.tex:784`). -/
noncomputable def matSupNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖M‖

lemma matSupNorm_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : matSupNorm M = ‖M‖ := by rfl

/-! ### Section 4: Best approximations, unimodular CF maps, and Lochs's function -/

/-- Definition 4.1 (`def:ba`, `Wine.tex:892-897`): a rational `p / q` (`q ≥ 1`) is a
*best approximation* of `α ∈ ℝ` if every `p' / q'` with `1 ≤ q' ≤ q` and `p / q ≠ p' / q'`
satisfies `|q α - p| < |q' α - p'|`. -/
def IsBestApproximation (α : ℝ) (p : ℤ) (q : ℕ) : Prop :=
  1 ≤ q ∧ ∀ (p' : ℤ) (q' : ℕ), 1 ≤ q' → q' ≤ q →
    (p : ℚ) / (q : ℚ) ≠ (p' : ℚ) / (q' : ℚ) →
      |(q : ℝ) * α - p| < |(q' : ℝ) * α - p'|

lemma isBestApproximation_def (α : ℝ) (p : ℤ) (q : ℕ) :
    IsBestApproximation α p q =
      (1 ≤ q ∧ ∀ (p' : ℤ) (q' : ℕ), 1 ≤ q' → q' ≤ q →
        (p : ℚ) / (q : ℚ) ≠ (p' : ℚ) / (q' : ℚ) →
          |(q : ℝ) * α - p| < |(q' : ℝ) * α - p'|) := by rfl

/-- Distance from a vector `v ∈ ℝ^d` to the integer lattice `ℤ^d` with respect to an arbitrary
norm `N : ℝ^d → ℝ` (`Wine.tex:562`, `Wine.tex:904-905`). -/
noncomputable def distToIntVec {d : ℕ} (N : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ p : Fin d → ℤ, r = N (fun i => v i - (p i : ℝ))}

lemma distToIntVec_def {d : ℕ} (N : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) :
    distToIntVec N v = sInf {r : ℝ | ∃ p : Fin d → ℤ, r = N (fun i => v i - (p i : ℝ))} := by
  rfl

/-- Definition 4.2 (`def:BAd`, `Wine.tex:903-910`): an increasing sequence `(q_n)` of positive
integers is a *sequence of best approximations* of `α ∈ [0, 1]^d` with respect to a norm `N`
if `|||q_n α||| < |||q α|||` for all `1 ≤ q < q_n`. -/
def IsBestApproximationSeq {d : ℕ} (N : (Fin d → ℝ) → ℝ) (α : Fin d → ℝ)
    (q : ℕ → ℕ) : Prop :=
  StrictMono q ∧ (∀ n, 1 ≤ q n) ∧
    ∀ n (q' : ℕ), 1 ≤ q' → q' < q n →
      distToIntVec N (fun i => (q n : ℝ) * α i) < distToIntVec N (fun i => (q' : ℝ) * α i)

lemma isBestApproximationSeq_def {d : ℕ} (N : (Fin d → ℝ) → ℝ) (α : Fin d → ℝ)
    (q : ℕ → ℕ) :
    IsBestApproximationSeq N α q =
      (StrictMono q ∧ (∀ n, 1 ≤ q n) ∧
        ∀ n (q' : ℕ), 1 ≤ q' → q' < q n →
          distToIntVec N (fun i => (q n : ℝ) * α i) <
            distToIntVec N (fun i => (q' : ℝ) * α i)) := by rfl

/-- The projective lift `(α, 1) ∈ ℝ^{d+1}` of a vector `α ∈ ℝ^d` (`Wine.tex:1009-1014`). -/
def liftOne {d : ℕ} (α : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc α (1 : ℝ)

@[simp] lemma liftOne_castSucc {d : ℕ} (α : Fin d → ℝ) (i : Fin d) :
    liftOne α i.castSucc = α i := by
  simp [liftOne]

@[simp] lemma liftOne_last {d : ℕ} (α : Fin d → ℝ) :
    liftOne α (Fin.last d) = 1 := by
  simp [liftOne]

/-- A `d`-dimensional unimodular continued fraction map `(T, A, θ)` on `X ⊆ [0, 1]^d`
satisfying `(α, 1)^T = θ(α) A(α) (T(α), 1)^T` on `X` (`Wine.tex:1002-1016`). -/
structure UnimodularCFMap (d : ℕ) where
  /-- Domain `X ⊆ [0, 1]^d`. -/
  X : Set (Fin d → ℝ)
  /-- Dynamical transformation `T : X → X`. -/
  T : (Fin d → ℝ) → (Fin d → ℝ)
  /-- Unimodular matrix cocycle `A : X → GL(d + 1, ℤ)`. -/
  A : (Fin d → ℝ) → Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ
  /-- Scalar renormalization factor `θ : X → ℝ`. -/
  θ : (Fin d → ℝ) → ℝ
  /-- Invariance of `X` under `T`. -/
  mapsTo_X : MapsTo T X X
  /-- Fundamental projective matrix identity (eq. (4.2), `Wine.tex:1008-1015`). -/
  eq_mul_liftOne : ∀ α ∈ X,
    liftOne α = θ α • ((A α : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ).map Int.cast *ᵥ
      liftOne (T α))

/-- The rank-`n` decimal cylinder `[⌊10^n x⌋ / 10^n, (⌊10^n x⌋ + 1) / 10^n)` containing `x`
(`Wine.tex:1295`). -/
noncomputable def decimalCylinder (n : ℕ) (x : ℝ) : Set ℝ :=
  Ico ((⌊(10 : ℝ) ^ n * x⌋ : ℝ) / (10 : ℝ) ^ n)
    (((⌊(10 : ℝ) ^ n * x⌋ : ℝ) + 1) / (10 : ℝ) ^ n)

lemma decimalCylinder_def (n : ℕ) (x : ℝ) :
    decimalCylinder n x =
      Ico ((⌊(10 : ℝ) ^ n * x⌋ : ℝ) / (10 : ℝ) ^ n)
        (((⌊(10 : ℝ) ^ n * x⌋ : ℝ) + 1) / (10 : ℝ) ^ n) := by rfl

/-- The rank-`m` regular continued fraction cylinder of `x`: all `y ∈ (0, 1)` sharing the
first `m` partial quotients with `x` (`Wine.tex:1295`). -/
noncomputable def cfDigitCylinder (m : ℕ) (x : ℝ) : Set ℝ :=
  {y ∈ Ioo (0 : ℝ) 1 | ∀ j < m, GenContFract.cfDigit y (j + 1) = GenContFract.cfDigit x (j + 1)}

lemma cfDigitCylinder_def (m : ℕ) (x : ℝ) :
    cfDigitCylinder m x =
      {y ∈ Ioo (0 : ℝ) 1 |
        ∀ j < m, GenContFract.cfDigit y (j + 1) = GenContFract.cfDigit x (j + 1)} := by rfl

/-- Lochs's function `m_n(x)`: the largest number `m` of regular continued fraction digits
of `x` determined by the first `n` decimal digits of `x` (`Wine.tex:1295-1299`). -/
noncomputable def lochsCount (n : ℕ) (x : ℝ) : ℕ :=
  sSup {m : ℕ | decimalCylinder n x ∩ Ioo (0 : ℝ) 1 ⊆ cfDigitCylinder m x}

lemma lochsCount_def (n : ℕ) (x : ℝ) :
    lochsCount n x =
      sSup {m : ℕ | decimalCylinder n x ∩ Ioo (0 : ℝ) 1 ⊆ cfDigitCylinder m x} := by rfl

/-- The `SL(3, ℕ)` family `M_n` of undecomposable matrices for `n ≥ 3` (`Wine.tex:873-881`). -/
def sl3UndecompMatrix (n : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, (n : ℤ);
     1, (n : ℤ) - 1, 0;
     1, 1, (n : ℤ) - 1]

lemma sl3UndecompMatrix_def (n : ℕ) :
    sl3UndecompMatrix n = !![1, 0, (n : ℤ); 1, (n : ℤ) - 1, 0; 1, 1, (n : ℤ) - 1] := by rfl

/-! ### Section 5: Homogeneous diagonal flow -/

/-- The diagonal flow `g_t = diag(e^t I_d, e^{-dt}) ∈ SL(d + 1, ℝ)` acting on unimodular
lattices (`Wine.tex:1538-1543`). -/
noncomputable def diagonalFlow (d : ℕ) (t : ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.diagonal fun i =>
    if i.1 < d then Real.exp t else Real.exp (-(d : ℝ) * t)

lemma diagonalFlow_def (d : ℕ) (t : ℝ) :
    diagonalFlow d t =
      Matrix.diagonal fun i =>
        if i.1 < d then Real.exp t else Real.exp (-(d : ℝ) * t) := by rfl

/-! ### Section 7: Nearest Integer Jacobi–Perron (NIJP) map, cylinders, and Markov partition -/

/-- The nearest-integer rounding function `⌊x + 1/2⌋` used in Section 7 (`Wine.tex:1667`,
`Wine.tex:1687`). -/
noncomputable def nearestInt (x : ℝ) : ℤ :=
  ⌊x + 1 / 2⌋

lemma nearestInt_def (x : ℝ) : nearestInt x = ⌊x + 1 / 2⌋ := by rfl

/-- The `d`-dimensional cube `C = [-1/2, 1/2]^d` (`Wine.tex:1665`). -/
noncomputable def nijpCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Icc (-1 / 2 : ℝ) (1 / 2)

lemma nijpCube_def (d : ℕ) :
    nijpCube d = Set.univ.pi fun _ => Icc (-1 / 2 : ℝ) (1 / 2) := by rfl

@[simp] lemma mem_nijpCube {d : ℕ} {x : Fin d → ℝ} :
    x ∈ nijpCube d ↔ ∀ i, x i ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  simp only [nijpCube, Set.mem_univ_pi]

/-- The 2D square `C = [-1/2, 1/2]^2 ⊂ ℝ × ℝ` (`Wine.tex:2064`, `Wine.tex:2110`). -/
noncomputable def nijpSquare : Set (ℝ × ℝ) :=
  Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)

lemma nijpSquare_def :
    nijpSquare = Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) := by rfl

@[simp] lemma mem_nijpSquare {p : ℝ × ℝ} :
    p ∈ nijpSquare ↔ -1 / 2 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ -1 / 2 ≤ p.2 ∧ p.2 ≤ 1 / 2 := by
  simp only [nijpSquare, Set.mem_prod, Set.mem_Icc, and_assoc]

/-- The `d`-dimensional nearest integer Jacobi–Perron (NIJP) map `T_0` on `[-1/2, 1/2]^d`
for `d ≥ 1` (`Wine.tex:1665-1667`). -/
noncomputable def nijpMap {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i =>
    if hi : i.1 + 1 < d then
      let r := x ⟨i.1 + 1, hi⟩ / x ⟨0, hd⟩
      r - (nearestInt r : ℝ)
    else
      let r := 1 / x ⟨0, hd⟩
      r - (nearestInt r : ℝ)

lemma nijpMap_def {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) :
    nijpMap hd x = fun i =>
      if hi : i.1 + 1 < d then
        let r := x ⟨i.1 + 1, hi⟩ / x ⟨0, hd⟩
        r - (nearestInt r : ℝ)
      else
        let r := 1 / x ⟨0, hd⟩
        r - (nearestInt r : ℝ) := by rfl

/-- The 2-dimensional NIJP map `T_0(x_1, x_2) = (x_2/x_1 - ⌊x_2/x_1 + 1/2⌋,
1/x_1 - ⌊1/x_1 + 1/2⌋)` (`Wine.tex:1667`, `Wine.tex:2110`). -/
noncomputable def nijpMap2 (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 / p.1 - (nearestInt (p.2 / p.1) : ℝ),
   1 / p.1 - (nearestInt (1 / p.1) : ℝ))

lemma nijpMap2_def (p : ℝ × ℝ) :
    nijpMap2 p =
      (p.2 / p.1 - (nearestInt (p.2 / p.1) : ℝ),
       1 / p.1 - (nearestInt (1 / p.1) : ℝ)) := by rfl

@[simp] lemma nijpMap2_fst (p : ℝ × ℝ) :
    (nijpMap2 p).1 = p.2 / p.1 - (nearestInt (p.2 / p.1) : ℝ) := by rfl

@[simp] lemma nijpMap2_snd (p : ℝ × ℝ) :
    (nijpMap2 p).2 = 1 / p.1 - (nearestInt (1 / p.1) : ℝ) := by rfl

/-- The linear `(d + 1)`-dimensional NIJP map
`(y_0, y_1, ..., y_d) ↦ (y_1, y_2 - ⌊y_2/y_1 + 1/2⌋ y_1, ..., y_0 - ⌊y_0/y_1 + 1/2⌋ y_1)`
for `d ≥ 1` (`Wine.tex:1674`). -/
noncomputable def nijpLinearMap {d : ℕ} (hd : 1 ≤ d) (y : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  fun i =>
    if i.1 = 0 then
      y ⟨1, by omega⟩
    else if hi : i.1 < d then
      y ⟨i.1 + 1, by omega⟩ -
        (nearestInt (y ⟨i.1 + 1, by omega⟩ / y ⟨1, by omega⟩) : ℝ) * y ⟨1, by omega⟩
    else
      y ⟨0, by omega⟩ -
        (nearestInt (y ⟨0, by omega⟩ / y ⟨1, by omega⟩) : ℝ) * y ⟨1, by omega⟩

lemma nijpLinearMap_def {d : ℕ} (hd : 1 ≤ d) (y : Fin (d + 1) → ℝ) :
    nijpLinearMap hd y = fun i =>
      if i.1 = 0 then
        y ⟨1, by omega⟩
      else if hi : i.1 < d then
        y ⟨i.1 + 1, by omega⟩ -
          (nearestInt (y ⟨i.1 + 1, by omega⟩ / y ⟨1, by omega⟩) : ℝ) * y ⟨1, by omega⟩
      else
        y ⟨0, by omega⟩ -
          (nearestInt (y ⟨0, by omega⟩ / y ⟨1, by omega⟩) : ℝ) * y ⟨1, by omega⟩ := by rfl

/-- The `(d + 1) × (d + 1)` NIJP transition matrix `A_0(a, b_2, ..., b_d)`
(eq. (7.1), `q:matrixnijp`, `Wine.tex:2054-2063`). -/
def nijpMatrix (d : ℕ) (a : ℤ) (b : Fin (d - 1) → ℤ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun i j =>
    if i.1 = 0 then
      if j.1 = 0 then a else if j.1 = d then 1 else 0
    else if i.1 = 1 then
      if j.1 = 0 then 1 else 0
    else if j.1 = 0 then
      if h : i.1 - 2 < d - 1 then b ⟨i.1 - 2, h⟩ else 0
    else if j.1 + 1 = i.1 then
      1
    else
      0

lemma nijpMatrix_def (d : ℕ) (a : ℤ) (b : Fin (d - 1) → ℤ) :
    nijpMatrix d a b =
      Matrix.of fun i j =>
        if i.1 = 0 then
          if j.1 = 0 then a else if j.1 = d then 1 else 0
        else if i.1 = 1 then
          if j.1 = 0 then 1 else 0
        else if j.1 = 0 then
          if h : i.1 - 2 < d - 1 then b ⟨i.1 - 2, h⟩ else 0
        else if j.1 + 1 = i.1 then
          1
        else
          0 := by rfl

/-- First NIJP digit `a(x) = ⌊1/x_1 + 1/2⌋` (`Wine.tex:1687`). -/
noncomputable def nijpDigitA {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) : ℤ :=
  nearestInt (1 / x ⟨0, hd⟩)

lemma nijpDigitA_def {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) :
    nijpDigitA hd x = nearestInt (1 / x ⟨0, hd⟩) := by rfl

/-- Higher NIJP digits `b^{(i)}(x) = ⌊x_i / x_1 + 1/2⌋` for `2 ≤ i ≤ d`, indexed by
`j : Fin (d - 1)` corresponding to coordinate `j + 1` (`Wine.tex:1687`). -/
noncomputable def nijpDigitB {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) (j : Fin (d - 1)) : ℤ :=
  nearestInt (x ⟨j.1 + 1, by omega⟩ / x ⟨0, hd⟩)

lemma nijpDigitB_def {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) (j : Fin (d - 1)) :
    nijpDigitB hd x j = nearestInt (x ⟨j.1 + 1, by omega⟩ / x ⟨0, hd⟩) := by rfl

/-- General `d`-dimensional NIJP cylinder set
`C_{a, b_2, ..., b_d} = {x ∈ C | x_1 ≠ 0, a(x) = a, b^{(i)}(x) = b_i}` (`Wine.tex:1694`). -/
def nijpCylinder {d : ℕ} (hd : 1 ≤ d) (a : ℤ) (b : Fin (d - 1) → ℤ) : Set (Fin d → ℝ) :=
  {x ∈ nijpCube d | x ⟨0, hd⟩ ≠ 0 ∧ nijpDigitA hd x = a ∧ ∀ j, nijpDigitB hd x j = b j}

lemma nijpCylinder_def {d : ℕ} (hd : 1 ≤ d) (a : ℤ) (b : Fin (d - 1) → ℤ) :
    nijpCylinder hd a b =
      {x ∈ nijpCube d | x ⟨0, hd⟩ ≠ 0 ∧ nijpDigitA hd x = a ∧ ∀ j, nijpDigitB hd x j = b j} := by
  rfl

/-- 2D NIJP cylinder set `C_{a, b} = {(x_1, x_2) ∈ C | x_1 ≠ 0, ⌊1/x_1 + 1/2⌋ = a,
⌊x_2/x_1 + 1/2⌋ = b}` (`Wine.tex:1694`, `Wine.tex:2114`). -/
def nijpCylinder2 (a b : ℤ) : Set (ℝ × ℝ) :=
  {p ∈ nijpSquare | p.1 ≠ 0 ∧ nearestInt (1 / p.1) = a ∧ nearestInt (p.2 / p.1) = b}

lemma nijpCylinder2_def (a b : ℤ) :
    nijpCylinder2 a b =
      {p ∈ nijpSquare | p.1 ≠ 0 ∧ nearestInt (1 / p.1) = a ∧ nearestInt (p.2 / p.1) = b} := by
  rfl

@[simp] lemma mem_nijpCylinder2 {a b : ℤ} {p : ℝ × ℝ} :
    p ∈ nijpCylinder2 a b ↔
      p ∈ nijpSquare ∧ p.1 ≠ 0 ∧ nearestInt (1 / p.1) = a ∧ nearestInt (p.2 / p.1) = b := by rfl

/-- The five polygonal regions `E, F, G, H, J` within each quadrant of `C = [-1/2, 1/2]^2`
(Figure 2, `f:mp`, `Wine.tex:2078-2100`). -/
inductive AtomKind : Type
  | E | F | G | H | J
  deriving DecidableEq, Repr

instance instFintypeAtomKind : Fintype AtomKind where
  elems := {.E, .F, .G, .H, .J}
  complete x := by cases x <;> simp

/-- The four quadrants `Q1 (+, +)`, `Q2 (-, +)`, `Q3 (-, -)`, `Q4 (+, -)` of `C = [-1/2, 1/2]^2`
(Figure 2, `f:mp`, `Wine.tex:2078-2100`). -/
inductive Quadrant : Type
  | Q1 | Q2 | Q3 | Q4
  deriving DecidableEq, Repr

instance instFintypeQuadrant : Fintype Quadrant where
  elems := {.Q1, .Q2, .Q3, .Q4}
  complete x := by cases x <;> simp

/-- Sign map folding quadrant `q` into the first quadrant `Q1` (`(x, y) ↦ (±x, ±y)`). -/
def quadrantFold (q : Quadrant) (p : ℝ × ℝ) : ℝ × ℝ :=
  match q with
  | .Q1 => (p.1, p.2)
  | .Q2 => (-p.1, p.2)
  | .Q3 => (-p.1, -p.2)
  | .Q4 => (p.1, -p.2)

@[simp] lemma quadrantFold_Q1 (p : ℝ × ℝ) : quadrantFold .Q1 p = (p.1, p.2) := by rfl
@[simp] lemma quadrantFold_Q2 (p : ℝ × ℝ) : quadrantFold .Q2 p = (-p.1, p.2) := by rfl
@[simp] lemma quadrantFold_Q3 (p : ℝ × ℝ) : quadrantFold .Q3 p = (-p.1, -p.2) := by rfl
@[simp] lemma quadrantFold_Q4 (p : ℝ × ℝ) : quadrantFold .Q4 p = (p.1, -p.2) := by rfl

@[simp] lemma quadrantFold_involutive (q : Quadrant) (p : ℝ × ℝ) :
    quadrantFold q (quadrantFold q p) = p := by
  cases q <;> simp [quadrantFold]

/-- The 5 open polygonal regions `E_1, F_1, G_1, H_1, J_1` in the first quadrant `(0, 1/2)^2`
bounded by `x_1 = 0`, `x_2 = 0`, `x_2 = x_1`, `x_2 = 2x_1`, and `x_2 = 1 - 2x_1`
(Figure 2, `f:mp`, Theorem 7.1, `Wine.tex:2068-2111`). -/
def atomSetQ1 : AtomKind → Set (ℝ × ℝ)
  | .E => {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 / 2 ∧ 2 * p.1 < p.2}
  | .F => {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 2 * p.1 ∧ p.2 < 1 - 2 * p.1}
  | .G => {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 / 2 ∧ 1 - 2 * p.1 < p.2}
  | .H => {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.2 < 1 - 2 * p.1}
  | .J => {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 / 2 ∧ 1 - 2 * p.1 < p.2}

lemma atomSetQ1_def (k : AtomKind) :
    atomSetQ1 k = match k with
      | .E => {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 / 2 ∧ 2 * p.1 < p.2}
      | .F => {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 2 * p.1 ∧ p.2 < 1 - 2 * p.1}
      | .G => {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 / 2 ∧ 1 - 2 * p.1 < p.2}
      | .H => {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.2 < 1 - 2 * p.1}
      | .J => {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 / 2 ∧ 1 - 2 * p.1 < p.2} := by rfl

@[simp] lemma mem_atomSetQ1_E {p : ℝ × ℝ} :
    p ∈ atomSetQ1 .E ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 / 2 ∧ 2 * p.1 < p.2 := by rfl
@[simp] lemma mem_atomSetQ1_F {p : ℝ × ℝ} :
    p ∈ atomSetQ1 .F ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 2 * p.1 ∧ p.2 < 1 - 2 * p.1 := by rfl
@[simp] lemma mem_atomSetQ1_G {p : ℝ × ℝ} :
    p ∈ atomSetQ1 .G ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 / 2 ∧ 1 - 2 * p.1 < p.2 := by rfl
@[simp] lemma mem_atomSetQ1_H {p : ℝ × ℝ} :
    p ∈ atomSetQ1 .H ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.2 < 1 - 2 * p.1 := by rfl
@[simp] lemma mem_atomSetQ1_J {p : ℝ × ℝ} :
    p ∈ atomSetQ1 .J ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 / 2 ∧ 1 - 2 * p.1 < p.2 := by rfl

/-- The 20 disjoint open polygonal atoms of the Markov partition `𝒫` of `C = [-1/2, 1/2]^2`,
bounded by the ten lines `x_1 = 0`, `x_2 = 0`, `x_2 = ±x_1`, `x_2 = ±2x_1`, `x_2 = ±1 ± 2x_1`
(Figure 2, Theorem 7.1, `Wine.tex:2068-2111`). -/
def markovAtomSet (idx : AtomKind × Quadrant) : Set (ℝ × ℝ) :=
  {p | quadrantFold idx.2 p ∈ atomSetQ1 idx.1}

lemma markovAtomSet_def (idx : AtomKind × Quadrant) :
    markovAtomSet idx = {p | quadrantFold idx.2 p ∈ atomSetQ1 idx.1} := by rfl

@[simp] lemma mem_markovAtomSet {idx : AtomKind × Quadrant} {p : ℝ × ℝ} :
    p ∈ markovAtomSet idx ↔ quadrantFold idx.2 p ∈ atomSetQ1 idx.1 := by rfl

/-- The ten boundary lines defining `𝒫` (`Wine.tex:2110`). -/
def markovTenLines : Set (ℝ × ℝ) :=
  {p | p.1 = 0 ∨ p.2 = 0 ∨ p.2 = p.1 ∨ p.2 = -p.1 ∨ p.2 = 2 * p.1 ∨ p.2 = -2 * p.1 ∨
       p.2 = 1 + 2 * p.1 ∨ p.2 = 1 - 2 * p.1 ∨ p.2 = -1 + 2 * p.1 ∨ p.2 = -1 - 2 * p.1}

lemma markovTenLines_def :
    markovTenLines =
      {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0 ∨ p.2 = p.1 ∨ p.2 = -p.1 ∨ p.2 = 2 * p.1 ∨
        p.2 = -2 * p.1 ∨ p.2 = 1 + 2 * p.1 ∨ p.2 = 1 - 2 * p.1 ∨
        p.2 = -1 + 2 * p.1 ∨ p.2 = -1 - 2 * p.1} := by rfl

/-- The Markov partition property for a finite family `P : ι → Set (ℝ × ℝ)` with respect to
the 2D NIJP map `T_0` and cylinder partition `{C_{a, b}}` (`Wine.tex:2064`, `Wine.tex:2110`):
(1) the pieces are pairwise disjoint subsets of `C` covering `C` up to Lebesgue measure zero;
(2) for every piece `P i` and every cylinder `C_{a, b}`, there is a subset `S : Finset ι` such
that `T_0(P i ∩ C_{a, b}) = ⋃ j ∈ S, P j` up to a set of Lebesgue measure zero. -/
def IsNIJPMarkovPartition {ι : Type*} (P : ι → Set (ℝ × ℝ)) : Prop :=
  Finite ι ∧
  (∀ i, P i ⊆ nijpSquare) ∧
  Pairwise (fun i j => Disjoint (P i) (P j)) ∧
  volume (symmDiff (⋃ i, P i) nijpSquare) = 0 ∧
  ∀ (i : ι) (a b : ℤ), ∃ S : Finset ι,
    volume (symmDiff (nijpMap2 '' (P i ∩ nijpCylinder2 a b)) (⋃ j ∈ S, P j)) = 0

lemma isNIJPMarkovPartition_def {ι : Type*} (P : ι → Set (ℝ × ℝ)) :
    IsNIJPMarkovPartition P =
      (Finite ι ∧
       (∀ i, P i ⊆ nijpSquare) ∧
       Pairwise (fun i j => Disjoint (P i) (P j)) ∧
       volume (symmDiff (⋃ i, P i) nijpSquare) = 0 ∧
       ∀ (i : ι) (a b : ℤ), ∃ S : Finset ι,
         volume (symmDiff (nijpMap2 '' (P i ∩ nijpCylinder2 a b)) (⋃ j ∈ S, P j)) = 0) := by rfl

end

end Papers.arxiv_2303_07777
