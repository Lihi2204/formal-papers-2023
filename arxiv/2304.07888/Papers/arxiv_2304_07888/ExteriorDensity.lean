module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxiong Chen, Lingwei Ma, "Gibbons'
   conjecture for entire solutions of master equations", arXiv:2304.07888,
   https://arxiv.org/abs/2304.07888, DOI: https://doi.org/10.1142/s0219199724500305. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Euclidean Coordinate Splitting and Asymptotic Exterior Ball-Measure Density

This module develops the Euclidean coordinate decomposition `x = (x', x_n)` on
`EuclideanSpace ℝ (Fin n)` (`[NeZero n]`), horizontal and acute-angle unit directions used in the
direct sliding argument, and the asymptotic exterior ball-measure density theory underlying the
maximum principle on unbounded domains in `arXiv:2304.07888`, formalized under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2304.07888».lastIdx`, `Papers.«arxiv-2304.07888».lastCoord`,
  `Papers.«arxiv-2304.07888».initCoords`, `Papers.«arxiv-2304.07888».splitCoords`:
  coordinate projection and reconstruction `x = (x', x_n)` on `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2304.07888».basisLast`, `Papers.«arxiv-2304.07888».shiftLast`,
  `Papers.«arxiv-2304.07888».upperHalfSpace`: vertical unit vector `e_n`, vertical translation
  `x + λ e_n`, and the upper half-space `{x | 0 < x_n}`.
* `Papers.«arxiv-2304.07888».exteriorBallRatio`,
  `Papers.«arxiv-2304.07888».HasUniformExteriorDensity`,
  `Papers.«arxiv-2304.07888».rScale`: asymptotic exterior ball-measure ratio, uniform exterior
  density condition, and dyadic annular radius scaling `R / 2^(1 / n)`.
* `Papers.«arxiv-2304.07888».exists_annular_exterior_density_radius`: annular exterior measure
  lower bound deduced from uniform exterior ball-measure density.
* `Papers.«arxiv-2304.07888».tendsto_exteriorBallRatio_halfSpace`,
  `Papers.«arxiv-2304.07888».hasUniformExteriorDensity_doubleSlab`,
  `Papers.«arxiv-2304.07888».not_exists_hasUniformExteriorDensity_slabExterior`: exterior
  ball-measure density limits for half-spaces (`1 / 2`), bounded-thickness double-slabs (`1`),
  and the complement of a bounded-thickness slab (`0`).

## Source correspondence

* Coordinate conventions `x = (x', x_n)` and `\mathbb{R}^n_+`: `main.tex:448-451`, `591-593`,
  `1369-1378` (`\label{Mainresult}`, `\label{Application}`).
* Exterior ball-measure density condition and annular lower bound: `main.tex:545-549`, `861-870`
  (`\label{MPUB}`, `\eqref{MPUB1}`, `\eqref{MPUB8}`).
* Concrete domains (half-spaces, bounded-thickness double-slabs, and slab-complement
  counterexample): `main.tex:566-572`, `590-593`, `1311-1314` (Remark 1.4, `\label{Application}`,
  Figure 6).
-/

public section

namespace Papers.arxiv_2304_07888

open Filter MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Euclidean Coordinate Splitting (`x = (x', x_n)`) -/

/-- The final coordinate index `n - 1` in `Fin n` for nonzero dimension `n`. -/
def lastIdx (n : ℕ) [NeZero n] : Fin n :=
  ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

theorem lastIdx_def (n : ℕ) [NeZero n] :
    lastIdx n = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by rfl

@[simp]
theorem val_lastIdx (n : ℕ) [NeZero n] : (lastIdx n).1 = n - 1 := by rfl

/-- The vertical (`n`-th) coordinate `x_n` of `x ∈ ℝ^n`. -/
def lastCoord {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x (lastIdx n)

theorem lastCoord_def (n : ℕ) [NeZero n] :
    (lastCoord (n := n)) = fun x ↦ x (lastIdx n) := by rfl

theorem lastCoord_apply {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord x = x (lastIdx n) := by rfl

/-- The horizontal projection `x' ∈ ℝ^{n-1}` retaining the first `n - 1` coordinates of
`x ∈ ℝ^n`. -/
def initCoords {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  (WithLp.equiv 2 _).symm fun i : Fin (n - 1) ↦ x ⟨i.1, Nat.lt_of_lt_pred i.2⟩

theorem initCoords_def (n : ℕ) :
    (initCoords (n := n)) = fun x ↦
      (WithLp.equiv 2 _).symm fun i : Fin (n - 1) ↦ x ⟨i.1, Nat.lt_of_lt_pred i.2⟩ := by rfl

@[simp]
theorem initCoords_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    initCoords x i = x ⟨i.1, Nat.lt_of_lt_pred i.2⟩ := by rfl

/-- Coordinate reconstruction `(x', x_n) ↦ x ∈ ℝ^n` from `x' ∈ ℝ^{n-1}` and `x_n ∈ ℝ`. -/
def splitCoords {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 _).symm fun i : Fin n ↦ if h : i.1 < n - 1 then x' ⟨i.1, h⟩ else xn

theorem splitCoords_def (n : ℕ) :
    (splitCoords (n := n)) = fun x' xn ↦
      (WithLp.equiv 2 _).symm fun i : Fin n ↦
        if h : i.1 < n - 1 then x' ⟨i.1, h⟩ else xn := by rfl

@[simp]
theorem splitCoords_apply {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ)
    (i : Fin n) :
    splitCoords x' xn i = if h : i.1 < n - 1 then x' ⟨i.1, h⟩ else xn := by rfl

/-- The unit basis vector `e_n` pointing in the positive `x_n`-direction in `ℝ^n`. -/
def basisLast (n : ℕ) [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (lastIdx n) 1

theorem basisLast_def (n : ℕ) [NeZero n] :
    basisLast n = EuclideanSpace.single (lastIdx n) 1 := by rfl

theorem basisLast_apply {n : ℕ} [NeZero n] (i : Fin n) :
    basisLast n i = if i = lastIdx n then 1 else 0 := by
  simp [basisLast, EuclideanSpace.single, PiLp.single_apply]

/-- Vertical translation `x ↦ x + λ e_n` along the `x_n`-axis. -/
def shiftLast {n : ℕ} [NeZero n] (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x + lam • basisLast n

theorem shiftLast_def {n : ℕ} [NeZero n] (lam : ℝ) :
    (shiftLast (n := n) lam) = fun x ↦ x + lam • basisLast n := by rfl

theorem shiftLast_apply {n : ℕ} [NeZero n] (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    shiftLast lam x = x + lam • basisLast n := by rfl

/-- The open upper half-space `ℝ^n_+ = {x ∈ ℝ^n | 0 < x_n}`. -/
def upperHalfSpace (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < lastCoord x}

theorem upperHalfSpace_def (n : ℕ) [NeZero n] :
    upperHalfSpace n = {x | 0 < lastCoord x} := by rfl

@[simp]
theorem lastCoord_splitCoords {n : ℕ} [NeZero n] (x' : EuclideanSpace ℝ (Fin (n - 1)))
    (xn : ℝ) :
    lastCoord (splitCoords x' xn) = xn := by
  simp [lastCoord]

@[simp]
theorem initCoords_splitCoords {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1)))
    (xn : ℝ) :
    initCoords (splitCoords x' xn) = x' := by
  ext i
  simp [i.2]

@[simp]
theorem splitCoords_initCoords_lastCoord {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    splitCoords (initCoords x) (lastCoord x) = x := by
  ext i
  simp only [splitCoords_apply, initCoords_apply, lastCoord_apply]
  split_ifs with h
  · rfl
  · have hi : i = lastIdx n := by
      ext
      simp only [val_lastIdx]
      omega
    rw [hi]

/-- Two vectors in `ℝ^n` agree whenever their horizontal projections and last coordinates agree. -/
theorem ext_initCoords_lastCoord {n : ℕ} [NeZero n] {x y : EuclideanSpace ℝ (Fin n)}
    (h₁ : initCoords x = initCoords y) (h₂ : lastCoord x = lastCoord y) :
    x = y := by
  rw [← splitCoords_initCoords_lastCoord x, ← splitCoords_initCoords_lastCoord y, h₁, h₂]

@[simp]
theorem lastCoord_zero (n : ℕ) [NeZero n] :
    lastCoord (0 : EuclideanSpace ℝ (Fin n)) = 0 := by rfl

@[simp]
theorem lastCoord_add {n : ℕ} [NeZero n] (x y : EuclideanSpace ℝ (Fin n)) :
    lastCoord (x + y) = lastCoord x + lastCoord y := by rfl

@[simp]
theorem lastCoord_sub {n : ℕ} [NeZero n] (x y : EuclideanSpace ℝ (Fin n)) :
    lastCoord (x - y) = lastCoord x - lastCoord y := by rfl

@[simp]
theorem lastCoord_neg {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord (-x) = -lastCoord x := by rfl

@[simp]
theorem lastCoord_smul {n : ℕ} [NeZero n] (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord (c • x) = c * lastCoord x := by rfl

@[simp]
theorem initCoords_zero (n : ℕ) :
    initCoords (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i
  simp

@[simp]
theorem initCoords_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    initCoords (x + y) = initCoords x + initCoords y := by
  ext i
  simp

@[simp]
theorem initCoords_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    initCoords (x - y) = initCoords x - initCoords y := by
  ext i
  simp

@[simp]
theorem initCoords_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    initCoords (-x) = -initCoords x := by
  ext i
  simp

@[simp]
theorem initCoords_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    initCoords (c • x) = c • initCoords x := by
  ext i
  simp

@[simp]
theorem splitCoords_zero (n : ℕ) :
    splitCoords (0 : EuclideanSpace ℝ (Fin (n - 1))) 0 = 0 := by
  ext i
  by_cases h : i.1 < n - 1 <;> simp [h]

/-- Additivity of `splitCoords` in both horizontal and vertical components. -/
theorem splitCoords_add {n : ℕ} (x' y' : EuclideanSpace ℝ (Fin (n - 1)))
    (xn yn : ℝ) :
    splitCoords (x' + y') (xn + yn) = splitCoords x' xn + splitCoords y' yn := by
  ext i
  by_cases h : i.1 < n - 1 <;> simp [h]

/-- Subtraction compatibility of `splitCoords` in both components. -/
theorem splitCoords_sub {n : ℕ} (x' y' : EuclideanSpace ℝ (Fin (n - 1)))
    (xn yn : ℝ) :
    splitCoords (x' - y') (xn - yn) = splitCoords x' xn - splitCoords y' yn := by
  ext i
  by_cases h : i.1 < n - 1 <;> simp [h]

/-- Negation compatibility of `splitCoords` in both components. -/
theorem splitCoords_neg {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) :
    splitCoords (-x') (-xn) = -splitCoords x' xn := by
  ext i
  by_cases h : i.1 < n - 1 <;> simp [h]

/-- Scalar-multiplication compatibility of `splitCoords` in both components. -/
theorem splitCoords_smul {n : ℕ} (c : ℝ) (x' : EuclideanSpace ℝ (Fin (n - 1)))
    (xn : ℝ) :
    splitCoords (c • x') (c * xn) = c • splitCoords x' xn := by
  ext i
  by_cases h : i.1 < n - 1 <;> simp [h]

/-- Pythagorean decomposition `‖(x', x_n)‖^2 = ‖x'‖^2 + x_n^2` on `ℝ^n`. -/
theorem norm_splitCoords_sq {n : ℕ} [NeZero n] (x' : EuclideanSpace ℝ (Fin (n - 1)))
    (xn : ℝ) :
    ‖splitCoords x' xn‖ ^ 2 = ‖x'‖ ^ 2 + xn ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hsum : (∑ i : Fin n, ‖splitCoords x' xn i‖ ^ 2) =
      (∑ i : Fin n with i ≠ lastIdx n, ‖splitCoords x' xn i‖ ^ 2) +
        ‖splitCoords x' xn (lastIdx n)‖ ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (lastIdx n))]
    congr 2
    ext i
    simp
  rw [hsum]
  congr 1
  · refine Finset.sum_bij (fun (i : Fin n) hi ↦ (⟨i.1, ?_⟩ : Fin (n - 1))) ?_ ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hne : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h)
      omega
    · intro _ _
      exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h)
    · intro j _
      refine ⟨⟨j.1, Nat.lt_of_lt_pred j.2⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h
      have hj := j.2
      have hv : j.1 = n - 1 := congrArg Fin.val h
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : i.1 < n - 1 := by
        have hne : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h)
        omega
      simp [splitCoords_apply, hlt]
  · simp [Real.norm_eq_abs]

/-- Norm-square decomposition `‖x‖^2 = ‖x'‖^2 + x_n^2` for any `x ∈ ℝ^n`. -/
theorem norm_initCoords_lastCoord_sq {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ‖initCoords x‖ ^ 2 + lastCoord x ^ 2 := by
  conv_lhs => rw [← splitCoords_initCoords_lastCoord x]
  exact norm_splitCoords_sq (initCoords x) (lastCoord x)

/-- The absolute value of the last coordinate is bounded by the Euclidean norm. -/
theorem norm_lastCoord_le {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    |lastCoord x| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg x)]
  apply Real.sqrt_le_sqrt
  rw [norm_initCoords_lastCoord_sq x]
  linarith [sq_nonneg ‖initCoords x‖]

/-- The Euclidean norm of `initCoords x` is bounded by `‖x‖`. -/
theorem norm_initCoords_le {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ‖initCoords x‖ ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (initCoords x)), ← Real.sqrt_sq (norm_nonneg x)]
  apply Real.sqrt_le_sqrt
  rw [norm_initCoords_lastCoord_sq x]
  linarith [sq_nonneg (lastCoord x)]

/-- Continuity of the vertical coordinate projection `lastCoord`. -/
theorem continuous_lastCoord (n : ℕ) [NeZero n] :
    Continuous (lastCoord (n := n)) :=
  (EuclideanSpace.proj (lastIdx n)).continuous

/-- Continuity of the horizontal coordinate projection `initCoords`. -/
theorem continuous_initCoords (n : ℕ) :
    Continuous (initCoords (n := n)) := by
  rw [initCoords_def]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact (EuclideanSpace.proj (⟨i.1, Nat.lt_of_lt_pred i.2⟩ : Fin n)).continuous

/-- Joint continuity of coordinate reconstruction `(x', x_n) ↦ splitCoords x' x_n`. -/
theorem continuous_splitCoords (n : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ splitCoords p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases h : i.1 < n - 1
  · simp only [h, ↓reduceDIte]
    exact ((EuclideanSpace.proj (⟨i.1, h⟩ : Fin (n - 1))).continuous).comp continuous_fst
  · simp only [h, ↓reduceDIte]
    exact continuous_snd

@[simp]
theorem inner_basisLast {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, basisLast n⟫ = lastCoord x := by
  rw [basisLast, EuclideanSpace.inner_single_right]
  simp [lastCoord]

@[simp]
theorem inner_basisLast_left {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ⟪basisLast n, x⟫ = lastCoord x := by
  rw [real_inner_comm, inner_basisLast]

@[simp]
theorem norm_basisLast (n : ℕ) [NeZero n] :
    ‖basisLast n‖ = 1 := by
  simp [basisLast]

theorem basisLast_ne_zero (n : ℕ) [NeZero n] :
    basisLast n ≠ 0 := by
  intro h
  have hn := norm_basisLast n
  rw [h, norm_zero] at hn
  norm_num at hn

@[simp]
theorem lastCoord_basisLast (n : ℕ) [NeZero n] :
    lastCoord (basisLast n) = 1 := by
  simp [basisLast, lastCoord]

@[simp]
theorem initCoords_basisLast (n : ℕ) [NeZero n] :
    initCoords (basisLast n) = 0 := by
  ext i
  simp only [initCoords_apply, basisLast_def, EuclideanSpace.single, PiLp.single_apply,
    PiLp.zero_apply, ite_eq_right_iff]
  intro h
  have hv : i.1 = n - 1 := congrArg Fin.val h
  have hi := i.2
  omega

@[simp]
theorem lastCoord_shiftLast {n : ℕ} [NeZero n] (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord (shiftLast lam x) = lastCoord x + lam := by
  simp [shiftLast]

@[simp]
theorem initCoords_shiftLast {n : ℕ} [NeZero n] (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    initCoords (shiftLast lam x) = initCoords x := by
  simp [shiftLast]

@[simp]
theorem shiftLast_splitCoords {n : ℕ} [NeZero n] (lam : ℝ)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) :
    shiftLast lam (splitCoords x' xn) = splitCoords x' (xn + lam) :=
  ext_initCoords_lastCoord (by simp) (by simp)

@[simp]
theorem shiftLast_zero {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    shiftLast 0 x = x := by
  simp [shiftLast]

/-- Additivity of vertical shifts in the shift parameter. -/
theorem shiftLast_add {n : ℕ} [NeZero n] (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    shiftLast (lam₁ + lam₂) x = shiftLast lam₂ (shiftLast lam₁ x) := by
  simp [shiftLast, add_smul, add_assoc]

@[simp]
theorem shiftLast_shiftLast {n : ℕ} [NeZero n] (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    shiftLast lam₂ (shiftLast lam₁ x) = shiftLast (lam₁ + lam₂) x :=
  (shiftLast_add lam₁ lam₂ x).symm

@[simp]
theorem mem_upperHalfSpace {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ upperHalfSpace n ↔ 0 < lastCoord x := by rfl

/-- The upper half-space `{x ∈ ℝ^n | 0 < x_n}` is open. -/
theorem isOpen_upperHalfSpace (n : ℕ) [NeZero n] :
    IsOpen (upperHalfSpace n) :=
  isOpen_lt continuous_const (continuous_lastCoord n)

/-- The closure of the open upper half-space is the closed upper half-space `{x | 0 ≤ x_n}`. -/
theorem closure_upperHalfSpace (n : ℕ) [NeZero n] :
    closure (upperHalfSpace n) = {x | 0 ≤ lastCoord x} := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hx ↦ show 0 ≤ lastCoord _ from le_of_lt hx)
      (isClosed_le continuous_const (continuous_lastCoord n))
  · intro x hx
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Tendsto (fun k : ℕ ↦ shiftLast (1 / ((k : ℝ) + 1)) x) atTop (nhds x) := by
      simpa [shiftLast] using tendsto_const_nhds.add (h0.smul_const (basisLast n))
    refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ ?_)
    simp only [mem_upperHalfSpace, lastCoord_shiftLast]
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hx' : 0 ≤ lastCoord x := hx
    linarith

/-- The complement of the open upper half-space is `{x | x_n ≤ 0}`. -/
theorem compl_upperHalfSpace (n : ℕ) [NeZero n] :
    (upperHalfSpace n)ᶜ = {x | lastCoord x ≤ 0} := by
  ext x
  simp [not_lt]

/-- Orthogonality to `e_n` is equivalent to vanishing of the last coordinate. -/
theorem inner_basisLast_eq_zero_iff {n : ℕ} [NeZero n] (w : EuclideanSpace ℝ (Fin n)) :
    ⟪w, basisLast n⟫ = 0 ↔ lastCoord w = 0 := by
  rw [inner_basisLast]

/-- The horizontal displacement `splitCoords y' 0 - splitCoords x' 0` has zero last coordinate. -/
theorem lastCoord_splitCoords_zero_sub {n : ℕ} [NeZero n]
    (x' y' : EuclideanSpace ℝ (Fin (n - 1))) :
    lastCoord (splitCoords y' 0 - splitCoords x' 0) = 0 := by
  simp

/-- Adding the horizontal displacement `splitCoords y' 0 - splitCoords x' 0` to
`splitCoords x' xn` yields `splitCoords y' xn` with the same last coordinate. -/
@[simp]
theorem splitCoords_add_splitCoords_zero_sub {n : ℕ}
    (x' y' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) :
    splitCoords x' xn + (splitCoords y' 0 - splitCoords x' 0) = splitCoords y' xn := by
  rw [← splitCoords_sub, ← splitCoords_add]
  simp

/-- Norm of a purely horizontal vector `splitCoords x' 0` equals `‖x'‖`. -/
@[simp]
theorem norm_splitCoords_zero {n : ℕ} [NeZero n] (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖splitCoords x' 0‖ = ‖x'‖ := by
  have hsq := norm_splitCoords_sq x' 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x'), hsq]

/-- Acute-angle perturbation `cos θ • w + sin θ • e_n` of a horizontal vector `w` toward `e_n`. -/
def tiltedDir {n : ℕ} [NeZero n] (w : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Real.cos θ • w + Real.sin θ • basisLast n

theorem tiltedDir_def {n : ℕ} [NeZero n] (w : EuclideanSpace ℝ (Fin n)) :
    tiltedDir w = fun θ ↦ Real.cos θ • w + Real.sin θ • basisLast n := by rfl

@[simp]
theorem tiltedDir_apply {n : ℕ} [NeZero n] (w : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    tiltedDir w θ = Real.cos θ • w + Real.sin θ • basisLast n := by rfl

/-- For a unit horizontal vector `w` (`lastCoord w = 0`, `‖w‖ = 1`), the tilted vector
`cos θ • w + sin θ • e_n` has unit Euclidean norm for every angle `θ`. -/
theorem norm_cos_smul_add_sin_smul_basisLast {n : ℕ} [NeZero n]
    {w : EuclideanSpace ℝ (Fin n)} (hw0 : lastCoord w = 0) (hw1 : ‖w‖ = 1) (θ : ℝ) :
    ‖Real.cos θ • w + Real.sin θ • basisLast n‖ = 1 := by
  have horth : ⟪Real.cos θ • w, Real.sin θ • basisLast n⟫ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_basisLast, hw0]
    simp
  have hsq : ‖Real.cos θ • w + Real.sin θ • basisLast n‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, horth, norm_smul, norm_smul, hw1, norm_basisLast]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (Real.cos θ • w + Real.sin θ • basisLast n)]

/-- For a horizontal vector `w` (`lastCoord w = 0`) and `θ ∈ (0, π / 2)`, the tilted vector
`cos θ • w + sin θ • e_n` has strictly positive last coordinate. -/
theorem lastCoord_cos_smul_add_sin_smul_basisLast_pos {n : ℕ} [NeZero n]
    {w : EuclideanSpace ℝ (Fin n)} (hw0 : lastCoord w = 0) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    0 < lastCoord (Real.cos θ • w + Real.sin θ • basisLast n) := by
  simp only [lastCoord_add, lastCoord_smul, hw0, mul_zero, lastCoord_basisLast, mul_one, zero_add]
  exact Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

/-- As `θ → 0⁺`, the tilted direction `cos θ • w + sin θ • e_n` converges to `w`. -/
theorem tendsto_cos_smul_add_sin_smul_basisLast {n : ℕ} [NeZero n]
    (w : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun θ : ℝ ↦ Real.cos θ • w + Real.sin θ • basisLast n)
      (nhdsWithin 0 (Ioi 0)) (nhds w) := by
  have hcont : Continuous (fun θ : ℝ ↦ Real.cos θ • w + Real.sin θ • basisLast n) :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have ht := (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  rwa [Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero] at ht

/-- Normalizing any nonzero horizontal vector `w` (`lastCoord w = 0`, `w ≠ 0`) produces a unit
horizontal vector `‖w‖⁻¹ • w` satisfying `‖w‖ • (‖w‖⁻¹ • w) = w` with `0 < ‖w‖`. -/
theorem horizontal_unit_normalization {n : ℕ} [NeZero n] {w : EuclideanSpace ℝ (Fin n)}
    (hw0 : lastCoord w = 0) (hw : w ≠ 0) :
    0 < ‖w‖ ∧ lastCoord (‖w‖⁻¹ • w) = 0 ∧ ‖‖w‖⁻¹ • w‖ = 1 ∧ ‖w‖ • (‖w‖⁻¹ • w) = w := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨hpos, by simp [hw0], ?_, smul_inv_smul₀ hpos.ne' w⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-! ### 2. Asymptotic Exterior Ball-Measure Density -/

/-- The ratio `|B_R(x) ∩ Ωᶜ| / |B_R(x)|` measuring the relative Lebesgue volume of the complement
`Ωᶜ` inside the Euclidean ball `B_R(x)`. -/
def exteriorBallRatio {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (R : ℝ) : ℝ :=
  (volume (ball x R ∩ Ωᶜ)).toReal / (volume (ball x R)).toReal

theorem exteriorBallRatio_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    exteriorBallRatio Ω x = fun R ↦
      (volume (ball x R ∩ Ωᶜ)).toReal / (volume (ball x R)).toReal := by rfl

@[simp]
theorem exteriorBallRatio_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    exteriorBallRatio Ω x R =
      (volume (ball x R ∩ Ωᶜ)).toReal / (volume (ball x R)).toReal := by rfl

/-- The exterior ball-measure ratio lies in `[0, 1]` for all `x` and `R`. -/
theorem exteriorBallRatio_nonneg {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    0 ≤ exteriorBallRatio Ω x R := by
  rw [exteriorBallRatio_apply]
  positivity

/-- The exterior ball-measure ratio never exceeds `1`. -/
theorem exteriorBallRatio_le_one {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    exteriorBallRatio Ω x R ≤ 1 := by
  rw [exteriorBallRatio_apply]
  by_cases h0 : (volume (ball x R)).toReal = 0
  · rw [h0, div_zero]
    norm_num
  · have hpos : 0 < (volume (ball x R)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    rw [div_le_one hpos]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_left)

/-- Uniform asymptotic exterior ball-measure density: there exists `cBar > 0` such that for every
`x ∈ Ω`, the limit `lim_{R → +∞} |B_R(x) ∩ Ωᶜ| / |B_R(x)|` exists and is at least `cBar`. -/
def HasUniformExteriorDensity {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (cBar : ℝ) : Prop :=
  0 < cBar ∧ ∀ x ∈ Ω, ∃ L : ℝ,
    Tendsto (exteriorBallRatio Ω x) atTop (nhds L) ∧ cBar ≤ L

theorem hasUniformExteriorDensity_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (cBar : ℝ) :
    HasUniformExteriorDensity Ω cBar =
      (0 < cBar ∧ ∀ x ∈ Ω, ∃ L : ℝ,
        Tendsto (exteriorBallRatio Ω x) atTop (nhds L) ∧ cBar ≤ L) := by rfl

@[simp]
theorem hasUniformExteriorDensity_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (cBar : ℝ) :
    HasUniformExteriorDensity Ω cBar ↔
      0 < cBar ∧ ∀ x ∈ Ω, ∃ L : ℝ,
        Tendsto (exteriorBallRatio Ω x) atTop (nhds L) ∧ cBar ≤ L := by rfl

/-- Dyadic volume-halving radius scale `r = R / 2^(1 / n)` in dimension `n`. -/
def rScale (n : ℕ) (R : ℝ) : ℝ :=
  R / (2 : ℝ) ^ (1 / (n : ℝ))

theorem rScale_def (n : ℕ) :
    rScale n = fun R ↦ R / (2 : ℝ) ^ (1 / (n : ℝ)) := by rfl

@[simp]
theorem rScale_apply (n : ℕ) (R : ℝ) :
    rScale n R = R / (2 : ℝ) ^ (1 / (n : ℝ)) := by rfl

/-- For `R > 0` and `n ≥ 1`, the scaled radius `rScale n R` is strictly positive. -/
theorem rScale_pos {n : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < rScale n R := by
  rw [rScale_apply]
  exact div_pos hR (Real.rpow_pos_of_pos two_pos _)

/-- For `R > 0` and nonzero dimension `n`, `3 * rScale n R < 3 * R`. -/
theorem three_mul_rScale_lt {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    3 * rScale n R < 3 * R := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hgt : 1 < (2 : ℝ) ^ (1 / (n : ℝ)) :=
    Real.one_lt_rpow one_lt_two (by positivity)
  have hr : rScale n R < R := by
    rw [rScale_apply]
    exact div_lt_self hR hgt
  linarith

/-- The inner ball `B_{3 rScale n R}(x)` has exact Lebesgue measure `(1 / 2) |B_{3R}(x)|`. -/
theorem volume_ball_three_mul_rScale {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    (R : ℝ) :
    volume (ball x (3 * rScale n R)) = ENNReal.ofReal (1 / 2) * volume (ball x (3 * R)) := by
  have hpow_pos : 0 < (2 : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos two_pos _
  by_cases hR : R ≤ 0
  · have hr : 3 * rScale n R ≤ 0 := by
      rw [rScale_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg hR hpow_pos.le)
    have h3R : 3 * R ≤ 0 := by linarith
    rw [ball_eq_empty.mpr hr, ball_eq_empty.mpr h3R]
    simp
  · push Not at hR
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hr_pos : 0 < 3 * rScale n R := mul_pos (by norm_num) (rScale_pos hR)
    have h3R_pos : 0 < 3 * R := by positivity
    rw [Measure.addHaar_ball_of_pos volume x hr_pos, Measure.addHaar_ball_of_pos volume x h3R_pos,
      finrank_euclideanSpace_fin, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    rw [rScale_apply, mul_div_assoc', div_pow]
    have h2 : ((2 : ℝ) ^ (1 / (n : ℝ))) ^ n = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, one_div_mul_cancel hn.ne',
        Real.rpow_one]
    rw [h2]
    ring

/-- Real-valued form of `volume_ball_three_mul_rScale`: `|B_{3 r}(x)| = (1 / 2) |B_{3R}(x)|`. -/
theorem toReal_volume_ball_three_mul_rScale {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    (R : ℝ) :
    (volume (ball x (3 * rScale n R))).toReal = (1 / 2) * (volume (ball x (3 * R))).toReal := by
  rw [volume_ball_three_mul_rScale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]

/-- Under `HasUniformExteriorDensity Ω cBar`, the relative exterior measure in the dyadic annulus
`B_{3R}(x) \ B_{3R / 2^(1/n)}(x)` converges as `R → +∞` to a limit `L' ≥ cBar / 2`. -/
theorem tendsto_annular_exterior_density {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {cBar : ℝ} (hΩ : HasUniformExteriorDensity Ω cBar)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ∃ L' : ℝ,
      Tendsto (fun R ↦
        (volume ((ball x (3 * R) \ ball x (3 * rScale n R)) ∩ Ωᶜ)).toReal /
          (volume (ball x (3 * R))).toReal) atTop (nhds L') ∧
      cBar / 2 ≤ L' := by
  rcases hΩ with ⟨_, hall⟩
  rcases hall x hx with ⟨L, hL, hcL⟩
  refine ⟨L / 2, ?_, by linarith⟩
  have hpow_pos : 0 < (2 : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hc_pos : 0 < 3 / (2 : ℝ) ^ (1 / (n : ℝ)) := div_pos (by norm_num) hpow_pos
  have ht1 : Tendsto (fun R : ℝ ↦ exteriorBallRatio Ω x (3 * R)) atTop (nhds L) :=
    hL.comp (tendsto_id.const_mul_atTop (by norm_num))
  have ht2 : Tendsto (fun R : ℝ ↦ (1 / 2 : ℝ) * exteriorBallRatio Ω x (3 * rScale n R))
      atTop (nhds ((1 / 2) * L)) := by
    refine tendsto_const_nhds.mul (hL.comp ?_)
    have heq : (fun R : ℝ ↦ 3 * rScale n R) =
        fun R : ℝ ↦ (3 / (2 : ℝ) ^ (1 / (n : ℝ))) * R := by
      ext R
      rw [rScale_apply]
      ring
    rw [heq]
    exact tendsto_id.const_mul_atTop hc_pos
  have hsub : Tendsto
      (fun R : ℝ ↦ exteriorBallRatio Ω x (3 * R) -
        (1 / 2) * exteriorBallRatio Ω x (3 * rScale n R))
      atTop (nhds (L / 2)) := by
    have h := ht1.sub ht2
    ring_nf at h ⊢
    exact h
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hlt : 3 * rScale n R < 3 * R := three_mul_rScale_lt hR
  have hsub_ball : ball x (3 * rScale n R) ⊆ ball x (3 * R) := ball_subset_ball hlt.le
  have hdecomp := measure_inter_add_sdiff (μ := volume) (ball x (3 * R) ∩ Ωᶜ)
    (isOpen_ball (x := x) (ε := 3 * rScale n R)).measurableSet
  have hinter : (ball x (3 * R) ∩ Ωᶜ) ∩ ball x (3 * rScale n R) =
      ball x (3 * rScale n R) ∩ Ωᶜ := by
    ext y
    simp only [mem_inter_iff]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hsub_ball h1, h2⟩, h1⟩⟩
  have hsdiff : (ball x (3 * R) ∩ Ωᶜ) \ ball x (3 * rScale n R) =
      (ball x (3 * R) \ ball x (3 * rScale n R)) ∩ Ωᶜ := by
    ext y
    simp only [Set.mem_sdiff, mem_inter_iff]
    tauto
  rw [hinter, hsdiff] at hdecomp
  have hfin1 : volume (ball x (3 * rScale n R) ∩ Ωᶜ) ≠ ⊤ :=
    ((measure_mono (inter_subset_left.trans hsub_ball)).trans_lt measure_ball_lt_top).ne
  have hfin2 : volume ((ball x (3 * R) \ ball x (3 * rScale n R)) ∩ Ωᶜ) ≠ ⊤ :=
    ((measure_mono (inter_subset_left.trans Set.sdiff_subset)).trans_lt measure_ball_lt_top).ne
  have htoReal : (volume (ball x (3 * R) ∩ Ωᶜ)).toReal =
      (volume (ball x (3 * rScale n R) ∩ Ωᶜ)).toReal +
        (volume ((ball x (3 * R) \ ball x (3 * rScale n R)) ∩ Ωᶜ)).toReal := by
    rw [← hdecomp, ENNReal.toReal_add hfin1 hfin2]
  have hvol_pos : 0 < (volume (ball x (3 * R))).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x (by positivity)).ne' measure_ball_lt_top.ne
  have hr_vol : (volume (ball x (3 * rScale n R))).toReal =
      (1 / 2) * (volume (ball x (3 * R))).toReal :=
    toReal_volume_ball_three_mul_rScale x R
  rw [exteriorBallRatio_apply, exteriorBallRatio_apply, htoReal]
  have hhalf : (1 / 2 : ℝ) *
      ((volume (ball x (3 * rScale n R) ∩ Ωᶜ)).toReal /
        (volume (ball x (3 * rScale n R))).toReal) =
      (volume (ball x (3 * rScale n R) ∩ Ωᶜ)).toReal / (volume (ball x (3 * R))).toReal := by
    rw [hr_vol]
    field_simp [hvol_pos.ne']
  rw [hhalf, add_div, add_sub_cancel_left]

/-- Quantitative annular exterior measure lower bound: for any `x ∈ Ω` under
`HasUniformExteriorDensity Ω cBar`, there exists `R₀ > 0` such that for all `R ≥ R₀`, the
exterior proportion in `B_{3R}(x) \ B_{3R / 2^(1/n)}(x)` is at least `cBar / 4`. -/
theorem exists_annular_exterior_density_radius {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {cBar : ℝ} (hΩ : HasUniformExteriorDensity Ω cBar)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ∃ R₀ > 0, ∀ R ≥ R₀,
      cBar / 4 ≤
        (volume ((ball x (3 * R) \ ball x (3 * rScale n R)) ∩ Ωᶜ)).toReal /
          (volume (ball x (3 * R))).toReal := by
  have hcBar : 0 < cBar := hΩ.1
  rcases tendsto_annular_exterior_density hΩ hx with ⟨L', hL', hcL'⟩
  have hlt : cBar / 4 < L' := by linarith
  have hev : ∀ᶠ R in atTop,
      cBar / 4 <
        (volume ((ball x (3 * R) \ ball x (3 * rScale n R)) ∩ Ωᶜ)).toReal /
          (volume (ball x (3 * R))).toReal :=
    (tendsto_order.mp hL').1 (cBar / 4) hlt
  rcases eventually_atTop.mp hev with ⟨R₁, hR₁⟩
  refine ⟨max R₁ 1, by positivity, fun R hR ↦ ?_⟩
  exact (hR₁ R ((le_max_left R₁ 1).trans hR)).le

/-! ### 3. Concrete Domains: Half-Spaces, Double-Slabs, and Slab-Complement Counterexample -/

/-- Any affine hyperplane `{y ∈ ℝ^n | ⟪y, ν⟫ = c}` (`ν ≠ 0`) has Lebesgue measure zero. -/
theorem volume_hyperplane_eq_zero {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ν ≠ 0) (c : ℝ) :
    volume {y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ = c} = 0 := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (innerSL ℝ ν).toLinearMap
  have hH_set : (H : Set (EuclideanSpace ℝ (Fin n))) = {z | ⟪z, ν⟫ = 0} := by
    ext z
    simp [H, real_inner_comm]
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hmem : ν ∈ H := htop ▸ Submodule.mem_top
    have h0 : ⟪ν, ν⟫ = 0 := by simpa [H] using hmem
    exact hν (inner_self_eq_zero.mp h0)
  have hzero : volume {z : EuclideanSpace ℝ (Fin n) | ⟪z, ν⟫ = 0} = 0 := by
    rw [← hH_set]
    exact Measure.addHaar_submodule volume H hH_ne_top
  let y₀ : EuclideanSpace ℝ (Fin n) := (c / ‖ν‖ ^ 2) • ν
  have hnorm_ne : ‖ν‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hν)
  have hy₀ : ⟪y₀, ν⟫ = c := by
    rw [inner_smul_left, real_inner_self_eq_norm_sq]
    simp [hnorm_ne]
  have hpre : {y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ = c} =
      (fun y ↦ -y₀ + y) ⁻¹' {z | ⟪z, ν⟫ = 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_preimage, inner_add_left, inner_neg_left, hy₀]
    constructor <;> intro h <;> linarith
  rw [hpre, measure_preimage_add volume (-y₀), hzero]

private theorem volume_unitBall_inter_pos_inner {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {z | 0 < ⟪z, ν⟫})).toReal =
      (1 / 2) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
  let P : Set (EuclideanSpace ℝ (Fin n)) := B₁ ∩ {z | 0 < ⟪z, ν⟫}
  let N : Set (EuclideanSpace ℝ (Fin n)) := B₁ ∩ {z | ⟪z, ν⟫ < 0}
  let Z : Set (EuclideanSpace ℝ (Fin n)) := B₁ ∩ {z | ⟪z, ν⟫ = 0}
  have hcont_inner : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, ν⟫) :=
    continuous_id.inner continuous_const
  have hP_meas : MeasurableSet P :=
    isOpen_ball.measurableSet.inter (isOpen_lt continuous_const hcont_inner).measurableSet
  have hZ_meas : MeasurableSet Z :=
    isOpen_ball.measurableSet.inter (isClosed_eq hcont_inner continuous_const).measurableSet
  have hneg_pre : (⇑(LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n)))) ⁻¹' P = N := by
    ext z
    simp only [P, N, B₁, LinearIsometryEquiv.coe_neg, mem_preimage, mem_inter_iff,
      mem_ball_zero_iff, norm_neg, Set.mem_ofPred_eq, inner_neg_left, Left.neg_pos_iff]
  have hNP : volume N = volume P := by
    rw [← hneg_pre]
    exact ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).measurePreserving
      ).measure_preimage hP_meas.nullMeasurableSet
  have hZ0 : volume Z = 0 :=
    measure_mono_null inter_subset_right (volume_hyperplane_eq_zero hν 0)
  have hsdiff : B₁ \ P = N ∪ Z := by
    ext z
    simp only [B₁, P, N, Z, Set.mem_sdiff, mem_inter_iff, Set.mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨hz, hnot⟩
      have hle : ⟪z, ν⟫ ≤ 0 := not_lt.mp fun hpos ↦ hnot ⟨hz, hpos⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hz, hlt⟩
      · exact Or.inr ⟨hz, heq⟩
    · rintro (⟨hz, hlt⟩ | ⟨hz, heq⟩)
      · exact ⟨hz, fun ⟨_, hpos⟩ ↦ lt_asymm hlt hpos⟩
      · exact ⟨hz, fun ⟨_, hpos⟩ ↦ by linarith⟩
  have hdisj : Disjoint N Z := by
    rw [disjoint_iff_inter_eq_empty]
    ext z
    simp only [N, Z, mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hlt⟩, ⟨_, heq⟩⟩
    exact ne_of_lt hlt heq
  have hpart := measure_inter_add_sdiff (μ := volume) B₁ hP_meas
  have hinter : B₁ ∩ P = P := inter_eq_right.mpr inter_subset_left
  rw [hinter, hsdiff, measure_union hdisj hZ_meas, hNP, hZ0, add_zero] at hpart
  have hP_fin : volume P ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have htoReal : (volume B₁).toReal = (volume P).toReal + (volume P).toReal := by
    rw [← hpart, ENNReal.toReal_add hP_fin hP_fin]
  linarith

private theorem exteriorBallRatio_halfSpace_eq {n : ℕ}
    (ν : EuclideanSpace ℝ (Fin n)) (M : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) :
    exteriorBallRatio {y | ⟪y, ν⟫ < M} x R =
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        {z | (M - ⟪x, ν⟫) / R ≤ ⟪z, ν⟫})).toReal /
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
  let S : Set (EuclideanSpace ℝ (Fin n)) := B₁ ∩ {z | (M - ⟪x, ν⟫) / R ≤ ⟪z, ν⟫}
  have hset : ball x R ∩ ({y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ < M})ᶜ =
      (fun y ↦ -x + y) ⁻¹' (R • S) := by
    ext y
    simp only [mem_inter_iff, mem_ball, dist_eq_norm, mem_compl_iff, Set.mem_ofPred_eq, not_lt,
      mem_preimage]
    constructor
    · rintro ⟨hy_ball, hy_ge⟩
      refine ⟨R⁻¹ • (-x + y), ⟨?_, ?_⟩, ?_⟩
      · simp only [B₁, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
        have hsub : -x + y = y - x := by abel
        rw [hsub, inv_mul_lt_iff₀ hR, mul_one]
        exact hy_ball
      · simp only [Set.mem_ofPred_eq, inner_smul_left, inner_add_left, inner_neg_left,
          RCLike.conj_to_real]
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hR.le)
      · dsimp only
        rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    · rintro ⟨z, ⟨hz_ball, hz_ge⟩, hz_eq⟩
      simp only [B₁, mem_ball_zero_iff] at hz_ball
      simp only [Set.mem_ofPred_eq] at hz_ge
      have hy_eq : y = x + R • z := by
        calc y = x + (-x + y) := by abel
          _ = x + R • z := by rw [← hz_eq]
      constructor
      · rw [hy_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
        nlinarith
      · rw [hy_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        have hmul := mul_le_mul_of_nonneg_left hz_ge hR.le
        rw [mul_div_cancel₀ _ hR.ne'] at hmul
        linarith
  rw [exteriorBallRatio_apply, hset, measure_preimage_add volume (-x),
    Measure.addHaar_smul_of_nonneg volume hR.le, Measure.addHaar_ball_of_pos volume x hR,
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hpow_pos : 0 < R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := pow_pos hR _
  have hofReal_pos :
      0 < (ENNReal.ofReal (R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))).toReal := by
    rw [ENNReal.toReal_ofReal hpow_pos.le]
    exact hpow_pos
  exact mul_div_mul_left _ _ hofReal_pos.ne'

/-- For any open half-space `{y ∈ ℝ^n | ⟪y, ν⟫ < M}` (`ν ≠ 0`) and any center `x ∈ ℝ^n`,
the exterior ball-measure ratio `|B_R(x) ∩ Ωᶜ| / |B_R(x)|` converges to `1 / 2` as `R → +∞`. -/
theorem tendsto_exteriorBallRatio_halfSpace {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (exteriorBallRatio {y | ⟪y, ν⟫ < M} x) atTop (nhds (1 / 2)) := by
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
  let P : Set (EuclideanSpace ℝ (Fin n)) := B₁ ∩ {z | 0 < ⟪z, ν⟫}
  let t : ℝ → ℝ := fun R ↦ (M - ⟪x, ν⟫) / R
  let S : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun R ↦ B₁ ∩ {z | t R ≤ ⟪z, ν⟫}
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun R ↦ (S R).indicator 1
  let f : EuclideanSpace ℝ (Fin n) → ℝ := P.indicator 1
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := B₁.indicator 1
  have hcont_inner : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, ν⟫) :=
    continuous_id.inner continuous_const
  have hS_meas : ∀ R : ℝ, MeasurableSet (S R) := fun R ↦
    isOpen_ball.measurableSet.inter (isClosed_le continuous_const hcont_inner).measurableSet
  have hP_meas : MeasurableSet P :=
    isOpen_ball.measurableSet.inter (isOpen_lt continuous_const hcont_inner).measurableSet
  have ht0 : Tendsto t atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hae_ne : ∀ᵐ z ∂volume, ⟪z, ν⟫ ≠ 0 := by
    rw [ae_iff]
    simpa [not_ne_iff] using volume_hyperplane_eq_zero hν 0
  have hint_tendsto : Tendsto (fun R ↦ ∫ z, F R z ∂volume) atTop (nhds (∫ z, f z ∂volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun R ↦
        (measurable_const.indicator (hS_meas R)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun z ↦ ?_
      by_cases hzS : z ∈ S R
      · have hzB : z ∈ B₁ := hzS.1
        simp [F, bound, hzS, hzB]
      · by_cases hzB : z ∈ B₁ <;> simp [F, bound, hzS, hzB]
    · rw [integrable_indicator_iff isOpen_ball.measurableSet]
      exact integrableOn_const measure_ball_lt_top.ne
    · filter_upwards [hae_ne] with z hz_ne
      by_cases hzB : z ∈ B₁
      · rcases lt_or_gt_of_ne hz_ne with hlt | hgt
        · have hnotP : z ∉ P := fun h ↦ (lt_asymm hlt h.2).elim
          have hev : (fun _ : ℝ ↦ f z) =ᶠ[atTop] fun R ↦ F R z := by
            filter_upwards [(tendsto_order.mp ht0).1 ⟪z, ν⟫ hlt] with R hR
            have hnotS : z ∉ S R := fun h ↦ (not_le_of_gt hR h.2).elim
            simp [F, f, hnotS, hnotP]
          exact tendsto_const_nhds.congr' hev
        · have hzP : z ∈ P := ⟨hzB, hgt⟩
          have hev : (fun _ : ℝ ↦ f z) =ᶠ[atTop] fun R ↦ F R z := by
            filter_upwards [(tendsto_order.mp ht0).2 ⟪z, ν⟫ hgt] with R hR
            have hzS : z ∈ S R := ⟨hzB, hR.le⟩
            simp [F, f, hzS, hzP]
          exact tendsto_const_nhds.congr' hev
      · have hnotP : z ∉ P := fun h ↦ hzB h.1
        have hev : (fun _ : ℝ ↦ f z) =ᶠ[atTop] fun R ↦ F R z := by
          refine Filter.Eventually.of_forall fun R ↦ ?_
          have hnotS : z ∉ S R := fun h ↦ hzB h.1
          simp [F, f, hnotS, hnotP]
        exact tendsto_const_nhds.congr' hev
  have hB1_pos : 0 < (volume B₁).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
      measure_ball_lt_top.ne
  have hdiv :
      Tendsto (fun R ↦ (∫ z, F R z ∂volume) / (volume B₁).toReal) atTop (nhds (1 / 2)) := by
    have h := hint_tendsto.div_const (volume B₁).toReal
    rw [integral_indicator_one hP_meas, measureReal_def,
      volume_unitBall_inter_pos_inner hν, mul_div_cancel_right₀ _ hB1_pos.ne'] at h
    exact h
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [exteriorBallRatio_halfSpace_eq ν M x hR, integral_indicator_one (hS_meas R),
    measureReal_def]

/-- Symmetric form of `tendsto_exteriorBallRatio_halfSpace` for `{y ∈ ℝ^n | M < ⟪y, ν⟫}`. -/
theorem tendsto_exteriorBallRatio_halfSpace_gt {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (exteriorBallRatio {y | M < ⟪y, ν⟫} x) atTop (nhds (1 / 2)) := by
  have heq : {y : EuclideanSpace ℝ (Fin n) | M < ⟪y, ν⟫} = {y | ⟪y, -ν⟫ < -M} := by
    ext y
    simp only [Set.mem_ofPred_eq, inner_neg_right, neg_lt_neg_iff]
  rw [heq]
  exact tendsto_exteriorBallRatio_halfSpace (neg_ne_zero.mpr hν) (-M) x

/-- Every open half-space `{y ∈ ℝ^n | ⟪y, ν⟫ < M}` (`ν ≠ 0`) satisfies uniform exterior
ball-measure density with constant `1 / 2`. -/
theorem hasUniformExteriorDensity_halfSpace {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) (M : ℝ) :
    HasUniformExteriorDensity {y | ⟪y, ν⟫ < M} (1 / 2) :=
  ⟨by norm_num, fun x _ ↦ ⟨1 / 2, tendsto_exteriorBallRatio_halfSpace hν M x, le_rfl⟩⟩

/-- Every open upper half-space `{y ∈ ℝ^n | M < ⟪y, ν⟫}` (`ν ≠ 0`) satisfies uniform exterior
ball-measure density with constant `1 / 2`. -/
theorem hasUniformExteriorDensity_halfSpace_gt {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) (M : ℝ) :
    HasUniformExteriorDensity {y | M < ⟪y, ν⟫} (1 / 2) :=
  ⟨by norm_num, fun x _ ↦ ⟨1 / 2, tendsto_exteriorBallRatio_halfSpace_gt hν M x, le_rfl⟩⟩

/-- The canonical upper half-space `ℝ^n_+ = {x ∈ ℝ^n | 0 < x_n}` satisfies uniform exterior
ball-measure density with constant `1 / 2`. -/
theorem hasUniformExteriorDensity_upperHalfSpace (n : ℕ) [NeZero n] :
    HasUniformExteriorDensity (upperHalfSpace n) (1 / 2) := by
  have heq : upperHalfSpace n = {y : EuclideanSpace ℝ (Fin n) | 0 < ⟪y, basisLast n⟫} := by
    ext y
    simp
  rw [heq]
  exact hasUniformExteriorDensity_halfSpace_gt (basisLast_ne_zero n) 0

/-- Every horizontal half-space `{x ∈ ℝ^n | x_n < M}` satisfies uniform exterior ball-measure
density with constant `1 / 2`. -/
theorem hasUniformExteriorDensity_lastCoord_lt {n : ℕ} [NeZero n] (M : ℝ) :
    HasUniformExteriorDensity {x : EuclideanSpace ℝ (Fin n) | lastCoord x < M} (1 / 2) := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | lastCoord x < M} =
      {x : EuclideanSpace ℝ (Fin n) | ⟪x, basisLast n⟫ < M} := by
    ext x
    simp
  rw [heq]
  exact hasUniformExteriorDensity_halfSpace (basisLast_ne_zero n) M

/-- For a closed half-space `{y ∈ ℝ^n | ⟪y, ν⟫ ≤ M}` (`ν ≠ 0`), the exterior ball-measure ratio
also tends to `1 / 2` because the boundary hyperplane `{⟪y, ν⟫ = M}` is null. -/
theorem tendsto_exteriorBallRatio_closedHalfSpace {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (exteriorBallRatio {y | ⟪y, ν⟫ ≤ M} x) atTop (nhds (1 / 2)) := by
  refine (tendsto_exteriorBallRatio_halfSpace hν M x).congr fun R ↦ ?_
  simp only [exteriorBallRatio_apply]
  congr 2
  have hsub : ball x R ∩ ({y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ ≤ M})ᶜ ⊆
      ball x R ∩ ({y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ < M})ᶜ := by
    intro y ⟨hy1, hy2⟩
    refine ⟨hy1, ?_⟩
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy2
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact hy2.le
  have hnull : volume ((ball x R ∩ ({y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ < M})ᶜ) \
      (ball x R ∩ ({y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ ≤ M})ᶜ)) = 0 :=
    measure_mono_null (fun y ⟨⟨hyB, hy1⟩, hy2⟩ ↦ by
      simp only [mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hy1
      simp only [mem_inter_iff, mem_compl_iff, Set.mem_ofPred_eq, not_le, not_and] at hy2
      exact le_antisymm (not_lt.mp (hy2 hyB)) hy1) (volume_hyperplane_eq_zero hν M)
  have hmeas : MeasurableSet (ball x R ∩ ({y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ ≤ M})ᶜ) :=
    isOpen_ball.measurableSet.inter
      (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet.compl
  have hpart := measure_inter_add_sdiff (μ := volume)
    (ball x R ∩ ({y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ < M})ᶜ) hmeas
  rw [inter_eq_right.mpr hsub, hnull, add_zero] at hpart
  exact hpart.symm

/-- For any bounded-thickness slab `S = {y ∈ ℝ^n | |⟪y, ν⟫| ≤ M}` (`ν ≠ 0`), the relative ball
measure `|B_R(x) ∩ S| / |B_R(x)|` converges to `0` as `R → +∞`. -/
theorem tendsto_slab_ball_ratio {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun R ↦
      (volume (ball x R ∩ {y | |⟪y, ν⟫| ≤ M})).toReal / (volume (ball x R)).toReal)
      atTop (nhds 0) := by
  by_cases hM : M < 0
  · have hempty : ∀ R : ℝ,
        (volume (ball x R ∩ {y | |⟪y, ν⟫| ≤ M})).toReal / (volume (ball x R)).toReal = 0 := by
      intro R
      have hs : {y : EuclideanSpace ℝ (Fin n) | |⟪y, ν⟫| ≤ M} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        linarith [abs_nonneg ⟪y, ν⟫]
      simp [hs]
    simp [hempty]
  · push Not at hM
    let S : Set (EuclideanSpace ℝ (Fin n)) := {y | |⟪y, ν⟫| ≤ M}
    let A₁ : Set (EuclideanSpace ℝ (Fin n)) := ({y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ ≤ M})ᶜ
    let A₂ : Set (EuclideanSpace ℝ (Fin n)) := ({y : EuclideanSpace ℝ (Fin n) | ⟪y, -ν⟫ ≤ M})ᶜ
    have hSc : Sᶜ = A₁ ∪ A₂ := by
      ext y
      simp only [S, A₁, A₂, mem_compl_iff, Set.mem_ofPred_eq, abs_le, inner_neg_right,
        mem_union, not_and_or, not_le]
      constructor
      · rintro (h1 | h2)
        · exact Or.inr (by linarith)
        · exact Or.inl h2
      · rintro (h1 | h2)
        · exact Or.inr h1
        · exact Or.inl (by linarith)
    have hdisj : Disjoint A₁ A₂ := by
      rw [disjoint_iff_inter_eq_empty]
      ext y
      simp only [A₁, A₂, mem_inter_iff, mem_compl_iff, Set.mem_ofPred_eq, inner_neg_right,
        not_le, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      linarith
    have hA2_meas : MeasurableSet A₂ :=
      (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet.compl
    have hS_meas : MeasurableSet S :=
      (isClosed_le (continuous_id.inner continuous_const).abs continuous_const).measurableSet
    have ht1 := tendsto_exteriorBallRatio_closedHalfSpace hν M x
    have ht2 := tendsto_exteriorBallRatio_closedHalfSpace (neg_ne_zero.mpr hν) M x
    have hsum : Tendsto (fun R ↦ 1 - (exteriorBallRatio {y | ⟪y, ν⟫ ≤ M} x R +
        exteriorBallRatio {y | ⟪y, -ν⟫ ≤ M} x R)) atTop (nhds 0) := by
      have h0 : (1 : ℝ) - (1 / 2 + 1 / 2) = 0 := by norm_num
      rw [← h0]
      exact (tendsto_const_nhds (x := (1 : ℝ))).sub (ht1.add ht2)
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hvol_pos : 0 < (volume (ball x R)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume x hR).ne' measure_ball_lt_top.ne
    have hpart_ball := measure_inter_add_sdiff (μ := volume) (ball x R) hS_meas
    have hsdiff_ball : ball x R \ S = ball x R ∩ Sᶜ := rfl
    rw [hsdiff_ball] at hpart_ball
    have hSc_union : ball x R ∩ Sᶜ = (ball x R ∩ A₁) ∪ (ball x R ∩ A₂) := by
      rw [hSc, inter_union_distrib_left]
    have hdisj_ball : Disjoint (ball x R ∩ A₁) (ball x R ∩ A₂) :=
      hdisj.mono inter_subset_right inter_subset_right
    have hSc_vol : volume (ball x R ∩ Sᶜ) =
        volume (ball x R ∩ A₁) + volume (ball x R ∩ A₂) := by
      rw [hSc_union, measure_union hdisj_ball (isOpen_ball.measurableSet.inter hA2_meas)]
    have hfinS : volume (ball x R ∩ S) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hfinSc : volume (ball x R ∩ Sᶜ) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hfinA1 : volume (ball x R ∩ A₁) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hfinA2 : volume (ball x R ∩ A₂) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    have htoReal_ball : (volume (ball x R)).toReal =
        (volume (ball x R ∩ S)).toReal + (volume (ball x R ∩ Sᶜ)).toReal := by
      rw [← hpart_ball, ENNReal.toReal_add hfinS hfinSc]
    have htoReal_Sc : (volume (ball x R ∩ Sᶜ)).toReal =
        (volume (ball x R ∩ A₁)).toReal + (volume (ball x R ∩ A₂)).toReal := by
      rw [hSc_vol, ENNReal.toReal_add hfinA1 hfinA2]
    rw [exteriorBallRatio_apply, exteriorBallRatio_apply]
    change 1 - ((volume (ball x R ∩ A₁)).toReal / (volume (ball x R)).toReal +
        (volume (ball x R ∩ A₂)).toReal / (volume (ball x R)).toReal) =
      (volume (ball x R ∩ S)).toReal / (volume (ball x R)).toReal
    rw [← add_div, ← htoReal_Sc]
    field_simp [hvol_pos.ne']
    linarith

/-- Any domain `Ω` contained in a bounded-thickness slab `{y ∈ ℝ^n | |⟪y, ν⟫| ≤ M}` (`ν ≠ 0`)
has asymptotic exterior ball-measure ratio `1` around every center `x ∈ ℝ^n`. -/
theorem tendsto_exteriorBallRatio_of_subset_slab {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) {M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hsub : Ω ⊆ {y | |⟪y, ν⟫| ≤ M})
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (exteriorBallRatio Ω x) atTop (nhds 1) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {y | |⟪y, ν⟫| ≤ M}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_id.inner continuous_const).abs continuous_const).measurableSet
  have hSc_tendsto : Tendsto (exteriorBallRatio S x) atTop (nhds 1) := by
    have h0 := tendsto_slab_ball_ratio hν M x
    have h1 : Tendsto (fun R ↦ 1 - (volume (ball x R ∩ S)).toReal / (volume (ball x R)).toReal)
        atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hvol_pos : 0 < (volume (ball x R)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume x hR).ne' measure_ball_lt_top.ne
    have hpart := measure_inter_add_sdiff (μ := volume) (ball x R) hS_meas
    have hsdiff : ball x R \ S = ball x R ∩ Sᶜ := rfl
    rw [hsdiff] at hpart
    have hfin1 : volume (ball x R ∩ S) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hfin2 : volume (ball x R ∩ Sᶜ) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    have htoReal : (volume (ball x R)).toReal =
        (volume (ball x R ∩ S)).toReal + (volume (ball x R ∩ Sᶜ)).toReal := by
      rw [← hpart, ENNReal.toReal_add hfin1 hfin2]
    rw [exteriorBallRatio_apply]
    field_simp [hvol_pos.ne']
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hSc_tendsto tendsto_const_nhds ?_ ?_
  · refine Filter.Eventually.of_forall fun R ↦ ?_
    rw [exteriorBallRatio_apply, exteriorBallRatio_apply]
    refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
    have hfin : volume (ball x R ∩ Ωᶜ) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    exact ENNReal.toReal_mono hfin
      (measure_mono (inter_subset_inter_right _ (compl_subset_compl.mpr hsub)))
  · exact Filter.Eventually.of_forall fun R ↦ exteriorBallRatio_le_one Ω x R

/-- For any bounded-thickness double-slab `Ω = {y ∈ ℝ^n | a < |⟪y, ν⟫| < M}` (`ν ≠ 0`),
the exterior ball-measure ratio converges to `1` as `R → +∞`. -/
theorem tendsto_exteriorBallRatio_doubleSlab {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) (a M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (exteriorBallRatio {y | a < |⟪y, ν⟫| ∧ |⟪y, ν⟫| < M} x) atTop (nhds 1) :=
  tendsto_exteriorBallRatio_of_subset_slab (Ω := {y | a < |⟪y, ν⟫| ∧ |⟪y, ν⟫| < M}) hν
    (fun _ hy ↦ show |⟪_, ν⟫| ≤ M from hy.2.le) x

/-- Every bounded-thickness double-slab `{y ∈ ℝ^n | a < |⟪y, ν⟫| < M}` (`ν ≠ 0`) satisfies
uniform exterior ball-measure density with constant `1`. -/
theorem hasUniformExteriorDensity_doubleSlab {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) (a M : ℝ) :
    HasUniformExteriorDensity {y | a < |⟪y, ν⟫| ∧ |⟪y, ν⟫| < M} 1 :=
  ⟨one_pos, fun x _ ↦ ⟨1, tendsto_exteriorBallRatio_doubleSlab hν a M x, le_rfl⟩⟩

/-- For the horizontal double-slab `{y ∈ ℝ^n | a < |y_n| < M}`, the exterior ball-measure ratio
converges to `1` as `R → +∞`. -/
theorem tendsto_exteriorBallRatio_lastCoord_doubleSlab {n : ℕ} [NeZero n]
    (a M : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto
      (exteriorBallRatio
        {y : EuclideanSpace ℝ (Fin n) | a < |lastCoord y| ∧ |lastCoord y| < M} x)
      atTop (nhds 1) := by
  have heq : {y : EuclideanSpace ℝ (Fin n) | a < |lastCoord y| ∧ |lastCoord y| < M} =
      {y : EuclideanSpace ℝ (Fin n) | a < |⟪y, basisLast n⟫| ∧ |⟪y, basisLast n⟫| < M} := by
    ext y
    simp
  rw [heq]
  exact tendsto_exteriorBallRatio_doubleSlab (basisLast_ne_zero n) a M x

/-- Every horizontal double-slab `{y ∈ ℝ^n | a < |y_n| < M}` satisfies uniform exterior
ball-measure density with constant `1`, and is open and nonempty when `0 ≤ a < M`. -/
theorem hasUniformExteriorDensity_lastCoord_doubleSlab {n : ℕ} [NeZero n] (a M : ℝ) :
    HasUniformExteriorDensity
      {y : EuclideanSpace ℝ (Fin n) | a < |lastCoord y| ∧ |lastCoord y| < M} 1 :=
  ⟨one_pos, fun x _ ↦ ⟨1, tendsto_exteriorBallRatio_lastCoord_doubleSlab a M x, le_rfl⟩⟩

/-- Openness and nonemptiness of the double-slab `{y ∈ ℝ^n | a < |⟪y, ν⟫| < M}` for `ν ≠ 0` and
`0 ≤ a < M`. -/
theorem isOpen_and_nonempty_doubleSlab {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) {a M : ℝ} (ha : 0 ≤ a) (haM : a < M) :
    IsOpen {y : EuclideanSpace ℝ (Fin n) | a < |⟪y, ν⟫| ∧ |⟪y, ν⟫| < M} ∧
      ({y : EuclideanSpace ℝ (Fin n) | a < |⟪y, ν⟫| ∧ |⟪y, ν⟫| < M}).Nonempty := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ |⟪y, ν⟫|) :=
    (continuous_id.inner continuous_const).abs
  refine ⟨(isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const), ?_⟩
  have hc_pos : 0 < (a + M) / 2 := by linarith
  have hnorm_ne : ‖ν‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hν)
  refine ⟨(((a + M) / 2) / ‖ν‖ ^ 2) • ν, ?_⟩
  have hinner : ⟪(((a + M) / 2) / ‖ν‖ ^ 2) • ν, ν⟫ = (a + M) / 2 := by
    rw [inner_smul_left, real_inner_self_eq_norm_sq]
    simp [hnorm_ne]
  simp only [Set.mem_ofPred_eq, hinner, abs_of_pos hc_pos]
  constructor <;> linarith

/-- Every single bounded-thickness stripe `{y ∈ ℝ^n | a < ⟪y, ν⟫ < M}` (`ν ≠ 0`) satisfies
uniform exterior ball-measure density with constant `1`. -/
theorem hasUniformExteriorDensity_stripe {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) (a M : ℝ) :
    HasUniformExteriorDensity {y | a < ⟪y, ν⟫ ∧ ⟪y, ν⟫ < M} 1 := by
  refine ⟨one_pos, fun x _ ↦ ⟨1, ?_, le_rfl⟩⟩
  refine tendsto_exteriorBallRatio_of_subset_slab
    (Ω := {y : EuclideanSpace ℝ (Fin n) | a < ⟪y, ν⟫ ∧ ⟪y, ν⟫ < M}) (M := max |a| |M|) hν ?_ x
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  simp only [Set.mem_ofPred_eq, abs_le]
  constructor
  · linarith [hy.1, neg_le_abs a, le_max_left |a| |M|]
  · linarith [hy.2, le_abs_self M, le_max_right |a| |M|]

/-- The complement of `{x ∈ ℝ^n | 1 < x_n ∨ x_n < -1}` is the unit-half-width slab
`{x ∈ ℝ^n | |x_n| ≤ 1}`. -/
theorem compl_slabExterior (n : ℕ) [NeZero n] :
    ({x : EuclideanSpace ℝ (Fin n) | 1 < lastCoord x ∨ lastCoord x < -1})ᶜ =
      {x : EuclideanSpace ℝ (Fin n) | |lastCoord x| ≤ 1} := by
  ext x
  simp only [mem_compl_iff, Set.mem_ofPred_eq, abs_le, not_or, not_lt]
  tauto

/-- For the complement-of-slab domain `Ω = {x ∈ ℝ^n | 1 < x_n ∨ x_n < -1}`, the exterior
ball-measure ratio `|B_R(x) ∩ Ωᶜ| / |B_R(x)|` tends to `0` as `R → +∞` around every `x ∈ ℝ^n`. -/
theorem tendsto_exteriorBallRatio_slabExterior {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto
      (exteriorBallRatio
        {y : EuclideanSpace ℝ (Fin n) | 1 < lastCoord y ∨ lastCoord y < -1} x)
      atTop (nhds 0) := by
  refine (tendsto_slab_ball_ratio (basisLast_ne_zero n) 1 x).congr fun R ↦ ?_
  rw [exteriorBallRatio_apply, compl_slabExterior]
  simp only [inner_basisLast]

/-- The unbounded domain `Ω = {x ∈ ℝ^n | 1 < x_n ∨ x_n < -1}` fails `HasUniformExteriorDensity`
for every constant `cBar`, despite `Ωᶜ` having infinite Lebesgue measure for `n ≥ 2`. -/
theorem not_exists_hasUniformExteriorDensity_slabExterior (n : ℕ) [NeZero n] :
    ¬ ∃ cBar : ℝ,
      HasUniformExteriorDensity
        {x : EuclideanSpace ℝ (Fin n) | 1 < lastCoord x ∨ lastCoord x < -1} cBar := by
  rintro ⟨cBar, hcBar, hall⟩
  let x₀ : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • basisLast n
  have hx₀ : x₀ ∈ {x : EuclideanSpace ℝ (Fin n) | 1 < lastCoord x ∨ lastCoord x < -1} := by
    left
    simp [x₀]
  rcases hall x₀ hx₀ with ⟨L, hL, hcL⟩
  have hL0 : L = 0 := tendsto_nhds_unique hL (tendsto_exteriorBallRatio_slabExterior x₀)
  linarith

end

end Papers.arxiv_2304_07888
