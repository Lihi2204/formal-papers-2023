module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierre-David Letourneau, Dalton Jones, Matthew Morse, M. Harper Langston, "An Efficient Framework
for Global Non-Convex Polynomial Optimization over the Hypercube", arXiv:2308.16731
(arXiv:2308.16731v1), https://arxiv.org/abs/2308.16731. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Definitions for Polynomial Optimization over the Hypercube via Product-Measure Moments

Core mathematical carriers, univariate moment and box-localizing matrices, product-moment
reformulations, Borel product-measure mixtures, and the total-variation metric space of finite
measures for global polynomial optimization over the symmetric unit hypercube `[-1, 1]^D`
(`arXiv:2308.16731v1`, `main.tex`):

1. **Symmetric unit hypercube and polynomial optimization**:
   `hypercube`, `hypercube_eq_Icc`, compactness, convexity, nonemptiness, coordinate bounds,
   monomial dimension count `card_boundedDegreeIndex_fin`, and the optimal polynomial value
   `polyMinValue` with attainment on `hypercube D`.
2. **Truncated univariate moment vectors and 1D moment / localizing matrices**:
   `momentVecExtend`, `momentMatrixOneD`, and `localizingMatrixBoxOneD`, together with symmetry,
   linearity, continuity, and positive-semidefiniteness consequences (nonnegative zeroth moment and
   vanishing of lower moments when the zeroth moment vanishes).
3. **Product-moment reformulation and moment image set (`\mathcal{F}_L`)**:
   `prodMomentSum`, `prodMomentMap`, `IsMomentReformFeasible`, `momentReformObj`, `momentImageSet`,
   `momentImageObj`, Dirac point-evaluation moment witnesses `diracMomentVec` /
   `diracProductMoment`, and normalized single-component moment tuples `scaledSingleProductMoment`.
4. **Unit-interval Borel measures, product-measure mixtures, and the moment map (`\mathcal{S}_L`,
   `\zeta`)**: `IsUnitIntervalMeasure`, `IsProductMeasureMixture`, `measureMixtureSet`,
   `measurePolyObj`, `momentMapζ`, total-variation Lipschitz bound
   `|momentMapζ d μ α - momentMapζ d ν α| ≤ tvDist μ ν`, and agreement of `momentMapζ` and
   `measurePolyObj` with product moments on `[-1, 1]^D`.
5. **Total-variation metric space of finite measures**:
   `TVFiniteMeasure`, `measureMixtureTVSet`, `momentMapζTV`, `lipschitzWith_momentMapζTV`, and
   `continuous_momentMapζTV`.

## Main declarations

- `Papers.«arxiv-2308.16731».hypercube`, `Papers.«arxiv-2308.16731».hypercube_eq_Icc`,
  `Papers.«arxiv-2308.16731».polyDegreeBounded`,
  `Papers.«arxiv-2308.16731».card_boundedDegreeIndex_fin`,
  `Papers.«arxiv-2308.16731».polyMinValue`,
  `Papers.«arxiv-2308.16731».exists_isMinOn_hypercube`,
  `Papers.«arxiv-2308.16731».polyMinValue_le_eval`,
  `Papers.«arxiv-2308.16731».le_polyMinValue_iff`.
- `Papers.«arxiv-2308.16731».momentVecExtend`, `Papers.«arxiv-2308.16731».momentMatrixOneD`,
  `Papers.«arxiv-2308.16731».localizingMatrixBoxOneD`,
  `Papers.«arxiv-2308.16731».moment_zero_nonneg_of_posSemidef_momentMatrixOneD`,
  `Papers.«arxiv-2308.16731».moment_eq_zero_of_moment_zero_eq_zero`.
- `Papers.«arxiv-2308.16731».prodMomentSum`, `Papers.«arxiv-2308.16731».prodMomentMap`,
  `Papers.«arxiv-2308.16731».IsMomentReformFeasible`,
  `Papers.«arxiv-2308.16731».momentReformObj`, `Papers.«arxiv-2308.16731».momentImageSet`,
  `Papers.«arxiv-2308.16731».momentImageObj`, `Papers.«arxiv-2308.16731».diracMomentVec`,
  `Papers.«arxiv-2308.16731».diracProductMoment`, `Papers.«arxiv-2308.16731».productWeight`,
  `Papers.«arxiv-2308.16731».scaledSingleProductMoment`,
  `Papers.«arxiv-2308.16731».momentReformObj_eq_sum_productWeight_mul_scaled`,
  `Papers.«arxiv-2308.16731».momentImageSet_nonempty`.
- `Papers.«arxiv-2308.16731».IsUnitIntervalMeasure`,
  `Papers.«arxiv-2308.16731».IsProductMeasureMixture`,
  `Papers.«arxiv-2308.16731».measureMixtureSet`, `Papers.«arxiv-2308.16731».measurePolyObj`,
  `Papers.«arxiv-2308.16731».momentMapζ`,
  `Papers.«arxiv-2308.16731».momentMapζ_mem_momentImageSet`,
  `Papers.«arxiv-2308.16731».abs_momentMapζ_sub_le_tvDist`,
  `Papers.«arxiv-2308.16731».tendsto_momentMapζ_of_tendsto_tvDist`,
  `Papers.«arxiv-2308.16731».measureMixtureSet_nonempty`,
  `Papers.«arxiv-2308.16731».polyMinValue_le_measurePolyObj`.
- `Papers.«arxiv-2308.16731».TVFiniteMeasure`,
  `Papers.«arxiv-2308.16731».instIsFiniteMeasureTVFiniteMeasure`,
  `Papers.«arxiv-2308.16731».instMetricSpaceTVFiniteMeasure`,
  `Papers.«arxiv-2308.16731».measureMixtureTVSet`, `Papers.«arxiv-2308.16731».momentMapζTV`,
  `Papers.«arxiv-2308.16731».lipschitzWith_momentMapζTV`,
  `Papers.«arxiv-2308.16731».continuous_momentMapζTV`.

## Source correspondence

- `\label{eq:problemcontinuous}`, `\label{eq:P_Dd}` (`arXiv:2308.16731v1`):
  `hypercube`, `hypercube_eq_Icc`, `polyDegreeBounded`, `card_boundedDegreeIndex_fin`,
  `polyMinValue`, `exists_isMinOn_hypercube`, `polyMinValue_le_eval`, `le_polyMinValue_iff`.
- `\label{sec:notation}`, `\label{eq:reformulationcontinuous}`, `\label{thm:globalmin}`:
  `momentVecExtend`, `momentMatrixOneD`, `localizingMatrixBoxOneD`,
  `moment_zero_nonneg_of_posSemidef_momentMatrixOneD`, `moment_eq_zero_of_moment_zero_eq_zero`,
  `prodMomentSum`, `prodMomentMap`, `IsMomentReformFeasible`, `momentReformObj`, `diracMomentVec`,
  `diracProductMoment`, `productWeight`, `scaledSingleProductMoment`,
  `momentReformObj_eq_sum_productWeight_mul_scaled`.
- `\label{prop:eqsets}`, `\label{eq:problemmoments}`, `\label{eq:problemmeasure}`,
  `\label{eq:invfunc}`:
  `momentImageSet`, `momentImageObj`, `IsUnitIntervalMeasure`, `IsProductMeasureMixture`,
  `measureMixtureSet`, `measurePolyObj`, `momentMapζ`, `momentMapζ_mem_momentImageSet`,
  `abs_momentMapζ_sub_le_tvDist`, `tendsto_momentMapζ_of_tendsto_tvDist`,
  `polyMinValue_le_measurePolyObj`, `TVFiniteMeasure`, `measureMixtureTVSet`, `momentMapζTV`,
  `lipschitzWith_momentMapζTV`, `continuous_momentMapζTV`.
-/

public section

open MeasureTheory MvPolynomial Set Optimization Optimization.SumOfSquares
open scoped BigOperators Matrix ENNReal NNReal Polynomial

namespace Papers.arxiv_2308_16731

/-! ### 1. Symmetric unit hypercube and polynomial optimization -/

section Hypercube

/-- The symmetric unit hypercube `[-1, 1]^D` in `Fin D → ℝ`. -/
def hypercube (D : ℕ) : Set (Fin D → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1

theorem hypercube_def (D : ℕ) : hypercube D = Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1 := by rfl

@[simp, grind =]
theorem mem_hypercube_iff {D : ℕ} {x : Fin D → ℝ} :
    x ∈ hypercube D ↔ ∀ i : Fin D, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [hypercube_def, Set.mem_univ_pi]

/-- Identification of `hypercube D` with the order interval `Set.Icc (-1) 1` in `Fin D → ℝ`. -/
theorem hypercube_eq_Icc (D : ℕ) : hypercube D = Set.Icc (-1 : Fin D → ℝ) 1 := by
  ext x
  simp [Set.mem_Icc, Pi.le_def, forall_and]

/-- The origin `0` belongs to `hypercube D` for every dimension `D : ℕ`. -/
theorem zero_mem_hypercube (D : ℕ) : (0 : Fin D → ℝ) ∈ hypercube D :=
  mem_hypercube_iff.mpr fun _ ↦ ⟨by norm_num, zero_le_one⟩

/-- For every dimension `D : ℕ`, `hypercube D` is nonempty. -/
theorem nonempty_hypercube (D : ℕ) : (hypercube D).Nonempty := ⟨0, zero_mem_hypercube D⟩

/-- For every dimension `D : ℕ`, `hypercube D` is compact. -/
theorem isCompact_hypercube (D : ℕ) : IsCompact (hypercube D) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Compactness typeclass instance on the subtype `hypercube D`. -/
instance instCompactSpaceHypercube (D : ℕ) : CompactSpace (hypercube D) :=
  isCompact_iff_compactSpace.mp (isCompact_hypercube D)

/-- For every dimension `D : ℕ`, `hypercube D` is closed. -/
theorem isClosed_hypercube (D : ℕ) : IsClosed (hypercube D) := (isCompact_hypercube D).isClosed

/-- For every dimension `D : ℕ`, `hypercube D` is Borel measurable. -/
theorem measurableSet_hypercube (D : ℕ) : MeasurableSet (hypercube D) :=
  (isClosed_hypercube D).measurableSet

/-- For every dimension `D : ℕ`, `hypercube D` is convex over `ℝ`. -/
theorem convex_hypercube (D : ℕ) : Convex ℝ (hypercube D) :=
  convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1

/-- Every coordinate of `x ∈ hypercube D` satisfies `|x i| ≤ 1`. -/
theorem abs_le_one_of_mem_hypercube {D : ℕ} {x : Fin D → ℝ} (hx : x ∈ hypercube D) (i : Fin D) :
    |x i| ≤ 1 :=
  abs_le.mpr (mem_hypercube_iff.mp hx i)

/-- Every monomial `∏ i, x i ^ n i` at `x ∈ hypercube D` has absolute value at most `1`. -/
theorem abs_prod_pow_le_one_of_mem_hypercube {D : ℕ} {x : Fin D → ℝ} (hx : x ∈ hypercube D)
    (n : Fin D → ℕ) : |∏ i : Fin D, x i ^ n i| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le_one_of_mem_hypercube hx i)

/-- The set `\mathbb{P}_{D, d}` of `D`-variate real polynomials of total degree at most `d`. -/
@[expose]
def polyDegreeBounded (D d : ℕ) : Set (MvPolynomial (Fin D) ℝ) := {p | p.totalDegree ≤ d}

theorem polyDegreeBounded_def (D d : ℕ) :
    polyDegreeBounded D d = {p | p.totalDegree ≤ d} := by rfl

@[simp, grind =]
theorem mem_polyDegreeBounded_iff {D d : ℕ} {p : MvPolynomial (Fin D) ℝ} :
    p ∈ polyDegreeBounded D d ↔ p.totalDegree ≤ d := by rfl

/-- Binomial count `(D + d).choose d` of multi-indices in `BoundedDegreeIndex (Fin D) d`, matching
the dimension of `\mathbb{P}_{D, d}`. -/
theorem card_boundedDegreeIndex_fin (D d : ℕ) :
    Fintype.card (BoundedDegreeIndex (Fin D) d) = (D + d).choose d := by
  rw [card_boundedDegreeIndex, Fintype.card_fin, Nat.add_comm d D, ← Nat.choose_symm_add]

/-- Every `α ∈ p.support` for `p.totalDegree ≤ d` has `α.degree ≤ d`. -/
theorem degree_le_of_mem_support_of_totalDegree_le {D d : ℕ} {p : MvPolynomial (Fin D) ℝ}
    (hp : p.totalDegree ≤ d) {α : Fin D →₀ ℕ} (hα : α ∈ p.support) : α.degree ≤ d :=
  (MvPolynomial.le_totalDegree hα).trans hp

/-- Every coordinate `α i` of `α ∈ p.support` for `p.totalDegree ≤ d` satisfies `α i ≤ d`. -/
theorem apply_le_of_mem_support_of_totalDegree_le {D d : ℕ} {p : MvPolynomial (Fin D) ℝ}
    (hp : p.totalDegree ≤ d) {α : Fin D →₀ ℕ} (hα : α ∈ p.support) (i : Fin D) : α i ≤ d :=
  (Finsupp.le_degree i α).trans (degree_le_of_mem_support_of_totalDegree_le hp hα)

/-- The global minimum value `\min_{x \in [-1, 1]^D} p(x)` of `p` over `hypercube D`. -/
noncomputable def polyMinValue (D : ℕ) (p : MvPolynomial (Fin D) ℝ) : ℝ :=
  sInf ((fun x ↦ MvPolynomial.eval x p) '' hypercube D)

theorem polyMinValue_def (D : ℕ) (p : MvPolynomial (Fin D) ℝ) :
    polyMinValue D p = sInf ((fun x ↦ MvPolynomial.eval x p) '' hypercube D) := by rfl

/-- Every polynomial `p : MvPolynomial (Fin D) ℝ` attains its minimum on `hypercube D`. -/
theorem exists_isMinOn_hypercube (D : ℕ) (p : MvPolynomial (Fin D) ℝ) :
    ∃ x ∈ hypercube D, IsMinOn (fun y ↦ MvPolynomial.eval y p) (hypercube D) x :=
  (isCompact_hypercube D).exists_isMinOn (nonempty_hypercube D)
    (MvPolynomial.continuous_eval p).continuousOn

/-- The image `(fun x ↦ eval x p) '' hypercube D` is bounded below. -/
theorem bddBelow_image_eval_hypercube (D : ℕ) (p : MvPolynomial (Fin D) ℝ) :
    BddBelow ((fun x ↦ MvPolynomial.eval x p) '' hypercube D) :=
  ((isCompact_hypercube D).image_of_continuousOn
    (MvPolynomial.continuous_eval p).continuousOn).bddBelow

/-- For every `x ∈ hypercube D`, `polyMinValue D p ≤ eval x p`. -/
theorem polyMinValue_le_eval {D : ℕ} (p : MvPolynomial (Fin D) ℝ) {x : Fin D → ℝ}
    (hx : x ∈ hypercube D) : polyMinValue D p ≤ MvPolynomial.eval x p :=
  csInf_le (bddBelow_image_eval_hypercube D p) ⟨x, hx, rfl⟩

/-- `c ≤ polyMinValue D p` if and only if `c ≤ eval x p` for every `x ∈ hypercube D`. -/
theorem le_polyMinValue_iff {D : ℕ} {p : MvPolynomial (Fin D) ℝ} {c : ℝ} :
    c ≤ polyMinValue D p ↔ ∀ x ∈ hypercube D, c ≤ MvPolynomial.eval x p := by
  rw [polyMinValue_def, le_csInf_iff (bddBelow_image_eval_hypercube D p)
    ((nonempty_hypercube D).image _)]
  simp

/-- There exists a global minimizer `x ∈ hypercube D` with `eval x p = polyMinValue D p`. -/
theorem exists_eval_eq_polyMinValue (D : ℕ) (p : MvPolynomial (Fin D) ℝ) :
    ∃ x ∈ hypercube D, MvPolynomial.eval x p = polyMinValue D p := by
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_hypercube D p
  exact ⟨x, hx, le_antisymm (le_polyMinValue_iff.mpr fun y hy ↦ isMinOn_iff.mp hmin y hy)
    (polyMinValue_le_eval p hx)⟩

/-- A point `x ∈ hypercube D` minimizes `p` on `hypercube D` iff `eval x p = polyMinValue D p`. -/
theorem isMinOn_hypercube_iff_eval_eq_polyMinValue {D : ℕ} {p : MvPolynomial (Fin D) ℝ}
    {x : Fin D → ℝ} (hx : x ∈ hypercube D) :
    IsMinOn (fun y ↦ MvPolynomial.eval y p) (hypercube D) x ↔
      MvPolynomial.eval x p = polyMinValue D p := by
  refine ⟨fun hmin ↦ le_antisymm (le_polyMinValue_iff.mpr fun y hy ↦ isMinOn_iff.mp hmin y hy)
    (polyMinValue_le_eval p hx), fun heq ↦ isMinOn_iff.mpr fun y hy ↦ ?_⟩
  rw [heq]
  exact polyMinValue_le_eval p hy

@[simp]
theorem polyMinValue_C (D : ℕ) (c : ℝ) : polyMinValue D (MvPolynomial.C c) = c := by
  obtain ⟨_, _, heq⟩ := exists_eval_eq_polyMinValue D (MvPolynomial.C c)
  simpa using heq.symm

end Hypercube

/-! ### 2. Truncated univariate moment vectors and 1D moment / localizing matrices -/

section MomentMatricesOneD

/-- Extension of `v : Fin (2 * d + 1) → ℝ` by `0` beyond degree `2 * d`. -/
def momentVecExtend (d : ℕ) (v : Fin (2 * d + 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : k < 2 * d + 1 then v ⟨k, hk⟩ else 0

theorem momentVecExtend_def (d : ℕ) (v : Fin (2 * d + 1) → ℝ) (k : ℕ) :
    momentVecExtend d v k = if hk : k < 2 * d + 1 then v ⟨k, hk⟩ else 0 := by rfl

@[simp, grind =]
theorem momentVecExtend_of_lt {d : ℕ} (v : Fin (2 * d + 1) → ℝ) {k : ℕ} (hk : k < 2 * d + 1) :
    momentVecExtend d v k = v ⟨k, hk⟩ := by exact dite_eq_left hk

@[simp]
theorem momentVecExtend_coe {d : ℕ} (v : Fin (2 * d + 1) → ℝ) (k : Fin (2 * d + 1)) :
    momentVecExtend d v k.1 = v k := by exact dite_eq_left k.2

theorem momentVecExtend_of_le {d : ℕ} (v : Fin (2 * d + 1) → ℝ) {k : ℕ} (hk : k ≤ 2 * d) :
    momentVecExtend d v k = v ⟨k, by omega⟩ := by exact dite_eq_left (by omega)

@[simp, grind =]
theorem momentVecExtend_of_ge {d : ℕ} (v : Fin (2 * d + 1) → ℝ) {k : ℕ} (hk : 2 * d + 1 ≤ k) :
    momentVecExtend d v k = 0 := by exact dite_eq_right (not_lt.mpr hk)

@[simp]
theorem momentVecExtend_zero (d k : ℕ) : momentVecExtend d (0 : Fin (2 * d + 1) → ℝ) k = 0 := by
  by_cases hk : k < 2 * d + 1 <;> simp [momentVecExtend_def, hk]

theorem momentVecExtend_add (d : ℕ) (u v : Fin (2 * d + 1) → ℝ) (k : ℕ) :
    momentVecExtend d (u + v) k = momentVecExtend d u k + momentVecExtend d v k := by
  by_cases hk : k < 2 * d + 1 <;> simp [momentVecExtend_def, hk]

theorem momentVecExtend_smul (d : ℕ) (c : ℝ) (v : Fin (2 * d + 1) → ℝ) (k : ℕ) :
    momentVecExtend d (c • v) k = c * momentVecExtend d v k := by
  by_cases hk : k < 2 * d + 1 <;> simp [momentVecExtend_def, hk]

/-- Continuity of `v ↦ momentVecExtend d v k` on `Fin (2 * d + 1) → ℝ`. -/
theorem continuous_momentVecExtend (d k : ℕ) :
    Continuous (fun v : Fin (2 * d + 1) → ℝ ↦ momentVecExtend d v k) := by
  by_cases hk : k < 2 * d + 1
  · simpa only [momentVecExtend_of_lt _ hk] using continuous_apply (⟨k, hk⟩ : Fin (2 * d + 1))
  · simpa only [momentVecExtend_def, dite_eq_right hk] using continuous_const

/-- The degree-`d` 1D Hankel moment matrix `\mathcal{M}_d(v)` of size `(d + 1) × (d + 1)` with
`(m, n)`-entry `v (m + n)`. -/
def momentMatrixOneD (d : ℕ) (v : Fin (2 * d + 1) → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun m n ↦ v ⟨m.1 + n.1, by omega⟩

theorem momentMatrixOneD_def (d : ℕ) (v : Fin (2 * d + 1) → ℝ) :
    momentMatrixOneD d v = Matrix.of fun m n ↦ v ⟨m.1 + n.1, by omega⟩ := by rfl

@[simp, grind =]
theorem momentMatrixOneD_apply (d : ℕ) (v : Fin (2 * d + 1) → ℝ) (m n : Fin (d + 1)) :
    momentMatrixOneD d v m n = v ⟨m.1 + n.1, by omega⟩ := by rfl

/-- The box-localizing matrix `\mathcal{M}_{d - 1}(v; 1 - x^2)` of size `d × d` (`Fin d × Fin d`),
whose `(m, n)`-entry is `v (m + n) - v (m + n + 2)`. -/
def localizingMatrixBoxOneD (d : ℕ) (v : Fin (2 * d + 1) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun m n ↦ v ⟨m.1 + n.1, by omega⟩ - v ⟨m.1 + n.1 + 2, by omega⟩

theorem localizingMatrixBoxOneD_def (d : ℕ) (v : Fin (2 * d + 1) → ℝ) :
    localizingMatrixBoxOneD d v =
      Matrix.of fun m n ↦ v ⟨m.1 + n.1, by omega⟩ - v ⟨m.1 + n.1 + 2, by omega⟩ := by rfl

@[simp, grind =]
theorem localizingMatrixBoxOneD_apply (d : ℕ) (v : Fin (2 * d + 1) → ℝ) (m n : Fin d) :
    localizingMatrixBoxOneD d v m n =
      v ⟨m.1 + n.1, by omega⟩ - v ⟨m.1 + n.1 + 2, by omega⟩ := by rfl

/-- `momentMatrixOneD d v` is symmetric. -/
theorem isSymm_momentMatrixOneD (d : ℕ) (v : Fin (2 * d + 1) → ℝ) :
    (momentMatrixOneD d v).IsSymm := by
  ext m n; simp [Matrix.transpose_apply, Nat.add_comm]

/-- `momentMatrixOneD d v` is Hermitian (real symmetric). -/
theorem isHermitian_momentMatrixOneD (d : ℕ) (v : Fin (2 * d + 1) → ℝ) :
    (momentMatrixOneD d v).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_momentMatrixOneD d v)

/-- `localizingMatrixBoxOneD d v` is symmetric. -/
theorem isSymm_localizingMatrixBoxOneD (d : ℕ) (v : Fin (2 * d + 1) → ℝ) :
    (localizingMatrixBoxOneD d v).IsSymm := by
  ext m n; simp [Matrix.transpose_apply, Nat.add_comm]

/-- `localizingMatrixBoxOneD d v` is Hermitian (real symmetric). -/
theorem isHermitian_localizingMatrixBoxOneD (d : ℕ) (v : Fin (2 * d + 1) → ℝ) :
    (localizingMatrixBoxOneD d v).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_localizingMatrixBoxOneD d v)

@[simp]
theorem momentMatrixOneD_zero (d : ℕ) : momentMatrixOneD d (0 : Fin (2 * d + 1) → ℝ) = 0 := by
  ext m n; simp

theorem momentMatrixOneD_add (d : ℕ) (u v : Fin (2 * d + 1) → ℝ) :
    momentMatrixOneD d (u + v) = momentMatrixOneD d u + momentMatrixOneD d v := by
  ext m n; simp

theorem momentMatrixOneD_smul (d : ℕ) (c : ℝ) (v : Fin (2 * d + 1) → ℝ) :
    momentMatrixOneD d (c • v) = c • momentMatrixOneD d v := by
  ext m n; simp

@[simp]
theorem localizingMatrixBoxOneD_zero (d : ℕ) :
    localizingMatrixBoxOneD d (0 : Fin (2 * d + 1) → ℝ) = 0 := by
  ext m n; simp

theorem localizingMatrixBoxOneD_add (d : ℕ) (u v : Fin (2 * d + 1) → ℝ) :
    localizingMatrixBoxOneD d (u + v) =
      localizingMatrixBoxOneD d u + localizingMatrixBoxOneD d v := by
  ext m n; simp [sub_add_sub_comm]

theorem localizingMatrixBoxOneD_smul (d : ℕ) (c : ℝ) (v : Fin (2 * d + 1) → ℝ) :
    localizingMatrixBoxOneD d (c • v) = c • localizingMatrixBoxOneD d v := by
  ext m n; simp [mul_sub]

/-- Continuity of `v ↦ momentMatrixOneD d v`. -/
theorem continuous_momentMatrixOneD (d : ℕ) : Continuous (momentMatrixOneD d) :=
  continuous_matrix fun m n ↦ continuous_apply (⟨m.1 + n.1, by omega⟩ : Fin (2 * d + 1))

/-- Continuity of `v ↦ localizingMatrixBoxOneD d v`. -/
theorem continuous_localizingMatrixBoxOneD (d : ℕ) : Continuous (localizingMatrixBoxOneD d) :=
  continuous_matrix fun m n ↦
    (continuous_apply (⟨m.1 + n.1, by omega⟩ : Fin (2 * d + 1))).sub
      (continuous_apply (⟨m.1 + n.1 + 2, by omega⟩ : Fin (2 * d + 1)))

/-- At degree `d = 0`, `localizingMatrixBoxOneD 0 v` is automatically positive semidefinite. -/
theorem posSemidef_localizingMatrixBoxOneD_zero (v : Fin 1 → ℝ) :
    (localizingMatrixBoxOneD 0 v).PosSemidef := by
  rw [Subsingleton.elim (localizingMatrixBoxOneD 0 v) 0]
  exact Matrix.PosSemidef.zero

/-- If `momentMatrixOneD d v` is positive semidefinite, then `0 ≤ v 0`. -/
theorem moment_zero_nonneg_of_posSemidef_momentMatrixOneD {d : ℕ} {v : Fin (2 * d + 1) → ℝ}
    (hv : (momentMatrixOneD d v).PosSemidef) : 0 ≤ v 0 := by
  simpa [momentMatrixOneD_apply] using hv.diag_nonneg (i := (0 : Fin (d + 1)))

/-- If `momentMatrixOneD d v` is positive semidefinite and `v 0 = 0`, then `v ⟨k, hk⟩ = 0` for
every `k ≤ d`. -/
theorem moment_eq_zero_of_moment_zero_eq_zero {d : ℕ} {v : Fin (2 * d + 1) → ℝ}
    (hv : (momentMatrixOneD d v).PosSemidef) (hv0 : v 0 = 0) {k : ℕ} (hk : k ≤ d) :
    v ⟨k, by omega⟩ = 0 := by
  by_cases hk0 : k = 0
  · subst hk0; exact hv0
  · let i0 : Fin (d + 1) := ⟨0, by omega⟩
    let ik : Fin (d + 1) := ⟨k, by omega⟩
    have hne : i0 ≠ ik := fun h ↦ hk0 (congrArg Fin.val h).symm
    by_contra hvk
    let t : ℝ := -(momentMatrixOneD d v ik ik + 1) / (2 * v ⟨k, by omega⟩)
    let w : Fin (d + 1) → ℝ := fun j ↦ if j = i0 then t else if j = ik then 1 else 0
    have hquad : 0 ≤ w ⬝ᵥ (momentMatrixOneD d v *ᵥ w) := by
      simpa only [star_trivial] using hv.dotProduct_mulVec_nonneg w
    have hsupp : ∀ j : Fin (d + 1), j ∉ ({i0, ik} : Finset (Fin (d + 1))) → w j = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [w, hj.1, hj.2]
    have hmul : ∀ m : Fin (d + 1), (momentMatrixOneD d v *ᵥ w) m =
        momentMatrixOneD d v m i0 * t + momentMatrixOneD d v m ik := fun m ↦ by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (s₁ := {i0, ik}) (s₂ := Finset.univ)
        (Finset.subset_univ _) fun j _ hj ↦ by rw [hsupp j hj, mul_zero], Finset.sum_pair hne]
      simp [w, hne.symm]
    have hexpand : w ⬝ᵥ (momentMatrixOneD d v *ᵥ w) =
        2 * t * v ⟨k, by omega⟩ + momentMatrixOneD d v ik ik := by
      rw [dotProduct, ← Finset.sum_subset (s₁ := {i0, ik}) (s₂ := Finset.univ)
        (Finset.subset_univ _) fun j _ hj ↦ by rw [hsupp j hj, zero_mul],
        Finset.sum_pair hne, hmul i0, hmul ik]
      have hm00 : momentMatrixOneD d v i0 i0 = 0 := by simpa [i0, momentMatrixOneD_apply] using hv0
      simp only [w, ↓reduceIte, hne.symm, hm00]
      simp only [i0, ik, momentMatrixOneD_apply, zero_add, add_zero]
      ring
    rw [hexpand] at hquad
    have hcalc : 2 * t * v ⟨k, by omega⟩ + momentMatrixOneD d v ik ik = -1 := by
      dsimp [t]; field_simp [hvk]; ring
    linarith

end MomentMatricesOneD

/-! ### 3. Product-moment reformulation and moment image set (`eq:reformulationcontinuous`,
`\mathcal{F}_L`) -/

section ProductMomentReformulation

/-- The product-moment sum `\sum_{l = 1}^L \prod_{i = 1}^D \mu^{(l)}_{i, \alpha_i}` at `α`. -/
def prodMomentSum {D L : ℕ} (d : ℕ) (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (α : Fin D →₀ ℕ) : ℝ :=
  ∑ l : Fin L, ∏ i : Fin D, momentVecExtend d (μ l i) (α i)

theorem prodMomentSum_def {D L : ℕ} (d : ℕ) (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (α : Fin D →₀ ℕ) :
    prodMomentSum d μ α = ∑ l : Fin L, ∏ i : Fin D, momentVecExtend d (μ l i) (α i) := by rfl

/-- When every coordinate satisfies `α i ≤ d`, `prodMomentSum` reads only indices within
`Fin (2 * d + 1)`. -/
theorem prodMomentSum_of_forall_le {D L : ℕ} (d : ℕ) (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    {α : Fin D →₀ ℕ} (hα : ∀ i, α i ≤ d) :
    prodMomentSum d μ α = ∑ l : Fin L, ∏ i : Fin D, μ l i ⟨α i, by have := hα i; omega⟩ := by
  rw [prodMomentSum_def]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun i _ ↦
    momentVecExtend_of_lt (μ l i) (by have := hα i; omega)

@[simp]
theorem prodMomentSum_zero_index {D L : ℕ} (d : ℕ) (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) :
    prodMomentSum d μ 0 = ∑ l : Fin L, ∏ i : Fin D, μ l i 0 := by
  rw [prodMomentSum_of_forall_le d μ (fun _ ↦ by simp)]; rfl

/-- Continuity of `μ ↦ prodMomentSum d μ α` on `Fin L → Fin D → Fin (2 * d + 1) → ℝ`. -/
theorem continuous_prodMomentSum {D L : ℕ} (d : ℕ) (α : Fin D →₀ ℕ) :
    Continuous (fun μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ ↦ prodMomentSum d μ α) := by
  rw [funext fun μ ↦ prodMomentSum_def d μ α]
  have hcoord : ∀ (l : Fin L) (i : Fin D),
      Continuous (fun μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ ↦
        momentVecExtend d (μ l i) (α i)) :=
    fun l i ↦ (continuous_momentVecExtend d (α i)).comp
      ((continuous_apply i).comp (continuous_apply l))
  fun_prop

/-- The truncated product-moment map `\phi` restricting `prodMomentSum` to multi-indices of total
degree at most `d`. -/
def prodMomentMap {D L : ℕ} (d : ℕ) (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) :
    SumOfSquares.BoundedDegreeIndex (Fin D) d → ℝ :=
  fun α ↦ prodMomentSum d μ α.1

theorem prodMomentMap_def {D L : ℕ} (d : ℕ) (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) :
    prodMomentMap d μ = fun α ↦ prodMomentSum d μ α.1 := by rfl

@[simp, grind =]
theorem prodMomentMap_apply {D L : ℕ} (d : ℕ) (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (α : SumOfSquares.BoundedDegreeIndex (Fin D) d) :
    prodMomentMap d μ α =
      ∑ l : Fin L, ∏ i : Fin D,
        μ l i ⟨α.1 i, by have := (Finsupp.le_degree i α.1).trans α.2; omega⟩ :=
  prodMomentSum_of_forall_le d μ fun i ↦ (Finsupp.le_degree i α.1).trans α.2

/-- Continuity of `prodMomentMap d` between finite-dimensional spaces. -/
theorem continuous_prodMomentMap {D L : ℕ} (d : ℕ) :
    Continuous (prodMomentMap (D := D) (L := L) d) :=
  continuous_pi fun α ↦ continuous_prodMomentSum d α.1

/-- Feasibility of `μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ` for the semidefinite product-moment
reformulation: positive-semidefinite 1D moment and box-localizing matrices in each factor together
with unit total product mass. -/
@[expose]
def IsMomentReformFeasible (D d L : ℕ) (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) : Prop :=
  (∀ l : Fin L, ∀ i : Fin D,
      (momentMatrixOneD d (μ l i)).PosSemidef ∧
      (localizingMatrixBoxOneD d (μ l i)).PosSemidef) ∧
    (∑ l : Fin L, ∏ i : Fin D, μ l i 0) = 1

theorem isMomentReformFeasible_def (D d L : ℕ) (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) :
    IsMomentReformFeasible D d L μ =
      ((∀ l : Fin L, ∀ i : Fin D,
          (momentMatrixOneD d (μ l i)).PosSemidef ∧
          (localizingMatrixBoxOneD d (μ l i)).PosSemidef) ∧
        (∑ l : Fin L, ∏ i : Fin D, μ l i 0) = 1) := by rfl

@[simp, grind =]
theorem isMomentReformFeasible_iff {D d L : ℕ} {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ} :
    IsMomentReformFeasible D d L μ ↔
      (∀ l : Fin L, ∀ i : Fin D,
          (momentMatrixOneD d (μ l i)).PosSemidef ∧
          (localizingMatrixBoxOneD d (μ l i)).PosSemidef) ∧
        (∑ l : Fin L, ∏ i : Fin D, μ l i 0) = 1 := by rfl

/-- When `L = 0`, no parameter `μ` satisfies `IsMomentReformFeasible D d 0 μ`. -/
theorem not_isMomentReformFeasible_zero (D d : ℕ) (μ : Fin 0 → Fin D → Fin (2 * d + 1) → ℝ) :
    ¬ IsMomentReformFeasible D d 0 μ := by simp [IsMomentReformFeasible]

/-- The product-mass weight `\alpha^{(l)} = \prod_{i = 1}^D \mu^{(l)}_{i, 0}` of component `l`. -/
def productWeight {D L : ℕ} {d : ℕ} (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin L) : ℝ :=
  ∏ i : Fin D, μ l i 0

theorem productWeight_def {D L : ℕ} {d : ℕ} (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (l : Fin L) : productWeight μ l = ∏ i : Fin D, μ l i 0 := by rfl

@[simp, grind =]
theorem productWeight_apply {D L : ℕ} {d : ℕ} (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (l : Fin L) : productWeight μ l = ∏ i : Fin D, μ l i 0 := by rfl

/-- Under `IsMomentReformFeasible`, every component weight `productWeight μ l` is nonnegative. -/
theorem productWeight_nonneg_of_isMomentReformFeasible {D d L : ℕ}
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ} (hμ : IsMomentReformFeasible D d L μ) (l : Fin L) :
    0 ≤ productWeight μ l :=
  Finset.prod_nonneg fun i _ ↦ moment_zero_nonneg_of_posSemidef_momentMatrixOneD (hμ.1 l i).1

/-- Under `IsMomentReformFeasible`, `productWeight μ l ≠ 0` implies `0 < productWeight μ l`. -/
theorem productWeight_pos_of_ne_zero {D d L : ℕ} {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : IsMomentReformFeasible D d L μ) {l : Fin L} (hl : productWeight μ l ≠ 0) :
    0 < productWeight μ l :=
  lt_of_le_of_ne (productWeight_nonneg_of_isMomentReformFeasible hμ l) hl.symm

/-- Under `IsMomentReformFeasible`, if `productWeight μ l = 0`, then for every `α` with
`∀ i, α i ≤ d`, the `l`-th product moment vanishes. -/
theorem prod_moment_eq_zero_of_productWeight_eq_zero {D d L : ℕ}
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ} (hμ : IsMomentReformFeasible D d L μ) {l : Fin L}
    (hl : productWeight μ l = 0) {α : Fin D →₀ ℕ} (hα : ∀ i, α i ≤ d) :
    (∏ i : Fin D, momentVecExtend d (μ l i) (α i)) = 0 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hl
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  rw [momentVecExtend_of_lt (μ l i₀) (by have := hα i₀; omega)]
  exact moment_eq_zero_of_moment_zero_eq_zero (hμ.1 l i₀).1 hi₀ (hα i₀)

/-- The product-moment objective functional `\sum_{{\bf n} \in \mathrm{supp}(p)} p_{\bf n}
\phi_{\bf n}(\mu)` associated to `p`. -/
noncomputable def momentReformObj {D : ℕ} (d L : ℕ) (p : MvPolynomial (Fin D) ℝ)
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) : ℝ :=
  ∑ α ∈ p.support, p.coeff α * prodMomentSum d μ α

theorem momentReformObj_def {D : ℕ} (d L : ℕ) (p : MvPolynomial (Fin D) ℝ)
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) :
    momentReformObj d L p μ = ∑ α ∈ p.support, p.coeff α * prodMomentSum d μ α := by rfl

@[simp]
theorem momentReformObj_zero {D : ℕ} (d L : ℕ) (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) :
    momentReformObj d L (0 : MvPolynomial (Fin D) ℝ) μ = 0 := by simp [momentReformObj_def]

@[simp]
theorem momentReformObj_C {D : ℕ} (d L : ℕ) (c : ℝ) (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) :
    momentReformObj d L (MvPolynomial.C c) μ = c * ∑ l : Fin L, ∏ i : Fin D, μ l i 0 := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [momentReformObj_def]
  · have hsupp : (MvPolynomial.C c : MvPolynomial (Fin D) ℝ).support = {0} := by
      ext α
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, Finset.mem_singleton]
      by_cases h : 0 = α
      · subst h; simp [hc]
      · simp [ite_eq_right h, Ne.symm h]
    rw [momentReformObj_def, hsupp, Finset.sum_singleton, MvPolynomial.coeff_C, ite_eq_left rfl,
      prodMomentSum_zero_index]

/-- Continuity of `μ ↦ momentReformObj d L p μ`. -/
theorem continuous_momentReformObj {D : ℕ} (d L : ℕ) (p : MvPolynomial (Fin D) ℝ) :
    Continuous (momentReformObj d L p) := by
  rw [funext fun μ ↦ momentReformObj_def d L p μ]
  have hterm : ∀ α : Fin D →₀ ℕ,
      Continuous (fun μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ ↦
        p.coeff α * prodMomentSum d μ α) :=
    fun α ↦ continuous_const.mul (continuous_prodMomentSum d α)
  fun_prop

/-- The image set `\mathcal{F}_L` of truncated degree-`d` moment vectors generated by feasible
product-moment parameters `IsMomentReformFeasible D d L μ`. -/
@[expose]
def momentImageSet (D d L : ℕ) : Set (SumOfSquares.BoundedDegreeIndex (Fin D) d → ℝ) :=
  prodMomentMap d '' {μ | IsMomentReformFeasible D d L μ}

theorem momentImageSet_def (D d L : ℕ) :
    momentImageSet D d L = prodMomentMap d '' {μ | IsMomentReformFeasible D d L μ} := by rfl

@[simp, grind =]
theorem mem_momentImageSet_iff {D d L : ℕ}
    {y : SumOfSquares.BoundedDegreeIndex (Fin D) d → ℝ} :
    y ∈ momentImageSet D d L ↔
      ∃ μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ,
        IsMomentReformFeasible D d L μ ∧ prodMomentMap d μ = y := by rfl

/-- The linear polynomial objective `\sum_{|\alpha| \le d} p_\alpha y_\alpha` on
`BoundedDegreeIndex (Fin D) d → ℝ`. -/
noncomputable def momentImageObj {D d : ℕ} (p : MvPolynomial (Fin D) ℝ)
    (y : SumOfSquares.BoundedDegreeIndex (Fin D) d → ℝ) : ℝ :=
  ∑ α : SumOfSquares.BoundedDegreeIndex (Fin D) d, p.coeff α.1 * y α

theorem momentImageObj_def {D d : ℕ} (p : MvPolynomial (Fin D) ℝ)
    (y : SumOfSquares.BoundedDegreeIndex (Fin D) d → ℝ) :
    momentImageObj p y =
      ∑ α : SumOfSquares.BoundedDegreeIndex (Fin D) d, p.coeff α.1 * y α := by rfl

/-- Continuity of `momentImageObj p` on `BoundedDegreeIndex (Fin D) d → ℝ`. -/
theorem continuous_momentImageObj {D d : ℕ} (p : MvPolynomial (Fin D) ℝ) :
    Continuous (momentImageObj (D := D) (d := d) p) := by
  rw [funext fun y ↦ momentImageObj_def p y]; fun_prop

private lemma sum_boundedDegreeIndex_eq_sum_support {D d : ℕ} {p : MvPolynomial (Fin D) ℝ}
    (hp : p.totalDegree ≤ d) (g : (Fin D →₀ ℕ) → ℝ) :
    (∑ α : SumOfSquares.BoundedDegreeIndex (Fin D) d, p.coeff α.1 * g α.1) =
      ∑ α ∈ p.support, p.coeff α * g α := by
  classical
  let s : Finset (Fin D →₀ ℕ) :=
    Finset.univ.image (Subtype.val : SumOfSquares.BoundedDegreeIndex (Fin D) d → Fin D →₀ ℕ)
  have hsub : p.support ⊆ s := fun α hα ↦
    Finset.mem_image.mpr ⟨⟨α, degree_le_of_mem_support_of_totalDegree_le hp hα⟩,
      Finset.mem_univ _, rfl⟩
  rw [Finset.sum_subset hsub fun α _ hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul],
    Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]

/-- When `p.totalDegree ≤ d`, `momentImageObj p (prodMomentMap d μ)` equals
`momentReformObj d L p μ`. -/
theorem momentImageObj_prodMomentMap_eq {D d L : ℕ} {p : MvPolynomial (Fin D) ℝ}
    (hp : p.totalDegree ≤ d) (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) :
    momentImageObj p (prodMomentMap d μ) = momentReformObj d L p μ :=
  sum_boundedDegreeIndex_eq_sum_support hp (prodMomentSum d μ)

/-- The truncated 1D moment vector `(1, t, t^2, ..., t^{2d})` of the Dirac mass `\delta_t`. -/
def diracMomentVec (d : ℕ) (t : ℝ) : Fin (2 * d + 1) → ℝ := fun k ↦ t ^ k.1

theorem diracMomentVec_def (d : ℕ) (t : ℝ) : diracMomentVec d t = fun k ↦ t ^ k.1 := by rfl

@[simp, grind =]
theorem diracMomentVec_apply (d : ℕ) (t : ℝ) (k : Fin (2 * d + 1)) :
    diracMomentVec d t k = t ^ k.1 := by rfl

/-- The zeroth entry of `diracMomentVec d t` equals `1`. -/
theorem diracMomentVec_zero_idx (d : ℕ) (t : ℝ) : diracMomentVec d t 0 = 1 := by
  simp [diracMomentVec_apply]

/-- For every `t : ℝ`, `momentMatrixOneD d (diracMomentVec d t)` is positive semidefinite. -/
theorem posSemidef_momentMatrixOneD_diracMomentVec (d : ℕ) (t : ℝ) :
    (momentMatrixOneD d (diracMomentVec d t)).PosSemidef := by
  have heq : momentMatrixOneD d (diracMomentVec d t) =
      Matrix.vecMulVec (fun m : Fin (d + 1) ↦ t ^ m.1) (fun n : Fin (d + 1) ↦ t ^ n.1) := by
    ext m n; simp [momentMatrixOneD_apply, diracMomentVec_apply, Matrix.vecMulVec_apply, pow_add]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star (fun m : Fin (d + 1) ↦ t ^ m.1)

/-- For `t ∈ [-1, 1]`, `localizingMatrixBoxOneD d (diracMomentVec d t)` is positive semidefinite. -/
theorem posSemidef_localizingMatrixBoxOneD_diracMomentVec (d : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (localizingMatrixBoxOneD d (diracMomentVec d t)).PosSemidef := by
  have heq : localizingMatrixBoxOneD d (diracMomentVec d t) =
      (1 - t ^ 2) • Matrix.vecMulVec (fun m : Fin d ↦ t ^ m.1) (fun n : Fin d ↦ t ^ n.1) := by
    ext m n
    simp only [localizingMatrixBoxOneD_apply, diracMomentVec_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    rw [pow_add, pow_add, ← pow_add]; ring
  rw [heq]
  exact (Matrix.posSemidef_vecMulVec_self_star (fun m : Fin d ↦ t ^ m.1)).smul
    (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht)))

/-- The `L`-component moment parameter placing the Dirac product moment at `x : Fin D → ℝ` in slot
`l₀ : Fin L` and `0` in all other slots. -/
def diracProductMoment {D L : ℕ} (d : ℕ) (l₀ : Fin L) (x : Fin D → ℝ) :
    Fin L → Fin D → Fin (2 * d + 1) → ℝ :=
  fun l i ↦ if l = l₀ then diracMomentVec d (x i) else 0

theorem diracProductMoment_def {D L : ℕ} (d : ℕ) (l₀ : Fin L) (x : Fin D → ℝ) :
    diracProductMoment d l₀ x = fun l i ↦ if l = l₀ then diracMomentVec d (x i) else 0 := by rfl

@[simp, grind =]
theorem diracProductMoment_apply {D L : ℕ} (d : ℕ) (l₀ : Fin L) (x : Fin D → ℝ)
    (l : Fin L) (i : Fin D) :
    diracProductMoment d l₀ x l i = if l = l₀ then diracMomentVec d (x i) else 0 := by rfl

/-- In positive dimension `0 < D`, for any `x ∈ hypercube D` and `l₀ : Fin L`,
`diracProductMoment d l₀ x` satisfies `IsMomentReformFeasible D d L`. -/
theorem isMomentReformFeasible_diracProductMoment {D d L : ℕ} (hD : 0 < D) (l₀ : Fin L)
    {x : Fin D → ℝ} (hx : x ∈ hypercube D) :
    IsMomentReformFeasible D d L (diracProductMoment d l₀ x) := by
  refine ⟨fun l i ↦ ?_, ?_⟩
  · by_cases hl : l = l₀
    · simp only [diracProductMoment_apply, hl, ↓reduceIte]
      exact ⟨posSemidef_momentMatrixOneD_diracMomentVec d (x i),
        posSemidef_localizingMatrixBoxOneD_diracMomentVec d (mem_hypercube_iff.mp hx i)⟩
    · simp only [diracProductMoment_apply, hl, ↓reduceIte, momentMatrixOneD_zero,
        localizingMatrixBoxOneD_zero]
      exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  · rw [Finset.sum_eq_single l₀]
    · simp
    · intro l _ hl
      simp only [diracProductMoment_apply, hl, ↓reduceIte, Pi.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩) rfl
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ l₀))

/-- In positive dimension `0 < D`, for `p.totalDegree ≤ d`, `momentReformObj` at
`diracProductMoment d l₀ x` equals `eval x p`. -/
theorem momentReformObj_diracProductMoment {D d L : ℕ} (hD : 0 < D) (l₀ : Fin L)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d) (x : Fin D → ℝ) :
    momentReformObj d L p (diracProductMoment d l₀ x) = MvPolynomial.eval x p := by
  rw [momentReformObj_def, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  congr 1
  rw [prodMomentSum_of_forall_le d _ (apply_le_of_mem_support_of_totalDegree_le hp hα),
    Finset.sum_eq_single l₀]
  · simp only [diracProductMoment_apply, ↓reduceIte, diracMomentVec_apply]
    exact (Finsupp.prod_fintype α (fun i e ↦ x i ^ e) fun _ ↦ pow_zero _).symm
  · intro l _ hl
    simp only [diracProductMoment_apply, hl, ↓reduceIte, Pi.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩) rfl
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ l₀))

/-- The normalized single-component two-product moment tuple
`{(μ_1^{(l)} / α^{(l)}, μ_2^{(l)}, ..., μ_D^{(l)}), (0, ..., 0)}` placing component `l` rescaled
by `(productWeight μ l)⁻¹` in slot `0` and `0` in slot `1`. -/
noncomputable def scaledSingleProductMoment {D d : ℕ}
    (μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin 2) :
    Fin 2 → Fin D → Fin (2 * d + 1) → ℝ :=
  fun r i ↦
    if r = 0 then if i.1 = 0 then (productWeight μ l)⁻¹ • μ l i else μ l i else 0

theorem scaledSingleProductMoment_def {D d : ℕ}
    (μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin 2) :
    scaledSingleProductMoment μ l = fun r i ↦
      if r = 0 then if i.1 = 0 then (productWeight μ l)⁻¹ • μ l i else μ l i else 0 := by rfl

@[simp, grind =]
theorem scaledSingleProductMoment_zero_apply {D d : ℕ}
    (μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin 2) (i : Fin D) :
    scaledSingleProductMoment μ l 0 i =
      if i.1 = 0 then (productWeight μ l)⁻¹ • μ l i else μ l i := by rfl

@[simp, grind =]
theorem scaledSingleProductMoment_one_apply {D d : ℕ}
    (μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin 2) (i : Fin D) :
    scaledSingleProductMoment μ l 1 i = 0 := by rfl

private lemma prod_scaled_first_coord {D : ℕ} (hD : 0 < D) (c : ℝ) (f : Fin D → ℝ) :
    (∏ i : Fin D, if i.1 = 0 then c * f i else f i) = c * ∏ i : Fin D, f i := by
  let i0 : Fin D := ⟨0, hD⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have hi0 : (if i0.1 = 0 then c * f i0 else f i0) = c * f i0 := ite_eq_left rfl
  have herase : (∏ i ∈ Finset.univ.erase i0, if i.1 = 0 then c * f i else f i) =
      ∏ i ∈ Finset.univ.erase i0, f i :=
    Finset.prod_congr rfl fun i hi ↦
      ite_eq_right fun hval ↦ (Finset.ne_of_mem_erase hi) (Fin.ext hval)
  rw [hi0, herase, mul_assoc, Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i0)]

/-- In positive dimension `0 < D`, if `μ` satisfies `IsMomentReformFeasible D d 2 μ` and
`productWeight μ l ≠ 0`, then `scaledSingleProductMoment μ l` is also feasible. -/
theorem isMomentReformFeasible_scaledSingleProductMoment {D d : ℕ} (hD : 0 < D)
    {μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ} (hμ : IsMomentReformFeasible D d 2 μ)
    {l : Fin 2} (hl : productWeight μ l ≠ 0) :
    IsMomentReformFeasible D d 2 (scaledSingleProductMoment μ l) := by
  have hinv_nonneg : 0 ≤ (productWeight μ l)⁻¹ :=
    inv_nonneg.mpr (productWeight_pos_of_ne_zero hμ hl).le
  refine ⟨fun r i ↦ ?_, ?_⟩
  · fin_cases r
    · change (momentMatrixOneD d (scaledSingleProductMoment μ l 0 i)).PosSemidef ∧
        (localizingMatrixBoxOneD d (scaledSingleProductMoment μ l 0 i)).PosSemidef
      rw [scaledSingleProductMoment_zero_apply]
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte, momentMatrixOneD_smul, localizingMatrixBoxOneD_smul]
        exact ⟨(hμ.1 l i).1.smul hinv_nonneg, (hμ.1 l i).2.smul hinv_nonneg⟩
      · simp only [hi, ↓reduceIte]; exact hμ.1 l i
    · change (momentMatrixOneD d (scaledSingleProductMoment μ l 1 i)).PosSemidef ∧
        (localizingMatrixBoxOneD d (scaledSingleProductMoment μ l 1 i)).PosSemidef
      rw [scaledSingleProductMoment_one_apply, momentMatrixOneD_zero, localizingMatrixBoxOneD_zero]
      exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  · rw [Fin.sum_univ_two]
    have h1 : (∏ i : Fin D, scaledSingleProductMoment μ l 1 i 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩) rfl
    rw [h1, add_zero]
    have hrew : (∏ i : Fin D, scaledSingleProductMoment μ l 0 i 0) =
        ∏ i : Fin D, if i.1 = 0 then (productWeight μ l)⁻¹ * μ l i 0 else μ l i 0 :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [scaledSingleProductMoment_zero_apply]; split_ifs <;> rfl
    rw [hrew, prod_scaled_first_coord hD, ← productWeight_def, inv_mul_cancel₀ hl]

/-- In positive dimension `0 < D`, `prodMomentSum` at `scaledSingleProductMoment μ l` equals
`(productWeight μ l)⁻¹` times the `l`-th product moment of `μ`. -/
theorem prodMomentSum_scaledSingleProductMoment {D d : ℕ} (hD : 0 < D)
    (μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin 2) (α : Fin D →₀ ℕ) :
    prodMomentSum d (scaledSingleProductMoment μ l) α =
      (productWeight μ l)⁻¹ * ∏ i : Fin D, momentVecExtend d (μ l i) (α i) := by
  rw [prodMomentSum_def, Fin.sum_univ_two]
  have h1 : (∏ i : Fin D, momentVecExtend d (scaledSingleProductMoment μ l 1 i) (α i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩) (by simp)
  rw [h1, add_zero]
  have hrew : (∏ i : Fin D, momentVecExtend d (scaledSingleProductMoment μ l 0 i) (α i)) =
      ∏ i : Fin D, if i.1 = 0 then (productWeight μ l)⁻¹ * momentVecExtend d (μ l i) (α i)
        else momentVecExtend d (μ l i) (α i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [scaledSingleProductMoment_zero_apply]
      split_ifs <;> simp [momentVecExtend_smul]
  rw [hrew, prod_scaled_first_coord hD]

end ProductMomentReformulation

/-! ### 4. Unit-interval Borel measures, product-measure mixtures, and the moment map
(`\mathcal{S}_L`, `\zeta`) -/

section MeasureMixtures

/-- A Borel measure `m : Measure ℝ` belongs to `\mathbb{B}_1` (finite regular Borel measures
supported on `[-1, 1]`) when it is finite, regular, and assigns zero mass to `(Icc (-1) 1)ᶜ`. -/
@[expose]
def IsUnitIntervalMeasure (m : Measure ℝ) : Prop :=
  IsFiniteMeasure m ∧ m.Regular ∧ m (Set.Icc (-1 : ℝ) 1)ᶜ = 0

theorem isUnitIntervalMeasure_def (m : Measure ℝ) :
    IsUnitIntervalMeasure m =
      (IsFiniteMeasure m ∧ m.Regular ∧ m (Set.Icc (-1 : ℝ) 1)ᶜ = 0) := by rfl

@[simp, grind =]
theorem isUnitIntervalMeasure_iff {m : Measure ℝ} :
    IsUnitIntervalMeasure m ↔
      IsFiniteMeasure m ∧ m.Regular ∧ m (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by rfl

/-- Every finite Borel measure on `ℝ` assigning zero mass to `(Icc (-1) 1)ᶜ` is regular. -/
theorem isUnitIntervalMeasure_of_isFiniteMeasure (m : Measure ℝ) [IsFiniteMeasure m]
    (hsupp : m (Set.Icc (-1 : ℝ) 1)ᶜ = 0) : IsUnitIntervalMeasure m :=
  ⟨‹_›, inferInstance, hsupp⟩

/-- The zero measure on `ℝ` satisfies `IsUnitIntervalMeasure`. -/
theorem isUnitIntervalMeasure_zero : IsUnitIntervalMeasure (0 : Measure ℝ) :=
  isUnitIntervalMeasure_of_isFiniteMeasure 0 (by simp)

/-- For `t ∈ [-1, 1]`, `Measure.dirac t` satisfies `IsUnitIntervalMeasure`. -/
theorem isUnitIntervalMeasure_dirac {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    IsUnitIntervalMeasure (Measure.dirac t) :=
  isUnitIntervalMeasure_of_isFiniteMeasure (Measure.dirac t) (by simp [ht])

/-- `IsUnitIntervalMeasure` is closed under scaling by any finite `c : ℝ≥0`. -/
theorem IsUnitIntervalMeasure.smul {m : Measure ℝ} (hm : IsUnitIntervalMeasure m) (c : ℝ≥0) :
    IsUnitIntervalMeasure (c • m) := by
  have hfin : IsFiniteMeasure m := hm.1
  exact isUnitIntervalMeasure_of_isFiniteMeasure (c • m) (by simp [hm.2.2])

/-- If `IsUnitIntervalMeasure m`, then `m.restrict (Icc (-1) 1) = m`. -/
theorem IsUnitIntervalMeasure.restrict_Icc_eq {m : Measure ℝ} (hm : IsUnitIntervalMeasure m) :
    m.restrict (Set.Icc (-1 : ℝ) 1) = m :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hm.2.2)

/-- If `IsUnitIntervalMeasure m`, then `m Set.univ = m (Set.Icc (-1) 1)`. -/
theorem IsUnitIntervalMeasure.measure_univ_eq {m : Measure ℝ} (hm : IsUnitIntervalMeasure m) :
    m Set.univ = m (Set.Icc (-1 : ℝ) 1) := by
  conv_lhs => rw [← hm.restrict_Icc_eq, Measure.restrict_apply_univ]

/-- If `∀ i, IsUnitIntervalMeasure (m i)`, then `Measure.pi m (hypercube D)ᶜ = 0`. -/
theorem measure_pi_compl_hypercube_eq_zero {D : ℕ} {m : Fin D → Measure ℝ}
    (hm : ∀ i, IsUnitIntervalMeasure (m i)) :
    Measure.pi m (hypercube D)ᶜ = 0 := by
  have hfin : ∀ i, IsFiniteMeasure (m i) := fun i ↦ (hm i).1
  have hsub : (hypercube D)ᶜ ⊆ ⋃ i : Fin D, Function.eval i ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ := by
    intro x hx
    rw [Set.mem_compl_iff, mem_hypercube_iff, not_forall] at hx
    exact Set.mem_iUnion.mpr hx
  exact measure_mono_null hsub <| measure_iUnion_null fun i ↦
    Measure.pi_eval_preimage_null m (hm i).2.2

/-- If `∀ i, IsUnitIntervalMeasure (m i)`, then `(Measure.pi m).restrict (hypercube D) =
Measure.pi m`. -/
theorem restrict_hypercube_measure_pi_eq {D : ℕ} {m : Fin D → Measure ℝ}
    (hm : ∀ i, IsUnitIntervalMeasure (m i)) :
    (Measure.pi m).restrict (hypercube D) = Measure.pi m :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (measure_pi_compl_hypercube_eq_zero hm))

private lemma finset_sum_measure_apply {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (t : Set X) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Membership predicate for `\mathcal{S}_L`: `ν : Measure (Fin D → ℝ)` is a normalized sum
`∑ l : Fin L, Measure.pi (m l)` of `L` product measures of unit-interval factors with
`ν (hypercube D) = 1`. -/
@[expose]
def IsProductMeasureMixture (D L : ℕ) (ν : Measure (Fin D → ℝ)) : Prop :=
  ∃ m : Fin L → Fin D → Measure ℝ,
    (∀ l i, IsUnitIntervalMeasure (m l i)) ∧
    ν = (∑ l : Fin L, Measure.pi (m l)) ∧
    ν (hypercube D) = 1

theorem isProductMeasureMixture_def (D L : ℕ) (ν : Measure (Fin D → ℝ)) :
    IsProductMeasureMixture D L ν =
      (∃ m : Fin L → Fin D → Measure ℝ,
        (∀ l i, IsUnitIntervalMeasure (m l i)) ∧
        ν = (∑ l : Fin L, Measure.pi (m l)) ∧
        ν (hypercube D) = 1) := by rfl

@[simp, grind =]
theorem isProductMeasureMixture_iff {D L : ℕ} {ν : Measure (Fin D → ℝ)} :
    IsProductMeasureMixture D L ν ↔
      ∃ m : Fin L → Fin D → Measure ℝ,
        (∀ l i, IsUnitIntervalMeasure (m l i)) ∧
        ν = (∑ l : Fin L, Measure.pi (m l)) ∧
        ν (hypercube D) = 1 := by rfl

/-- The set `\mathcal{S}_L` of normalized sums of `L` Borel product measures supported on
`hypercube D`. -/
@[expose]
def measureMixtureSet (D L : ℕ) : Set (Measure (Fin D → ℝ)) := {ν | IsProductMeasureMixture D L ν}

theorem measureMixtureSet_def (D L : ℕ) :
    measureMixtureSet D L = {ν | IsProductMeasureMixture D L ν} := by rfl

@[simp, grind =]
theorem mem_measureMixtureSet_iff {D L : ℕ} {ν : Measure (Fin D → ℝ)} :
    ν ∈ measureMixtureSet D L ↔ IsProductMeasureMixture D L ν := by rfl

/-- Every measure `ν ∈ measureMixtureSet D L` assigns zero mass to `(hypercube D)ᶜ`. -/
theorem IsProductMeasureMixture.compl_hypercube_eq_zero {D L : ℕ} {ν : Measure (Fin D → ℝ)}
    (hν : IsProductMeasureMixture D L ν) : ν (hypercube D)ᶜ = 0 := by
  obtain ⟨m, hm, rfl, _⟩ := hν
  rw [finset_sum_measure_apply]
  exact Finset.sum_eq_zero fun l _ ↦ measure_pi_compl_hypercube_eq_zero (hm l)

/-- Restricting a product-measure mixture `ν` to `hypercube D` leaves `ν` unchanged. -/
theorem IsProductMeasureMixture.restrict_hypercube_eq {D L : ℕ} {ν : Measure (Fin D → ℝ)}
    (hν : IsProductMeasureMixture D L ν) : ν.restrict (hypercube D) = ν :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν.compl_hypercube_eq_zero)

/-- Every product-measure mixture `ν ∈ measureMixtureSet D L` is a Borel probability measure. -/
theorem IsProductMeasureMixture.isProbabilityMeasure {D L : ℕ} {ν : Measure (Fin D → ℝ)}
    (hν : IsProductMeasureMixture D L ν) : IsProbabilityMeasure ν := by
  refine ⟨?_⟩
  rw [← hν.restrict_hypercube_eq, Measure.restrict_apply_univ]
  exact hν.choose_spec.2.2

/-- Every product-measure mixture `ν ∈ measureMixtureSet D L` is a finite Borel measure. -/
theorem IsProductMeasureMixture.isFiniteMeasure {D L : ℕ} {ν : Measure (Fin D → ℝ)}
    (hν : IsProductMeasureMixture D L ν) : IsFiniteMeasure ν := by
  have := hν.isProbabilityMeasure; infer_instance

/-- For any `x ∈ hypercube D`, `0 < D`, and `0 < L`, `Measure.dirac x ∈ measureMixtureSet D L`. -/
theorem dirac_mem_measureMixtureSet {D L : ℕ} (hD : 0 < D) (hL : 0 < L)
    {x : Fin D → ℝ} (hx : x ∈ hypercube D) :
    Measure.dirac x ∈ measureMixtureSet D L := by
  let l0 : Fin L := ⟨0, hL⟩
  let m : Fin L → Fin D → Measure ℝ := fun l i ↦ if l = l0 then Measure.dirac (x i) else 0
  refine ⟨m, fun l i ↦ ?_, ?_, by simp [hx]⟩
  · by_cases hl : l = l0
    · simp only [m, hl, ↓reduceIte]; exact isUnitIntervalMeasure_dirac (mem_hypercube_iff.mp hx i)
    · simp only [m, hl, ↓reduceIte]; exact isUnitIntervalMeasure_zero
  · rw [Finset.sum_eq_single l0]
    · simp only [m, ↓reduceIte]
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.dirac_apply' x (MeasurableSet.univ_pi hs)]
      by_cases hmem : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hmem, Pi.one_apply, Finset.prod_eq_one]
        intro i _
        rw [Measure.dirac_apply' (x i) (hs i), Set.indicator_of_mem (hmem i trivial), Pi.one_apply]
      · rw [Set.indicator_of_notMem hmem]
        rw [Set.mem_univ_pi, not_forall] at hmem
        obtain ⟨i, hi⟩ := hmem
        refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
        rw [Measure.dirac_apply' (x i) (hs i), Set.indicator_of_notMem hi]
    · intro l _ hl
      simp only [m, hl, ↓reduceIte]
      ext s _
      refine measure_mono_null (Set.subset_univ s) ?_
      rw [Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩) (by simp)
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ l0))

/-- The measure-optimization objective `\int_{[-1, 1]^D} p(x) \, d\nu(x)` over `hypercube D`. -/
noncomputable def measurePolyObj {D : ℕ} (p : MvPolynomial (Fin D) ℝ)
    (ν : Measure (Fin D → ℝ)) : ℝ :=
  ∫ x in hypercube D, MvPolynomial.eval x p ∂ν

theorem measurePolyObj_def {D : ℕ} (p : MvPolynomial (Fin D) ℝ) (ν : Measure (Fin D → ℝ)) :
    measurePolyObj p ν = ∫ x in hypercube D, MvPolynomial.eval x p ∂ν := by rfl

/-- For `ν ∈ measureMixtureSet D L`, `measurePolyObj p ν` equals `∫ x, eval x p ∂ν`. -/
theorem IsProductMeasureMixture.measurePolyObj_eq_integral {D L : ℕ} {ν : Measure (Fin D → ℝ)}
    (hν : IsProductMeasureMixture D L ν) (p : MvPolynomial (Fin D) ℝ) :
    measurePolyObj p ν = ∫ x, MvPolynomial.eval x p ∂ν := by
  rw [measurePolyObj_def, hν.restrict_hypercube_eq]

/-- The truncated moment map `\zeta` sending `ν` to
`α ↦ ∫ x in hypercube D, ∏ i, x i ^ α.1 i ∂ν`. -/
noncomputable def momentMapζ {D : ℕ} (d : ℕ) (ν : Measure (Fin D → ℝ)) :
    SumOfSquares.BoundedDegreeIndex (Fin D) d → ℝ :=
  fun α ↦ ∫ x in hypercube D, (∏ i : Fin D, x i ^ α.1 i) ∂ν

theorem momentMapζ_def {D : ℕ} (d : ℕ) (ν : Measure (Fin D → ℝ)) :
    momentMapζ d ν = fun α ↦ ∫ x in hypercube D, (∏ i : Fin D, x i ^ α.1 i) ∂ν := by rfl

@[simp, grind =]
theorem momentMapζ_apply {D : ℕ} (d : ℕ) (ν : Measure (Fin D → ℝ))
    (α : SumOfSquares.BoundedDegreeIndex (Fin D) d) :
    momentMapζ d ν α = ∫ x in hypercube D, (∏ i : Fin D, x i ^ α.1 i) ∂ν := by rfl

/-- When `p.totalDegree ≤ d` and `IsFiniteMeasure ν`, `momentImageObj p (momentMapζ d ν)` equals
`measurePolyObj p ν`. -/
theorem momentImageObj_momentMapζ_eq {D d : ℕ} {p : MvPolynomial (Fin D) ℝ}
    (hp : p.totalDegree ≤ d) (ν : Measure (Fin D → ℝ)) [IsFiniteMeasure ν] :
    momentImageObj p (momentMapζ d ν) = measurePolyObj p ν := by
  have hcont : ∀ α : Fin D →₀ ℕ,
      Continuous (fun x : Fin D → ℝ ↦ p.coeff α * ∏ i : Fin D, x i ^ α i) := fun _ ↦ by fun_prop
  have hint : ∀ α : Fin D →₀ ℕ,
      Integrable (fun x : Fin D → ℝ ↦ p.coeff α * ∏ i : Fin D, x i ^ α i)
        (ν.restrict (hypercube D)) :=
    fun α ↦ (hcont α).continuousOn.integrableOn_compact (isCompact_hypercube D)
  have heval : (fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) =
      fun x ↦ ∑ α ∈ p.support, p.coeff α * ∏ i : Fin D, x i ^ α i := by
    ext x; rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1; exact Finsupp.prod_fintype α (fun i e ↦ x i ^ e) fun _ ↦ pow_zero _
  rw [measurePolyObj_def, heval, integral_finsetSum p.support fun α _ ↦ hint α]
  simp_rw [integral_const_mul]
  exact sum_boundedDegreeIndex_eq_sum_support hp
    fun α ↦ ∫ x in hypercube D, (∏ i : Fin D, x i ^ α i) ∂ν

/-- If `IsUnitIntervalMeasure m`, every continuous function on `ℝ` is integrable against `m`. -/
theorem IsUnitIntervalMeasure.integrable_of_continuous {m : Measure ℝ}
    (hm : IsUnitIntervalMeasure m) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f m := by
  have hfin : IsFiniteMeasure m := hm.1
  rw [← hm.restrict_Icc_eq]
  exact hf.continuousOn.integrableOn_compact isCompact_Icc

private lemma poly_sq_expand {n : ℕ} (c : Fin n → ℝ) (t : ℝ) :
    (∑ j : Fin n, c j * t ^ j.1) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, c i * c j * t ^ (i.1 + j.1) := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]; ring

/-- If `IsUnitIntervalMeasure m`, its truncated moment vector has positive semidefinite
`momentMatrixOneD`. -/
theorem IsUnitIntervalMeasure.posSemidef_momentMatrixOneD (d : ℕ) {m : Measure ℝ}
    (hm : IsUnitIntervalMeasure m) :
    (momentMatrixOneD d
      (fun k : Fin (2 * d + 1) ↦ ∫ t in Set.Icc (-1 : ℝ) 1, t ^ k.1 ∂m)).PosSemidef := by
  have hfin : IsFiniteMeasure m := hm.1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_momentMatrixOneD d _) fun c ↦ ?_
  rw [star_trivial, Matrix.dotProduct_mulVec]
  have hint : ∀ i j : Fin (d + 1),
      Integrable (fun t : ℝ ↦ c i * c j * t ^ (i.1 + j.1)) (m.restrict (Set.Icc (-1 : ℝ) 1)) :=
    fun i j ↦ (continuous_const.mul
      (continuous_pow (i.1 + j.1))).continuousOn.integrableOn_compact isCompact_Icc
  have hsum : c ᵥ* momentMatrixOneD d
        (fun k : Fin (2 * d + 1) ↦ ∫ t in Set.Icc (-1 : ℝ) 1, t ^ k.1 ∂m) ⬝ᵥ c =
      ∫ t in Set.Icc (-1 : ℝ) 1, (∑ j : Fin (d + 1), c j * t ^ j.1) ^ 2 ∂m := by
    simp_rw [poly_sq_expand c]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint _ j, integral_const_mul]
    rw [dotProduct, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.vecMul, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [momentMatrixOneD_apply]; ring
  rw [hsum]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- If `IsUnitIntervalMeasure m`, its truncated moment vector has positive semidefinite
`localizingMatrixBoxOneD`. -/
theorem IsUnitIntervalMeasure.posSemidef_localizingMatrixBoxOneD (d : ℕ) {m : Measure ℝ}
    (hm : IsUnitIntervalMeasure m) :
    (localizingMatrixBoxOneD d
      (fun k : Fin (2 * d + 1) ↦ ∫ t in Set.Icc (-1 : ℝ) 1, t ^ k.1 ∂m)).PosSemidef := by
  have hfin : IsFiniteMeasure m := hm.1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_localizingMatrixBoxOneD d _) fun c ↦ ?_
  rw [star_trivial, Matrix.dotProduct_mulVec]
  have hint : ∀ i j : Fin d,
      Integrable (fun t : ℝ ↦ c i * c j * (t ^ (i.1 + j.1) - t ^ (i.1 + j.1 + 2)))
        (m.restrict (Set.Icc (-1 : ℝ) 1)) :=
    fun i j ↦ (continuous_const.mul ((continuous_pow (i.1 + j.1)).sub
      (continuous_pow (i.1 + j.1 + 2)))).continuousOn.integrableOn_compact isCompact_Icc
  have hsum : c ᵥ* localizingMatrixBoxOneD d
        (fun k : Fin (2 * d + 1) ↦ ∫ t in Set.Icc (-1 : ℝ) 1, t ^ k.1 ∂m) ⬝ᵥ c =
      ∫ t in Set.Icc (-1 : ℝ) 1, (1 - t ^ 2) * (∑ j : Fin d, c j * t ^ j.1) ^ 2 ∂m := by
    have hsq : (fun t : ℝ ↦ (1 - t ^ 2) * (∑ j : Fin d, c j * t ^ j.1) ^ 2) =
        fun t ↦ ∑ i : Fin d, ∑ j : Fin d, c i * c j * (t ^ (i.1 + j.1) - t ^ (i.1 + j.1 + 2)) := by
      ext t; rw [poly_sq_expand c t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add (a := t) (m := i.1 + j.1) (n := 2)]; ring
    rw [hsq, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint _ j, integral_const_mul]
    rw [dotProduct, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.vecMul, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sub ((continuous_pow _).continuousOn.integrableOn_compact isCompact_Icc)
      ((continuous_pow _).continuousOn.integrableOn_compact isCompact_Icc),
      localizingMatrixBoxOneD_apply]
    ring
  rw [hsum]
  exact setIntegral_nonneg measurableSet_Icc fun t ht ↦
    mul_nonneg (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))) (sq_nonneg _)

/-- For any product mixture `ν = ∑ l, Measure.pi (m l)` with `∀ l i, IsUnitIntervalMeasure (m l i)`,
`momentMapζ d ν α` factors as `∑ l, ∏ i, ∫ t in Icc (-1) 1, t ^ α.1 i ∂(m l i)`. -/
theorem momentMapζ_sum_pi_eq {D d L : ℕ} {m : Fin L → Fin D → Measure ℝ}
    (hm : ∀ l i, IsUnitIntervalMeasure (m l i))
    (α : SumOfSquares.BoundedDegreeIndex (Fin D) d) :
    momentMapζ d (∑ l : Fin L, Measure.pi (m l)) α =
      ∑ l : Fin L, ∏ i : Fin D, ∫ t in Set.Icc (-1 : ℝ) 1, t ^ α.1 i ∂(m l i) := by
  have hfin : ∀ l i, IsFiniteMeasure (m l i) := fun l i ↦ (hm l i).1
  have hrest : (∑ l : Fin L, Measure.pi (m l)).restrict (hypercube D) =
      ∑ l : Fin L, Measure.pi (m l) := by
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
    rw [finset_sum_measure_apply]
    exact Finset.sum_eq_zero fun l _ ↦ measure_pi_compl_hypercube_eq_zero (hm l)
  rw [momentMapζ_apply, hrest, integral_finsetSum_measure fun l _ ↦
    Integrable.fintype_prod fun i ↦ (hm l i).integrable_of_continuous (continuous_pow _)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun i t ↦ t ^ α.1 i)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [(hm l i).restrict_Icc_eq]

/-- Every `ν ∈ measureMixtureSet D L` maps under `momentMapζ d` into `momentImageSet D d L`. -/
theorem momentMapζ_mem_momentImageSet {D d L : ℕ} {ν : Measure (Fin D → ℝ)}
    (hν : ν ∈ measureMixtureSet D L) : momentMapζ d ν ∈ momentImageSet D d L := by
  obtain ⟨m, hm, rfl, hmass⟩ := hν
  have hfin : ∀ l i, IsFiniteMeasure (m l i) := fun l i ↦ (hm l i).1
  let μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ :=
    fun l i k ↦ ∫ t in Set.Icc (-1 : ℝ) 1, t ^ k.1 ∂(m l i)
  refine ⟨μ, ⟨fun l i ↦ ⟨(hm l i).posSemidef_momentMatrixOneD d,
    (hm l i).posSemidef_localizingMatrixBoxOneD d⟩, ?_⟩, ?_⟩
  · have h0 : ∀ l i, μ l i 0 = (m l i).real (Set.Icc (-1 : ℝ) 1) := fun l i ↦ by simp [μ]
    simp_rw [h0]
    have hmass_real : ((∑ l : Fin L, Measure.pi (m l)) (hypercube D)).toReal = 1 := by
      rw [hmass, ENNReal.toReal_one]
    refine Eq.trans ?_ hmass_real
    rw [finset_sum_measure_apply, ENNReal.toReal_sum fun l _ ↦ measure_ne_top _ _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hypercube_def, Measure.pi_pi, ENNReal.toReal_prod]; rfl
  · ext α; rw [prodMomentMap_apply, momentMapζ_sum_pi_eq hm α]

private lemma abs_setIntegral_sub_le_of_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set X}
    (hle : μ.restrict s ≤ ν.restrict s) {f : X → ℝ}
    (hf_μ : Integrable f μ) (hf_ν : Integrable f ν) (hbdd : ∀ x, |f x| ≤ 1) :
    |∫ x in s, f x ∂ν - ∫ x in s, f x ∂μ| ≤ ν.real s - μ.real s := by
  let δ : Measure X := ν.restrict s - μ.restrict s
  have hadd : δ + μ.restrict s = ν.restrict s := Measure.sub_add_cancel_of_le hle
  have hf_νs : Integrable f (ν.restrict s) := hf_ν.integrableOn
  have hf_δ : Integrable f δ := hf_νs.mono_measure Measure.sub_le
  have hint_eq : ∫ x, f x ∂(ν.restrict s) = ∫ x, f x ∂δ + ∫ x, f x ∂(μ.restrict s) := by
    rw [← hadd, integral_add_measure hf_δ hf_μ.integrableOn]
  have hsub_eq : ∫ x in s, f x ∂ν - ∫ x in s, f x ∂μ = ∫ x, f x ∂δ := by linarith
  rw [hsub_eq, ← Real.norm_eq_abs]
  have hnorm : ‖∫ x, f x ∂δ‖ ≤ 1 * δ.real Set.univ :=
    norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hbdd x)
  rw [one_mul] at hnorm
  have h2 := congrArg ENNReal.toReal (show δ Set.univ + (μ.restrict s) Set.univ =
      (ν.restrict s) Set.univ by rw [← add_apply, hadd])
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h2
  have hδ_univ : δ.real Set.univ = ν.real s - μ.real s := by
    change (δ Set.univ).toReal = (ν s).toReal - (μ s).toReal; linarith
  exact hnorm.trans_eq hδ_univ

private lemma abs_integral_sub_le_tvDist_of_abs_le_one {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : X → ℝ}
    (hf_μ : Integrable f μ) (hf_ν : Integrable f ν) (hbdd : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ MeasureTheory.tvDist μ ν := by
  obtain ⟨s, hs⟩ := MeasureTheory.exists_isHahnDecomposition μ ν
  have hle_s : |∫ x in s, f x ∂μ - ∫ x in s, f x ∂ν| ≤ ν.real s - μ.real s := by
    rw [abs_sub_comm]; exact abs_setIntegral_sub_le_of_le hs.le_on hf_μ hf_ν hbdd
  have hle_sc : |∫ x in sᶜ, f x ∂μ - ∫ x in sᶜ, f x ∂ν| ≤ μ.real sᶜ - ν.real sᶜ :=
    abs_setIntegral_sub_le_of_le hs.ge_on_compl hf_ν hf_μ hbdd
  rw [hs.tvDist_eq, ← integral_add_compl hs.measurableSet hf_μ,
    ← integral_add_compl hs.measurableSet hf_ν]
  calc
    |(∫ x in s, f x ∂μ + ∫ x in sᶜ, f x ∂μ) - (∫ x in s, f x ∂ν + ∫ x in sᶜ, f x ∂ν)|
      = |(∫ x in s, f x ∂μ - ∫ x in s, f x ∂ν) + (∫ x in sᶜ, f x ∂μ - ∫ x in sᶜ, f x ∂ν)| := by
          ring_nf
    _ ≤ |∫ x in s, f x ∂μ - ∫ x in s, f x ∂ν| + |∫ x in sᶜ, f x ∂μ - ∫ x in sᶜ, f x ∂ν| :=
          abs_add_le _ _
    _ ≤ (ν.real s - μ.real s) + (μ.real sᶜ - ν.real sᶜ) := add_le_add hle_s hle_sc

/-- Total-variation Lipschitz bound for `momentMapζ`: for any two finite Borel measures `μ, ν` on
`Fin D → ℝ` and any multi-index `α : BoundedDegreeIndex (Fin D) d`,
`|momentMapζ d μ α - momentMapζ d ν α| ≤ tvDist μ ν`. -/
theorem abs_momentMapζ_sub_le_tvDist {D d : ℕ} (μ ν : Measure (Fin D → ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (α : SumOfSquares.BoundedDegreeIndex (Fin D) d) :
    |momentMapζ d μ α - momentMapζ d ν α| ≤ MeasureTheory.tvDist μ ν := by
  have hcont : Continuous (fun x : Fin D → ℝ ↦ ∏ i : Fin D, x i ^ α.1 i) := by fun_prop
  have hint_μ :
      Integrable (Set.indicator (hypercube D) fun x : Fin D → ℝ ↦ ∏ i : Fin D, x i ^ α.1 i) μ :=
    (integrable_indicator_iff (measurableSet_hypercube D)).mpr
      (hcont.continuousOn.integrableOn_compact (isCompact_hypercube D))
  have hint_ν :
      Integrable (Set.indicator (hypercube D) fun x : Fin D → ℝ ↦ ∏ i : Fin D, x i ^ α.1 i) ν :=
    (integrable_indicator_iff (measurableSet_hypercube D)).mpr
      (hcont.continuousOn.integrableOn_compact (isCompact_hypercube D))
  rw [momentMapζ_apply, momentMapζ_apply,
    ← integral_indicator (measurableSet_hypercube D),
    ← integral_indicator (measurableSet_hypercube D)]
  refine abs_integral_sub_le_tvDist_of_abs_le_one hint_μ hint_ν fun x ↦ ?_
  by_cases hx : x ∈ hypercube D
  · rw [Set.indicator_of_mem hx]
    exact abs_prod_pow_le_one_of_mem_hypercube hx (fun i ↦ α.1 i)
  · rw [Set.indicator_of_notMem hx, abs_zero]
    exact zero_le_one

/-- Continuity of `momentMapζ d` with respect to total variation `tvDist`: if `tvDist (μ k) ν → 0`
among finite measures, then `momentMapζ d (μ k) → momentMapζ d ν`. -/
theorem tendsto_momentMapζ_of_tendsto_tvDist {D d : ℕ} {ι : Type*} {l : Filter ι}
    {μ : ι → Measure (Fin D → ℝ)} {ν : Measure (Fin D → ℝ)}
    [∀ k, IsFiniteMeasure (μ k)] [IsFiniteMeasure ν]
    (h : Filter.Tendsto (fun k ↦ MeasureTheory.tvDist (μ k) ν) l (nhds 0)) :
    Filter.Tendsto (fun k ↦ momentMapζ d (μ k)) l (nhds (momentMapζ d ν)) := by
  rw [tendsto_pi_nhds]
  intro α
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with k hk
  rw [Real.dist_eq] at hk ⊢
  rw [sub_zero, abs_of_nonneg MeasureTheory.tvDist_nonneg] at hk
  exact (abs_momentMapζ_sub_le_tvDist (μ k) ν α).trans_lt hk

/-- When `0 < D` and `0 < L`, `measureMixtureSet D L` is nonempty (`Measure.dirac 0`). -/
theorem measureMixtureSet_nonempty {D L : ℕ} (hD : 0 < D) (hL : 0 < L) :
    (measureMixtureSet D L).Nonempty :=
  ⟨Measure.dirac 0, dirac_mem_measureMixtureSet hD hL (zero_mem_hypercube D)⟩

/-- When `0 < D` and `0 < L`, `momentImageSet D d L` is nonempty. -/
theorem momentImageSet_nonempty {D d L : ℕ} (hD : 0 < D) (hL : 0 < L) :
    (momentImageSet D d L).Nonempty :=
  ⟨prodMomentMap d (diracProductMoment d ⟨0, hL⟩ 0),
    diracProductMoment d ⟨0, hL⟩ 0,
    isMomentReformFeasible_diracProductMoment hD ⟨0, hL⟩ (zero_mem_hypercube D), rfl⟩

/-- Under `IsMomentReformFeasible D d 2 μ`, in positive dimension `0 < D` and `p.totalDegree ≤ d`,
the objective splits over `Fin 2` weighted by `productWeight μ l`. -/
theorem momentReformObj_eq_sum_productWeight_mul_scaled {D d : ℕ} (hD : 0 < D)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d)
    {μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ} (hμ : IsMomentReformFeasible D d 2 μ) :
    momentReformObj d 2 p μ =
      ∑ l : Fin 2, productWeight μ l * momentReformObj d 2 p (scaledSingleProductMoment μ l) := by
  classical
  simp_rw [momentReformObj_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hle : ∀ i, α i ≤ d := apply_le_of_mem_support_of_totalDegree_le hp hα
  have hrhs : (∑ l : Fin 2,
        productWeight μ l * (p.coeff α * prodMomentSum d (scaledSingleProductMoment μ l) α)) =
      p.coeff α * ∑ l : Fin 2,
        productWeight μ l * prodMomentSum d (scaledSingleProductMoment μ l) α := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrhs]
  congr 1
  rw [prodMomentSum_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : productWeight μ l = 0
  · rw [hl, zero_mul, prod_moment_eq_zero_of_productWeight_eq_zero hμ hl hle]
  · rw [prodMomentSum_scaledSingleProductMoment hD μ l α, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]

/-- Lower bound on `measurePolyObj p ν`: for any `ν ∈ measureMixtureSet D L`,
`polyMinValue D p ≤ measurePolyObj p ν`. -/
theorem polyMinValue_le_measurePolyObj {D L : ℕ} {p : MvPolynomial (Fin D) ℝ}
    {ν : Measure (Fin D → ℝ)} (hν : ν ∈ measureMixtureSet D L) :
    polyMinValue D p ≤ measurePolyObj p ν := by
  have hprob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hint : Integrable (fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) (ν.restrict (hypercube D)) :=
    (MvPolynomial.continuous_eval p).continuousOn.integrableOn_compact (isCompact_hypercube D)
  have hconst : Integrable (fun _ : Fin D → ℝ ↦ polyMinValue D p) (ν.restrict (hypercube D)) :=
    integrable_const _
  have hle := setIntegral_mono_on hconst hint (measurableSet_hypercube D)
    fun x hx ↦ polyMinValue_le_eval p hx
  have hmass : ν.real (hypercube D) = 1 := by
    change (ν (hypercube D)).toReal = 1
    rw [hν.choose_spec.2.2, ENNReal.toReal_one]
  simpa [measurePolyObj_def, hmass] using hle

end MeasureMixtures

/-! ### 5. Total-variation metric space of finite measures and continuous moment map -/

section TVMetricSpace

/-- The type of finite measures on a measurable space `X`, equipped with the total-variation metric
`dist μ ν = MeasureTheory.tvDist μ.measure ν.measure`. -/
@[ext]
structure TVFiniteMeasure (X : Type*) [MeasurableSpace X] where
  /-- Underlying measure on `X`. -/
  measure : Measure X
  /-- Witness that `measure` is finite. -/
  isFinite : IsFiniteMeasure measure

/-- Every `TVFiniteMeasure X` carries a canonical `IsFiniteMeasure` instance on `μ.measure`. -/
instance instIsFiniteMeasureTVFiniteMeasure {X : Type*} [MeasurableSpace X]
    (μ : TVFiniteMeasure X) : IsFiniteMeasure μ.measure :=
  μ.isFinite

/-- Metric space structure on `TVFiniteMeasure X` given by total-variation distance
`MeasureTheory.tvDist`. -/
noncomputable instance instMetricSpaceTVFiniteMeasure (X : Type*) [MeasurableSpace X] :
    MetricSpace (TVFiniteMeasure X) where
  dist μ ν := MeasureTheory.tvDist μ.measure ν.measure
  dist_self μ := MeasureTheory.tvDist_self μ.measure
  dist_comm μ ν := MeasureTheory.tvDist_comm μ.measure ν.measure
  dist_triangle μ ν ξ := MeasureTheory.tvDist_triangle μ.measure ν.measure ξ.measure
  eq_of_dist_eq_zero h := TVFiniteMeasure.ext (MeasureTheory.tvDist_eq_zero_iff.mp h)

@[simp, grind =]
theorem TVFiniteMeasure.dist_eq {X : Type*} [MeasurableSpace X] (μ ν : TVFiniteMeasure X) :
    dist μ ν = MeasureTheory.tvDist μ.measure ν.measure := by rfl

/-- The zero measure as an element of `TVFiniteMeasure X`. -/
def TVFiniteMeasure.zero (X : Type*) [MeasurableSpace X] : TVFiniteMeasure X :=
  ⟨0, inferInstance⟩

@[simp]
theorem TVFiniteMeasure.zero_measure (X : Type*) [MeasurableSpace X] :
    (TVFiniteMeasure.zero X).measure = 0 := by rfl

/-- The Dirac point mass at `x : X` as an element of `TVFiniteMeasure X`. -/
noncomputable def TVFiniteMeasure.dirac {X : Type*} [MeasurableSpace X] (x : X) :
    TVFiniteMeasure X :=
  ⟨Measure.dirac x, inferInstance⟩

@[simp]
theorem TVFiniteMeasure.dirac_measure {X : Type*} [MeasurableSpace X] (x : X) :
    (TVFiniteMeasure.dirac x).measure = Measure.dirac x := by rfl

/-- Bundling a product-measure mixture `ν` (`IsProductMeasureMixture D L ν`) into
`TVFiniteMeasure (Fin D → ℝ)`. -/
def IsProductMeasureMixture.toTVFiniteMeasure {D L : ℕ} {ν : Measure (Fin D → ℝ)}
    (hν : IsProductMeasureMixture D L ν) : TVFiniteMeasure (Fin D → ℝ) :=
  ⟨ν, hν.isFiniteMeasure⟩

@[simp]
theorem IsProductMeasureMixture.toTVFiniteMeasure_measure {D L : ℕ} {ν : Measure (Fin D → ℝ)}
    (hν : IsProductMeasureMixture D L ν) : hν.toTVFiniteMeasure.measure = ν := by rfl

/-- The subset `\mathcal{S}_L` inside the total-variation metric space
`TVFiniteMeasure (Fin D → ℝ)`. -/
@[expose]
def measureMixtureTVSet (D L : ℕ) : Set (TVFiniteMeasure (Fin D → ℝ)) :=
  {μ | μ.measure ∈ measureMixtureSet D L}

theorem measureMixtureTVSet_def (D L : ℕ) :
    measureMixtureTVSet D L = {μ | μ.measure ∈ measureMixtureSet D L} := by rfl

@[simp, grind =]
theorem mem_measureMixtureTVSet_iff {D L : ℕ} {μ : TVFiniteMeasure (Fin D → ℝ)} :
    μ ∈ measureMixtureTVSet D L ↔ μ.measure ∈ measureMixtureSet D L := by rfl

/-- When `0 < D` and `0 < L`, `measureMixtureTVSet D L` is nonempty (`TVFiniteMeasure.dirac 0`). -/
theorem measureMixtureTVSet_nonempty {D L : ℕ} (hD : 0 < D) (hL : 0 < L) :
    (measureMixtureTVSet D L).Nonempty :=
  ⟨TVFiniteMeasure.dirac 0, dirac_mem_measureMixtureSet hD hL (zero_mem_hypercube D)⟩

/-- The truncated moment map `\zeta` evaluated on `TVFiniteMeasure (Fin D → ℝ)`. -/
noncomputable def momentMapζTV {D : ℕ} (d : ℕ) (μ : TVFiniteMeasure (Fin D → ℝ)) :
    SumOfSquares.BoundedDegreeIndex (Fin D) d → ℝ :=
  momentMapζ d μ.measure

theorem momentMapζTV_def {D : ℕ} (d : ℕ) (μ : TVFiniteMeasure (Fin D → ℝ)) :
    momentMapζTV d μ = momentMapζ d μ.measure := by rfl

@[simp, grind =]
theorem momentMapζTV_apply {D : ℕ} (d : ℕ) (μ : TVFiniteMeasure (Fin D → ℝ))
    (α : SumOfSquares.BoundedDegreeIndex (Fin D) d) :
    momentMapζTV d μ α = momentMapζ d μ.measure α := by rfl

/-- `momentMapζTV d` is `1`-Lipschitz from the total-variation metric on
`TVFiniteMeasure (Fin D → ℝ)` to the supremum norm on bounded-degree moment vectors. -/
theorem lipschitzWith_momentMapζTV {D d : ℕ} :
    LipschitzWith 1 (momentMapζTV (D := D) d) := by
  refine LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_
  rw [NNReal.coe_one, one_mul, TVFiniteMeasure.dist_eq, dist_pi_le_iff MeasureTheory.tvDist_nonneg]
  intro α
  rw [Real.dist_eq, momentMapζTV_apply, momentMapζTV_apply]
  exact abs_momentMapζ_sub_le_tvDist μ.measure ν.measure α

/-- Continuity of `momentMapζTV d` with respect to the total-variation metric. -/
theorem continuous_momentMapζTV {D d : ℕ} :
    Continuous (momentMapζTV (D := D) d) :=
  lipschitzWith_momentMapζTV.continuous

end TVMetricSpace

end Papers.arxiv_2308_16731
