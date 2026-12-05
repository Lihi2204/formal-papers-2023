module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi, "Mixed-integer linearity in nonlinear optimization: a trust region approach",
arXiv:2310.17285 (v1), https://arxiv.org/abs/2310.17285. Original paper copyright (c) 2023 Alberto
De Marchi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate Decomposition and Partial-Localization Norms (`arXiv:2310.17285v1`)

This module formalizes the coordinate decomposition into real- and integer-constrained variables,
the continuous-subspace $\ell_\infty$ and $\ell_1$ seminorms, partial-localization norms
$\|\cdot\|_{\mathrm{PL}}$, norm equivalence constants, and the projected-gradient trust-region
step bound from Section 2.1 of Alberto De Marchi, *Mixed-integer linearity in nonlinear
optimization: a trust region approach* (`arXiv:2310.17285v1`):

- Coordinate projections `realPart` and `intPart` on `EuclideanSpace ℝ (Fin n)` relative to an
  integer-constrained index set `I : Finset (Fin n)`, orthogonality, Pythagorean inner product
  decomposition, and Euclidean nonexpansiveness.
- Continuous-variable seminorms `realInfNorm`, `realL1Norm`, and ambient $\ell_1$ norm `l1Norm`
  with equivalence bounds and Hölder pairing.
- Partial-localization seminorms `PLNorm n I`, upper and lower norm equivalences with
  `realInfNorm` and the Euclidean norm, the canonical polyhedral instances `plNormLInf` and
  `plNormL1`, and the projected-gradient trust-region step bound `seminorm_proj_step_le_two_mul`.

## Main declarations

- `Papers.«arxiv-2310.17285».realPart`, `Papers.«arxiv-2310.17285».intPart`,
  `Papers.«arxiv-2310.17285».realPart_apply`, `Papers.«arxiv-2310.17285».intPart_apply`,
  `Papers.«arxiv-2310.17285».realPart_add_intPart`,
  `Papers.«arxiv-2310.17285».inner_eq_inner_realPart_add_intPart`,
  `Papers.«arxiv-2310.17285».norm_realPart_le`, `Papers.«arxiv-2310.17285».norm_intPart_le`.
- `Papers.«arxiv-2310.17285».realInfNorm`, `Papers.«arxiv-2310.17285».realL1Norm`,
  `Papers.«arxiv-2310.17285».l1Norm`, `Papers.«arxiv-2310.17285».norm_le_l1Norm`,
  `Papers.«arxiv-2310.17285».l1Norm_le_sqrt_mul_norm`,
  `Papers.«arxiv-2310.17285».abs_inner_realPart_le_l1_mul_realInfNorm`.
- `Papers.«arxiv-2310.17285».PLNorm`, `Papers.«arxiv-2310.17285».PLNorm.exists_pos_le_realInfNorm`,
  `Papers.«arxiv-2310.17285».PLNorm.exists_pos_realInfNorm_le`,
  `Papers.«arxiv-2310.17285».PLNorm.exists_pos_norm_realPart_le`,
  `Papers.«arxiv-2310.17285».PLNorm.continuous`,
  `Papers.«arxiv-2310.17285».plNormLInf`, `Papers.«arxiv-2310.17285».plNormL1`,
  `Papers.«arxiv-2310.17285».seminorm_proj_step_le_two_mul`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2310.17285v1`),
Section 2.1 (partial localization $\normlp{\cdot}$, $\ell_1$ and $\ell_\infty$ specializations,
norm equivalence constant $c_{\mathrm{PL}}$, and projected-gradient step bound).

## Formalization notes

None in this module; see `Papers/arxiv-2310.17285/README.md` (`## Formalization Notes`) for
compiled-source discrepancies in downstream results.
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2310_17285

/-! ### Coordinate projections and continuous-variable norms -/

section Coordinates

variable {n : ℕ}

/-- Continuous linear projection onto the real-valued coordinates `i ∉ I`. -/
noncomputable def realPart (I : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ if i ∈ I then 0 else x i
      map_add' := fun x y ↦ by ext i; by_cases hi : i ∈ I <;> simp [hi]
      map_smul' := fun c x ↦ by ext i; by_cases hi : i ∈ I <;> simp [hi] }

/-- Continuous linear projection onto the integer-constrained coordinates `i ∈ I`. -/
noncomputable def intPart (I : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ if i ∈ I then x i else 0
      map_add' := fun x y ↦ by ext i; by_cases hi : i ∈ I <;> simp [hi]
      map_smul' := fun c x ↦ by ext i; by_cases hi : i ∈ I <;> simp [hi] }

@[simp, grind =]
theorem realPart_apply (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    realPart I x i = if i ∈ I then 0 else x i := by simp [realPart]

@[simp, grind =]
theorem intPart_apply (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    intPart I x i = if i ∈ I then x i else 0 := by simp [intPart]

@[simp]
theorem realPart_add_intPart (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    realPart I x + intPart I x = x := by ext i; by_cases hi : i ∈ I <;> simp [hi]

@[simp]
theorem realPart_realPart (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    realPart I (realPart I x) = realPart I x := by ext i; by_cases hi : i ∈ I <;> simp [hi]

@[simp]
theorem intPart_intPart (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    intPart I (intPart I x) = intPart I x := by ext i; by_cases hi : i ∈ I <;> simp [hi]

@[simp]
theorem realPart_intPart (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    realPart I (intPart I x) = 0 := by ext i; by_cases hi : i ∈ I <;> simp [hi]

@[simp]
theorem intPart_realPart (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    intPart I (realPart I x) = 0 := by ext i; by_cases hi : i ∈ I <;> simp [hi]

@[simp]
theorem inner_realPart_intPart (I : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪realPart I x, intPart I y⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i ∈ I <;> simp [hi]

@[simp]
theorem inner_intPart_realPart (I : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪intPart I x, realPart I y⟫_ℝ = 0 := by rw [real_inner_comm, inner_realPart_intPart]

@[simp]
theorem realPart_empty (x : EuclideanSpace ℝ (Fin n)) :
    realPart (∅ : Finset (Fin n)) x = x := by ext i; simp

@[simp]
theorem intPart_empty (x : EuclideanSpace ℝ (Fin n)) :
    intPart (∅ : Finset (Fin n)) x = 0 := by ext i; simp

/-- Symmetry of `realPart` with respect to the Euclidean inner product. -/
theorem inner_realPart_left (I : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪realPart I x, y⟫_ℝ = ⟪x, realPart I y⟫_ℝ := by
  simp only [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ I <;> simp [hi]

/-- Symmetry of `intPart` with respect to the Euclidean inner product. -/
theorem inner_intPart_left (I : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪intPart I x, y⟫_ℝ = ⟪x, intPart I y⟫_ℝ := by
  simp only [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ I <;> simp [hi]

/-- Pythagorean decomposition of the Euclidean inner product along `realPart` and `intPart`. -/
theorem inner_eq_inner_realPart_add_intPart (I : Finset (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = ⟪realPart I x, realPart I y⟫_ℝ + ⟪intPart I x, intPart I y⟫_ℝ := by
  conv_lhs => rw [← realPart_add_intPart I x, ← realPart_add_intPart I y]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_realPart_intPart,
    inner_intPart_realPart]
  ring

/-- `realPart` is nonexpansive for the Euclidean norm. -/
theorem norm_realPart_le (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖realPart I x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ by by_cases hi : i ∈ I <;> simp [hi, sq_nonneg]

/-- `intPart` is nonexpansive for the Euclidean norm. -/
theorem norm_intPart_le (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖intPart I x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ by by_cases hi : i ∈ I <;> simp [hi, sq_nonneg]

/-- The $\ell_\infty$ seminorm restricted to the real-valued coordinates `i ∉ I`. -/
@[expose] public def realInfNorm (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((Finset.univ.sup fun i : Fin n ↦ if i ∈ I then (0 : ℝ≥0) else ‖x i‖₊ : ℝ≥0) : ℝ)

/-- Definitional unfolding of `realInfNorm`. -/
theorem realInfNorm_def (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    realInfNorm I x =
      ((Finset.univ.sup fun i : Fin n ↦ if i ∈ I then (0 : ℝ≥0) else ‖x i‖₊ : ℝ≥0) : ℝ) := rfl

/-- The $\ell_1$ seminorm restricted to the real-valued coordinates `i ∉ I`. -/
@[expose] public def realL1Norm (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ∉ I), |x i|

/-- Definitional unfolding of `realL1Norm`. -/
theorem realL1Norm_def (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    realL1Norm I x = ∑ i ∈ Finset.univ.filter (· ∉ I), |x i| := rfl

/-- The ambient $\ell_1$ norm on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] public def l1Norm (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i : Fin n, |x i|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def (x : EuclideanSpace ℝ (Fin n)) : l1Norm x = ∑ i : Fin n, |x i| := rfl

private lemma abs_sub_le_of_seminorm {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hadd : ∀ u v, q (u + v) ≤ q u + q v) (hneg : ∀ u, q (-u) = q u)
    (x y : EuclideanSpace ℝ (Fin n)) : |q x - q y| ≤ q (x - y) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · simpa [sub_add_cancel] using sub_le_iff_le_add.mpr (hadd (x - y) y)
  · have h := hadd (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, hneg] at h
    linarith

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Subadditivity of `l1Norm`. -/
theorem l1Norm_add_le (x y : EuclideanSpace ℝ (Fin n)) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- Absolute homogeneity of `l1Norm`. -/
theorem l1Norm_smul (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm (α • x) = |α| * l1Norm x := by
  simp only [l1Norm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [abs_mul]

/-- `l1Norm x = 0` iff `x = 0`. -/
theorem l1Norm_eq_zero_iff (x : EuclideanSpace ℝ (Fin n)) : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact ⟨fun h ↦ by ext i; exact abs_eq_zero.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by simp [h]⟩

/-- Euclidean norm is bounded above by the $\ell_1$ norm: `‖x‖ ≤ l1Norm x`. -/
theorem norm_le_l1Norm (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ l1Norm x := by
  rw [← sq_le_sq₀ (norm_nonneg x) (l1Norm_nonneg x), EuclideanSpace.real_norm_sq_eq, l1Norm_def]
  calc ∑ i : Fin n, (x i) ^ 2
      = ∑ i : Fin n, |x i| * |x i| := Finset.sum_congr rfl fun i _ ↦ by rw [← sq, sq_abs]
    _ ≤ ∑ i : Fin n, |x i| * ∑ j : Fin n, |x j| := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j : Fin n ↦ |x j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
    _ = (∑ i : Fin n, |x i|) ^ 2 := by rw [← Finset.sum_mul, sq]

/-- Cauchy–Schwarz bound `l1Norm x ≤ √n * ‖x‖`. -/
theorem l1Norm_le_sqrt_mul_norm (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm x ≤ Real.sqrt n * ‖x‖ := by
  rw [← sq_le_sq₀ (l1Norm_nonneg x) (by positivity), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.real_norm_sq_eq, l1Norm_def]
  simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i|)

/-- Continuity of `l1Norm`. -/
theorem continuous_l1Norm : Continuous (l1Norm (n := n)) := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε / (Real.sqrt n + 1), by positivity, fun y hy ↦ ?_⟩
  have hneg : ∀ u : EuclideanSpace ℝ (Fin n), l1Norm (-u) = l1Norm u := fun u ↦ by
    simpa [neg_one_smul] using l1Norm_smul (-1) u
  rw [Real.dist_eq]
  calc |l1Norm y - l1Norm x| ≤ l1Norm (y - x) := abs_sub_le_of_seminorm l1Norm_add_le hneg y x
    _ ≤ Real.sqrt n * ‖y - x‖ := l1Norm_le_sqrt_mul_norm (y - x)
    _ < (Real.sqrt n + 1) * (ε / (Real.sqrt n + 1)) := by
        have hlt : ‖y - x‖ < ε / (Real.sqrt n + 1) := by simpa [dist_eq_norm] using hy
        nlinarith [norm_nonneg (y - x), Real.sqrt_nonneg n]
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Restriction inequality `realL1Norm I x ≤ l1Norm x`. -/
theorem realL1Norm_le_l1Norm (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    realL1Norm I x ≤ l1Norm x := by
  rw [realL1Norm_def, l1Norm_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _

/-- Nonnegativity of `realInfNorm`. -/
theorem realInfNorm_nonneg (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ realInfNorm I x := NNReal.coe_nonneg _

/-- Coordinate bound `|x i| ≤ realInfNorm I x` for `i ∉ I`. -/
theorem abs_le_realInfNorm {I : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hi : i ∉ I) : |x i| ≤ realInfNorm I x := by
  rw [realInfNorm_def]
  have hle : (if i ∈ I then (0 : ℝ≥0) else ‖x i‖₊) ≤
      Finset.univ.sup (fun j : Fin n ↦ if j ∈ I then (0 : ℝ≥0) else ‖x j‖₊) :=
    Finset.le_sup (f := fun j : Fin n ↦ if j ∈ I then (0 : ℝ≥0) else ‖x j‖₊) (Finset.mem_univ i)
  simpa [hi, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle

/-- Upper bound characterization for `realInfNorm`. -/
theorem realInfNorm_le_iff {I : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 ≤ r) :
    realInfNorm I x ≤ r ↔ ∀ i : Fin n, i ∉ I → |x i| ≤ r := by
  refine ⟨fun h i hi ↦ (abs_le_realInfNorm hi).trans h, fun h ↦ ?_⟩
  rw [realInfNorm_def]
  have hnn : (Finset.univ.sup fun i : Fin n ↦ if i ∈ I then (0 : ℝ≥0) else ‖x i‖₊) ≤
      ⟨r, hr⟩ := by
    refine Finset.sup_le fun i _ ↦ ?_
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte]; exact zero_le
    · simp only [hi, ↓reduceIte]; exact_mod_cast h i hi
  exact_mod_cast hnn

/-- `realInfNorm I x = 0` iff `realPart I x = 0`. -/
theorem realInfNorm_eq_zero_iff (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    realInfNorm I x = 0 ↔ realPart I x = 0 := by
  refine ⟨fun h ↦ by
    ext i; by_cases hi : i ∈ I
    · simp [hi]
    · simp [hi, abs_nonpos_iff.mp (h ▸ abs_le_realInfNorm hi)], fun h ↦ le_antisymm
    ((realInfNorm_le_iff le_rfl).mpr fun i hi ↦ by
      have hxi : x i = 0 := by simpa [hi] using congr_fun (congr_arg WithLp.ofLp h) i
      simp [hxi])
    (realInfNorm_nonneg I x)⟩

@[simp]
theorem realInfNorm_realPart (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    realInfNorm I (realPart I x) = realInfNorm I x := by
  rw [realInfNorm_def, realInfNorm_def]; congr 1
  exact Finset.sup_congr rfl fun i _ ↦ by by_cases hi : i ∈ I <;> simp [hi]

/-- Subadditivity of `realInfNorm`. -/
theorem realInfNorm_add_le (I : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    realInfNorm I (x + y) ≤ realInfNorm I x + realInfNorm I y := by
  refine (realInfNorm_le_iff (add_nonneg (realInfNorm_nonneg I x) (realInfNorm_nonneg I y))).mpr
    fun i hi ↦ (abs_add_le (x i) (y i)).trans
      (add_le_add (abs_le_realInfNorm hi) (abs_le_realInfNorm hi))

/-- Absolute homogeneity of `realInfNorm`. -/
theorem realInfNorm_smul (I : Finset (Fin n)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    realInfNorm I (α • x) = |α| * realInfNorm I x := by
  refine le_antisymm ((realInfNorm_le_iff (mul_nonneg (abs_nonneg α)
      (realInfNorm_nonneg I x))).mpr fun i hi ↦ ?_) ?_
  · calc |α * x i| = |α| * |x i| := abs_mul α (x i)
      _ ≤ |α| * realInfNorm I x := mul_le_mul_of_nonneg_left (abs_le_realInfNorm hi) (abs_nonneg α)
  · by_cases hα : α = 0
    · simp [hα, realInfNorm_nonneg]
    · have hpos : 0 < |α| := abs_pos.mpr hα
      rw [← le_div_iff₀' hpos]
      refine (realInfNorm_le_iff (div_nonneg (realInfNorm_nonneg I _) hpos.le)).mpr fun i hi ↦ ?_
      rw [le_div_iff₀' hpos, ← abs_mul]
      exact abs_le_realInfNorm (x := α • x) hi

/-- `realInfNorm I x ≤ ‖realPart I x‖`. -/
theorem realInfNorm_le_norm_realPart (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    realInfNorm I x ≤ ‖realPart I x‖ :=
  (realInfNorm_le_iff (norm_nonneg _)).mpr fun i hi ↦ by
    simpa [hi, Real.norm_eq_abs] using PiLp.norm_apply_le (realPart I x) i

/-- `realInfNorm I x ≤ ‖x‖`. -/
theorem realInfNorm_le_norm (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    realInfNorm I x ≤ ‖x‖ := (realInfNorm_le_norm_realPart I x).trans (norm_realPart_le I x)

/-- `‖realPart I x‖ ≤ √n * realInfNorm I x`. -/
theorem norm_realPart_le_sqrt_mul_realInfNorm (I : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖realPart I x‖ ≤ Real.sqrt n * realInfNorm I x := by
  have hrhs : 0 ≤ Real.sqrt n * realInfNorm I x :=
    mul_nonneg (Real.sqrt_nonneg _) (realInfNorm_nonneg I x)
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs, EuclideanSpace.norm_sq_eq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i : Fin n, ‖realPart I x i‖ ^ 2
      ≤ ∑ _i : Fin n, (realInfNorm I x) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i ∈ I
        · simp [hi, sq_nonneg]
        · simp only [realPart_apply, hi, ↓reduceIte, Real.norm_eq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) (realInfNorm_nonneg I x)).mpr (abs_le_realInfNorm hi)
    _ = (n : ℝ) * (realInfNorm I x) ^ 2 := by simp

/-- Continuity of `realInfNorm I`. -/
theorem continuous_realInfNorm (I : Finset (Fin n)) : Continuous (realInfNorm I) := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
  have hneg : ∀ u : EuclideanSpace ℝ (Fin n), realInfNorm I (-u) = realInfNorm I u := fun u ↦ by
    simpa [neg_one_smul] using realInfNorm_smul I (-1) u
  rw [Real.dist_eq]
  calc |realInfNorm I y - realInfNorm I x| ≤ realInfNorm I (y - x) :=
        abs_sub_le_of_seminorm (realInfNorm_add_le I) hneg y x
    _ ≤ ‖y - x‖ := realInfNorm_le_norm I (y - x)
    _ < ε := by simpa [dist_eq_norm] using hy

/-- Hölder $\ell_1$–$\ell_\infty$ pairing bound on the continuous coordinates. -/
theorem abs_inner_realPart_le_l1_mul_realInfNorm (I : Finset (Fin n))
    (g d : EuclideanSpace ℝ (Fin n)) :
    |⟪g, realPart I d⟫_ℝ| ≤ l1Norm g * realInfNorm I d := by
  rw [PiLp.inner_apply, l1Norm_def, Finset.sum_mul]
  calc |∑ i : Fin n, realPart I d i * g i|
      ≤ ∑ i : Fin n, |realPart I d i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, |g i| * realInfNorm I d := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i ∈ I
        · simp [hi, mul_nonneg (abs_nonneg _) (realInfNorm_nonneg I d)]
        · simp only [realPart_apply, hi, ↓reduceIte, abs_mul]; rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (abs_le_realInfNorm hi) (abs_nonneg _)

/-- Nonnegativity of `realL1Norm`. -/
theorem realL1Norm_nonneg (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ realL1Norm I x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Subadditivity of `realL1Norm`. -/
theorem realL1Norm_add_le (I : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    realL1Norm I (x + y) ≤ realL1Norm I x + realL1Norm I y := by
  simp only [realL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- Absolute homogeneity of `realL1Norm`. -/
theorem realL1Norm_smul (I : Finset (Fin n)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    realL1Norm I (α • x) = |α| * realL1Norm I x := by
  simp only [realL1Norm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [abs_mul]

@[simp]
theorem realL1Norm_realPart (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    realL1Norm I (realPart I x) = realL1Norm I x := by
  simp only [realL1Norm_def]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]

/-- `realL1Norm I x = 0` iff `realPart I x = 0`. -/
theorem realL1Norm_eq_zero_iff (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    realL1Norm I x = 0 ↔ realPart I x = 0 := by
  rw [realL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  refine ⟨fun h ↦ by
    ext i; by_cases hi : i ∈ I
    · simp [hi]
    · simp [hi, abs_eq_zero.mp (h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))],
    fun h i hi ↦ by
      have hi' : i ∉ I := (Finset.mem_filter.mp hi).2
      have hxi : x i = 0 := by simpa [hi'] using congr_fun (congr_arg WithLp.ofLp h) i
      simp [hxi]⟩

end Coordinates

/-! ### Partial-localization norms -/

section PLNormSection

variable {n : ℕ} {I : Finset (Fin n)}

/-- A partial-localization seminorm `‖·‖_PL` on `EuclideanSpace ℝ (Fin n)` relative to the
integer-constrained index set `I`: a norm on the continuous coordinates `i ∉ I` that ignores the
integer coordinates `i ∈ I`. -/
@[ext]
structure PLNorm (n : ℕ) (I : Finset (Fin n)) where
  /-- Underlying seminorm function. -/
  toFun : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonnegativity. -/
  nonneg' : ∀ x, 0 ≤ toFun x
  /-- Subadditivity (triangle inequality). -/
  add_le' : ∀ x y, toFun (x + y) ≤ toFun x + toFun y
  /-- Absolute homogeneity. -/
  smul' : ∀ (α : ℝ) x, toFun (α • x) = |α| * toFun x
  /-- Dependence solely on the continuous coordinates. -/
  map_realPart' : ∀ x, toFun (realPart I x) = toFun x
  /-- Positive definiteness on the continuous coordinates. -/
  eq_zero_iff' : ∀ x, toFun x = 0 ↔ realPart I x = 0

instance : CoeFun (PLNorm n I) (fun _ ↦ EuclideanSpace ℝ (Fin n) → ℝ) where
  coe p := p.toFun

namespace PLNorm

/-- Nonnegativity of a partial-localization norm. -/
theorem nonneg (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ p x := p.nonneg' x

/-- Subadditivity of a partial-localization norm. -/
theorem add_le (p : PLNorm n I) (x y : EuclideanSpace ℝ (Fin n)) : p (x + y) ≤ p x + p y :=
  p.add_le' x y

@[simp]
theorem map_smul (p : PLNorm n I) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    p (α • x) = |α| * p x := p.smul' α x

@[simp]
theorem map_realPart (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) :
    p (realPart I x) = p x := p.map_realPart' x

/-- Kernel characterization of a partial-localization norm. -/
theorem eq_zero_iff (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) :
    p x = 0 ↔ realPart I x = 0 := p.eq_zero_iff' x

@[simp] theorem map_zero (p : PLNorm n I) : p 0 = 0 := (p.eq_zero_iff 0).mpr (by simp)

@[simp]
theorem map_neg (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) : p (-x) = p x := by
  simpa [neg_one_smul] using p.map_smul (-1) x

/-- Symmetry `p (x - y) = p (y - x)`. -/
theorem map_sub_comm (p : PLNorm n I) (x y : EuclideanSpace ℝ (Fin n)) : p (x - y) = p (y - x) := by
  rw [← p.map_neg, neg_sub]

@[simp]
theorem map_intPart (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) : p (intPart I x) = 0 :=
  (p.eq_zero_iff _).mpr (realPart_intPart I x)

@[simp]
theorem map_add_intPart (p : PLNorm n I) (x y : EuclideanSpace ℝ (Fin n)) :
    p (x + intPart I y) = p x := by
  rw [← p.map_realPart, map_add, realPart_intPart, add_zero, p.map_realPart]

/-- Reverse triangle inequality `|p x - p y| ≤ p (x - y)`. -/
theorem abs_sub_le (p : PLNorm n I) (x y : EuclideanSpace ℝ (Fin n)) :
    |p x - p y| ≤ p (x - y) := abs_sub_le_of_seminorm p.add_le p.map_neg x y

/-- Triangle inequality for finite sums. -/
theorem sum_le {ι : Type*} (p : PLNorm n I) (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [p.add_le (f a) (∑ x ∈ s, f x), ih]

/-- Upper norm equivalence `p x ≤ C * realInfNorm I x` for some `C > 0`. -/
theorem exists_pos_le_realInfNorm (p : PLNorm n I) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin n), p x ≤ C * realInfNorm I x := by
  let C : ℝ := 1 + ∑ i ∈ Finset.univ.filter (· ∉ I), p (EuclideanSpace.single i 1)
  have hC : 0 < C := by
    linarith [Finset.sum_nonneg (s := Finset.univ.filter (· ∉ I))
      fun i _ ↦ p.nonneg (EuclideanSpace.single i 1)]
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hdecomp : realPart I x =
      ∑ i ∈ Finset.univ.filter (· ∉ I), x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    change realPart I x j =
      (WithLp.ofLp (∑ i ∈ Finset.univ.filter (· ∉ I), x i • EuclideanSpace.single i (1 : ℝ))) j
    rw [realPart_apply, WithLp.ofLp_sum, Finset.sum_apply]
    by_cases hj : j ∈ I
    · simp only [hj, ↓reduceIte]
      exact (Finset.sum_eq_zero fun i hi ↦ by
        simp [show j ≠ i from fun h ↦ (Finset.mem_filter.mp hi).2 (h ▸ hj)]).symm
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hj'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hj'
  calc p x = p (realPart I x) := (p.map_realPart x).symm
    _ = p (∑ i ∈ Finset.univ.filter (· ∉ I), x i • EuclideanSpace.single i 1) := by rw [hdecomp]
    _ ≤ ∑ i ∈ Finset.univ.filter (· ∉ I), p (x i • EuclideanSpace.single i 1) := p.sum_le _ _
    _ = ∑ i ∈ Finset.univ.filter (· ∉ I), |x i| * p (EuclideanSpace.single i 1) :=
        Finset.sum_congr rfl fun i _ ↦ p.map_smul _ _
    _ ≤ ∑ i ∈ Finset.univ.filter (· ∉ I), realInfNorm I x * p (EuclideanSpace.single i 1) :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_right (abs_le_realInfNorm (Finset.mem_filter.mp hi).2) (p.nonneg _)
    _ = (∑ i ∈ Finset.univ.filter (· ∉ I), p (EuclideanSpace.single i 1)) * realInfNorm I x := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ C * realInfNorm I x :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (realInfNorm_nonneg I x)

/-- Upper bound `p x ≤ C * ‖x‖` for some `C > 0`. -/
theorem exists_pos_le_norm (p : PLNorm n I) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin n), p x ≤ C * ‖x‖ := by
  obtain ⟨C, hC, hle⟩ := p.exists_pos_le_realInfNorm
  exact ⟨C, hC, fun x ↦ (hle x).trans (mul_le_mul_of_nonneg_left (realInfNorm_le_norm I x) hC.le)⟩

/-- Continuity of a partial-localization norm. -/
theorem continuous (p : PLNorm n I) : Continuous p := by
  obtain ⟨C, hC, hle⟩ := p.exists_pos_le_norm
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / C, div_pos hε hC, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  calc |p y - p x| ≤ p (y - x) := p.abs_sub_le y x
    _ ≤ C * ‖y - x‖ := hle (y - x)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hy) hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Lower norm equivalence `realInfNorm I x ≤ c * p x` for some `c > 0`
(the constant $c_{\mathrm{PL}}$). -/
theorem exists_pos_realInfNorm_le (p : PLNorm n I) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin n), realInfNorm I x ≤ c * p x := by
  by_cases hcont : ∃ i : Fin n, i ∉ I
  · obtain ⟨i₀, hi₀⟩ := hcont
    let S : Set (EuclideanSpace ℝ (Fin n)) := {u | realPart I u = u ∧ realInfNorm I u = 1}
    have hS_ne : S.Nonempty := by
      refine ⟨EuclideanSpace.single i₀ 1, ?_, ?_⟩
      · ext j; by_cases hj : j ∈ I
        · simp [hj, show j ≠ i₀ from fun h ↦ hi₀ (h ▸ hj)]
        · simp [hj]
      · refine le_antisymm ((realInfNorm_le_iff zero_le_one).mpr fun j _ ↦ ?_) ?_
        · by_cases hji : j = i₀ <;> simp [hji]
        · simpa using abs_le_realInfNorm (x := EuclideanSpace.single i₀ 1) hi₀
    have hS_closed : IsClosed S :=
      (isClosed_eq (realPart I).continuous continuous_id).inter
        (isClosed_eq (continuous_realInfNorm I) continuous_const)
    have hS_bdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨Real.sqrt n, fun u hu ↦ ?_⟩
      simpa [Metric.mem_closedBall, dist_zero_right, hu.1, hu.2] using
        norm_realPart_le_sqrt_mul_realInfNorm I u
    obtain ⟨u₀, hu₀, hmin⟩ :=
      (Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd).exists_isMinOn hS_ne
        p.continuous.continuousOn
    have hu₀_pos : 0 < p u₀ := by
      refine lt_of_le_of_ne (p.nonneg u₀) (Ne.symm fun h0 ↦ ?_)
      have hinf0 := (realInfNorm_eq_zero_iff I u₀).mpr ((p.eq_zero_iff u₀).mp h0)
      linarith [hu₀.2]
    refine ⟨1 / p u₀, div_pos one_pos hu₀_pos, fun x ↦ ?_⟩
    by_cases hx : realInfNorm I x = 0
    · rw [hx]; exact mul_nonneg (div_nonneg zero_le_one hu₀_pos.le) (p.nonneg x)
    · have hx_pos : 0 < realInfNorm I x := lt_of_le_of_ne (realInfNorm_nonneg I x) (Ne.symm hx)
      let u : EuclideanSpace ℝ (Fin n) := (realInfNorm I x)⁻¹ • realPart I x
      have huS : u ∈ S := ⟨by simp [u], by
        rw [realInfNorm_smul, abs_of_pos (inv_pos.mpr hx_pos), realInfNorm_realPart,
          inv_mul_cancel₀ hx_pos.ne']⟩
      have hpu : p u₀ ≤ p u := hmin huS
      rw [p.map_smul, abs_of_pos (inv_pos.mpr hx_pos), p.map_realPart] at hpu
      have hmul : p u₀ * realInfNorm I x ≤ p x := by
        simpa [inv_mul_eq_div, div_mul_cancel₀ _ hx_pos.ne'] using
          mul_le_mul_of_nonneg_right hpu hx_pos.le
      rwa [one_div, inv_mul_eq_div, le_div_iff₀' hu₀_pos]
  · push Not at hcont
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    have h0 : realInfNorm I x = 0 := le_antisymm
      ((realInfNorm_le_iff le_rfl).mpr fun i hi ↦ False.elim (hi (hcont i)))
      (realInfNorm_nonneg I x)
    rw [h0, one_mul]; exact p.nonneg x

/-- Lower norm equivalence `‖realPart I x‖ ≤ c * p x` for some `c > 0`. -/
theorem exists_pos_norm_realPart_le (p : PLNorm n I) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖realPart I x‖ ≤ c * p x := by
  obtain ⟨c, hc, hle⟩ := p.exists_pos_realInfNorm_le
  refine ⟨(Real.sqrt n + 1) * c, mul_pos (by positivity) hc, fun x ↦ ?_⟩
  calc ‖realPart I x‖ ≤ Real.sqrt n * realInfNorm I x := norm_realPart_le_sqrt_mul_realInfNorm I x
    _ ≤ (Real.sqrt n + 1) * realInfNorm I x :=
        mul_le_mul_of_nonneg_right (by linarith) (realInfNorm_nonneg I x)
    _ ≤ (Real.sqrt n + 1) * (c * p x) := mul_le_mul_of_nonneg_left (hle x) (by positivity)
    _ = (Real.sqrt n + 1) * c * p x := by ring

end PLNorm

/-- The canonical polyhedral $\ell_\infty$ partial-localization norm. -/
@[expose] def plNormLInf (n : ℕ) (I : Finset (Fin n)) : PLNorm n I where
  toFun := realInfNorm I; nonneg' := realInfNorm_nonneg I; add_le' := realInfNorm_add_le I
  smul' := realInfNorm_smul I; map_realPart' := realInfNorm_realPart I
  eq_zero_iff' := realInfNorm_eq_zero_iff I

@[simp, grind =]
theorem plNormLInf_apply (n : ℕ) (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    plNormLInf n I x = realInfNorm I x := rfl

/-- The canonical polyhedral $\ell_1$ partial-localization norm. -/
@[expose] def plNormL1 (n : ℕ) (I : Finset (Fin n)) : PLNorm n I where
  toFun := realL1Norm I; nonneg' := realL1Norm_nonneg I; add_le' := realL1Norm_add_le I
  smul' := realL1Norm_smul I; map_realPart' := realL1Norm_realPart I
  eq_zero_iff' := realL1Norm_eq_zero_iff I

@[simp, grind =]
theorem plNormL1_apply (n : ℕ) (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    plNormL1 n I x = realL1Norm I x := rfl

end PLNormSection

section ProjBound

/-- Projected-gradient trust-region-like bound: for any seminorm `q` on `EuclideanSpace ℝ (Fin n)`
and any `xplus ∈ X` minimizing `y ↦ q (xbar - γ • gradient f xbar - y)` over `X` with `xbar ∈ X`
and `0 ≤ γ`, both `q (xplus - xbar + γ • gradient f xbar) ≤ γ * q (gradient f xbar)` and
`q (xplus - xbar) ≤ 2 * γ * q (gradient f xbar)` hold. -/
theorem seminorm_proj_step_le_two_mul {n : ℕ}
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar xplus : EuclideanSpace ℝ (Fin n)} {γ : ℝ} :
    q 0 = 0 → (∀ u v, q (u + v) ≤ q u + q v) → (∀ (α : ℝ) u, q (α • u) = |α| * q u) →
    xbar ∈ X → xplus ∈ X → 0 ≤ γ →
    (∀ y ∈ X, q (xbar - γ • gradient f xbar - xplus) ≤ q (xbar - γ • gradient f xbar - y)) →
    q (xplus - xbar + γ • gradient f xbar) ≤ γ * q (gradient f xbar) ∧
      q (xplus - xbar) ≤ 2 * γ * q (gradient f xbar) := by
  intro _ hq_add hq_smul hxbar _ hγ hopt
  have hneg : ∀ u, q (-u) = q u := fun u ↦ by simpa [neg_one_smul] using hq_smul (-1) u
  have h1 : q (xplus - xbar + γ • gradient f xbar) ≤ γ * q (gradient f xbar) := by
    have hstep := hopt xbar hxbar
    have heq1 : xbar - γ • gradient f xbar - xplus = -(xplus - xbar + γ • gradient f xbar) := by
      abel
    have heq2 : xbar - γ • gradient f xbar - xbar = (-γ) • gradient f xbar := by
      rw [neg_smul]; abel
    rwa [heq1, hneg, heq2, hq_smul, abs_neg, abs_of_nonneg hγ] at hstep
  refine ⟨h1, ?_⟩
  have hsplit : xplus - xbar =
      (xplus - xbar + γ • gradient f xbar) + (-γ) • gradient f xbar := by rw [neg_smul]; abel
  calc q (xplus - xbar)
      = q ((xplus - xbar + γ • gradient f xbar) + (-γ) • gradient f xbar) := by
        conv_lhs => rw [hsplit]
    _ ≤ q (xplus - xbar + γ • gradient f xbar) + q ((-γ) • gradient f xbar) := hq_add _ _
    _ ≤ γ * q (gradient f xbar) + γ * q (gradient f xbar) := by
        rw [hq_smul, abs_neg, abs_of_nonneg hγ]; linarith [h1]
    _ = 2 * γ * q (gradient f xbar) := by ring

end ProjBound

end Papers.arxiv_2310_17285
