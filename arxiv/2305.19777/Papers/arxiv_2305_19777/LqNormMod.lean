module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yael Eisenberg, Itamar Rot, and Muli Safra, "On the Shortest Lattice Vector vs. the Shortest
Basis", arXiv:2305.19777 (v1), https://arxiv.org/abs/2305.19777v1. Original paper copyright (c) 2023
Yael Eisenberg, Itamar Rot, and Muli Safra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Floor.Defs

/-!
# $\ell^q$ Norms, Open Balls, and Modular $\ell^q$ Distances on $\mathbb{R}^n$

This module formalizes Section 2.1 (`main.tex:301–323`) of Yael Eisenberg, Itamar Rot, and Muli
Safra, *On the Shortest Lattice Vector vs. the Shortest Basis*, `arXiv:2305.19777v1`: the $\ell^q$
norm `lqNorm` and centralized open $\ell^q$ ball `lqOpenBall` on `Fin n → ℝ`, the scalar modular
distance `absMod` from $m\mathbb{Z}$, and the $\ell^q$ norm modulo $m$ (`lqNormMod`) measuring the
$\ell^q$ distance to $m\mathbb{Z}^n$.

## Main declarations

- **$\ell^q$ norms and balls**: `lqNorm`, `lqNorm_def`, `lqNorm_of_one_le`, `lqNorm_nonneg`,
  `lqNorm_zero`, `lqNorm_neg`, `lqNorm_smul`, `lqNorm_add_le`, `lqNorm_eq_zero_iff`,
  `lqNorm_pos_iff`, `lqNorm_eq_sum_rpow`, `lqNorm_pow_eq_sum`, `lqNorm_pow_le_iff`,
  `lqNorm_pow_lt_iff`, `lqNorm_one_eq_sum`, `lqNorm_two_eq_euclidean`, `lqNorm_single`,
  `abs_le_lqNorm`, `lqNorm_le_lqNorm_of_abs_le`, `lqNorm_eq_lqNorm_iff_of_abs_le`,
  `lqNorm_lt_lqNorm_of_abs_le_of_lt`, `lqOpenBall`, `lqOpenBall_def`, `mem_lqOpenBall_iff`.
- **Scalar distance modulo $m$**: `absMod`, `absMod_def`, `absMod_nonneg`, `absMod_le_abs`,
  `absMod_zero_right`, `absMod_zero_left`, `absMod_neg_left`, `absMod_neg`, `absMod_add_int_mul`,
  `absMod_int_mul`, `exists_int_abs_sub_mul_eq_absMod`, `absMod_le_half`, `absMod_eq_abs_iff`,
  `absMod_intCast_eq_abs_iff`, `absMod_intCast_eq_iff_modeq`, `absMod_intCast_eq_zero_iff_dvd`,
  `one_le_absMod_intCast_of_not_dvd`.
- **$\ell^q$ norm modulo $m$**: `lqNormMod`, `lqNormMod_def`, `lqNormMod_nonneg`,
  `lqNormMod_eq_sum_rpow`, `lqNormMod_pow_eq_sum`, `lqNormMod_neg`, `lqNormMod_add_int_mul`,
  `lqNormMod_eq_sInf_dist`, `lqNormMod_le_lqNorm`, `lqNormMod_eq_lqNorm_iff`,
  `lqNormMod_intCast_eq_lqNorm_iff`.

## Source correspondence

Corresponds to Section 2.1 of `main.tex` (`arXiv:2305.19777v1`):
- `main.tex:303–306` ($\ell^q$ norm and open ball $\mathcal{B}_q(r)$): `lqNorm`, `lqOpenBall`.
- `main.tex:309–323` ($\ell^q$ norm modulo $m$): `absMod`, `lqNormMod`,
  `absMod_intCast_eq_iff_modeq`, `lqNormMod_eq_sInf_dist`, `lqNormMod_le_lqNorm`,
  `lqNormMod_eq_lqNorm_iff`, `lqNormMod_intCast_eq_lqNorm_iff`.

## Formalization Notes

Minor statement clarifications in Section 2.1 of `arXiv:2305.19777v1`:
- On `main.tex:313`, the inline formula writes $|\alpha|_m = \min_{z \in \mathbb{Z}} |\alpha - z|$,
  omitting the factor $m$ described in the surrounding prose (`main.tex:311–312, 319`, distance to
  $m\mathbb{Z}^n$); `absMod` formalizes $\inf_{z \in \mathbb{Z}} |\alpha - z m|$.
- On `main.tex:315`, the equivalence $|\alpha|_m = k \iff \alpha \bmod m = \pm k$ requires
  $0 \le k \le m / 2$ (`absMod_intCast_eq_iff_modeq`).
- On `main.tex:322`, for general $\boldsymbol{x} \in \mathbb{R}^n$ and $m > 0$,
  $\|\boldsymbol{x} \bmod m\|_q = \|\boldsymbol{x}\|_q$ holds iff
  $\boldsymbol{x} \in [-m/2, m/2]^n$ (`lqNormMod_eq_lqNorm_iff`), specializing to
  $[-(m-1)/2, (m-1)/2]^n$ for integer vectors and odd $m$ (`lqNormMod_intCast_eq_lqNorm_iff`).
-/

public section

open Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_19777

/-! ## $\ell^q$ Norm and Open Balls on $\mathbb{R}^n$ -/

/-- The $\ell^q$ norm of `x : Fin n → ℝ` for `1 ≤ q` (taking value `0` when `q = 0`), defined via
the canonical `PiLp (q : ℝ≥0∞)` norm without requiring a `Fact` typeclass parameter. -/
noncomputable def lqNorm (q : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if hq : 1 ≤ q then
    let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
    ‖(WithLp.toLp (q : ℝ≥0∞) x : PiLp (q : ℝ≥0∞) (fun _ : Fin n ↦ ℝ))‖
  else 0

theorem lqNorm_def (q : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    lqNorm q x =
      if hq : 1 ≤ q then
        let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
        ‖(WithLp.toLp (q : ℝ≥0∞) x : PiLp (q : ℝ≥0∞) (fun _ : Fin n ↦ ℝ))‖
      else 0 := by rfl

/-- For `1 ≤ q`, `lqNorm q x` agrees with the norm on `PiLp (q : ℝ≥0∞)`. -/
theorem lqNorm_of_one_le {q n : ℕ} (hq : 1 ≤ q) (x : Fin n → ℝ) :
    lqNorm q x = ‖(WithLp.toLp (q : ℝ≥0∞) x : PiLp (q : ℝ≥0∞) (fun _ : Fin n ↦ ℝ))‖ :=
  dite_eq_left hq

/-- `lqNorm` is nonnegative for all `q : ℕ`. -/
theorem lqNorm_nonneg (q : ℕ) {n : ℕ} (x : Fin n → ℝ) : 0 ≤ lqNorm q x := by
  by_cases hq : 1 ≤ q
  · have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
    exact (lqNorm_of_one_le hq x).symm ▸ norm_nonneg _
  · simp [lqNorm, hq]

@[simp, grind =]
theorem lqNorm_zero (q : ℕ) {n : ℕ} : lqNorm q (0 : Fin n → ℝ) = 0 := by
  by_cases hq : 1 ≤ q
  · have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
    rw [lqNorm_of_one_le hq, WithLp.toLp_zero, norm_zero]
  · simp [lqNorm, hq]

@[simp, grind =]
theorem lqNorm_neg (q : ℕ) {n : ℕ} (x : Fin n → ℝ) : lqNorm q (-x) = lqNorm q x := by
  by_cases hq : 1 ≤ q
  · have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
    rw [lqNorm_of_one_le hq, lqNorm_of_one_le hq, WithLp.toLp_neg, norm_neg]
  · simp [lqNorm, hq]

/-- Positive homogeneity of `lqNorm` for `1 ≤ q`. -/
theorem lqNorm_smul {q n : ℕ} (hq : 1 ≤ q) (c : ℝ) (x : Fin n → ℝ) :
    lqNorm q (c • x) = |c| * lqNorm q x := by
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  rw [lqNorm_of_one_le hq, lqNorm_of_one_le hq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- Triangle inequality for `lqNorm` when `1 ≤ q`. -/
theorem lqNorm_add_le {q n : ℕ} (hq : 1 ≤ q) (x y : Fin n → ℝ) :
    lqNorm q (x + y) ≤ lqNorm q x + lqNorm q y := by
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  rw [lqNorm_of_one_le hq, lqNorm_of_one_le hq, lqNorm_of_one_le hq, WithLp.toLp_add]
  exact norm_add_le _ _

/-- For `1 ≤ q`, the $\ell^q$ norm vanishes if and only if the vector is zero. -/
theorem lqNorm_eq_zero_iff {q n : ℕ} (hq : 1 ≤ q) {x : Fin n → ℝ} :
    lqNorm q x = 0 ↔ x = 0 := by
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  rw [lqNorm_of_one_le hq, norm_eq_zero, WithLp.toLp_eq_zero]

/-- For `1 ≤ q`, the $\ell^q$ norm is strictly positive if and only if the vector is nonzero. -/
theorem lqNorm_pos_iff {q n : ℕ} (hq : 1 ≤ q) {x : Fin n → ℝ} :
    0 < lqNorm q x ↔ x ≠ 0 := by
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  rw [lqNorm_of_one_le hq, norm_pos_iff, Ne, WithLp.toLp_eq_zero]

/-- Explicit coordinate formula `(∑ i, |x i| ^ q) ^ (1 / q)` for `lqNorm` when `1 ≤ q`. -/
theorem lqNorm_eq_sum_rpow {q n : ℕ} (hq : 1 ≤ q) (x : Fin n → ℝ) :
    lqNorm q x = (∑ i, |x i| ^ q) ^ (1 / (q : ℝ)) := by
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  rw [lqNorm_of_one_le hq, PiLp.norm_eq_of_nat q rfl]
  simp [Real.norm_eq_abs]

/-- For `1 ≤ q`, the `q`-th power of the $\ell^q$ norm is the sum of `|x i| ^ q`. -/
theorem lqNorm_pow_eq_sum {q n : ℕ} (hq : 1 ≤ q) (x : Fin n → ℝ) :
    lqNorm q x ^ q = ∑ i, |x i| ^ q := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : 0 ≤ ∑ i, |x i| ^ q := Finset.sum_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) _
  rw [lqNorm_eq_sum_rpow hq, ← Real.rpow_natCast, ← Real.rpow_mul hsum, one_div_mul_cancel hq0,
    Real.rpow_one]

/-- For `1 ≤ q` and `0 ≤ r`, `lqNorm q x ≤ r` is equivalent to `∑ i, |x i| ^ q ≤ r ^ q`. -/
theorem lqNorm_pow_le_iff {q n : ℕ} (hq : 1 ≤ q) (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    lqNorm q x ≤ r ↔ ∑ i, |x i| ^ q ≤ r ^ q := by
  rw [← lqNorm_pow_eq_sum hq]
  exact ⟨fun h ↦ pow_le_pow_left₀ (lqNorm_nonneg q x) h q,
    fun h ↦ le_of_pow_le_pow_left₀ (by omega : q ≠ 0) hr h⟩

/-- For `1 ≤ q` and `0 ≤ r`, `lqNorm q x < r` is equivalent to `∑ i, |x i| ^ q < r ^ q`. -/
theorem lqNorm_pow_lt_iff {q n : ℕ} (hq : 1 ≤ q) (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    lqNorm q x < r ↔ ∑ i, |x i| ^ q < r ^ q := by
  rw [← lqNorm_pow_eq_sum hq]
  exact ⟨fun h ↦ pow_lt_pow_left₀ h (lqNorm_nonneg q x) (by omega : q ≠ 0),
    fun h ↦ lt_of_pow_lt_pow_left₀ q hr h⟩

/-- The $\ell^1$ norm equals the sum of coordinate absolute values. -/
theorem lqNorm_one_eq_sum {n : ℕ} (x : Fin n → ℝ) : lqNorm 1 x = ∑ i, |x i| := by
  rw [lqNorm_eq_sum_rpow le_rfl]; simp

/-- The $\ell^2$ norm agrees with the norm on `EuclideanSpace ℝ (Fin n)`. -/
theorem lqNorm_two_eq_euclidean {n : ℕ} (x : Fin n → ℝ) :
    lqNorm 2 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  rw [lqNorm_of_one_le (by decide : 1 ≤ 2)]; rfl

@[simp]
theorem lqNorm_single {q n : ℕ} (hq : 1 ≤ q) (i : Fin n) (c : ℝ) :
    lqNorm q (Pi.single i c) = |c| := by
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  rw [lqNorm_of_one_le hq, PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs]

/-- Coordinate bound `|x i| ≤ lqNorm q x` for `1 ≤ q`. -/
theorem abs_le_lqNorm {q n : ℕ} (hq : 1 ≤ q) (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ lqNorm q x := by
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  rw [lqNorm_of_one_le hq, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (WithLp.toLp (q : ℝ≥0∞) x) i

/-- Coordinatewise monotonicity of `lqNorm` for `1 ≤ q`. -/
theorem lqNorm_le_lqNorm_of_abs_le {q n : ℕ} (hq : 1 ≤ q) {x y : Fin n → ℝ}
    (hxy : ∀ i, |x i| ≤ |y i|) : lqNorm q x ≤ lqNorm q y := by
  rw [lqNorm_eq_sum_rpow hq, lqNorm_eq_sum_rpow hq]
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hxy i) q) (by positivity)

/-- Equality characterization under coordinatewise domination `|x i| ≤ |y i|` (`1 ≤ q`). -/
theorem lqNorm_eq_lqNorm_iff_of_abs_le {q n : ℕ} (hq : 1 ≤ q) {x y : Fin n → ℝ}
    (hxy : ∀ i, |x i| ≤ |y i|) : lqNorm q x = lqNorm q y ↔ ∀ i, |x i| = |y i| := by
  refine ⟨fun heq i ↦ ?_, fun heq ↦ by simp_rw [lqNorm_eq_sum_rpow hq, heq]⟩
  have hsum : ∑ j, (|y j| ^ q - |x j| ^ q) = 0 := by
    rw [Finset.sum_sub_distrib, ← lqNorm_pow_eq_sum hq y, ← lqNorm_pow_eq_sum hq x, heq, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr
    (pow_le_pow_left₀ (abs_nonneg _) (hxy j) q)).mp hsum i (Finset.mem_univ i)
  exact ((pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) (by omega : q ≠ 0)).mp
    (sub_eq_zero.mp hzero)).symm

/-- Strict coordinatewise inequality at one index implies strict $\ell^q$ norm inequality
(`1 ≤ q`). -/
theorem lqNorm_lt_lqNorm_of_abs_le_of_lt {q n : ℕ} (hq : 1 ≤ q) {x y : Fin n → ℝ}
    (hxy : ∀ i, |x i| ≤ |y i|) {i₀ : Fin n} (hlt : |x i₀| < |y i₀|) :
    lqNorm q x < lqNorm q y := by
  refine lt_of_le_of_ne (lqNorm_le_lqNorm_of_abs_le hq hxy) fun heq ↦ ?_
  exact hlt.ne ((lqNorm_eq_lqNorm_iff_of_abs_le hq hxy).mp heq i₀)

/-- The centralized open $\ell^q$ ball of radius `r` in `ℝⁿ`. -/
def lqOpenBall (q n : ℕ) (r : ℝ) : Set (Fin n → ℝ) := {x | lqNorm q x < r}

theorem lqOpenBall_def (q n : ℕ) (r : ℝ) : lqOpenBall q n r = {x | lqNorm q x < r} := by rfl

@[simp, grind =]
theorem mem_lqOpenBall_iff {q n : ℕ} {r : ℝ} {x : Fin n → ℝ} :
    x ∈ lqOpenBall q n r ↔ lqNorm q x < r := by rfl

/-! ## Scalar and $\ell^q$ Distance Modulo $m$ -/

/-- The distance of `α : ℝ` from the scaled integer lattice `mℤ`, `inf_{z ∈ ℤ} |α - z * m|`. -/
noncomputable def absMod (m α : ℝ) : ℝ := sInf ((fun z : ℤ ↦ |α - z * m|) '' Set.univ)

theorem absMod_def (m α : ℝ) : absMod m α = sInf ((fun z : ℤ ↦ |α - z * m|) '' Set.univ) := by rfl

private lemma absMod_le_abs_sub_mul (m α : ℝ) (z : ℤ) : absMod m α ≤ |α - z * m| :=
  csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _⟩ ⟨z, Set.mem_univ z, rfl⟩

/-- `absMod` is always nonnegative. -/
theorem absMod_nonneg (m α : ℝ) : 0 ≤ absMod m α :=
  Real.sInf_nonneg (by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _)

/-- `absMod m α` is bounded above by `|α|`. -/
theorem absMod_le_abs (m α : ℝ) : absMod m α ≤ |α| := by simpa using absMod_le_abs_sub_mul m α 0

@[simp]
theorem absMod_zero_right (m : ℝ) : absMod m 0 = 0 :=
  le_antisymm ((absMod_le_abs m 0).trans (by simp)) (absMod_nonneg m 0)

@[simp]
theorem absMod_zero_left (α : ℝ) : absMod 0 α = |α| :=
  le_antisymm (absMod_le_abs 0 α)
    (le_csInf ⟨|α|, 0, Set.mem_univ 0, by simp⟩ (by rintro _ ⟨_, -, rfl⟩; simp))

@[simp]
theorem absMod_neg_left (m α : ℝ) : absMod (-m) α = absMod m α := by
  rw [absMod_def, absMod_def]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_univ, true_and]
  refine ⟨?_, ?_⟩ <;> rintro ⟨z, rfl⟩ <;> exact ⟨-z, by simp⟩

@[simp, grind =]
theorem absMod_neg (m α : ℝ) : absMod m (-α) = absMod m α := by
  rw [absMod_def, absMod_def]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_univ, true_and]
  refine ⟨?_, ?_⟩ <;> rintro ⟨z, rfl⟩ <;> refine ⟨-z, ?_⟩ <;>
    (rw [Int.cast_neg, ← abs_neg]; ring_nf)

@[simp]
theorem absMod_add_int_mul (m α : ℝ) (z : ℤ) : absMod m (α + z * m) = absMod m α := by
  rw [absMod_def, absMod_def]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_univ, true_and]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w - z, by rw [← hw, Int.cast_sub]; ring_nf⟩,
    fun ⟨w, hw⟩ ↦ ⟨w + z, by rw [← hw, Int.cast_add]; ring_nf⟩⟩

@[simp]
theorem absMod_int_mul (m : ℝ) (z : ℤ) : absMod m (z * m) = 0 := by
  simpa using absMod_add_int_mul m 0 z

private lemma exists_int_abs_sub_mul_eq_absMod_of_pos {m : ℝ} (hm : 0 < m) (α : ℝ) :
    ∃ z : ℤ, |α - z * m| = absMod m α ∧ |α - z * m| ≤ m / 2 := by
  let z : ℤ := ⌊α / m + 1 / 2⌋
  have h1 : (z : ℝ) * m ≤ α + m / 2 := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (α / m + 1 / 2)) hm.le
    rw [add_mul, div_mul_cancel₀ _ hm.ne'] at this; linarith
  have h2 : α + m / 2 < (z : ℝ) * m + m := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (α / m + 1 / 2)) hm
    rw [add_mul, div_mul_cancel₀ _ hm.ne'] at this; linarith
  have habs : |α - z * m| ≤ m / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨z, le_antisymm (le_csInf ⟨_, z, Set.mem_univ z, rfl⟩ ?_)
    (absMod_le_abs_sub_mul m α z), habs⟩
  rintro _ ⟨w, -, rfl⟩
  by_cases hwz : w = z
  · subst hwz; exact le_rfl
  · have hzw1 : (1 : ℝ) ≤ |((z - w : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hwz))
    have hmul : m ≤ |(z : ℝ) * m - (w : ℝ) * m| := by
      rw [← sub_mul, abs_mul, abs_of_pos hm, ← Int.cast_sub]; nlinarith
    have htri : |(z : ℝ) * m - (w : ℝ) * m| ≤ |α - w * m| + |α - z * m| :=
      (by ring_nf : (z : ℝ) * m - (w : ℝ) * m = (α - w * m) - (α - z * m)) ▸ abs_sub _ _
    linarith

/-- For any `m ≠ 0`, the infimum defining `absMod m α` is attained by some integer `z`. -/
theorem exists_int_abs_sub_mul_eq_absMod {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    ∃ z : ℤ, |α - z * m| = absMod m α := by
  rcases hm.lt_or_gt with hneg | hpos
  · obtain ⟨z, hz, -⟩ := exists_int_abs_sub_mul_eq_absMod_of_pos (neg_pos.mpr hneg) α
    exact ⟨-z, by simpa [absMod_neg_left] using hz⟩
  · obtain ⟨z, hz, -⟩ := exists_int_abs_sub_mul_eq_absMod_of_pos hpos α
    exact ⟨z, hz⟩

/-- For `0 < m`, the distance from `α` to `mℤ` is at most `m / 2`. -/
theorem absMod_le_half {m : ℝ} (hm : 0 < m) (α : ℝ) : absMod m α ≤ m / 2 := by
  obtain ⟨z, hz, hle⟩ := exists_int_abs_sub_mul_eq_absMod_of_pos hm α
  exact hz ▸ hle

/-- For `0 < m`, `absMod m α = |α|` if and only if `α ∈ [-m / 2, m / 2]`. -/
theorem absMod_eq_abs_iff {m : ℝ} (hm : 0 < m) (α : ℝ) :
    absMod m α = |α| ↔ α ∈ Set.Icc (-m / 2) (m / 2) := by
  rw [Set.mem_Icc, neg_div, ← abs_le]
  refine ⟨fun h ↦ h ▸ absMod_le_half hm α, fun h ↦ le_antisymm (absMod_le_abs m α) ?_⟩
  refine le_csInf ⟨|α|, 0, Set.mem_univ 0, by simp⟩ ?_
  rintro _ ⟨w, -, rfl⟩
  by_cases hw : w = 0
  · subst hw; simp
  · have hw1 : (1 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast Int.one_le_abs hw
    have hmul : m ≤ |(w : ℝ) * m| := by rw [abs_mul, abs_of_pos hm]; nlinarith
    have htri : |(w : ℝ) * m| ≤ |α| + |α - w * m| := by
      calc |(w : ℝ) * m| = |α - (α - w * m)| := by ring_nf
        _ ≤ |α| + |α - w * m| := abs_sub _ _
    linarith

/-- For an odd natural number `m` and integer `a`, `absMod m a = |a|` holds if and only if
`a ∈ [-(m - 1) / 2, (m - 1) / 2]`. -/
theorem absMod_intCast_eq_abs_iff {m : ℕ} (hm : Odd m) (a : ℤ) :
    absMod m a = |(a : ℝ)| ↔
      (a : ℝ) ∈ Set.Icc (-(((m : ℝ) - 1) / 2)) (((m : ℝ) - 1) / 2) := by
  obtain ⟨t, rfl⟩ := hm
  rw [absMod_eq_abs_iff (by positivity : 0 < ((2 * t + 1 : ℕ) : ℝ)), Set.mem_Icc, Set.mem_Icc]
  push_cast
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have h1' : -2 * (t : ℤ) - 1 ≤ 2 * a := by
    exact_mod_cast (by linarith : -2 * (t : ℝ) - 1 ≤ 2 * (a : ℝ))
  have h2' : 2 * a ≤ 2 * (t : ℤ) + 1 := by
    exact_mod_cast (by linarith : 2 * (a : ℝ) ≤ 2 * (t : ℝ) + 1)
  have h1'' : -(t : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : -(t : ℤ) ≤ a)
  have h2'' : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : a ≤ (t : ℤ))
  exact ⟨by linarith, by linarith⟩

/-- For an integer modulus `0 < m` and `0 ≤ k` with `2 * k ≤ m`, `absMod m a = k` holds if and
only if `a ≡ k [ZMOD m]` or `a ≡ -k [ZMOD m]`. -/
theorem absMod_intCast_eq_iff_modeq {m : ℕ} (hm : 0 < m) {a k : ℤ} (hk0 : 0 ≤ k)
    (hkm : 2 * k ≤ m) :
    absMod m a = k ↔ a ≡ k [ZMOD m] ∨ a ≡ -k [ZMOD m] := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  constructor
  · intro h
    obtain ⟨z, hz⟩ := exists_int_abs_sub_mul_eq_absMod hmR.ne' (a : ℝ)
    have hz_int : |a - z * (m : ℤ)| = k := by exact_mod_cast hz.trans h
    rcases (abs_eq hk0).mp hz_int with hpos | hneg
    · exact .inl (Int.modEq_iff_dvd.mpr ⟨-z, by linarith⟩)
    · exact .inr (Int.modEq_iff_dvd.mpr ⟨-z, by linarith⟩)
  · intro hmod
    have hex : ∃ z : ℤ, |a - z * (m : ℤ)| = k := by
      rcases hmod with hk | hnk
      · obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hk
        exact ⟨-c, by rw [show a - -c * (m : ℤ) = k by linarith, abs_of_nonneg hk0]⟩
      · obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hnk
        exact ⟨-c, by rw [show a - -c * (m : ℤ) = -k by linarith, abs_neg, abs_of_nonneg hk0]⟩
    obtain ⟨z, hz⟩ := hex
    let r : ℤ := a - z * (m : ℤ)
    have ha : (a : ℝ) = (r : ℝ) + (z : ℝ) * (m : ℝ) := by dsimp [r]; push_cast; ring
    have hr_abs : |(r : ℝ)| = (k : ℝ) := by exact_mod_cast hz
    have hkmR : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    have hr_mem : (r : ℝ) ∈ Set.Icc (-(m : ℝ) / 2) ((m : ℝ) / 2) := by
      rw [Set.mem_Icc, neg_div, ← abs_le, hr_abs]; linarith
    rw [ha, absMod_add_int_mul, (absMod_eq_abs_iff hmR (r : ℝ)).mpr hr_mem, hr_abs]

/-- For `0 < m` and `a : ℤ`, `absMod m a = 0` holds if and only if `(m : ℤ) ∣ a`. -/
theorem absMod_intCast_eq_zero_iff_dvd {m : ℕ} (hm : 0 < m) (a : ℤ) :
    absMod m a = 0 ↔ (m : ℤ) ∣ a := by
  have h := absMod_intCast_eq_iff_modeq hm (a := a) (k := 0) le_rfl (by omega)
  simpa [Int.modEq_zero_iff_dvd] using h

/-- For `0 < m` and `a : ℤ` not divisible by `m`, `1 ≤ absMod m a`. -/
theorem one_le_absMod_intCast_of_not_dvd {m : ℕ} (hm : 0 < m) {a : ℤ} (hdvd : ¬ ((m : ℤ) ∣ a)) :
    1 ≤ absMod m a := by
  obtain ⟨z, hz⟩ := exists_int_abs_sub_mul_eq_absMod (Nat.cast_ne_zero.mpr hm.ne') (a : ℝ)
  rw [← hz]
  have hne : a - z * (m : ℤ) ≠ 0 := fun h0 ↦ hdvd ⟨z, by linarith⟩
  exact_mod_cast Int.one_le_abs hne

/-- The $\ell^q$ norm of `x : Fin n → ℝ` modulo `m`, defined as the $\ell^q$ norm of its
coordinatewise distances `absMod m (x i)`. -/
noncomputable def lqNormMod (q : ℕ) (m : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  lqNorm q (fun i ↦ absMod m (x i))

theorem lqNormMod_def (q : ℕ) (m : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    lqNormMod q m x = lqNorm q (fun i ↦ absMod m (x i)) := by rfl

/-- `lqNormMod` is nonnegative for all `q` and `m`. -/
theorem lqNormMod_nonneg (q : ℕ) (m : ℝ) {n : ℕ} (x : Fin n → ℝ) : 0 ≤ lqNormMod q m x :=
  lqNorm_nonneg q _

/-- Explicit coordinate formula `(∑ i, absMod m (x i) ^ q) ^ (1 / q)` for `1 ≤ q`. -/
theorem lqNormMod_eq_sum_rpow {q n : ℕ} (hq : 1 ≤ q) (m : ℝ) (x : Fin n → ℝ) :
    lqNormMod q m x = (∑ i, absMod m (x i) ^ q) ^ (1 / (q : ℝ)) := by
  rw [lqNormMod_def, lqNorm_eq_sum_rpow hq]; simp_rw [abs_of_nonneg (absMod_nonneg m _)]

/-- For `1 ≤ q`, the `q`-th power of `lqNormMod q m x` is `∑ i, absMod m (x i) ^ q`. -/
theorem lqNormMod_pow_eq_sum {q n : ℕ} (hq : 1 ≤ q) (m : ℝ) (x : Fin n → ℝ) :
    lqNormMod q m x ^ q = ∑ i, absMod m (x i) ^ q := by
  rw [lqNormMod_def, lqNorm_pow_eq_sum hq]; simp_rw [abs_of_nonneg (absMod_nonneg m _)]

@[simp]
theorem lqNormMod_neg (q : ℕ) (m : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    lqNormMod q m (-x) = lqNormMod q m x := by simp [lqNormMod_def]

/-- Translation invariance of `lqNormMod` along `mℤⁿ`. -/
theorem lqNormMod_add_int_mul (q : ℕ) (m : ℝ) {n : ℕ} (x : Fin n → ℝ) (z : Fin n → ℤ) :
    lqNormMod q m (fun i ↦ x i + (z i : ℝ) * m) = lqNormMod q m x := by simp [lqNormMod_def]

/-- For `1 ≤ q` and `m ≠ 0`, `lqNormMod q m x` equals the $\ell^q$ distance from `x` to `mℤⁿ`. -/
theorem lqNormMod_eq_sInf_dist {q n : ℕ} (hq : 1 ≤ q) {m : ℝ} (hm : m ≠ 0) (x : Fin n → ℝ) :
    lqNormMod q m x =
      sInf ((fun z : Fin n → ℤ ↦ lqNorm q (fun i ↦ x i - (z i : ℝ) * m)) '' Set.univ) := by
  choose z₀ hz₀ using fun i ↦ exists_int_abs_sub_mul_eq_absMod hm (x i)
  have hmem : lqNormMod q m x ∈
      (fun z : Fin n → ℤ ↦ lqNorm q (fun i ↦ x i - (z i : ℝ) * m)) '' Set.univ := by
    refine ⟨z₀, Set.mem_univ z₀, ?_⟩
    dsimp only; rw [lqNormMod_def, lqNorm_eq_sum_rpow hq, lqNorm_eq_sum_rpow hq]
    simp_rw [hz₀, abs_of_nonneg (absMod_nonneg m _)]
  refine (IsLeast.csInf_eq ⟨hmem, ?_⟩).symm
  rintro _ ⟨z, -, rfl⟩
  rw [lqNormMod_def]
  refine lqNorm_le_lqNorm_of_abs_le hq fun i ↦ ?_
  rw [abs_of_nonneg (absMod_nonneg m _)]
  exact csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _⟩ ⟨z i, Set.mem_univ _, rfl⟩

/-- For `1 ≤ q`, reducing modulo `m` does not increase the $\ell^q$ norm. -/
theorem lqNormMod_le_lqNorm {q n : ℕ} (hq : 1 ≤ q) (m : ℝ) (x : Fin n → ℝ) :
    lqNormMod q m x ≤ lqNorm q x := by
  rw [lqNormMod_def]
  exact lqNorm_le_lqNorm_of_abs_le hq fun i ↦ by
    rw [abs_of_nonneg (absMod_nonneg m _)]; exact absMod_le_abs m (x i)

/-- For `1 ≤ q` and `0 < m`, `lqNormMod q m x = lqNorm q x` holds if and only if every coordinate
lies in `[-m / 2, m / 2]`. -/
theorem lqNormMod_eq_lqNorm_iff {q n : ℕ} (hq : 1 ≤ q) {m : ℝ} (hm : 0 < m) (x : Fin n → ℝ) :
    lqNormMod q m x = lqNorm q x ↔ ∀ i, x i ∈ Set.Icc (-m / 2) (m / 2) := by
  rw [lqNormMod_def, lqNorm_eq_lqNorm_iff_of_abs_le hq fun i ↦ by
    rw [abs_of_nonneg (absMod_nonneg m _)]; exact absMod_le_abs m (x i)]
  exact forall_congr' fun i ↦ by
    rw [abs_of_nonneg (absMod_nonneg m _), absMod_eq_abs_iff hm]

/-- For `1 ≤ q`, odd `m : ℕ`, and `z : Fin n → ℤ`, `lqNormMod q m z = lqNorm q z` holds if and only
if every coordinate lies in `[-(m - 1) / 2, (m - 1) / 2]`. -/
theorem lqNormMod_intCast_eq_lqNorm_iff {q n : ℕ} (hq : 1 ≤ q) {m : ℕ} (hm : Odd m)
    (z : Fin n → ℤ) :
    lqNormMod q m (fun i ↦ (z i : ℝ)) = lqNorm q (fun i ↦ (z i : ℝ)) ↔
      ∀ i, (z i : ℝ) ∈ Set.Icc (-(((m : ℝ) - 1) / 2)) (((m : ℝ) - 1) / 2) := by
  rw [lqNormMod_def, lqNorm_eq_lqNorm_iff_of_abs_le hq fun i ↦ by
    rw [abs_of_nonneg (absMod_nonneg m _)]; exact absMod_le_abs m (z i : ℝ)]
  exact forall_congr' fun i ↦ by
    rw [abs_of_nonneg (absMod_nonneg m _), absMod_intCast_eq_abs_iff hm]

end Papers.arxiv_2305_19777
