module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Eamaz, Farhang Yeganegi, Mojtaba
   Soltanalian, "Matrix Completion from One-Bit Dither Samples", arXiv:2310.03224 (v1),
   https://arxiv.org/abs/2310.03224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MatrixCompletion.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Uniform

/-!
# Dithered One-Bit Sensing, Polyhedra, and Masked Data Matrices

Foundational scalar/vector operators, normalized Hamming distance, discrete dithering grid and law,
multi-dither one-bit polyhedra, coordinate mask projections, and noiseless/noisy one-bit data
matrices for Arian Eamaz, Farhang Yeganegi, and Mojtaba Soltanalian,
*"Matrix Completion from One-Bit Dither Samples"* (`arXiv:2310.03224v1`), under standard Lean
axioms.

## Main declarations

- **Positive part, one-bit sign, and normalized Hamming distance**:
  `Papers.arxiv_2310_03224.posPart`, `Papers.arxiv_2310_03224.vecPosPart`,
  `Papers.arxiv_2310_03224.posPart_sub_posPart_sq_le`,
  `Papers.arxiv_2310_03224.sum_sq_vecPosPart_sub_le`,
  `Papers.arxiv_2310_03224.vecPosPart_sub_mulVec_eq_zero_iff`,
  `Papers.arxiv_2310_03224.oneBitSign`, `Papers.arxiv_2310_03224.oneBitSign_mul_sub_nonneg`,
  `Papers.arxiv_2310_03224.normalizedHammingDist`,
  `Papers.arxiv_2310_03224.normalizedHammingDist_eq_sum_ite`.
- **Discrete dither scheme and vector one-bit polyhedron**:
  `Papers.arxiv_2310_03224.discreteDitherLevel`,
  `Papers.arxiv_2310_03224.discreteDitherSupport`,
  `Papers.arxiv_2310_03224.discreteDitherMeasure`,
  `Papers.arxiv_2310_03224.card_discreteDitherSupport`,
  `Papers.arxiv_2310_03224.abs_discreteDitherLevel_le`,
  `Papers.arxiv_2310_03224.sum_discreteDitherLevel_eq_zero`,
  `Papers.arxiv_2310_03224.diagSignMulVec_ge_iff`,
  `Papers.arxiv_2310_03224.oneBitPolyhedron`,
  `Papers.arxiv_2310_03224.convex_oneBitPolyhedron`,
  `Papers.arxiv_2310_03224.mem_oneBitPolyhedron_of_oneBitSign`.
- **Matrix mask projection and one-bit data matrices**:
  `Papers.arxiv_2310_03224.maskProj`,
  `Papers.arxiv_2310_03224.maskProj_eq_iff_agreesOnMask`,
  `Papers.arxiv_2310_03224.frobeniusBilin_maskProj_left`,
  `Papers.arxiv_2310_03224.frobeniusBilin_maskProj_right`,
  `Papers.arxiv_2310_03224.sq_frobeniusNorm_maskProj_eq_sum`,
  `Papers.arxiv_2310_03224.sq_frobeniusNorm_maskProj_le`,
  `Papers.arxiv_2310_03224.oneBitDataMatrix`,
  `Papers.arxiv_2310_03224.noisyOneBitDataMatrix`.

## Source correspondence

- `OB-MC-ver02.tex`:
  - Section I.C: `posPart`, `vecPosPart`, `oneBitSign`,
    `normalizedHammingDist`.
  - Section II.A:
    `discreteDitherLevel`, `discreteDitherSupport`, `discreteDitherMeasure`,
    `diagSignMulVec_ge_iff`, `oneBitPolyhedron`.
  - Section II.B: `maskProj`, `oneBitDataMatrix`.
  - Section II.C: `noisyOneBitDataMatrix`, `vecPosPart_sub_mulVec_eq_zero_iff`,
    `sub_le_mulVec_iff_of_mulVec_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_03224

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### 1. Positive Part, One-Bit Sign, and Normalized Hamming Distance -/

section PosPartAndSign

/-- Scalar positive-part operator `(x)⁺ = max(x, 0)`. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Definitional expansion of `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max x 0 := by rfl

/-- Coordinatewise vector positive-part operator `(v)⁺_i = max(v_i, 0)`. -/
def vecPosPart {ι : Type*} (v : ι → ℝ) : ι → ℝ := fun i ↦ posPart (v i)

/-- Definitional expansion of `vecPosPart`. -/
theorem vecPosPart_def {ι : Type*} (v : ι → ℝ) : vecPosPart v = fun i ↦ posPart (v i) := by rfl

@[simp, grind =]
theorem vecPosPart_apply {ι : Type*} (v : ι → ℝ) (i : ι) : vecPosPart v i = posPart (v i) := by rfl

/-- `posPart x` is always nonnegative. -/
@[simp]
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

/-- `vecPosPart v` is entrywise nonnegative. -/
theorem vecPosPart_nonneg {ι : Type*} (v : ι → ℝ) (i : ι) : 0 ≤ vecPosPart v i :=
  posPart_nonneg (v i)

/-- `posPart x = x` when `0 ≤ x`. -/
theorem posPart_eq_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx

/-- `posPart x = 0` when `x ≤ 0`. -/
theorem posPart_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx

/-- `posPart 0 = 0`. -/
@[simp]
theorem posPart_zero : posPart 0 = 0 := max_self 0

/-- `posPart x` is at least `x`. -/
theorem le_posPart (x : ℝ) : x ≤ posPart x := le_max_left x 0

/-- `posPart x ≤ y` if and only if `x ≤ y` and `0 ≤ y`. -/
@[simp, grind =]
theorem posPart_le_iff {x y : ℝ} : posPart x ≤ y ↔ x ≤ y ∧ 0 ≤ y := max_le_iff

/-- `posPart x = 0` if and only if `x ≤ 0`. -/
@[simp, grind =]
theorem posPart_eq_zero_iff (x : ℝ) : posPart x = 0 ↔ x ≤ 0 := by
  rw [posPart_def]
  exact ⟨fun h ↦ by linarith [le_max_left x 0], max_eq_right⟩

/-- Positive homogeneity of `posPart` for nonnegative scalars `0 ≤ c`. -/
theorem posPart_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    posPart (c * x) = c * posPart x := by
  rw [posPart_def, posPart_def, mul_max_of_nonneg x 0 hc, mul_zero]

/-- Squared positive part is bounded by the square: `(posPart x)² ≤ x²`. -/
theorem sq_posPart_le_sq (x : ℝ) : (posPart x) ^ 2 ≤ x ^ 2 := by
  rcases le_total x 0 with hx | hx
  · rw [posPart_eq_zero_of_nonpos hx, zero_pow two_ne_zero]
    exact sq_nonneg x
  · rw [posPart_eq_self_of_nonneg hx]

/-- `vecPosPart v = 0` if and only if `v ≤ 0` entrywise. -/
@[simp, grind =]
theorem vecPosPart_eq_zero_iff {ι : Type*} (v : ι → ℝ) : vecPosPart v = 0 ↔ ∀ i, v i ≤ 0 := by
  simp [funext_iff]

/-- Non-expansiveness of the scalar positive-part operator: `((x)⁺ - (y)⁺)² ≤ (x - y)²`. -/
theorem posPart_sub_posPart_sq_le (x y : ℝ) : (posPart x - posPart y) ^ 2 ≤ (x - y) ^ 2 := by
  simp only [posPart_def]
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]; nlinarith
  · rw [max_eq_right hx, max_eq_left hy]; nlinarith
  · rw [max_eq_left hx, max_eq_right hy]; nlinarith
  · rw [max_eq_left hx, max_eq_left hy]

/-- Euclidean `ℓ₂` non-expansiveness of `vecPosPart`:
`∑ i, ((u)⁺_i - (v)⁺_i)² ≤ ∑ i, (u_i - v_i)²`. -/
theorem sum_sq_vecPosPart_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ∑ i : ι, (vecPosPart u i - vecPosPart v i) ^ 2 ≤ ∑ i : ι, (u i - v i) ^ 2 :=
  Finset.sum_le_sum fun i _ ↦ posPart_sub_posPart_sq_le (u i) (v i)

/-- Positive-part characterization of linear inequality feasibility `(b - C x)⁺ = 0 ↔ b ≤ C x`. -/
theorem vecPosPart_sub_mulVec_eq_zero_iff {m n : Type*} [Fintype n]
    (C : Matrix m n ℝ) (x : n → ℝ) (b : m → ℝ) :
    vecPosPart (b - C *ᵥ x) = 0 ↔ b ≤ C *ᵥ x := by
  rw [vecPosPart_eq_zero_iff, Pi.le_def]
  exact forall_congr' fun i ↦ by simp [Pi.sub_apply]

/-- When `C *ᵥ x ≤ b`, entrywise `|b_i - (C *ᵥ x)_i| ≤ σ_i` is equivalent to
`b_i - σ_i ≤ (C *ᵥ x)_i`. -/
theorem sub_le_mulVec_iff_of_mulVec_le {m n : Type*} [Fintype n]
    (C : Matrix m n ℝ) (x : n → ℝ) (b σ : m → ℝ) (hle : C *ᵥ x ≤ b) :
    (∀ i, |b i - (C *ᵥ x) i| ≤ σ i) ↔ ∀ i, b i - σ i ≤ (C *ᵥ x) i := by
  refine forall_congr' fun i ↦ ?_
  have hnonneg : 0 ≤ b i - (C *ᵥ x) i := sub_nonneg.mpr (hle i)
  rw [abs_of_nonneg hnonneg, sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]

/-- Two-valued one-bit quantization sign function taking `+1` on `[0, ∞)` and `-1` on `(-∞, 0)`. -/
noncomputable def oneBitSign (x : ℝ) : ℝ := by
  classical
  exact if 0 ≤ x then 1 else -1

/-- Definitional expansion of `oneBitSign`. -/
theorem oneBitSign_def (x : ℝ) :
    oneBitSign x = (by classical exact if 0 ≤ x then 1 else -1) := by rfl

/-- `oneBitSign x = 1` when `0 ≤ x`. -/
theorem oneBitSign_of_nonneg {x : ℝ} (hx : 0 ≤ x) : oneBitSign x = 1 := by
  classical simp [oneBitSign_def, hx]

/-- `oneBitSign x = 1` when `0 < x`. -/
theorem oneBitSign_of_pos {x : ℝ} (hx : 0 < x) : oneBitSign x = 1 :=
  oneBitSign_of_nonneg hx.le

/-- `oneBitSign x = -1` when `x < 0`. -/
theorem oneBitSign_of_neg {x : ℝ} (hx : x < 0) : oneBitSign x = -1 := by
  classical simp [oneBitSign_def, not_le.mpr hx]

@[simp]
theorem oneBitSign_zero : oneBitSign 0 = 1 :=
  oneBitSign_of_nonneg le_rfl

@[simp]
theorem oneBitSign_one : oneBitSign 1 = 1 :=
  oneBitSign_of_nonneg zero_le_one

@[simp]
theorem oneBitSign_neg_one : oneBitSign (-1) = -1 :=
  oneBitSign_of_neg (by norm_num)

/-- Equality characterization for `oneBitSign`: two reals have equal `oneBitSign` if and only if
either both are nonnegative or both are strictly negative. -/
theorem oneBitSign_eq_iff {x y : ℝ} :
    oneBitSign x = oneBitSign y ↔ (0 ≤ x ↔ 0 ≤ y) := by
  classical
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
    simp [oneBitSign_def, hx, hy] <;> norm_num

/-- Every one-bit sign value has unit square `(oneBitSign x)² = 1`. -/
@[simp]
theorem sq_oneBitSign (x : ℝ) : oneBitSign x ^ 2 = 1 := by
  classical
  by_cases hx : 0 ≤ x <;> simp [oneBitSign_def, hx]

/-- Every one-bit sign value has unit absolute value `|oneBitSign x| = 1`. -/
@[simp]
theorem abs_oneBitSign (x : ℝ) : |oneBitSign x| = 1 := by
  classical
  by_cases hx : 0 ≤ x <;> simp [oneBitSign_def, hx]

/-- Multiplying `x` by `oneBitSign x` recovers `|x|`. -/
@[simp]
theorem oneBitSign_mul_self (x : ℝ) : oneBitSign x * x = |x| := by
  classical
  by_cases hx : 0 ≤ x
  · simp [oneBitSign_def, hx, abs_of_nonneg hx]
  · have hlt : x < 0 := not_le.mp hx
    simp [oneBitSign_def, hx, abs_of_neg hlt]

/-- Dithered one-bit geometric sign consistency `r_k (x_k - τ_k) = |x_k - τ_k| ≥ 0`. -/
theorem oneBitSign_mul_sub_nonneg (x τ : ℝ) : 0 ≤ oneBitSign (x - τ) * (x - τ) := by
  rw [oneBitSign_mul_self]
  exact abs_nonneg (x - τ)

/-- Normalized Hamming distance `d_H(u, v) = (hammingDist u v : ℝ) / |ι|` on a finite index type
`ι`, built directly from Mathlib's `hammingDist`. -/
noncomputable def normalizedHammingDist {ι α : Type*} [Fintype ι]
    (u v : ι → α) : ℝ := by
  classical
  exact (_root_.hammingDist u v : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `normalizedHammingDist`. -/
theorem normalizedHammingDist_def {ι α : Type*} [Fintype ι] (u v : ι → α) :
    normalizedHammingDist u v =
      (by classical exact (_root_.hammingDist u v : ℝ) / (Fintype.card ι : ℝ)) := by rfl

/-- Indicator-sum formula `|ι|⁻¹ ∑_{i ∈ ι} 1_{u_i ≠ v_i}` for `normalizedHammingDist`. -/
theorem normalizedHammingDist_eq_sum_ite {ι α : Type*} [Fintype ι] (u v : ι → α) :
    normalizedHammingDist u v =
      (by classical
        exact (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, if u i ≠ v i then (1 : ℝ) else 0) := by
  classical
  rw [normalizedHammingDist_def, div_eq_inv_mul, _root_.hammingDist, Finset.card_filter,
    Nat.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : u i ≠ v i <;> simp [h]

/-- Filter-cardinality ratio formula for `normalizedHammingDist`. -/
theorem normalizedHammingDist_eq_card_filter_div {ι α : Type*} [Fintype ι] (u v : ι → α) :
    normalizedHammingDist u v =
      (by classical
        exact ((Finset.univ.filter fun i : ι ↦ u i ≠ v i).card : ℝ) /
          (Fintype.card ι : ℝ)) := by
  classical
  rfl

/-- `normalizedHammingDist u v` is always nonnegative. -/
theorem normalizedHammingDist_nonneg {ι α : Type*} [Fintype ι] (u v : ι → α) :
    0 ≤ normalizedHammingDist u v := by
  classical
  rw [normalizedHammingDist_def]
  positivity

/-- `normalizedHammingDist u v ≤ 1`. -/
theorem normalizedHammingDist_le_one {ι α : Type*} [Fintype ι] (u v : ι → α) :
    normalizedHammingDist u v ≤ 1 := by
  classical
  rw [normalizedHammingDist_def]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (hammingDist_le_card_fintype)

/-- Symmetry of `normalizedHammingDist`. -/
theorem normalizedHammingDist_comm {ι α : Type*} [Fintype ι] (u v : ι → α) :
    normalizedHammingDist u v = normalizedHammingDist v u := by
  classical
  simp only [normalizedHammingDist_def, hammingDist_comm]

/-- `normalizedHammingDist u u = 0`. -/
@[simp]
theorem normalizedHammingDist_self {ι α : Type*} [Fintype ι] (u : ι → α) :
    normalizedHammingDist u u = 0 := by
  classical
  simp [normalizedHammingDist_def]

/-- On a nonempty finite index type, `normalizedHammingDist u v = 0 ↔ u = v`. -/
theorem normalizedHammingDist_eq_zero_iff {ι α : Type*} [Fintype ι] [Nonempty ι]
    (u v : ι → α) :
    normalizedHammingDist u v = 0 ↔ u = v := by
  classical
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [normalizedHammingDist_def, div_eq_zero_iff, or_iff_left hcard, Nat.cast_eq_zero,
    hammingDist_eq_zero]

end PosPartAndSign

/-! ### 2. Discrete Dither Scheme and Vector One-Bit Polyhedron -/

section DitherAndPolyhedron

/-- Discrete dither level `τ_k = (k / M) D` for level index `k : ℤ`, resolution `M : ℕ`, and
peak-to-peak amplitude `D : ℝ`. -/
noncomputable def discreteDitherLevel (M : ℕ) (D : ℝ) (k : ℤ) : ℝ := ((k : ℝ) / (M : ℝ)) * D

/-- Definitional expansion of `discreteDitherLevel`. -/
theorem discreteDitherLevel_def (M : ℕ) (D : ℝ) (k : ℤ) :
    discreteDitherLevel M D k = ((k : ℝ) / (M : ℝ)) * D := by rfl

/-- Symmetric non-zero integer index support `{-K, …, -1, 1, …, K}` for discrete dithering with
even resolution `M = 2 K`. -/
def discreteDitherSupport (K : ℕ) : Finset ℤ :=
  (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0

/-- Definitional expansion of `discreteDitherSupport`. -/
theorem discreteDitherSupport_def (K : ℕ) :
    discreteDitherSupport K = (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0 := by rfl

@[simp, grind =]
theorem mem_discreteDitherSupport_iff {K : ℕ} {k : ℤ} :
    k ∈ discreteDitherSupport K ↔ k ≠ 0 ∧ -(K : ℤ) ≤ k ∧ k ≤ (K : ℤ) := by
  simp [discreteDitherSupport_def]

/-- The discrete dither support `{-K, …, -1, 1, …, K}` has exact cardinality `2 K`. -/
@[simp]
theorem card_discreteDitherSupport (K : ℕ) : (discreteDitherSupport K).card = 2 * K := by
  rw [discreteDitherSupport_def]
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by simp
  rw [Finset.card_erase_of_mem h0, Int.card_Icc]
  omega

/-- Equiprobable discrete dither probability measure pushing the uniform distribution on
`discreteDitherSupport K` forward along `discreteDitherLevel (2 * K) D`. -/
noncomputable def discreteDitherMeasure (K : ℕ) (D : ℝ) : Measure ℝ :=
  (ProbabilityTheory.uniformOn (discreteDitherSupport K : Set ℤ)).map
    (discreteDitherLevel (2 * K) D)

/-- Definitional expansion of `discreteDitherMeasure`. -/
theorem discreteDitherMeasure_def (K : ℕ) (D : ℝ) :
    discreteDitherMeasure K D =
      (ProbabilityTheory.uniformOn (discreteDitherSupport K : Set ℤ)).map
        (discreteDitherLevel (2 * K) D) := by rfl

/-- For `0 < K`, `discreteDitherMeasure K D` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_discreteDitherMeasure {K : ℕ} (hK : 0 < K) (D : ℝ) :
    IsProbabilityMeasure (discreteDitherMeasure K D) := by
  have hne : ((discreteDitherSupport K : Finset ℤ) : Set ℤ).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos, card_discreteDitherSupport]
    omega
  let _ : IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (discreteDitherSupport K : Set ℤ)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _) hne
  rw [discreteDitherMeasure_def]
  exact ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Each discrete dither level in `discreteDitherSupport K` (with `M = 2 K` and `0 ≤ D`) satisfies
`|τ_k| ≤ D / 2`. -/
theorem abs_discreteDitherLevel_le {K : ℕ} {D : ℝ} (hD : 0 ≤ D) {k : ℤ}
    (hk : k ∈ discreteDitherSupport K) :
    |discreteDitherLevel (2 * K) D k| ≤ D / 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [discreteDitherSupport_def] at hk
  · rw [mem_discreteDitherSupport_iff] at hk
    rw [discreteDitherLevel_def, abs_mul, abs_div, abs_of_nonneg hD]
    have h2K : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := by positivity
    rw [abs_of_pos h2K, div_mul_eq_mul_div, div_le_iff₀ h2K]
    have hk_abs : |(k : ℝ)| ≤ (K : ℝ) := abs_le.mpr ⟨by exact_mod_cast hk.2.1,
      by exact_mod_cast hk.2.2⟩
    push_cast
    nlinarith

/-- The discrete dither levels over `discreteDitherSupport K` sum to `0` by odd symmetry. -/
theorem sum_discreteDitherLevel_eq_zero (K : ℕ) (M : ℕ) (D : ℝ) :
    ∑ k ∈ discreteDitherSupport K, discreteDitherLevel M D k = 0 := by
  simp only [discreteDitherLevel_def, ← Finset.sum_mul, ← Finset.sum_div]
  suffices hsum : (∑ k ∈ discreteDitherSupport K, (k : ℝ)) = 0 by
    rw [hsum, zero_div, zero_mul]
  rw [discreteDitherSupport_def, Finset.sum_erase_eq_sub (by simp), Int.cast_zero, sub_zero]
  have hsym : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (k : ℝ) =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), -(k : ℝ) := by
    refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro a _ b _ h; exact neg_inj.mp h
    · intro b hb
      refine ⟨-b, ?_, neg_neg b⟩
      simp only [Finset.mem_Icc] at hb ⊢
      omega
    · intro _ _; simp
  rw [Finset.sum_neg_distrib] at hsym
  linarith

/-- Vectorized sign-diagonal inequality equivalence `Ω x ≥ r ⊙ τ ↔ ∀ i, 0 ≤ r_i (x_i - τ_i)`. -/
theorem diagSignMulVec_ge_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r x τ : ι → ℝ) :
    (fun i ↦ r i * τ i) ≤ Matrix.diagonal r *ᵥ x ↔ ∀ i : ι, 0 ≤ r i * (x i - τ i) := by
  rw [Pi.le_def]
  refine forall_congr' fun i ↦ ?_
  rw [Matrix.mulVec_diagonal, mul_sub, sub_nonneg]

/-- Multi-dither one-bit polyhedron
`P = {x : ι → ℝ | ∀ ℓ : Fin m, ∀ i : ι, r_i^{(ℓ)} τ_i^{(ℓ)} ≤ r_i^{(ℓ)} x_i}`. -/
def oneBitPolyhedron {ι : Type*} (m : ℕ) (r τ : Fin m → ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ ℓ : Fin m, ∀ i : ι, r ℓ i * τ ℓ i ≤ r ℓ i * x i}

/-- Definitional expansion of `oneBitPolyhedron`. -/
theorem oneBitPolyhedron_def {ι : Type*} (m : ℕ) (r τ : Fin m → ι → ℝ) :
    oneBitPolyhedron m r τ = {x | ∀ ℓ : Fin m, ∀ i : ι, r ℓ i * τ ℓ i ≤ r ℓ i * x i} := by rfl

@[simp, grind =]
theorem mem_oneBitPolyhedron_iff {ι : Type*} {m : ℕ} {r τ : Fin m → ι → ℝ} {x : ι → ℝ} :
    x ∈ oneBitPolyhedron m r τ ↔ ∀ ℓ : Fin m, ∀ i : ι, r ℓ i * τ ℓ i ≤ r ℓ i * x i := by rfl

/-- The one-bit polyhedron `oneBitPolyhedron m r τ` is convex. -/
theorem convex_oneBitPolyhedron {ι : Type*} (m : ℕ) (r τ : Fin m → ι → ℝ) :
    Convex ℝ (oneBitPolyhedron m r τ) := by
  intro x hx y hy a b ha hb hab ℓ i
  have hx' := hx ℓ i
  have hy' := hy ℓ i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc r ℓ i * τ ℓ i = (a + b) * (r ℓ i * τ ℓ i) := by rw [hab, one_mul]
    _ = a * (r ℓ i * τ ℓ i) + b * (r ℓ i * τ ℓ i) := by ring
    _ ≤ a * (r ℓ i * x i) + b * (r ℓ i * y i) :=
      add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    _ = r ℓ i * (a * x i + b * y i) := by ring

/-- Every signal `x` belongs to the one-bit polyhedron generated by its dithered sign comparisons
`r ℓ i = oneBitSign (x i - τ ℓ i)`. -/
theorem mem_oneBitPolyhedron_of_oneBitSign {ι : Type*} (m : ℕ) (x : ι → ℝ) (τ : Fin m → ι → ℝ) :
    x ∈ oneBitPolyhedron m (fun ℓ i ↦ oneBitSign (x i - τ ℓ i)) τ := by
  intro ℓ i
  have h := oneBitSign_mul_sub_nonneg (x i) (τ ℓ i)
  linarith

end DitherAndPolyhedron

/-! ### 3. Matrix Mask Projection and One-Bit Data Matrices -/

section MaskAndDataMatrix

variable {I J : Type*}

/-- Coordinate mask orthogonal projector `P_Ω(X)` keeping entries in `Ω` and zeroing entries
outside `Ω`. -/
noncomputable def maskProj (Ω : Set (I × J)) (X : Matrix I J ℝ) : Matrix I J ℝ := by
  classical
  exact Matrix.of fun i j ↦ if (i, j) ∈ Ω then X i j else 0

/-- Definitional expansion of `maskProj`. -/
theorem maskProj_def (Ω : Set (I × J)) (X : Matrix I J ℝ) :
    maskProj Ω X = (by classical exact Matrix.of fun i j ↦ if (i, j) ∈ Ω then X i j else 0) := by
  rfl

@[simp, grind =]
theorem maskProj_apply (Ω : Set (I × J)) (X : Matrix I J ℝ) (i : I) (j : J) :
    maskProj Ω X i j = (by classical exact if (i, j) ∈ Ω then X i j else 0) := by rfl

theorem maskProj_apply_of_mem {Ω : Set (I × J)} (X : Matrix I J ℝ)
    {i : I} {j : J} (h : (i, j) ∈ Ω) :
    maskProj Ω X i j = X i j := by
  classical simp [h]

theorem maskProj_apply_of_notMem {Ω : Set (I × J)} (X : Matrix I J ℝ)
    {i : I} {j : J} (h : (i, j) ∉ Ω) :
    maskProj Ω X i j = 0 := by
  classical simp [h]

/-- Two matrices have equal `maskProj Ω` if and only if they satisfy `Matrix.AgreesOnMask Ω`. -/
theorem maskProj_eq_iff_agreesOnMask (Ω : Set (I × J)) (X Y : Matrix I J ℝ) :
    maskProj Ω X = maskProj Ω Y ↔ Matrix.AgreesOnMask Ω X Y := by
  classical
  rw [← Matrix.ext_iff, Matrix.agreesOnMask_iff]
  exact forall₂_congr fun i j ↦ by by_cases h : (i, j) ∈ Ω <;> simp [h]

@[simp]
theorem maskProj_zero (Ω : Set (I × J)) :
    maskProj Ω (0 : Matrix I J ℝ) = 0 := by
  ext i j; classical simp

theorem maskProj_add (Ω : Set (I × J)) (X Y : Matrix I J ℝ) :
    maskProj Ω (X + Y) = maskProj Ω X + maskProj Ω Y := by
  classical
  ext i j; by_cases h : (i, j) ∈ Ω <;> simp [h]

theorem maskProj_sub (Ω : Set (I × J)) (X Y : Matrix I J ℝ) :
    maskProj Ω (X - Y) = maskProj Ω X - maskProj Ω Y := by
  classical
  ext i j; by_cases h : (i, j) ∈ Ω <;> simp [h]

theorem maskProj_smul (Ω : Set (I × J)) (c : ℝ) (X : Matrix I J ℝ) :
    maskProj Ω (c • X) = c • maskProj Ω X := by
  classical
  ext i j; by_cases h : (i, j) ∈ Ω <;> simp [h]

@[simp]
theorem maskProj_idem (Ω : Set (I × J)) (X : Matrix I J ℝ) :
    maskProj Ω (maskProj Ω X) = maskProj Ω X := by
  classical
  ext i j; by_cases h : (i, j) ∈ Ω <;> simp [h]

@[simp]
theorem maskProj_univ (X : Matrix I J ℝ) :
    maskProj (Set.univ : Set (I × J)) X = X := by
  ext i j; simp

/-- Self-adjointness of `maskProj Ω` with respect to `Matrix.frobeniusBilin`. -/
theorem frobeniusBilin_maskProj_left [Fintype I] [Fintype J]
    (Ω : Set (I × J)) (X Y : Matrix I J ℝ) :
    Matrix.frobeniusBilin I J (maskProj Ω X) Y =
      Matrix.frobeniusBilin I J (maskProj Ω X) (maskProj Ω Y) := by
  classical
  simp only [Matrix.frobeniusBilin_apply, maskProj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (i, j) ∈ Ω <;> simp [h]

/-- Symmetry of `maskProj Ω` in `Matrix.frobeniusBilin`. -/
theorem frobeniusBilin_maskProj_right [Fintype I] [Fintype J]
    (Ω : Set (I × J)) (X Y : Matrix I J ℝ) :
    Matrix.frobeniusBilin I J X (maskProj Ω Y) =
      Matrix.frobeniusBilin I J (maskProj Ω X) (maskProj Ω Y) := by
  rw [Matrix.frobeniusBilin_symm X, frobeniusBilin_maskProj_left, Matrix.frobeniusBilin_symm]

open scoped Matrix.Norms.Frobenius in
/-- For a finite mask `Ω : Finset (I × J)`, `‖maskProj Ω X‖_F² = ∑ ω ∈ Ω, X_{ω.1, ω.2}²`. -/
theorem sq_frobeniusNorm_maskProj_eq_sum [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (X : Matrix I J ℝ) :
    ‖maskProj (Ω : Set (I × J)) X‖ ^ 2 = ∑ ω ∈ Ω, (X ω.1 ω.2) ^ 2 := by
  classical
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
  refine (Fintype.sum_prod_type fun p : I × J ↦
    maskProj (Ω : Set (I × J)) X p.1 p.2 * maskProj (Ω : Set (I × J)) X p.1 p.2).symm.trans ?_
  rw [← Finset.sum_subset (Finset.subset_univ Ω)]
  · refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hmem : (ω.1, ω.2) ∈ (Ω : Set (I × J)) := hω
    rw [maskProj_apply_of_mem X hmem, sq]
  · intro ω _ hω
    have hnot : (ω.1, ω.2) ∉ (Ω : Set (I × J)) := hω
    rw [maskProj_apply_of_notMem X hnot, zero_mul]

open scoped Matrix.Norms.Frobenius in
/-- `maskProj Ω` is a contraction in the Frobenius norm: `‖maskProj Ω X‖_F² ≤ ‖X‖_F²`. -/
theorem sq_frobeniusNorm_maskProj_le [Fintype I] [Fintype J]
    (Ω : Set (I × J)) (X : Matrix I J ℝ) :
    ‖maskProj Ω X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  classical
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, ← Matrix.frobeniusBilin_self_eq_norm_sq]
  simp only [Matrix.frobeniusBilin_apply, maskProj_apply]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases h : (i, j) ∈ Ω
  · simp [h]
  · simp [h, mul_self_nonneg]

/-- Partially observed one-bit data matrix `R^{(ℓ)}_{i,j} = oneBitSign (X_{i,j} - T_{i,j})` on `Ω`
and `0` outside `Ω`. -/
noncomputable def oneBitDataMatrix (Ω : Set (I × J)) (X T : Matrix I J ℝ) : Matrix I J ℝ := by
  classical
  exact Matrix.of fun i j ↦ if (i, j) ∈ Ω then oneBitSign (X i j - T i j) else 0

/-- Definitional expansion of `oneBitDataMatrix`. -/
theorem oneBitDataMatrix_def (Ω : Set (I × J)) (X T : Matrix I J ℝ) :
    oneBitDataMatrix Ω X T =
      (by classical
        exact Matrix.of fun i j ↦ if (i, j) ∈ Ω then oneBitSign (X i j - T i j) else 0) := by
  rfl

@[simp, grind =]
theorem oneBitDataMatrix_apply (Ω : Set (I × J)) (X T : Matrix I J ℝ) (i : I) (j : J) :
    oneBitDataMatrix Ω X T i j =
      (by classical exact if (i, j) ∈ Ω then oneBitSign (X i j - T i j) else 0) := by rfl

theorem oneBitDataMatrix_apply_of_mem {Ω : Set (I × J)} (X T : Matrix I J ℝ)
    {i : I} {j : J} (h : (i, j) ∈ Ω) :
    oneBitDataMatrix Ω X T i j = oneBitSign (X i j - T i j) := by
  classical simp [h]

theorem oneBitDataMatrix_apply_of_notMem {Ω : Set (I × J)} (X T : Matrix I J ℝ)
    {i : I} {j : J} (h : (i, j) ∉ Ω) :
    oneBitDataMatrix Ω X T i j = 0 := by
  classical simp [h]

theorem sq_oneBitDataMatrix_apply_of_mem {Ω : Set (I × J)} (X T : Matrix I J ℝ)
    {i : I} {j : J} (h : (i, j) ∈ Ω) :
    (oneBitDataMatrix Ω X T i j) ^ 2 = 1 := by
  rw [oneBitDataMatrix_apply_of_mem X T h, sq_oneBitSign]

theorem oneBitDataMatrix_mul_sub_of_mem {Ω : Set (I × J)} (X T : Matrix I J ℝ)
    {i : I} {j : J} (h : (i, j) ∈ Ω) :
    oneBitDataMatrix Ω X T i j * (X i j - T i j) = |X i j - T i j| := by
  rw [oneBitDataMatrix_apply_of_mem X T h, oneBitSign_mul_self]

/-- Noisy one-bit data matrix generated from pre-quantization additive noise `Z`:
`R^{(ℓ)} = oneBitDataMatrix Ω (X + Z) T^{(ℓ)}`. -/
noncomputable def noisyOneBitDataMatrix (Ω : Set (I × J)) (X Z T : Matrix I J ℝ) : Matrix I J ℝ :=
  oneBitDataMatrix Ω (X + Z) T

/-- Definitional expansion of `noisyOneBitDataMatrix`. -/
theorem noisyOneBitDataMatrix_def (Ω : Set (I × J)) (X Z T : Matrix I J ℝ) :
    noisyOneBitDataMatrix Ω X Z T = oneBitDataMatrix Ω (X + Z) T := by rfl

@[simp, grind =]
theorem noisyOneBitDataMatrix_apply (Ω : Set (I × J)) (X Z T : Matrix I J ℝ) (i : I) (j : J) :
    noisyOneBitDataMatrix Ω X Z T i j =
      (by classical exact if (i, j) ∈ Ω then oneBitSign (X i j + Z i j - T i j) else 0) := by
  rfl

end MaskAndDataMatrix

end Papers.arxiv_2310_03224
