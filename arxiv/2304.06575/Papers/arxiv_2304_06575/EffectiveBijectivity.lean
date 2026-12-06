module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Badger, "Adversarial Examples
   from Dimensional Invariance", arXiv:2304.06575 (v1), https://arxiv.org/abs/2304.06575v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Effective Bijectivity and Dataset Inversion

Formalization of Section 2 ("Deep Learning Classifiers are typically Bijective over their
Inputs") of Benjamin L. Badger, *Adversarial Examples from Dimensional Invariance*
(`arXiv:2304.06575v1`).

When a parametrized model `O : (Fin n → ℝ) → Θ → (Fin m → ℝ)` is evaluated on a finite
nontrivial dataset `x : S → Fin n → ℝ` at parameters `θ : Θ`, its minimum pairwise `L¹` output
separation `d_m` determines whether `O (·, θ)` is injective on the dataset and quantifies the
radius `d_m / 2` within which nearest-neighbor output inversion uniquely recovers the dataset
input.

## Main declarations

* `l1_norm`: coordinate-sum formula `∑ k, |v k|` for the `PiLp 1` norm on `Fin m → ℝ`.
* `minPairwiseOutputDist`: minimum pairwise `L¹` distance `d_m` between outputs on distinct
  dataset examples.
* `minPairwiseOutputDist_def`, `minPairwiseOutputDist_nonneg`, `minPairwiseOutputDist_le`,
  `exists_pair_ne_eq_minPairwiseOutputDist`, `le_minPairwiseOutputDist_iff`: core order and
  attainment API for `d_m`.
* `minPairwiseOutputDist_pos_iff_injective`, `injective_inputs_of_minPairwiseOutputDist_pos`,
  `injOn_range_of_minPairwiseOutputDist_pos`,
  `exists_leftInverse_on_range_of_minPairwiseOutputDist_pos`:
  equivalence between `d_m > 0` and effective injectivity over the finite dataset.
* `lt_dist_of_dist_lt_half_minPairwiseOutputDist`,
  `existsUnique_of_dist_lt_half_minPairwiseOutputDist`, `approxInvert`, `approxInvert_spec`:
  unique `L¹` nearest-neighbor recovery of `x i` inside the ball of radius `d_m / 2` around
  `O (x i) θ`.
* `witnessMLP`, `witnessMLP_def`, `witnessMLP_width`, `witnessMLP_activation`,
  `witnessModel`, `witnessParams`, `witnessInputs`, `witnessInputs_zero`, `witnessInputs_one`,
  `witnessInputs_two`, `witness_minPairwiseOutputDist_eq`,
  `witness_minPairwiseOutputDist_lower_bound`, `witness_minPairwiseOutputDist_pos`:
  explicit non-degenerate `tanh` MLP witness on `ℝ³ → ℝ²` with `d_m = 6 * Real.tanh 1 > 18 / 5`.

## Source correspondence

* Equation (1) (`d_m`, Section 2, `template.tex:83–86` of `arXiv:2304.06575v1`):
  `minPairwiseOutputDist`.
* Effective injectivity (`d_m > 0`, Section 2, lines 88 and 109 of `arXiv:2304.06575v1`):
  `minPairwiseOutputDist_pos_iff_injective`, `injOn_range_of_minPairwiseOutputDist_pos`.
* Effective approximate inversion on a finite dataset (Section 2, line 109 of `arXiv:2304.06575v1`):
  `existsUnique_of_dist_lt_half_minPairwiseOutputDist`, `approxInvert`,
  `approxInvert_eq_of_dist_lt_half_minPairwiseOutputDist`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_06575

/-! ### `L¹` Norm and Minimum Pairwise Output Distance -/

/-- The `L¹` norm on `ℝ^m`, modeled via `PiLp 1 (fun _ : Fin m ↦ ℝ)`, equals the sum of the
absolute values of its coordinates. -/
theorem l1_norm {m : ℕ} (v : Fin m → ℝ) :
    ‖WithLp.toLp 1 v‖ = ∑ k : Fin m, |v k| := by
  simpa [Real.norm_eq_abs] using PiLp.norm_eq_of_L1 (WithLp.toLp 1 v)

private noncomputable def pairwiseDistFinset {S Θ : Type*} [Fintype S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) : Finset ℝ :=
  (Finset.univ : Finset S).offDiag.image
    (fun p ↦ ‖WithLp.toLp 1 (O (x p.1) θ - O (x p.2) θ)‖)

private lemma pairwiseDistFinset_nonempty {S Θ : Type*} [Fintype S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) :
    (pairwiseDistFinset O x θ).Nonempty := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne S
  exact ⟨_, Finset.mem_image.mpr ⟨(i, j), Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩, rfl⟩⟩

private noncomputable def pairwiseDistMin {S Θ : Type*} [Fintype S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) : ℝ :=
  (pairwiseDistFinset O x θ).min' (pairwiseDistFinset_nonempty O x θ)

/-- The minimum pairwise `L¹` output distance `d_m` of a model `O` with parameters `θ` across
distinct indices in a finite nontrivial dataset `x : S → Fin n → ℝ`. -/
noncomputable def minPairwiseOutputDist {S Θ : Type*} [Finite S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) : ℝ :=
  @pairwiseDistMin S Θ (Fintype.ofFinite S) ‹Nontrivial S› n m O x θ

private lemma pairwiseOutputDistSet_nonempty {S Θ : Type*} [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) :
    { d : ℝ | ∃ i j : S, i ≠ j ∧ d = ‖WithLp.toLp 1 (O (x i) θ - O (x j) θ)‖ }.Nonempty := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne S
  exact ⟨‖WithLp.toLp 1 (O (x i) θ - O (x j) θ)‖, i, j, hij, rfl⟩

private lemma pairwiseOutputDistSet_bddBelow {S Θ : Type*} {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) :
    BddBelow { d : ℝ | ∃ i j : S, i ≠ j ∧ d = ‖WithLp.toLp 1 (O (x i) θ - O (x j) θ)‖ } := by
  refine ⟨0, ?_⟩
  rintro d ⟨i, j, hij, rfl⟩
  exact norm_nonneg _

private lemma pairwiseDistMin_nonneg {S Θ : Type*} [Fintype S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) :
    0 ≤ pairwiseDistMin O x θ := by
  refine Finset.le_min' _ _ _ ?_
  intro d hd
  rw [pairwiseDistFinset, Finset.mem_image] at hd
  rcases hd with ⟨p, _, rfl⟩
  exact norm_nonneg _

private lemma pairwiseDistMin_le {S Θ : Type*} [Fintype S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ)
    {i j : S} (hij : i ≠ j) :
    pairwiseDistMin O x θ ≤ ‖WithLp.toLp 1 (O (x i) θ - O (x j) θ)‖ :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i, j),
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩, rfl⟩)

private lemma exists_pair_ne_eq_pairwiseDistMin {S Θ : Type*} [Fintype S] [Nontrivial S]
    {n m : ℕ} (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) :
    ∃ i j : S, i ≠ j ∧
      pairwiseDistMin O x θ = ‖WithLp.toLp 1 (O (x i) θ - O (x j) θ)‖ := by
  have hmem : pairwiseDistMin O x θ ∈ pairwiseDistFinset O x θ :=
    Finset.min'_mem (pairwiseDistFinset O x θ) (pairwiseDistFinset_nonempty O x θ)
  rw [pairwiseDistFinset, Finset.mem_image] at hmem
  rcases hmem with ⟨⟨i, j⟩, hp, hEq⟩
  rw [Finset.mem_offDiag] at hp
  exact ⟨i, j, hp.2.2, hEq.symm⟩

private lemma le_pairwiseDistMin_iff {S Θ : Type*} [Fintype S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) (c : ℝ) :
    c ≤ pairwiseDistMin O x θ ↔
      ∀ i j : S, i ≠ j → c ≤ ‖WithLp.toLp 1 (O (x i) θ - O (x j) θ)‖ := by
  constructor
  · intro hc i j hij
    exact hc.trans (pairwiseDistMin_le O x θ hij)
  · intro hc
    refine Finset.le_min' _ _ _ ?_
    intro d hd
    rw [pairwiseDistFinset, Finset.mem_image] at hd
    rcases hd with ⟨⟨i, j⟩, hp, rfl⟩
    rw [Finset.mem_offDiag] at hp
    exact hc i j hp.2.2

/-- The minimum pairwise output distance is nonnegative. -/
theorem minPairwiseOutputDist_nonneg {S Θ : Type*} [Finite S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) :
    0 ≤ minPairwiseOutputDist O x θ :=
  @pairwiseDistMin_nonneg S Θ (Fintype.ofFinite S) ‹Nontrivial S› n m O x θ

/-- The minimum pairwise output distance bounds every distinct pair's `L¹` output distance from
below. -/
theorem minPairwiseOutputDist_le {S Θ : Type*} [Finite S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ)
    {i j : S} (hij : i ≠ j) :
    minPairwiseOutputDist O x θ ≤ ‖WithLp.toLp 1 (O (x i) θ - O (x j) θ)‖ :=
  @pairwiseDistMin_le S Θ (Fintype.ofFinite S) ‹Nontrivial S› n m O x θ i j hij

/-- Because the dataset index `S` is finite and nontrivial, the minimum pairwise output distance is
attained by some pair of distinct indices. -/
theorem exists_pair_ne_eq_minPairwiseOutputDist {S Θ : Type*} [Finite S] [Nontrivial S]
    {n m : ℕ} (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) :
    ∃ i j : S, i ≠ j ∧
      minPairwiseOutputDist O x θ = ‖WithLp.toLp 1 (O (x i) θ - O (x j) θ)‖ :=
  @exists_pair_ne_eq_pairwiseDistMin S Θ (Fintype.ofFinite S) ‹Nontrivial S› n m O x θ

/-- A real number `c` is at most `minPairwiseOutputDist O x θ` if and only if it is at most the
`L¹` output distance for every pair of distinct dataset indices. -/
theorem le_minPairwiseOutputDist_iff {S Θ : Type*} [Finite S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) (c : ℝ) :
    c ≤ minPairwiseOutputDist O x θ ↔
      ∀ i j : S, i ≠ j → c ≤ ‖WithLp.toLp 1 (O (x i) θ - O (x j) θ)‖ :=
  @le_pairwiseDistMin_iff S Θ (Fintype.ofFinite S) ‹Nontrivial S› n m O x θ c

/-- Characterization of `minPairwiseOutputDist` as an infimum of pairwise `L¹` output distances
over distinct dataset indices. -/
theorem minPairwiseOutputDist_def {S Θ : Type*} [Finite S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) :
    minPairwiseOutputDist O x θ =
      sInf { d : ℝ | ∃ i j : S, i ≠ j ∧ d = ‖WithLp.toLp 1 (O (x i) θ - O (x j) θ)‖ } := by
  apply le_antisymm
  · refine le_csInf (pairwiseOutputDistSet_nonempty O x θ) ?_
    rintro d ⟨i, j, hij, rfl⟩
    exact minPairwiseOutputDist_le O x θ hij
  · obtain ⟨i, j, hij, hEq⟩ := exists_pair_ne_eq_minPairwiseOutputDist O x θ
    rw [hEq]
    exact csInf_le (pairwiseOutputDistSet_bddBelow O x θ) ⟨i, j, hij, rfl⟩

/-! ### Effective Injectivity Over a Finite Dataset -/

/-- The minimum pairwise output distance is strictly positive if and only if the indexed output map
`i ↦ O (x i) θ` is injective on `S`. -/
theorem minPairwiseOutputDist_pos_iff_injective {S Θ : Type*} [Finite S] [Nontrivial S]
    {n m : ℕ} (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) :
    0 < minPairwiseOutputDist O x θ ↔ Function.Injective (fun i : S ↦ O (x i) θ) := by
  constructor
  · intro hpos i j hij
    by_contra hne
    have hle := minPairwiseOutputDist_le O x θ hne
    have hzero : ‖WithLp.toLp 1 (O (x i) θ - O (x j) θ)‖ = 0 := by
      simp [hij]
    linarith
  · intro hinj
    obtain ⟨i, j, hij, hEq⟩ := exists_pair_ne_eq_minPairwiseOutputDist O x θ
    rw [hEq, norm_pos_iff]
    intro hzero
    apply hij
    apply hinj
    have hsub : O (x i) θ - O (x j) θ = 0 :=
      (WithLp.toLp_eq_zero 1).mp hzero
    exact sub_eq_zero.mp hsub

/-- Positive minimum pairwise output distance implies that the dataset inputs `x : S → Fin n → ℝ`
have no duplicates. -/
theorem injective_inputs_of_minPairwiseOutputDist_pos {S Θ : Type*} [Finite S] [Nontrivial S]
    {n m : ℕ} {O : (Fin n → ℝ) → Θ → (Fin m → ℝ)} {x : S → Fin n → ℝ} {θ : Θ}
    (hpos : 0 < minPairwiseOutputDist O x θ) :
    Function.Injective x := by
  intro i j hij
  exact (minPairwiseOutputDist_pos_iff_injective O x θ).mp hpos (congrArg (fun v ↦ O v θ) hij)

/-- When `minPairwiseOutputDist O x θ > 0`, the model `v ↦ O v θ` is injective on the dataset
image `Set.range x`. -/
theorem injOn_range_of_minPairwiseOutputDist_pos {S Θ : Type*} [Finite S] [Nontrivial S]
    {n m : ℕ} {O : (Fin n → ℝ) → Θ → (Fin m → ℝ)} {x : S → Fin n → ℝ} {θ : Θ}
    (hpos : 0 < minPairwiseOutputDist O x θ) :
    Set.InjOn (fun v ↦ O v θ) (Set.range x) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  have hinj : Function.Injective (fun k : S ↦ O (x k) θ) :=
    (minPairwiseOutputDist_pos_iff_injective O x θ).mp hpos
  exact congrArg x (hinj hij)

/-! ### Effective Approximate Inversion Within Radius `d_m / 2` -/

/-- Any output `y` strictly within `d_m / 2` in `L¹` distance of `O (x i) θ` has `L¹` distance
strictly greater than `d_m / 2` to `O (x j) θ` for every `j ≠ i`. -/
theorem half_minPairwiseOutputDist_lt_of_ne {S Θ : Type*} [Finite S] [Nontrivial S]
    {n m : ℕ} {O : (Fin n → ℝ) → Θ → (Fin m → ℝ)} {x : S → Fin n → ℝ} {θ : Θ}
    {y : Fin m → ℝ} {i j : S}
    (hi : ‖WithLp.toLp 1 (y - O (x i) θ)‖ < minPairwiseOutputDist O x θ / 2)
    (hij : j ≠ i) :
    minPairwiseOutputDist O x θ / 2 < ‖WithLp.toLp 1 (y - O (x j) θ)‖ := by
  have hdm : minPairwiseOutputDist O x θ ≤ ‖WithLp.toLp 1 (O (x i) θ - O (x j) θ)‖ :=
    minPairwiseOutputDist_le O x θ hij.symm
  have hsplit : (WithLp.toLp 1 (O (x i) θ - O (x j) θ) : PiLp 1 (fun _ : Fin m ↦ ℝ)) =
      WithLp.toLp 1 (y - O (x j) θ) - WithLp.toLp 1 (y - O (x i) θ) := by
    ext k
    simp [sub_sub_sub_cancel_left]
  have htri : ‖WithLp.toLp 1 (O (x i) θ - O (x j) θ)‖ ≤
      ‖WithLp.toLp 1 (y - O (x j) θ)‖ + ‖WithLp.toLp 1 (y - O (x i) θ)‖ := by
    rw [hsplit]
    exact norm_sub_le _ _
  linarith

/-- Any output `y` strictly within `d_m / 2` in `L¹` distance of `O (x i) θ` is strictly closer
to `O (x i) θ` than to `O (x j) θ` for every other dataset index `j ≠ i`. -/
theorem lt_dist_of_dist_lt_half_minPairwiseOutputDist {S Θ : Type*} [Finite S] [Nontrivial S]
    {n m : ℕ} {O : (Fin n → ℝ) → Θ → (Fin m → ℝ)} {x : S → Fin n → ℝ} {θ : Θ}
    {y : Fin m → ℝ} {i j : S}
    (hi : ‖WithLp.toLp 1 (y - O (x i) θ)‖ < minPairwiseOutputDist O x θ / 2)
    (hij : j ≠ i) :
    ‖WithLp.toLp 1 (y - O (x i) θ)‖ < ‖WithLp.toLp 1 (y - O (x j) θ)‖ :=
  hi.trans (half_minPairwiseOutputDist_lt_of_ne hi hij)

/-- If an output `y` lies strictly within `L¹` distance `d_m / 2` of `O (x i) θ`, then `i` is
the unique dataset index within `L¹` distance `d_m / 2` of `y`. -/
theorem existsUnique_of_dist_lt_half_minPairwiseOutputDist {S Θ : Type*} [Finite S] [Nontrivial S]
    {n m : ℕ} {O : (Fin n → ℝ) → Θ → (Fin m → ℝ)} {x : S → Fin n → ℝ} {θ : Θ}
    {y : Fin m → ℝ} {i : S}
    (hi : ‖WithLp.toLp 1 (y - O (x i) θ)‖ < minPairwiseOutputDist O x θ / 2) :
    ∃! j : S, ‖WithLp.toLp 1 (y - O (x j) θ)‖ < minPairwiseOutputDist O x θ / 2 := by
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hij
  have hgt := half_minPairwiseOutputDist_lt_of_ne hi hij
  linarith

private noncomputable def nearestInputIndex {S Θ : Type*} [Finite S] [Nontrivial S]
    {n m : ℕ} (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ)
    (y : Fin m → ℝ) : S :=
  let _inst : Fintype S := Fintype.ofFinite S
  (Finset.univ.exists_min_image (fun j : S ↦ ‖WithLp.toLp 1 (y - O (x j) θ)‖)
    Finset.univ_nonempty).choose

private lemma nearestInputIndex_min {S Θ : Type*} [Finite S] [Nontrivial S]
    {n m : ℕ} (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ)
    (y : Fin m → ℝ) (k : S) :
    ‖WithLp.toLp 1 (y - O (x (nearestInputIndex O x θ y)) θ)‖ ≤
      ‖WithLp.toLp 1 (y - O (x k) θ)‖ := by
  let _inst : Fintype S := Fintype.ofFinite S
  exact (Finset.univ.exists_min_image (fun j : S ↦ ‖WithLp.toLp 1 (y - O (x j) θ)‖)
    Finset.univ_nonempty).choose_spec.2 k (Finset.mem_univ k)

/-- Approximate `L¹` nearest-neighbor inversion of a model `O` at parameters `θ` over a finite
nontrivial dataset `x : S → Fin n → ℝ`. Returns a dataset input `x j` minimizing
`‖y - O (x j) θ‖₁`. -/
noncomputable def approxInvert {S Θ : Type*} [Finite S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ)
    (y : Fin m → ℝ) : Fin n → ℝ :=
  x (nearestInputIndex O x θ y)

/-- The approximate inverse always returns an element of the dataset `Set.range x`. -/
theorem approxInvert_mem_range {S Θ : Type*} [Finite S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) (y : Fin m → ℝ) :
    approxInvert O x θ y ∈ Set.range x :=
  ⟨nearestInputIndex O x θ y, rfl⟩

/-- The approximate inverse minimizes the `L¹` output residual `‖y - O (·, θ)‖₁` over all
dataset points `x k`. -/
theorem dist_approxInvert_le {S Θ : Type*} [Finite S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ)
    (y : Fin m → ℝ) (k : S) :
    ‖WithLp.toLp 1 (y - O (approxInvert O x θ y) θ)‖ ≤ ‖WithLp.toLp 1 (y - O (x k) θ)‖ :=
  nearestInputIndex_min O x θ y k

/-- Specification of `approxInvert`: it returns an element of `Set.range x` attaining the
minimum `L¹` distance to `y` among all dataset outputs. -/
theorem approxInvert_spec {S Θ : Type*} [Finite S] [Nontrivial S] {n m : ℕ}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : S → Fin n → ℝ) (θ : Θ) (y : Fin m → ℝ) :
    approxInvert O x θ y ∈ Set.range x ∧
      ∀ k : S, ‖WithLp.toLp 1 (y - O (approxInvert O x θ y) θ)‖ ≤
        ‖WithLp.toLp 1 (y - O (x k) θ)‖ :=
  ⟨approxInvert_mem_range O x θ y, dist_approxInvert_le O x θ y⟩

/-- Whenever an output `y` is within `L¹` distance `d_m / 2` of `O (x i) θ`, approximate
nearest-neighbor inversion recovers `x i` exactly. -/
theorem approxInvert_eq_of_dist_lt_half_minPairwiseOutputDist {S Θ : Type*} [Finite S]
    [Nontrivial S] {n m : ℕ} {O : (Fin n → ℝ) → Θ → (Fin m → ℝ)} {x : S → Fin n → ℝ}
    {θ : Θ} {y : Fin m → ℝ} {i : S}
    (hi : ‖WithLp.toLp 1 (y - O (x i) θ)‖ < minPairwiseOutputDist O x θ / 2) :
    approxInvert O x θ y = x i := by
  have hmin : ‖WithLp.toLp 1 (y - O (x (nearestInputIndex O x θ y)) θ)‖ ≤
      ‖WithLp.toLp 1 (y - O (x i) θ)‖ :=
    nearestInputIndex_min O x θ y i
  have hj : nearestInputIndex O x θ y = i := by
    by_contra hne
    have hlt := lt_dist_of_dist_lt_half_minPairwiseOutputDist hi hne
    linarith
  simp [approxInvert, hj]

/-- When `minPairwiseOutputDist O x θ > 0`, approximate nearest-neighbor inversion recovers `x i`
from the exact model output `O (x i) θ`. -/
theorem approxInvert_apply_of_minPairwiseOutputDist_pos {S Θ : Type*} [Finite S] [Nontrivial S]
    {n m : ℕ} {O : (Fin n → ℝ) → Θ → (Fin m → ℝ)} {x : S → Fin n → ℝ} {θ : Θ}
    (hpos : 0 < minPairwiseOutputDist O x θ) (i : S) :
    approxInvert O x θ (O (x i) θ) = x i := by
  refine approxInvert_eq_of_dist_lt_half_minPairwiseOutputDist ?_
  simpa using half_pos hpos

/-- When `minPairwiseOutputDist O x θ > 0`, `approxInvert O x θ` is a left inverse to
`v ↦ O v θ` on the dataset image `Set.range x`. -/
theorem exists_leftInverse_on_range_of_minPairwiseOutputDist_pos {S Θ : Type*} [Finite S]
    [Nontrivial S] {n m : ℕ} {O : (Fin n → ℝ) → Θ → (Fin m → ℝ)} {x : S → Fin n → ℝ}
    {θ : Θ} (hpos : 0 < minPairwiseOutputDist O x θ) :
    ∃ g : (Fin m → ℝ) → (Fin n → ℝ), Set.LeftInvOn g (fun v ↦ O v θ) (Set.range x) := by
  refine ⟨approxInvert O x θ, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact approxInvert_apply_of_minPairwiseOutputDist_pos hpos i

/-! ### Non-Degenerate `TauCeti.Neuromanifold.MLPSpec` Witness -/

/-- A non-degenerate depth-2 hyperbolic-tangent MLP specification mapping `ℝ³ → ℝ²` with hidden
width `4`, instantiated via `TauCeti.Neuromanifold.MLPSpec`. -/
@[expose] noncomputable def witnessMLP : TauCeti.Neuromanifold.MLPSpec ℝ 2 where
  width := ![3, 4, 2]
  activation := fun _ ↦ Real.tanh

/-- Definitional unfolding of `witnessMLP`. -/
theorem witnessMLP_def : witnessMLP = ⟨![3, 4, 2], fun _ ↦ Real.tanh⟩ := rfl

/-- Widths of `witnessMLP` are `![3, 4, 2]`. -/
@[simp] theorem witnessMLP_width : witnessMLP.width = ![3, 4, 2] := rfl

/-- Hidden activation of `witnessMLP` is `Real.tanh`. -/
@[simp] theorem witnessMLP_activation (j : Fin 1) : witnessMLP.activation j = Real.tanh := rfl

/-- The input-first realization map `(Fin 3 → ℝ) → witnessMLP.Parameters → (Fin 2 → ℝ)` of
`witnessMLP`. -/
noncomputable def witnessModel (v : Fin 3 → ℝ) (θ : witnessMLP.Parameters) : Fin 2 → ℝ :=
  witnessMLP.realize θ v

/-- Definitional unfolding of `witnessModel` as `witnessMLP.realize`. -/
theorem witnessModel_def (v : Fin 3 → ℝ) (θ : witnessMLP.Parameters) :
    witnessModel v θ = witnessMLP.realize θ v :=
  (rfl)

private def witnessW0 : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of ![
    ![1, 1, 1],
    ![1, -1, 1],
    ![1, 1, -1],
    ![-1, 1, 1]
  ]

private def witnessB0 : Fin 4 → ℝ := ![-1, -1, -1, -1]

private def witnessW1 : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![
    ![1, 2, -1, 1],
    ![1, -1, 2, 1]
  ]

private def witnessB1 : Fin 2 → ℝ := ![1, -1]

/-- Explicit non-degenerate affine weights and biases for `witnessMLP`. -/
def witnessParams : witnessMLP.Parameters
  | 0 => (witnessW0, witnessB0)
  | 1 => (witnessW1, witnessB1)

/-- A 3-point linearly independent dataset in `ℝ³` for `witnessMLP`. -/
def witnessInputs : Fin 3 → Fin 3 → ℝ
  | 0 => ![1, 1, 0]
  | 1 => ![1, 0, 1]
  | 2 => ![0, 1, 1]

/-- Entry `0` of `witnessInputs` is `![1, 1, 0]`. -/
@[simp] theorem witnessInputs_zero : witnessInputs 0 = ![1, 1, 0] := by rfl

/-- Entry `1` of `witnessInputs` is `![1, 0, 1]`. -/
@[simp] theorem witnessInputs_one : witnessInputs 1 = ![1, 0, 1] := by rfl

/-- Entry `2` of `witnessInputs` is `![0, 1, 1]`. -/
@[simp] theorem witnessInputs_two : witnessInputs 2 = ![0, 1, 1] := by rfl

private lemma witness_tanh_one_gt : (3 / 5 : ℝ) < Real.tanh 1 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have hlt : 1 + (1 : ℝ) < Real.exp 1 := Real.add_one_lt_exp one_ne_zero
    linarith
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hden : 0 < Real.exp 1 + Real.exp (-1) :=
    add_pos (Real.exp_pos 1) (Real.exp_pos (-1))
  rw [Real.tanh_eq, lt_div_iff₀ hden, Real.exp_neg]
  nlinarith [mul_inv_cancel₀ hexp_pos.ne']

private lemma witness_tanh_one_pos : 0 < Real.tanh 1 := by
  linarith [witness_tanh_one_gt]

private lemma witnessModel_eval (v : Fin 3 → ℝ) :
    witnessModel v witnessParams =
      Matrix.mulVec witnessW1
        (fun j ↦ Real.tanh (Matrix.mulVec witnessW0 v j + witnessB0 j)) + witnessB1 := by
  have h0 : witnessMLP.evalPrefix witnessParams v 0 = v :=
    TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero witnessMLP witnessParams v
  have hact0 : witnessMLP.layerActivation (Fin.castSucc 0) = Real.tanh :=
    TauCeti.Neuromanifold.MLPSpec.layerActivation_castSucc witnessMLP 0
  have h1 : witnessMLP.evalPrefix witnessParams v (Fin.succ 0) =
      fun j : Fin 4 ↦ Real.tanh (Matrix.mulVec witnessW0 v j + witnessB0 j) := by
    refine (TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ witnessMLP witnessParams v 0).trans ?_
    funext j
    change witnessMLP.layerActivation (Fin.castSucc 0)
        (Matrix.mulVec (witnessParams 0).1 (witnessMLP.evalPrefix witnessParams v 0) j +
          (witnessParams 0).2 j) = _
    rw [hact0, h0]
    rfl
  have h2 : witnessMLP.realize witnessParams v =
      Matrix.mulVec (witnessParams (Fin.last 1)).1
          (witnessMLP.evalPrefix witnessParams v (Fin.last 1).castSucc) +
        (witnessParams (Fin.last 1)).2 :=
    TauCeti.Neuromanifold.MLPSpec.realize_succ witnessMLP witnessParams v
  refine h2.trans ?_
  change Matrix.mulVec witnessW1
      (witnessMLP.evalPrefix witnessParams v (Fin.succ 0)) + witnessB1 = _
  rw [h1]

private lemma witness_hidden_cases (i : Fin 3) :
    (fun j ↦ Real.tanh (Matrix.mulVec witnessW0 (witnessInputs i) j + witnessB0 j)) =
      match i with
      | 0 => ![Real.tanh 1, -Real.tanh 1, Real.tanh 1, -Real.tanh 1]
      | 1 => ![Real.tanh 1, Real.tanh 1, -Real.tanh 1, -Real.tanh 1]
      | 2 => ![Real.tanh 1, -Real.tanh 1, -Real.tanh 1, Real.tanh 1] := by
  funext j
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp [witnessW0, witnessB0, witnessInputs, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma witness_realize_cases (i : Fin 3) :
    witnessModel (witnessInputs i) witnessParams =
      match i with
      | 0 => ![-3 * Real.tanh 1 + 1, 3 * Real.tanh 1 - 1]
      | 1 => ![3 * Real.tanh 1 + 1, -3 * Real.tanh 1 - 1]
      | 2 => ![Real.tanh 1 + 1, Real.tanh 1 - 1] := by
  rw [witnessModel_eval, witness_hidden_cases]
  funext k
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    simp [witnessW1, witnessB1] <;>
    ring

private lemma witness_dist_zero_one :
    ‖WithLp.toLp 1 (witnessModel (witnessInputs 0) witnessParams -
      witnessModel (witnessInputs 1) witnessParams)‖ = 12 * Real.tanh 1 := by
  have ht := witness_tanh_one_pos
  rw [l1_norm, witness_realize_cases 0, witness_realize_cases 1, Fin.sum_univ_two]
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (-3 * Real.tanh 1 + 1) - (3 * Real.tanh 1 + 1) = -(6 * Real.tanh 1) by ring,
    show (3 * Real.tanh 1 - 1) - (-3 * Real.tanh 1 - 1) = 6 * Real.tanh 1 by ring,
    abs_neg, abs_of_pos (by linarith)]
  ring

private lemma witness_dist_zero_two :
    ‖WithLp.toLp 1 (witnessModel (witnessInputs 0) witnessParams -
      witnessModel (witnessInputs 2) witnessParams)‖ = 6 * Real.tanh 1 := by
  have ht := witness_tanh_one_pos
  rw [l1_norm, witness_realize_cases 0, witness_realize_cases 2, Fin.sum_univ_two]
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (-3 * Real.tanh 1 + 1) - (Real.tanh 1 + 1) = -(4 * Real.tanh 1) by ring,
    show (3 * Real.tanh 1 - 1) - (Real.tanh 1 - 1) = 2 * Real.tanh 1 by ring,
    abs_neg, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  ring

private lemma witness_dist_one_two :
    ‖WithLp.toLp 1 (witnessModel (witnessInputs 1) witnessParams -
      witnessModel (witnessInputs 2) witnessParams)‖ = 6 * Real.tanh 1 := by
  have ht := witness_tanh_one_pos
  rw [l1_norm, witness_realize_cases 1, witness_realize_cases 2, Fin.sum_univ_two]
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (3 * Real.tanh 1 + 1) - (Real.tanh 1 + 1) = 2 * Real.tanh 1 by ring,
    show (-3 * Real.tanh 1 - 1) - (Real.tanh 1 - 1) = -(4 * Real.tanh 1) by ring,
    abs_neg, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  ring

private lemma witness_dist_symm (i j : Fin 3) :
    ‖WithLp.toLp 1 (witnessModel (witnessInputs i) witnessParams -
      witnessModel (witnessInputs j) witnessParams)‖ =
    ‖WithLp.toLp 1 (witnessModel (witnessInputs j) witnessParams -
      witnessModel (witnessInputs i) witnessParams)‖ := by
  have hneg :
      (WithLp.toLp 1 (witnessModel (witnessInputs i) witnessParams -
        witnessModel (witnessInputs j) witnessParams) : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) =
      -WithLp.toLp 1 (witnessModel (witnessInputs j) witnessParams -
        witnessModel (witnessInputs i) witnessParams) := by
    ext k
    simp [neg_sub]
  rw [hneg, norm_neg]

/-- Exact value of `minPairwiseOutputDist` for `witnessModel` at `witnessParams` on
`witnessInputs`. -/
theorem witness_minPairwiseOutputDist_eq :
    minPairwiseOutputDist witnessModel witnessInputs witnessParams = 6 * Real.tanh 1 := by
  apply le_antisymm
  · exact (minPairwiseOutputDist_le witnessModel witnessInputs witnessParams
      (by decide : (0 : Fin 3) ≠ 2)).trans_eq witness_dist_zero_two
  · rw [le_minPairwiseOutputDist_iff]
    intro i j hij
    have ht := witness_tanh_one_pos
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact False.elim (hij rfl)
    · rw [witness_dist_zero_one]; linarith
    · rw [witness_dist_zero_two]
    · rw [witness_dist_symm, witness_dist_zero_one]; linarith
    · exact False.elim (hij rfl)
    · rw [witness_dist_one_two]
    · rw [witness_dist_symm, witness_dist_zero_two]
    · rw [witness_dist_symm, witness_dist_one_two]
    · exact False.elim (hij rfl)

/-- Explicit rational lower bound `18 / 5 < d_m` for the `witnessMLP` dataset. -/
theorem witness_minPairwiseOutputDist_lower_bound :
    (18 / 5 : ℝ) < minPairwiseOutputDist witnessModel witnessInputs witnessParams := by
  rw [witness_minPairwiseOutputDist_eq]
  linarith [witness_tanh_one_gt]

/-- Positivity of `d_m` for the non-degenerate `witnessMLP` witness. -/
theorem witness_minPairwiseOutputDist_pos :
    0 < minPairwiseOutputDist witnessModel witnessInputs witnessParams :=
  lt_trans (by norm_num) witness_minPairwiseOutputDist_lower_bound

/-- Concrete approximate-inversion recovery on `witnessMLP`: perturbing the output of
`witnessInputs 2` by `1` in the first coordinate stays inside `d_m / 2` and recovers
`witnessInputs 2`. -/
theorem witness_approxInvert_perturbation :
    approxInvert witnessModel witnessInputs witnessParams
      ![Real.tanh 1 + 2, Real.tanh 1 - 1] = witnessInputs 2 := by
  refine approxInvert_eq_of_dist_lt_half_minPairwiseOutputDist (i := 2) ?_
  rw [witness_minPairwiseOutputDist_eq, l1_norm, witness_realize_cases 2, Fin.sum_univ_two]
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  linarith [witness_tanh_one_gt]

end Papers.arxiv_2304_06575
