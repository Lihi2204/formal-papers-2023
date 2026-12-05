module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Polaczyk,
   "Concentration bounds for sampling without replacement and Hoeffding statistics",
   arXiv:2301.03096 (v1), https://arxiv.org/abs/2301.03096. Original paper copyright (c) 2023
   Bartłomiej Polaczyk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_03096.SupremumHoeffding

/-!
# Concentration for Suprema of Empirical Processes Under Sampling Without Replacement

This module formalizes Section 2 ("Sampling without replacement -- concentration for suprema"),
Appendix A ("Proof of Lemma 2.1"), and Appendix B ("Proof of Lemma 2.4") of Bartłomiej Polaczyk,
*Concentration bounds for sampling without replacement and Hoeffding statistics*
(`arXiv:2301.03096v1`, https://arxiv.org/abs/2301.03096), under standard Lean axioms.

For a set of vectors `X : Set (Fin n → ℝ)` and sample size `m ≤ n`:

1. **Suprema under sampling without and with replacement (`eq:Z_def`)**:
   - `worSup hm X σ = sSup ((fun x ↦ ∑ k : Fin m, x (σ (Fin.castLE hm k))) '' X)` under
     `Equiv.Perm.uniformMeasure (Fin n)`.
   - `wrSup X J = sSup ((fun x ↦ ∑ k : Fin m, x (J k)) '' X)` under the uniform product measure
     `wrMeasure n m` on `Fin m → Fin n`.
   - Quadratic envelopes `worSupSq hm X` and `wrSupSq X`, and matrix embedding
     `repeatRowMatrix hm x` identifying `worSup hm X` with `hoeffdingSup (repeatRowMatrix hm '' X)`.
2. **Hoeffding's convex comparison (`Lemma 2.1` & `Appendix A`)**:
   for every convex monotone `φ : ℝ → ℝ` and bounded `X`,
   `E[φ (worSup hm X)] ≤ E[φ (wrSup X)]`, giving in particular `E[worSup hm X] ≤ E[wrSup X]`
   and `E[worSupSq hm X] ≤ E[wrSupSq X]`.
3. **Bernstein tail bound (`Proposition 2.5`)**: for `X ⊆ [-1, 1]^n` and `t ≥ 0`,
   `π_n.real {σ | E[worSup hm X] + t ≤ worSup hm X σ} ≤
     Real.exp (-min (t / 32) (t ^ 2 / (128 * E[worSupSq hm X])))`.
   (Ledoux's MGF bound `Lemma 2.4` and the Bennett-type upper-tail inequality `Theorem 2.2` with
   `C₁ = 36, C₂ = 46` are proved in `Papers.arxiv_2301_03096.SamplingBennett`.)

## Main declarations

* `Papers.arxiv_2301_03096.worSup`, `Papers.arxiv_2301_03096.wrSup`,
  `Papers.arxiv_2301_03096.worSupSq`, `Papers.arxiv_2301_03096.wrSupSq`:
  suprema of linear and squared empirical sums without and with replacement.
* `Papers.arxiv_2301_03096.hoeffding_convex_increasing_worSup_le_wrSup`:
  Hoeffding's convex comparison `E[φ(Z)] ≤ E[φ(Z')]` (`Lemma 2.1`).
* `Papers.arxiv_2301_03096.integral_worSup_le_integral_wrSup`,
  `Papers.arxiv_2301_03096.integral_worSupSq_le_integral_wrSupSq`:
  expectation comparison corollaries for `Z` and `\Sigma^2`.
* `Papers.arxiv_2301_03096.worSup_bernstein`:
  Bernstein upper-tail bound for `worSup hm X` (`Proposition 2.5`).

## Source correspondence

* `sampling.tex`, Section 2 (`\label{sec:suprema}`, lines 151–335,
  1071–1073) and Appendix A (`\label{sec:hoeffding}`, lines 1324–1370):
  - Suprema definitions (`\label{eq:Z_def}`, lines 155–161) ↔
    `Papers.arxiv_2301_03096.worSup`, `Papers.arxiv_2301_03096.wrSup`,
    `Papers.arxiv_2301_03096.worSupSq`, `Papers.arxiv_2301_03096.wrSupSq`.
  - Lemma 2.1 (`\label{L:hoeffding}`, lines 217–223, 1324–1370) ↔
    `Papers.arxiv_2301_03096.hoeffding_convex_increasing_worSup_le_wrSup`.
  - Proposition 2.5 (`\label{L:Z-Bernstein-general}`, lines 317–335, 1071–1073) ↔
    `Papers.arxiv_2301_03096.worSup_bernstein`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Set Real
open scoped BigOperators Topology ENNReal

namespace Papers.arxiv_2301_03096

/-! ### 1. Definitions, uniform product measure, and matrix representation -/

section Definitions

/-- Uniform probability measure on `Fin n` (scaled counting measure `(n : ℝ≥0∞)⁻¹ • Measure.count`,
which is the zero measure when `n = 0`). -/
@[expose] noncomputable def unifFinMeasure (n : ℕ) : Measure (Fin n) :=
  (n : ℝ≥0∞)⁻¹ • Measure.count

/-- Uniform product measure on `Fin m → Fin n` representing i.i.d. uniform sampling with
replacement `(J_1, ..., J_m)` from `Fin n`. -/
@[expose] noncomputable def wrMeasure (n m : ℕ) : Measure (Fin m → Fin n) :=
  Measure.pi (fun _ : Fin m ↦ unifFinMeasure n)

private lemma unifFinMeasure_singleton (n : ℕ) (y : Fin n) :
    unifFinMeasure n {y} = (n : ℝ≥0∞)⁻¹ := by
  simp [unifFinMeasure, Measure.count_singleton']

instance instIsProbabilityMeasureUnifFinMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (unifFinMeasure n) := by
  refine ⟨?_⟩
  have huniv :
      (Set.univ : Set (Fin n)) = ⋃ y ∈ (Finset.univ : Finset (Fin n)), ({y} : Set (Fin n)) := by
    ext y; simp
  rw [huniv, measure_biUnion_finset (fun y _ z _ hyz ↦ Set.disjoint_singleton.mpr hyz)
    (fun _ _ ↦ measurableSet_singleton _)]
  simp only [unifFinMeasure_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)

instance instIsProbabilityMeasureWrMeasure (n m : ℕ) [NeZero n] :
    IsProbabilityMeasure (wrMeasure n m) := by
  dsimp only [wrMeasure]
  infer_instance

/-- Supremum of empirical sums under sampling without replacement:
`worSup hm X σ = sSup ((fun x ↦ ∑ k : Fin m, x (σ (Fin.castLE hm k))) '' X)`. -/
@[expose] noncomputable def worSup {n m : ℕ} (hm : m ≤ n) (X : Set (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (σ (Fin.castLE hm k))) '' X)

/-- Definitional unfolding of `worSup`. -/
theorem worSup_def {n m : ℕ} (hm : m ≤ n) (X : Set (Fin n → ℝ)) (σ : Equiv.Perm (Fin n)) :
    worSup hm X σ = sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (σ (Fin.castLE hm k))) '' X) :=
  rfl

/-- Quadratic envelope under sampling without replacement:
`worSupSq hm X σ = sSup ((fun x ↦ ∑ k : Fin m, x (σ (Fin.castLE hm k)) ^ 2) '' X)`. -/
@[expose] noncomputable def worSupSq {n m : ℕ} (hm : m ≤ n) (X : Set (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (σ (Fin.castLE hm k)) ^ 2) '' X)

/-- Definitional unfolding of `worSupSq`. -/
theorem worSupSq_def {n m : ℕ} (hm : m ≤ n) (X : Set (Fin n → ℝ)) (σ : Equiv.Perm (Fin n)) :
    worSupSq hm X σ = sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (σ (Fin.castLE hm k)) ^ 2) '' X) :=
  rfl

/-- Supremum of empirical sums under sampling with replacement:
`wrSup X J = sSup ((fun x ↦ ∑ k : Fin m, x (J k)) '' X)`. -/
@[expose] noncomputable def wrSup {n m : ℕ} (X : Set (Fin n → ℝ)) (J : Fin m → Fin n) : ℝ :=
  sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (J k)) '' X)

/-- Definitional unfolding of `wrSup`. -/
theorem wrSup_def {n m : ℕ} (X : Set (Fin n → ℝ)) (J : Fin m → Fin n) :
    wrSup X J = sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (J k)) '' X) :=
  rfl

/-- Quadratic envelope under sampling with replacement:
`wrSupSq X J = sSup ((fun x ↦ ∑ k : Fin m, x (J k) ^ 2) '' X)`. -/
@[expose] noncomputable def wrSupSq {n m : ℕ} (X : Set (Fin n → ℝ)) (J : Fin m → Fin n) : ℝ :=
  sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (J k) ^ 2) '' X)

/-- Definitional unfolding of `wrSupSq`. -/
theorem wrSupSq_def {n m : ℕ} (X : Set (Fin n → ℝ)) (J : Fin m → Fin n) :
    wrSupSq X J = sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (J k) ^ 2) '' X) :=
  rfl

@[simp]
theorem worSup_empty {n m : ℕ} (hm : m ≤ n) (σ : Equiv.Perm (Fin n)) :
    worSup hm (∅ : Set (Fin n → ℝ)) σ = 0 := by
  simp [worSup_def]

@[simp]
theorem worSupSq_empty {n m : ℕ} (hm : m ≤ n) (σ : Equiv.Perm (Fin n)) :
    worSupSq hm (∅ : Set (Fin n → ℝ)) σ = 0 := by
  simp [worSupSq_def]

@[simp]
theorem wrSup_empty {n m : ℕ} (J : Fin m → Fin n) :
    wrSup (∅ : Set (Fin n → ℝ)) J = 0 := by
  simp [wrSup_def]

@[simp]
theorem wrSupSq_empty {n m : ℕ} (J : Fin m → Fin n) :
    wrSupSq (∅ : Set (Fin n → ℝ)) J = 0 := by
  simp [wrSupSq_def]

/-- Repeated-row matrix `a^x` associated with `x : Fin n → ℝ` and `m ≤ n`: the first `m` rows
equal `x` and the remaining `n - m` rows are identically zero (`Section 2`). -/
@[expose] def repeatRowMatrix {n m : ℕ} (_hm : m ≤ n) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i.1 < m then x j else 0

/-- Definitional unfolding of `repeatRowMatrix`. -/
theorem repeatRowMatrix_def {n m : ℕ} (hm : m ≤ n) (x : Fin n → ℝ) (i j : Fin n) :
    repeatRowMatrix hm x i j = if i.1 < m then x j else 0 :=
  rfl

/-- Diagonal sum along `σ` of `repeatRowMatrix hm x` equals
`∑ k : Fin m, x (σ (Fin.castLE hm k))`. -/
theorem sum_repeatRowMatrix_perm {n m : ℕ} (hm : m ≤ n) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, repeatRowMatrix hm x i (σ i)) = ∑ k : Fin m, x (σ (Fin.castLE hm k)) := by
  have himg :
      (∑ k : Fin m, x (σ (Fin.castLE hm k))) =
        ∑ i ∈ Finset.univ.image (Fin.castLE hm), x (σ i) :=
    (Finset.sum_image (f := fun i ↦ x (σ i)) (g := Fin.castLE hm) (s := Finset.univ)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)).symm
  rw [himg, ← Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases h : i.1 < m
    · simp [repeatRowMatrix_def, h]
    · exfalso
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact h k.2
  · intro i _ hi
    have hnot : ¬ i.1 < m := fun hlt ↦
      hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [repeatRowMatrix_def, hnot]

/-- `worSup hm X` equals `hoeffdingSup (repeatRowMatrix hm '' X)`. -/
theorem worSup_eq_hoeffdingSup {n m : ℕ} (hm : m ≤ n) (X : Set (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) :
    worSup hm X σ = hoeffdingSup (repeatRowMatrix hm '' X) σ := by
  simp only [worSup_def, hoeffdingSup_def, Set.image_image]
  congr 1
  ext y
  simp only [Set.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (sum_repeatRowMatrix_perm hm x σ).trans h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (sum_repeatRowMatrix_perm hm x σ).symm.trans h⟩⟩

/-- `worSupSq hm X` equals `hoeffdingSupSq (repeatRowMatrix hm '' X)`. -/
theorem worSupSq_eq_hoeffdingSupSq {n m : ℕ} (hm : m ≤ n) (X : Set (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) :
    worSupSq hm X σ = hoeffdingSupSq (repeatRowMatrix hm '' X) σ := by
  have hsq : ∀ x : Fin n → ℝ, repeatRowMatrix hm (fun j ↦ x j ^ 2) =
      fun i j ↦ repeatRowMatrix hm x i j ^ 2 := by
    intro x
    ext i j
    simp only [repeatRowMatrix_def]
    split_ifs <;> simp
  simp only [worSupSq_def, hoeffdingSupSq_def, Set.image_image]
  congr 1
  ext y
  simp only [Set.mem_image]
  refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, ?_⟩⟩
  · have h1 := sum_repeatRowMatrix_perm hm (fun j ↦ x j ^ 2) σ
    rw [hsq] at h1
    exact h1.trans h
  · have h1 := sum_repeatRowMatrix_perm hm (fun j ↦ x j ^ 2) σ
    rw [hsq] at h1
    exact h1.symm.trans h

theorem worSupSq_eq_worSup_sq {n m : ℕ} (hm : m ≤ n) (X : Set (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) :
    worSupSq hm X σ = worSup hm ((fun x j ↦ x j ^ 2) '' X) σ := by
  simp only [worSupSq_def, worSup_def, Set.image_image]

theorem wrSupSq_eq_wrSup_sq {n m : ℕ} (X : Set (Fin n → ℝ)) (J : Fin m → Fin n) :
    wrSupSq X J = wrSup ((fun x j ↦ x j ^ 2) '' X) J := by
  simp only [wrSupSq_def, wrSup_def, Set.image_image]

theorem bddAbove_wrSup_image {n m : ℕ} {X : Set (Fin n → ℝ)} {M : ℝ}
    (hX : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ M) (J : Fin m → Fin n) :
    BddAbove ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (J k)) '' X) := by
  refine ⟨(m : ℝ) * max M 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc
    ∑ k : Fin m, x (J k) ≤ ∑ k : Fin m, |x (J k)| :=
      Finset.sum_le_sum fun k _ ↦ le_abs_self _
    _ ≤ ∑ _k : Fin m, max M 0 :=
      Finset.sum_le_sum fun k _ ↦ (hX x hx (J k)).trans (le_max_left M 0)
    _ = (m : ℝ) * max M 0 := by simp

theorem bddAbove_wrSupSq_image {n m : ℕ} {X : Set (Fin n → ℝ)} {M : ℝ}
    (hX : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ M) (J : Fin m → Fin n) :
    BddAbove ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (J k) ^ 2) '' X) := by
  refine ⟨(m : ℝ) * max M 0 ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc
    ∑ k : Fin m, x (J k) ^ 2 ≤ ∑ _k : Fin m, max M 0 ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 : |x (J k)| ≤ max M 0 := (hX x hx (J k)).trans (le_max_left M 0)
      nlinarith [sq_abs (x (J k)), abs_nonneg (x (J k)), le_max_right M 0]
    _ = (m : ℝ) * max M 0 ^ 2 := by simp

theorem sum_le_wrSup {n m : ℕ} {X : Set (Fin n → ℝ)} {M : ℝ}
    (hX : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ M) {x : Fin n → ℝ} (hx : x ∈ X) (J : Fin m → Fin n) :
    ∑ k : Fin m, x (J k) ≤ wrSup X J :=
  le_csSup (bddAbove_wrSup_image hX J) ⟨x, hx, rfl⟩

theorem sum_sq_le_wrSupSq {n m : ℕ} {X : Set (Fin n → ℝ)} {M : ℝ}
    (hX : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ M) {x : Fin n → ℝ} (hx : x ∈ X) (J : Fin m → Fin n) :
    ∑ k : Fin m, x (J k) ^ 2 ≤ wrSupSq X J :=
  le_csSup (bddAbove_wrSupSq_image hX J) ⟨x, hx, rfl⟩

theorem wrSup_nonneg_of_mem_Icc_zero_one {n m : ℕ} {X : Set (Fin n → ℝ)}
    (hX : ∀ x ∈ X, ∀ j : Fin n, x j ∈ Set.Icc (0 : ℝ) 1) (J : Fin m → Fin n) :
    0 ≤ wrSup X J := by
  have hM : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ 1 := fun x hx j ↦
    abs_le.mpr ⟨by linarith [(hX x hx j).1], (hX x hx j).2⟩
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact (Finset.sum_nonneg fun k _ ↦ (hX x hx (J k)).1).trans (sum_le_wrSup hM hx J)

theorem wrSupSq_nonneg {n m : ℕ} {X : Set (Fin n → ℝ)} {M : ℝ}
    (hX : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ M) (J : Fin m → Fin n) :
    0 ≤ wrSupSq X J := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact (Finset.sum_nonneg fun k _ ↦ sq_nonneg _).trans (sum_sq_le_wrSupSq hX hx J)

theorem wrSup_le_of_mem_Icc {n m : ℕ} {X : Set (Fin n → ℝ)}
    (hX : ∀ x ∈ X, ∀ j : Fin n, x j ∈ Set.Icc (-1 : ℝ) 1) (J : Fin m → Fin n) :
    wrSup X J ≤ (m : ℝ) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    calc
      ∑ k : Fin m, x (J k) ≤ ∑ _k : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ (hX x hx (J k)).2
      _ = (m : ℝ) := by simp

theorem wrSupSq_le_of_mem_Icc {n m : ℕ} {X : Set (Fin n → ℝ)}
    (hX : ∀ x ∈ X, ∀ j : Fin n, x j ∈ Set.Icc (-1 : ℝ) 1) (J : Fin m → Fin n) :
    wrSupSq X J ≤ (m : ℝ) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    calc
      ∑ k : Fin m, x (J k) ^ 2 ≤ ∑ _k : Fin m, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hlo := (hX x hx (J k)).1
        have hhi := (hX x hx (J k)).2
        nlinarith
      _ = (m : ℝ) := by simp

end Definitions

/-! ### 2. Integration over `wrMeasure` -/

section WrIntegration

private lemma integral_fintype_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    (∫ a : α, f a ∂μ) = ∑ a : α, μ.real {a} * f a := by
  have huniv : (Set.univ : Set α) = ⋃ a ∈ (Finset.univ : Finset α), ({a} : Set α) := by
    ext x; simp
  conv_lhs =>
    rw [← Measure.restrict_univ (μ := μ), huniv]
    rw [integral_biUnion_finset _
      (fun _ _ ↦ measurableSet_singleton _)
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ Integrable.of_finite.integrableOn)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_singleton, smul_eq_mul]

theorem integral_unifFinMeasure {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (∫ y : Fin n, f y ∂unifFinMeasure n) = (n : ℝ)⁻¹ * ∑ y : Fin n, f y := by
  rw [integral_fintype_eq_sum]
  simp only [Measure.real, unifFinMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum]

private lemma wrMeasure_singleton (n m : ℕ) [NeZero n] (J : Fin m → Fin n) :
    wrMeasure n m {J} = ((n : ℝ≥0∞) ^ m)⁻¹ := by
  have hpi : ({J} : Set (Fin m → Fin n)) = Set.univ.pi (fun k : Fin m ↦ {J k}) := by
    ext J'
    simp [funext_iff]
  rw [wrMeasure, hpi, Measure.pi_pi]
  simp [unifFinMeasure_singleton, ENNReal.inv_pow]

theorem integral_wrMeasure {n m : ℕ} [NeZero n] (F : (Fin m → Fin n) → ℝ) :
    (∫ J : Fin m → Fin n, F J ∂wrMeasure n m) =
      ((n : ℝ) ^ m)⁻¹ * ∑ J : Fin m → Fin n, F J := by
  rw [integral_fintype_eq_sum]
  simp only [Measure.real, wrMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ← Finset.mul_sum]

theorem integrable_wrMeasure {n m : ℕ} [NeZero n] (F : (Fin m → Fin n) → ℝ) :
    Integrable F (wrMeasure n m) :=
  Integrable.of_finite

end WrIntegration

/-! ### 3. Hoeffding's convex comparison (`Lemma 2.1` & `Appendix A`) -/

section HoeffdingComparison

private lemma card_powersetCard_superset {n m : ℕ} (_hm : m ≤ n) (S : Finset (Fin n))
    (hS : #S ≤ m) :
    #((Finset.univ : Finset (Fin n)).powersetCard m |>.filter (fun A ↦ S ⊆ A)) =
      Nat.choose (n - #S) (m - #S) := by
  let f : Finset (Fin n) → Finset (Fin n) := fun B ↦ S ∪ B
  have hbij :
      ((Finset.univ : Finset (Fin n)).powersetCard m |>.filter (fun A ↦ S ⊆ A)) =
        ((Finset.univ \ S).powersetCard (m - #S)).image f := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image, f]
    constructor
    · rintro ⟨hcard, hsub⟩
      refine ⟨A \ S, ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hsub⟩
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2
      · rw [Finset.card_sdiff_of_subset hsub, hcard]
    · rintro ⟨B, ⟨hBsub, hBcard⟩, rfl⟩
      have hdisj : Disjoint S B := by
        rw [Finset.disjoint_left]
        intro x hxS hxB
        exact (Finset.mem_sdiff.mp (hBsub hxB)).2 hxS
      refine ⟨?_, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hBcard]
      omega
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin]
  · intro B₁ hB₁ B₂ hB₂ heq
    have hdisj₁ : Disjoint S B₁ := Finset.disjoint_left.mpr fun x hxS hxB ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB₁).1 hxB)).2 hxS
    have hdisj₂ : Disjoint S B₂ := Finset.disjoint_left.mpr fun x hxS hxB ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB₂).1 hxB)).2 hxS
    have h1 : (S ∪ B₁) \ S = B₁ := Finset.union_sdiff_cancel_left hdisj₁
    have h2 : (S ∪ B₂) \ S = B₂ := Finset.union_sdiff_cancel_left hdisj₂
    rw [← h1, ← h2]
    exact congrArg (· \ S) heq

private lemma exists_perm_map_eq_of_card_eq {n : ℕ} (A₁ A₂ : Finset (Fin n))
    (hcard : #A₁ = #A₂) :
    ∃ τ : Equiv.Perm (Fin n), A₁.map τ.toEmbedding = A₂ := by
  let e : ↥A₁ ≃ ↥A₂ := Finset.equivOfCardEq hcard
  have hcomp : #((Finset.univ : Finset (Fin n)) \ A₁) =
      #((Finset.univ : Finset (Fin n)) \ A₂) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A₁),
      Finset.card_sdiff_of_subset (Finset.subset_univ A₂), hcard]
  let ec : ↥((Finset.univ : Finset (Fin n)) \ A₁) ≃
      ↥((Finset.univ : Finset (Fin n)) \ A₂) := Finset.equivOfCardEq hcomp
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦ if hx : x ∈ A₁ then (e ⟨x, hx⟩).1
        else (ec ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
      invFun := fun y ↦ if hy : y ∈ A₂ then (e.symm ⟨y, hy⟩).1
        else (ec.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ A₁
        · simp [hx]
        · have hy : (ec ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1 ∉ A₂ :=
            (Finset.mem_sdiff.mp (ec ⟨x, _⟩).2).2
          simp [hx, hy]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ A₂
        · simp [hy]
        · have hx : (ec.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1 ∉ A₁ :=
            (Finset.mem_sdiff.mp (ec.symm ⟨y, _⟩).2).2
          simp [hy, hx] }
  refine ⟨τ, ?_⟩
  ext y
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, τ]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [hx]
  · intro hy
    refine ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, ?_⟩
    simp [(e.symm ⟨y, hy⟩).2]

private lemma hoeffding_combinatorial_convex {n m : ℕ} [NeZero n] (hm : m ≤ n)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Fin n → E) {Ψ : E → ℝ} (hΨ : ConvexOn ℝ Set.univ Ψ) :
    ((Nat.factorial n : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), Ψ (∑ k : Fin m, g (σ (Fin.castLE hm k))) ≤
      ((n : ℝ) ^ m)⁻¹ *
        ∑ J : Fin m → Fin n, Ψ (∑ k : Fin m, g (J k)) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnm_pos : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  have hchoose_pos : (0 : ℝ) < (Nat.choose n m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm)
  let P_m : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard m
  have hP_card : #P_m = Nat.choose n m := by
    simp [P_m, Finset.card_powersetCard, Fintype.card_fin]
  let imgJ : (Fin m → Fin n) → Finset (Fin n) := fun J ↦ Finset.univ.image J
  let w : (Fin m → Fin n) → ℝ := fun J ↦
    ((n : ℝ) ^ m * (Nat.choose (n - #(imgJ J)) (m - #(imgJ J)) : ℝ))⁻¹
  have hw_pos : ∀ J : Fin m → Fin n, 0 < w J := by
    intro J
    have hr_le : #(imgJ J) ≤ m :=
      (Finset.card_image_le).trans (by simp)
    have hc_pos : 0 < Nat.choose (n - #(imgJ J)) (m - #(imgJ J)) :=
      Nat.choose_pos (by omega)
    dsimp only [w]
    positivity
  have hw_sum_A : ∀ J : Fin m → Fin n,
      (∑ A ∈ P_m.filter (fun A ↦ imgJ J ⊆ A), w J) = ((n : ℝ) ^ m)⁻¹ := by
    intro J
    have hr_le : #(imgJ J) ≤ m := (Finset.card_image_le).trans (by simp)
    have hc_pos : (Nat.choose (n - #(imgJ J)) (m - #(imgJ J)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [Finset.sum_const, card_powersetCard_superset hm (imgJ J) hr_le, nsmul_eq_mul]
    dsimp only [w]
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hc_pos, mul_one]
  let Sw : Finset (Fin n) → ℝ := fun A ↦
    ∑ J ∈ Finset.univ.filter (fun J : Fin m → Fin n ↦ imgJ J ⊆ A), w J
  have hSw_inv : ∀ (A : Finset (Fin n)) (τ : Equiv.Perm (Fin n)),
      Sw (A.map τ.toEmbedding) = Sw A := by
    intro A τ
    let eJ : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
      { toFun := fun J k ↦ τ.symm (J k)
        invFun := fun J k ↦ τ (J k)
        left_inv := fun J ↦ funext fun k ↦ τ.apply_symm_apply (J k)
        right_inv := fun J ↦ funext fun k ↦ τ.symm_apply_apply (J k) }
    dsimp only [Sw]
    refine Finset.sum_nbij eJ.toFun ?_ (fun _ _ _ _ h ↦ eJ.injective h) ?_ ?_
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      have hmem := hJ (Finset.mem_image_of_mem J (Finset.mem_univ k))
      obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp hmem
      simpa [eJ] using (τ.symm_apply_eq.mpr haeq.symm) ▸ ha
    · intro J hJ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      refine ⟨eJ.symm J, ?_, eJ.apply_symm_apply J⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_map.mpr ⟨J k, hJ (Finset.mem_image_of_mem J (Finset.mem_univ k)), rfl⟩
    · intro J _
      have hcard_eq : #(imgJ (eJ J)) = #(imgJ J) := by
        have himg : imgJ (eJ J) = (imgJ J).map τ.symm.toEmbedding := by
          ext y
          simp only [imgJ, eJ, Equiv.coe_fn_mk, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨k, hk⟩ ↦ ⟨J k, ⟨k, rfl⟩, hk⟩, fun ⟨_, ⟨k, rfl⟩, hk⟩ ↦ ⟨k, hk⟩⟩
        rw [himg, Finset.card_map]
      change w J = w (eJ J)
      dsimp only [w]
      rw [hcard_eq]
  have hSw_eq : ∀ A ∈ P_m, Sw A = (Nat.choose n m : ℝ)⁻¹ := by
    have htot : ∑ A ∈ P_m, Sw A = 1 := by
      dsimp only [Sw]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ J : Fin m → Fin n,
          (∑ A ∈ P_m, if imgJ J ⊆ A then w J else 0) = ((n : ℝ) ^ m)⁻¹ := by
        intro J
        rw [← Finset.sum_filter]
        exact hw_sum_A J
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, mul_inv_cancel₀ hnm_pos.ne']
    intro A hA
    have hA_card : #A = m := (Finset.mem_powersetCard.mp hA).2
    have hconst : ∑ A' ∈ P_m, Sw A' = (Nat.choose n m : ℝ) * Sw A := by
      have hall : ∀ A' ∈ P_m, Sw A' = Sw A := by
        intro A' hA'
        obtain ⟨τ, hτ⟩ := exists_perm_map_eq_of_card_eq A A'
          (hA_card.trans (Finset.mem_powersetCard.mp hA').2.symm)
        rw [← hτ, hSw_inv]
      rw [Finset.sum_congr rfl hall, Finset.sum_const, hP_card, nsmul_eq_mul]
    rw [htot] at hconst
    exact eq_inv_of_mul_eq_one_right hconst.symm
  have hsubset_bound : ∀ A ∈ P_m,
      Ψ (∑ a ∈ A, g a) ≤
        ∑ J ∈ Finset.univ.filter (fun J : Fin m → Fin n ↦ imgJ J ⊆ A),
          ((Nat.choose n m : ℝ) * w J) * Ψ (∑ k : Fin m, g (J k)) := by
    intro A hA
    let S_A := Finset.univ.filter (fun J : Fin m → Fin n ↦ imgJ J ⊆ A)
    let p : (Fin m → Fin n) → ℝ := fun J ↦ (Nat.choose n m : ℝ) * w J
    have hp_nn : ∀ J ∈ S_A, 0 ≤ p J := fun J _ ↦ mul_nonneg hchoose_pos.le (hw_pos J).le
    have hp_sum : ∑ J ∈ S_A, p J = 1 := by
      simp only [p, ← Finset.mul_sum]
      change (Nat.choose n m : ℝ) * Sw A = 1
      rw [hSw_eq A hA, mul_inv_cancel₀ hchoose_pos.ne']
    have hbar_eq : (∑ J ∈ S_A, p J • ∑ k : Fin m, g (J k)) = ∑ a ∈ A, g a := by
      have hJ_split : ∀ J : Fin m → Fin n, imgJ J ⊆ A →
          (∑ k : Fin m, g (J k)) =
            ∑ a ∈ A, (#(Finset.univ.filter (fun k : Fin m ↦ J k = a)) : ℝ) • g a := by
        intro J hJsub
        have hpart : (∑ k : Fin m, g (J k)) =
            ∑ a ∈ A, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ J k = a), g (J k) :=
          (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := A) (g := J)
            (fun k _ ↦ hJsub (Finset.mem_image_of_mem J (Finset.mem_univ k)))
            (fun k ↦ g (J k))).symm
        rw [hpart]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hcongr :
            ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ J k = a), g (J k) =
              ∑ _k ∈ Finset.univ.filter (fun k : Fin m ↦ J k = a), g a :=
          Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
        rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      calc
        ∑ J ∈ S_A, p J • ∑ k : Fin m, g (J k)
            = ∑ J ∈ S_A, p J • ∑ a ∈ A,
                (#(Finset.univ.filter (fun k : Fin m ↦ J k = a)) : ℝ) • g a :=
              Finset.sum_congr rfl fun J hJ ↦ by rw [hJ_split J (Finset.mem_filter.mp hJ).2]
        _ = ∑ a ∈ A,
              (∑ J ∈ S_A, p J * (#(Finset.univ.filter (fun k : Fin m ↦ J k = a)) : ℝ)) • g a := by
              simp_rw [Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_smul]
        _ = ∑ a ∈ A, (1 : ℝ) • g a := by
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              congr 1
              let c : Fin n → ℝ := fun x ↦
                ∑ J ∈ S_A, p J * (#(Finset.univ.filter (fun k : Fin m ↦ J k = x)) : ℝ)
              have hc_swap : ∀ a₁ ∈ A, ∀ a₂ ∈ A, c a₁ = c a₂ := by
                intro a₁ ha₁ a₂ ha₂
                let τ := Equiv.swap a₁ a₂
                let eJ : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
                  { toFun := fun J k ↦ τ (J k)
                    invFun := fun J k ↦ τ (J k)
                    left_inv := fun J ↦ funext fun k ↦ Equiv.swap_apply_self a₁ a₂ (J k)
                    right_inv := fun J ↦ funext fun k ↦ Equiv.swap_apply_self a₁ a₂ (J k) }
                dsimp only [c]
                refine Finset.sum_nbij eJ.toFun ?_ (fun _ _ _ _ h ↦ eJ.injective h) ?_ ?_
                · intro J hJ
                  simp only [S_A, Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
                  intro y hy
                  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
                  have hkA := hJ (Finset.mem_image_of_mem J (Finset.mem_univ k))
                  dsimp only [eJ, Equiv.coe_fn_mk, τ]
                  by_cases h1 : J k = a₁
                  · rw [h1, Equiv.swap_apply_left]; exact ha₂
                  · by_cases h2 : J k = a₂
                    · rw [h2, Equiv.swap_apply_right]; exact ha₁
                    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hkA
                · intro J hJ
                  simp only [S_A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
                    true_and] at hJ
                  refine ⟨eJ.symm J, ?_, eJ.apply_symm_apply J⟩
                  simp only [S_A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                  intro y hy
                  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
                  have hkA := hJ (Finset.mem_image_of_mem J (Finset.mem_univ k))
                  dsimp only [eJ, Equiv.coe_fn_symm_mk, τ]
                  by_cases h1 : J k = a₁
                  · rw [h1, Equiv.swap_apply_left]; exact ha₂
                  · by_cases h2 : J k = a₂
                    · rw [h2, Equiv.swap_apply_right]; exact ha₁
                    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hkA
                · intro J _
                  have hcard_img : #(imgJ (eJ J)) = #(imgJ J) := by
                    have himg : imgJ (eJ J) = (imgJ J).map τ.toEmbedding := by
                      ext y
                      simp only [imgJ, eJ, Equiv.coe_fn_mk, Finset.mem_image, Finset.mem_univ,
                        true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
                      exact ⟨fun ⟨k, hk⟩ ↦ ⟨J k, ⟨k, rfl⟩, hk⟩, fun ⟨_, ⟨k, rfl⟩, hk⟩ ↦ ⟨k, hk⟩⟩
                    rw [himg, Finset.card_map]
                  have hcard_fib :
                      #(Finset.univ.filter (fun k : Fin m ↦ eJ J k = a₂)) =
                        #(Finset.univ.filter (fun k : Fin m ↦ J k = a₁)) := by
                    congr 1
                    ext k
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eJ, Equiv.coe_fn_mk, τ]
                    exact ⟨fun h ↦ τ.injective (h.trans (Equiv.swap_apply_left a₁ a₂).symm),
                      fun h ↦ by rw [h, Equiv.swap_apply_left]⟩
                  change p J * (#(Finset.univ.filter (fun k : Fin m ↦ J k = a₁)) : ℝ) =
                    p (eJ J) * (#(Finset.univ.filter (fun k : Fin m ↦ eJ J k = a₂)) : ℝ)
                  dsimp only [p, w]
                  rw [hcard_img, hcard_fib]
              have hsum_c : ∑ x ∈ A, c x = (m : ℝ) := by
                dsimp only [c]
                rw [Finset.sum_comm]
                have hinner : ∀ J ∈ S_A,
                    (∑ x ∈ A, p J * (#(Finset.univ.filter (fun k : Fin m ↦ J k = x)) : ℝ)) =
                      p J * (m : ℝ) := by
                  intro J hJ
                  rw [← Finset.mul_sum]
                  congr 1
                  norm_cast
                  have hpart : (∑ x ∈ A, #(Finset.univ.filter (fun k : Fin m ↦ J k = x))) =
                      #(Finset.univ : Finset (Fin m)) :=
                    (Finset.card_eq_sum_card_fiberwise
                      (f := J) (s := Finset.univ) (t := A)
                      (fun k _ ↦ (Finset.mem_filter.mp hJ).2
                        (Finset.mem_image_of_mem J (Finset.mem_univ k)))).symm
                  simpa using hpart
                rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, hp_sum, one_mul]
              have hconst_c : ∑ x ∈ A, c x = (m : ℝ) * c a := by
                rw [Finset.sum_congr rfl fun x hx ↦ hc_swap x hx a ha, Finset.sum_const,
                  (Finset.mem_powersetCard.mp hA).2, nsmul_eq_mul]
              have hm_cases : m = 0 ∨ 0 < m := Nat.eq_zero_or_pos m
              rcases hm_cases with rfl | hm_pos
              · have hA0 : A = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hA).2
                simp [hA0] at ha
              · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
                rw [hsum_c] at hconst_c
                exact mul_left_cancel₀ hm_ne (hconst_c.symm.trans (mul_one _).symm)
        _ = ∑ a ∈ A, g a := by simp
    have hjen := hΨ.map_sum_le (p := fun J : Fin m → Fin n ↦ ∑ k : Fin m, g (J k))
      hp_nn hp_sum (fun J _ ↦ Set.mem_univ _)
    rw [hbar_eq] at hjen
    exact hjen
  have havg_P :
      (Nat.choose n m : ℝ)⁻¹ * ∑ A ∈ P_m, Ψ (∑ a ∈ A, g a) ≤
        ((n : ℝ) ^ m)⁻¹ * ∑ J : Fin m → Fin n, Ψ (∑ k : Fin m, g (J k)) := by
    calc
      (Nat.choose n m : ℝ)⁻¹ * ∑ A ∈ P_m, Ψ (∑ a ∈ A, g a)
          ≤ (Nat.choose n m : ℝ)⁻¹ *
              ∑ A ∈ P_m, ∑ J ∈ Finset.univ.filter (fun J : Fin m → Fin n ↦ imgJ J ⊆ A),
                ((Nat.choose n m : ℝ) * w J) * Ψ (∑ k : Fin m, g (J k)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsubset_bound) (by positivity)
      _ = ∑ A ∈ P_m, ∑ J ∈ Finset.univ.filter (fun J : Fin m → Fin n ↦ imgJ J ⊆ A),
            w J * Ψ (∑ k : Fin m, g (J k)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hchoose_pos.ne', one_mul]
      _ = ∑ J : Fin m → Fin n,
            (∑ A ∈ P_m.filter (fun A ↦ imgJ J ⊆ A), w J) * Ψ (∑ k : Fin m, g (J k)) := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> simp
      _ = ((n : ℝ) ^ m)⁻¹ * ∑ J : Fin m → Fin n, Ψ (∑ k : Fin m, g (J k)) := by
            simp_rw [hw_sum_A, ← Finset.mul_sum]
  have hperm_eq :
      ((Nat.factorial n : ℝ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), Ψ (∑ k : Fin m, g (σ (Fin.castLE hm k))) =
        (Nat.choose n m : ℝ)⁻¹ * ∑ A ∈ P_m, Ψ (∑ a ∈ A, g a) := by
    let imgPerm : Equiv.Perm (Fin n) → Finset (Fin n) := fun σ ↦
      Finset.univ.image (fun k : Fin m ↦ σ (Fin.castLE hm k))
    have himg_mem : ∀ σ : Equiv.Perm (Fin n), imgPerm σ ∈ P_m := by
      intro σ
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      dsimp only [imgPerm]
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.castLE_injective hm (σ.injective h)),
        Finset.card_univ, Fintype.card_fin]
    have hsum_perm_A : ∀ σ : Equiv.Perm (Fin n),
        (∑ k : Fin m, g (σ (Fin.castLE hm k))) = ∑ a ∈ imgPerm σ, g a := by
      intro σ
      exact (Finset.sum_image (fun _ _ _ _ h ↦
        (σ.injective.comp (Fin.castLE_injective hm)) h)).symm
    have hpart :
        ∑ σ : Equiv.Perm (Fin n), Ψ (∑ k : Fin m, g (σ (Fin.castLE hm k))) =
          ∑ A ∈ P_m, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ imgPerm σ = A),
            Ψ (∑ a ∈ A, g a) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := P_m)
        (g := imgPerm) (fun σ _ ↦ himg_mem σ) (fun σ ↦ Ψ (∑ k : Fin m, g (σ (Fin.castLE hm k))))]
      refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [hsum_perm_A, (Finset.mem_filter.mp hσ).2]
    have hfib_card : ∀ A ∈ P_m,
        #(Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ imgPerm σ = A)) =
          Nat.factorial m * Nat.factorial (n - m) := by
      intro A hA
      have hA_card : #A = m := (Finset.mem_powersetCard.mp hA).2
      let fMap : Equiv.Perm (Fin n) → (Fin m → Fin n) := fun σ k ↦ σ (Fin.castLE hm k)
      let T_A : Finset (Fin m → Fin n) :=
        Finset.univ.filter (fun f : Fin m → Fin n ↦ Function.Injective f ∧ Finset.univ.image f = A)
      have hfib_f : ∀ f ∈ T_A,
          #(Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ fMap σ = f)) =
            Nat.factorial (n - m) := by
        intro f hf
        obtain ⟨hf_inj, _⟩ := (Finset.mem_filter.mp hf).2
        let S_m : Finset (Fin n) := Finset.univ.image (Fin.castLE hm)
        let f' : Fin n → Fin n := fun i ↦ if hi : i.1 < m then f ⟨i.1, hi⟩ else i
        have hf'_inj : Set.InjOn f' (S_m : Set (Fin n)) := by
          intro i₁ hi₁ i₂ hi₂ heq
          obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi₁)
          obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi₂)
          simp only [f', Fin.val_castLE, k₁.2, k₂.2, ↓reduceDIte] at heq
          exact congrArg (Fin.castLE hm) (hf_inj heq)
        have heq_filt :
            Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ fMap σ = f) =
              Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∈ S_m, σ i = f' i) := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_m]
          refine ⟨fun h i hi ↦ ?_, fun h ↦ funext fun k ↦ ?_⟩
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
            have hk_lt : (Fin.castLE hm k).1 < m := k.2
            simp only [f', hk_lt, ↓reduceDIte]
            exact congrFun h k
          · have hk := h (Fin.castLE hm k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
            have hk_lt : (Fin.castLE hm k).1 < m := k.2
            simp only [f', hk_lt, ↓reduceDIte] at hk
            exact hk
        rw [heq_filt]
        have hcard1 := Equiv.Perm.card_filter_eqOn_finset S_m f' hf'_inj
        have hSm_card : #S_m = m := by
          rw [Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_univ,
            Fintype.card_fin]
        simp only [Fintype.card_fin, hSm_card] at hcard1
        convert hcard1 using 2
        ext σ; simp
      have hT_card : #T_A = Nat.factorial m := by
        let eA : (Fin m ≃ A) ≃
            {f : Fin m → Fin n // Function.Injective f ∧ Finset.univ.image f = A} :=
          { toFun := fun e ↦ ⟨fun k ↦ (e k).1,
              ⟨fun k₁ k₂ h ↦ e.injective (Subtype.ext h), by
                ext y
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2,
                  fun hy ↦ ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩⟩⟩⟩
            invFun := fun f ↦ Equiv.ofBijective
              (fun k ↦ ⟨f.1 k, by
                have hmem : f.1 k ∈ Finset.univ.image f.1 :=
                  Finset.mem_image_of_mem f.1 (Finset.mem_univ k)
                rwa [f.2.2] at hmem⟩)
              ⟨fun k₁ k₂ h ↦ f.2.1 (congrArg Subtype.val h),
               fun ⟨y, hy⟩ ↦ by
                 rw [← f.2.2] at hy
                 obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
                 exact ⟨k, rfl⟩⟩
            left_inv := fun e ↦ by ext k; rfl
            right_inv := fun f ↦ by ext k; rfl }
        have hcard_sub : #T_A = Fintype.card {f : Fin m → Fin n //
            Function.Injective f ∧ Finset.univ.image f = A} :=
          (Fintype.card_subtype _).symm
        rw [hcard_sub, ← Fintype.card_congr eA,
          Fintype.card_congr
            (Equiv.equivCongr (Equiv.refl (Fin m)) (Finset.equivFinOfCardEq hA_card)),
          Fintype.card_perm, Fintype.card_fin]
      have hdecomp :
          #(Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ imgPerm σ = A)) =
            ∑ f ∈ T_A, #(Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ fMap σ = f)) := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, T_A]
          refine ⟨fun hA_eq ↦ ⟨fMap σ, ⟨⟨?_, hA_eq⟩, rfl⟩⟩, ?_⟩
          · exact σ.injective.comp (Fin.castLE_injective hm)
          · rintro ⟨f, ⟨⟨_, hfA⟩, rfl⟩⟩
            exact hfA
        · intro f₁ _ f₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro σ h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hdecomp, Finset.sum_congr rfl hfib_f, Finset.sum_const, hT_card, smul_eq_mul]
    rw [hpart]
    have hconst_part :
        (∑ A ∈ P_m,
          ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ imgPerm σ = A),
            Ψ (∑ a ∈ A, g a)) =
        ∑ A ∈ P_m,
          (#(Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ imgPerm σ = A)) : ℝ) *
            Ψ (∑ a ∈ A, g a) := by
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst_part]
    have hrew_sum :
        (∑ A ∈ P_m,
          (#(Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ imgPerm σ = A)) : ℝ) *
            Ψ (∑ a ∈ A, g a)) =
        (Nat.factorial m * Nat.factorial (n - m) : ℝ) * ∑ A ∈ P_m, Ψ (∑ a ∈ A, g a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [hfib_card A hA, Nat.cast_mul, mul_assoc]
    rw [hrew_sum, ← mul_assoc]
    congr 1
    have hchoose_mul := Nat.choose_mul_factorial_mul_factorial hm
    rw [mul_assoc] at hchoose_mul
    have hchoose_mul_r :
        (Nat.choose n m : ℝ) * ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ)) =
          (Nat.factorial n : ℝ) := by
      exact_mod_cast hchoose_mul
    have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnm_ne : (Nat.factorial (n - m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
    rw [← hchoose_mul_r]
    field_simp [hchoose_pos.ne', hm_ne, hnm_ne]
  rw [hperm_eq]
  exact havg_P

/-- **Hoeffding's convex comparison (`Lemma 2.1` & `Appendix A`)**: for any bounded vector set
`X : Set (Fin n → ℝ)`, sample size `m ≤ n`, and convex monotone function `φ : ℝ → ℝ`,
`∫ σ, φ (worSup hm X σ) ∂Equiv.Perm.uniformMeasure (Fin n) ≤ ∫ J, φ (wrSup X J) ∂wrMeasure n m`. -/
theorem hoeffding_convex_increasing_worSup_le_wrSup {n m : ℕ} [NeZero n]
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hm : m ≤ n) {X : Set (Fin n → ℝ)} {M : ℝ}
    (hX : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ M)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_mono : Monotone φ) :
    (∫ σ : Equiv.Perm (Fin n), φ (worSup hm X σ) ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      ∫ J : Fin m → Fin n, φ (wrSup X J) ∂wrMeasure n m := by
  let g : Fin n → (Fin n → ℝ) := fun i ↦ Pi.single i (1 : ℝ)
  let h : (Fin n → ℝ) → ℝ := fun v ↦ sSup ((fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i * v i) '' X)
  let Ψ : (Fin n → ℝ) → ℝ := fun v ↦ φ (h v)
  have hbnd_h : ∀ v : Fin n → ℝ, BddAbove ((fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i * v i) '' X) := by
    intro v
    refine ⟨∑ i : Fin n, max M 0 * |v i|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      x i * v i ≤ |x i * v i| := le_abs_self _
      _ = |x i| * |v i| := abs_mul _ _
      _ ≤ max M 0 * |v i| :=
            mul_le_mul_of_nonneg_right ((hX x hx i).trans (le_max_left M 0)) (abs_nonneg _)
  have hh_conv : ConvexOn ℝ Set.univ h := by
    refine ⟨convex_univ, fun v _ w _ a b ha hb _ ↦ ?_⟩
    dsimp only [h]
    rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp [Set.image_empty, Real.sSup_empty]
    · refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hlin : ∑ i : Fin n, x i * (a • v + b • w) i =
          a * (∑ i : Fin n, x i * v i) + b * (∑ i : Fin n, x i * w i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only
      rw [hlin]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_csSup (hbnd_h v) ⟨x, hx, rfl⟩) ha)
        (mul_le_mul_of_nonneg_left (le_csSup (hbnd_h w) ⟨x, hx, rfl⟩) hb)
  have hΨ_conv : ConvexOn ℝ Set.univ Ψ := by
    refine ⟨convex_univ, fun v hv w hw a b ha hb hab ↦ ?_⟩
    dsimp only [Ψ]
    exact (hφ_mono (hh_conv.2 hv hw ha hb hab)).trans
      (hφ_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  have h_sum_single : ∀ (f : Fin m → Fin n) (x : Fin n → ℝ),
      (∑ i : Fin n, x i * (∑ k : Fin m, g (f k)) i) = ∑ k : Fin m, x (f k) := by
    intro f x
    simp only [g, Finset.sum_apply, Pi.single_apply]
    simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_ite_eq']
    simp
  have hwor_eq : ∀ σ : Equiv.Perm (Fin n),
      φ (worSup hm X σ) = Ψ (∑ k : Fin m, g (σ (Fin.castLE hm k))) := by
    intro σ
    dsimp only [Ψ, h, worSup_def]
    congr 2
    ext y
    simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (h_sum_single _ x).trans h⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (h_sum_single _ x).symm.trans h⟩⟩
  have hwr_eq : ∀ J : Fin m → Fin n,
      φ (wrSup X J) = Ψ (∑ k : Fin m, g (J k)) := by
    intro J
    dsimp only [Ψ, h, wrSup_def]
    congr 2
    ext y
    simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (h_sum_single J x).trans h⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (h_sum_single J x).symm.trans h⟩⟩
  simp_rw [hwor_eq, hwr_eq]
  rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin, integral_wrMeasure]
  exact hoeffding_combinatorial_convex hm g hΨ_conv

/-- Corollary of `Lemma 2.1` for expectations: `E[worSup hm X] ≤ E[wrSup X]`. -/
theorem integral_worSup_le_integral_wrSup {n m : ℕ} [NeZero n]
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hm : m ≤ n) {X : Set (Fin n → ℝ)} {M : ℝ}
    (hX : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ M) :
    (∫ σ : Equiv.Perm (Fin n), worSup hm X σ ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m :=
  hoeffding_convex_increasing_worSup_le_wrSup hm hX (convexOn_id convex_univ) monotone_id

/-- Corollary of `Lemma 2.1` for quadratic envelopes: `E[worSupSq hm X] ≤ E[wrSupSq X]`. -/
theorem integral_worSupSq_le_integral_wrSupSq {n m : ℕ} [NeZero n]
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hm : m ≤ n) {X : Set (Fin n → ℝ)} {M : ℝ}
    (hX : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ M) :
    (∫ σ : Equiv.Perm (Fin n), worSupSq hm X σ ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      ∫ J : Fin m → Fin n, wrSupSq X J ∂wrMeasure n m := by
  simp_rw [worSupSq_eq_worSup_sq, wrSupSq_eq_wrSup_sq]
  refine hoeffding_convex_increasing_worSup_le_wrSup hm (M := max M 0 ^ 2) ?_
    (convexOn_id convex_univ) monotone_id
  rintro _ ⟨x, hx, rfl⟩ j
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 := (hX x hx j).trans (le_max_left M 0)
  nlinarith [sq_abs (x j), abs_nonneg (x j), le_max_right M 0]

end HoeffdingComparison

/-! ### 4. Bernstein upper-tail bound (`Proposition 2.5`) -/

section WorBernstein

/-- **Bernstein concentration inequality for suprema under sampling without replacement
(`Proposition 2.5`)**: for `X ⊆ [-1, 1]^n`, `m ≤ n`, and `t ≥ 0`,
`(Equiv.Perm.uniformMeasure (Fin n)).real {σ | E[worSup hm X] + t ≤ worSup hm X σ} ≤
  Real.exp (-min (t / 32) (t ^ 2 / (128 * E[worSupSq hm X])))`. -/
theorem worSup_bernstein {n m : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hm : m ≤ n) {X : Set (Fin n → ℝ)}
    (hX : ∀ x ∈ X, ∀ j : Fin n, x j ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), worSup hm X τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            worSup hm X σ} ≤
      Real.exp (-min (t / 32)
        (t ^ 2 / (128 *
          ∫ τ : Equiv.Perm (Fin n), worSupSq hm X τ ∂Equiv.Perm.uniformMeasure (Fin n)))) := by
  have hR : ∀ r ∈ (repeatRowMatrix hm '' X), ∀ i j : Fin n, r i j ∈ Set.Icc (-1 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩ i j
    simp only [repeatRowMatrix_def]
    split_ifs
    · exact hX x hx j
    · exact ⟨by norm_num, by norm_num⟩
  have hb := hoeffdingSup_bernstein hR ht
  simpa only [← worSup_eq_hoeffdingSup hm X, ← worSupSq_eq_hoeffdingSupSq hm X] using hb

end WorBernstein

end Papers.arxiv_2301_03096
