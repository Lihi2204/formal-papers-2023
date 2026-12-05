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

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import Papers.arxiv_2301_03096.SamplingSuprema

/-!
# Rademacher Symmetrization Comparison (`Remark 2.3`)

This module formalizes Remark 2.3 of Bartłomiej Polaczyk,
*Concentration bounds for sampling without replacement and Hoeffding statistics*
(`arXiv:2301.03096v1`, https://arxiv.org/abs/2301.03096), in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_03096.rademacherProductMeasure`, `Papers.arxiv_2301_03096.rademacherSup`,
  `Papers.arxiv_2301_03096.coordVariance`: Rademacher product measure, Rademacher empirical
  process supremum, and coordinate variance under uniform sampling.
* `Papers.arxiv_2301_03096.integral_wrSupSq_le_variance_add_eight_rademacherSup`:
  Rademacher symmetrization and Ledoux–Talagrand contraction bound
  `E[wrSupSq X] ≤ m * sup_{x ∈ X} coordVariance x + 8 * E[rademacherSup X]`.
* `Papers.arxiv_2301_03096.integral_rademacherSup_le_two_integral_wrSup_of_symm` and
  `Papers.arxiv_2301_03096.integral_wrSupSq_le_eight_tbk_proxy_of_symm`:
  desymmetrization and variance-proxy comparison for origin-symmetric zero-mean sets (`Remark 2.3`).

## Source correspondence

* `sampling.tex`, Remark 2.3 (`\label{R:TBK-comparision}`,
  lines 245–298).
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Set Real
open scoped BigOperators Topology ENNReal

namespace Papers.arxiv_2301_03096

section RademacherComparison

/-- Independent Rademacher product measure on `Fin m → ℝ` built from
`TauCeti.Probability.rademacherMeasure`. -/
@[expose] noncomputable def rademacherProductMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)

/-- `rademacherProductMeasure m` is a probability measure on `Fin m → ℝ`. -/
instance instIsProbabilityMeasureRademacherProductMeasure (m : ℕ) :
    IsProbabilityMeasure (rademacherProductMeasure m) := by
  dsimp only [rademacherProductMeasure]
  infer_instance

/-- Rademacher empirical process supremum `sup_{x ∈ X} ∑_{k=1}^m ε_k x_{J_k}`. -/
@[expose] noncomputable def rademacherSup {n m : ℕ} (X : Set (Fin n → ℝ))
    (ε : Fin m → ℝ) (J : Fin m → Fin n) : ℝ :=
  sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * x (J k)) '' X)

/-- Definitional unfolding of `rademacherSup`. -/
theorem rademacherSup_def {n m : ℕ} (X : Set (Fin n → ℝ))
    (ε : Fin m → ℝ) (J : Fin m → Fin n) :
    rademacherSup X ε J = sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * x (J k)) '' X) :=
  rfl

/-- Coordinate variance `(1 / n) ∑_{j=1}^n (x_j - x̄)^2` under uniform sampling on `Fin n`. -/
@[expose] noncomputable def coordVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, (x j - (n : ℝ)⁻¹ * ∑ i : Fin n, x i) ^ 2

/-- The Rademacher hypercube `{-1, 1}^m` in `Fin m → ℝ`. -/
@[expose] noncomputable def rademacherCube (m : ℕ) : Finset (Fin m → ℝ) :=
  Fintype.piFinset (fun _ : Fin m ↦ ({-1, 1} : Finset ℝ))

/-- The Rademacher hypercube `{-1, 1}^m` has cardinality `2 ^ m`. -/
theorem card_rademacherCube (m : ℕ) : #(rademacherCube m) = 2 ^ m := by
  simp [rademacherCube, Fintype.card_piFinset, Finset.card_pair (by norm_num : (-1 : ℝ) ≠ 1)]

/-- Membership in `rademacherCube m` characterizes vectors with coordinates in `{-1, 1}`. -/
theorem mem_rademacherCube_iff {m : ℕ} (ε : Fin m → ℝ) :
    ε ∈ rademacherCube m ↔ ∀ k : Fin m, ε k = -1 ∨ ε k = 1 := by
  simp [rademacherCube, Fintype.mem_piFinset]

private lemma rademacherProductMeasure_singleton_of_mem {m : ℕ} {ε : Fin m → ℝ}
    (hε : ε ∈ rademacherCube m) :
    rademacherProductMeasure m {ε} = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  have hpi : ({ε} : Set (Fin m → ℝ)) = Set.univ.pi (fun k : Fin m ↦ {ε k}) := by
    ext ε'
    simp [funext_iff]
  rw [rademacherProductMeasure, hpi, Measure.pi_pi]
  have hk : ∀ k : Fin m, TauCeti.Probability.rademacherMeasure {ε k} = (2 : ℝ≥0∞)⁻¹ := by
    intro k
    have hk_mem := (mem_rademacherCube_iff ε).mp hε k
    simp [hk_mem]
  simp [hk, ENNReal.inv_pow]

private lemma rademacherProductMeasure_cube_compl (m : ℕ) :
    rademacherProductMeasure m ((rademacherCube m : Set (Fin m → ℝ))ᶜ) = 0 := by
  have hmeas : MeasurableSet (rademacherCube m : Set (Fin m → ℝ)) := Finset.measurableSet _
  have hcard : #(rademacherCube m) = 2 ^ m := card_rademacherCube m
  have huniv :
      (rademacherCube m : Set (Fin m → ℝ)) =
        ⋃ ε ∈ rademacherCube m, ({ε} : Set (Fin m → ℝ)) := by
    ext ε; simp
  have hmass : rademacherProductMeasure m (rademacherCube m : Set (Fin m → ℝ)) = 1 := by
    rw [huniv, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
    rw [Finset.sum_congr rfl fun ε hε ↦ rademacherProductMeasure_singleton_of_mem hε]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (pow_ne_zero m (by norm_num : (2 : ℝ≥0∞) ≠ 0))
      (ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  rw [measure_compl hmeas (measure_ne_top _ _), measure_univ, hmass, tsub_self]

/-- Bochner integration against `rademacherProductMeasure m` is the uniform average over
`{-1, 1}^m`. -/
theorem integral_rademacherProductMeasure {m : ℕ} (F : (Fin m → ℝ) → ℝ) :
    (∫ ε : Fin m → ℝ, F ε ∂rademacherProductMeasure m) =
      ((2 : ℝ) ^ m)⁻¹ * ∑ ε ∈ rademacherCube m, F ε := by
  have hae : F =ᵐ[rademacherProductMeasure m]
      (rademacherCube m : Set (Fin m → ℝ)).indicator F := by
    filter_upwards [ae_iff.mpr (rademacherProductMeasure_cube_compl m)] with ε hε
    exact (Set.indicator_of_mem hε F).symm
  rw [integral_congr_ae hae]
  have hind_eq :
      (∫ ε : Fin m → ℝ, (rademacherCube m : Set (Fin m → ℝ)).indicator F ε
        ∂rademacherProductMeasure m) =
      ∑ ε ∈ rademacherCube m, (rademacherProductMeasure m).real {ε} * F ε := by
    have huniv :
        (rademacherCube m : Set (Fin m → ℝ)) =
          ⋃ ε ∈ rademacherCube m, ({ε} : Set (Fin m → ℝ)) := by
      ext ε; simp
    rw [integral_indicator (Finset.measurableSet (rademacherCube m)), huniv,
      integral_biUnion_finset (rademacherCube m) (fun _ _ ↦ measurableSet_singleton _)
        (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ integrableOn_singleton)]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [integral_singleton, smul_eq_mul]
  rw [hind_eq]
  simp_rw [Measure.real]
  calc
    ∑ ε ∈ rademacherCube m, ((rademacherProductMeasure m) {ε}).toReal * F ε =
        ∑ ε ∈ rademacherCube m, ((2 : ℝ) ^ m)⁻¹ * F ε := by
      refine Finset.sum_congr rfl fun ε hε ↦ ?_
      rw [rademacherProductMeasure_singleton_of_mem hε, ENNReal.toReal_inv, ENNReal.toReal_pow]
      norm_num
    _ = ((2 : ℝ) ^ m)⁻¹ * ∑ ε ∈ rademacherCube m, F ε := by
      rw [← Finset.mul_sum]

/-- Every function `Fin m → ℝ → ℝ` is integrable against `rademacherProductMeasure m`. -/
theorem integrable_rademacherProductMeasure {m : ℕ} (F : (Fin m → ℝ) → ℝ) :
    Integrable F (rademacherProductMeasure m) := by
  have hfin : Integrable ((rademacherCube m : Set (Fin m → ℝ)).indicator F)
      (rademacherProductMeasure m) := by
    have huniv :
        (rademacherCube m : Set (Fin m → ℝ)) =
          ⋃ ε ∈ rademacherCube m, ({ε} : Set (Fin m → ℝ)) := by
      ext ε; simp
    rw [integrable_indicator_iff (Finset.measurableSet (rademacherCube m)), huniv,
      integrableOn_finset_iUnion]
    intro ε _
    exact integrableOn_singleton
  refine hfin.congr ?_
  filter_upwards [ae_iff.mpr (rademacherProductMeasure_cube_compl m)] with ε hε
  exact Set.indicator_of_mem hε F

private lemma rademacher_contraction_sq_step {n m : ℕ} {X : Set (Fin n → ℝ)}
    (hX : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ 1)
    (J : Fin m → Fin n) (r₀ : Fin m)
    (A : (Fin n → ℝ) → ℝ)
    (hA_bdd : ∃ M : ℝ, ∀ x ∈ X, |A x| ≤ M) :
    (1 / 2 : ℝ) * sSup ((fun x : Fin n → ℝ ↦ A x + x (J r₀) ^ 2) '' X) +
      (1 / 2 : ℝ) * sSup ((fun x : Fin n → ℝ ↦ A x - x (J r₀) ^ 2) '' X) ≤
    (1 / 2 : ℝ) * sSup ((fun x : Fin n → ℝ ↦ A x + 4 * x (J r₀)) '' X) +
      (1 / 2 : ℝ) * sSup ((fun x : Fin n → ℝ ↦ A x - 4 * x (J r₀)) '' X) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · obtain ⟨M, hM⟩ := hA_bdd
    have hbnd_p4 : BddAbove ((fun x : Fin n → ℝ ↦ A x + 4 * x (J r₀)) '' X) := by
      refine ⟨max M 0 + 4, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 := (le_abs_self (A x)).trans ((hM x hx).trans (le_max_left M 0))
      have h2 := (le_abs_self (x (J r₀))).trans (hX x hx (J r₀))
      linarith
    have hbnd_m4 : BddAbove ((fun x : Fin n → ℝ ↦ A x - 4 * x (J r₀)) '' X) := by
      refine ⟨max M 0 + 4, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 := (le_abs_self (A x)).trans ((hM x hx).trans (le_max_left M 0))
      have h2 := (neg_le_abs (x (J r₀))).trans (hX x hx (J r₀))
      linarith
    set S_p4 := sSup ((fun x : Fin n → ℝ ↦ A x + 4 * x (J r₀)) '' X)
    set S_m4 := sSup ((fun x : Fin n → ℝ ↦ A x - 4 * x (J r₀)) '' X)
    have hpair : ∀ x₁ ∈ X, ∀ x₂ ∈ X,
        (A x₁ + x₁ (J r₀) ^ 2) + (A x₂ - x₂ (J r₀) ^ 2) ≤ S_p4 + S_m4 := by
      intro x₁ hx₁ x₂ hx₂
      have hu₁ := abs_le.mp (hX x₁ hx₁ (J r₀))
      have hu₂ := abs_le.mp (hX x₂ hx₂ (J r₀))
      have hp1 : A x₁ + 4 * x₁ (J r₀) ≤ S_p4 := le_csSup hbnd_p4 ⟨x₁, hx₁, rfl⟩
      have hm2 : A x₂ - 4 * x₂ (J r₀) ≤ S_m4 := le_csSup hbnd_m4 ⟨x₂, hx₂, rfl⟩
      have hp2 : A x₂ + 4 * x₂ (J r₀) ≤ S_p4 := le_csSup hbnd_p4 ⟨x₂, hx₂, rfl⟩
      have hm1 : A x₁ - 4 * x₁ (J r₀) ≤ S_m4 := le_csSup hbnd_m4 ⟨x₁, hx₁, rfl⟩
      by_cases hle : x₂ (J r₀) ≤ x₁ (J r₀)
      · have hsq : x₁ (J r₀) ^ 2 - x₂ (J r₀) ^ 2 ≤ 4 * (x₁ (J r₀) - x₂ (J r₀)) := by nlinarith
        linarith
      · push Not at hle
        have hsq : x₁ (J r₀) ^ 2 - x₂ (J r₀) ^ 2 ≤ 4 * (x₂ (J r₀) - x₁ (J r₀)) := by nlinarith
        linarith
    have hsup1 : sSup ((fun x : Fin n → ℝ ↦ A x + x (J r₀) ^ 2) '' X) +
        sSup ((fun x : Fin n → ℝ ↦ A x - x (J r₀) ^ 2) '' X) ≤ S_p4 + S_m4 := by
      have h1 : ∀ x₂ ∈ X,
          sSup ((fun x : Fin n → ℝ ↦ A x + x (J r₀) ^ 2) '' X) + (A x₂ - x₂ (J r₀) ^ 2) ≤
            S_p4 + S_m4 := by
        intro x₂ hx₂
        rw [← le_sub_iff_add_le]
        refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
        rintro _ ⟨x₁, hx₁, rfl⟩
        rw [le_sub_iff_add_le]
        exact hpair x₁ hx₁ x₂ hx₂
      rw [add_comm, ← le_sub_iff_add_le]
      refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
      rintro _ ⟨x₂, hx₂, rfl⟩
      rw [le_sub_iff_add_le, add_comm]
      exact h1 x₂ hx₂
    linarith

private lemma rademacher_contraction_sq {n m : ℕ} {X : Set (Fin n → ℝ)}
    (hX : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ 1) (J : Fin m → Fin n) :
    (∫ ε : Fin m → ℝ,
        sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * x (J k) ^ 2) '' X)
        ∂rademacherProductMeasure m) ≤
      4 * ∫ ε : Fin m → ℝ, rademacherSup X ε J ∂rademacherProductMeasure m := by
  let G : ℕ → (Fin m → ℝ) → ℝ := fun idx ε ↦
    sSup ((fun x : Fin n → ℝ ↦
      (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < idx), ε k * x (J k) ^ 2) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ idx ≤ k.1), 4 * ε k * x (J k))) '' X)
  have hstep : ∀ idx : ℕ, idx < m →
      (∫ ε : Fin m → ℝ, G (idx + 1) ε ∂rademacherProductMeasure m) ≤
        ∫ ε : Fin m → ℝ, G idx ε ∂rademacherProductMeasure m := by
    intro idx hidx
    let r₀ : Fin m := ⟨idx, hidx⟩
    simp_rw [integral_rademacherProductMeasure]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let flip : (Fin m → ℝ) → (Fin m → ℝ) := fun ε ↦ Function.update ε r₀ (-ε r₀)
    have hflip_mem : ∀ ε ∈ rademacherCube m, flip ε ∈ rademacherCube m := by
      intro ε hε
      rw [mem_rademacherCube_iff] at hε ⊢
      intro k
      dsimp only [flip]
      by_cases hk : k = r₀
      · subst hk; simp only [Function.update_self]
        rcases hε r₀ with h1 | h1 <;> simp [h1]
      · simp only [Function.update_of_ne hk]; exact hε k
    have hflip_inv : ∀ ε : Fin m → ℝ, flip (flip ε) = ε := by
      intro ε; ext k
      dsimp only [flip]
      by_cases hk : k = r₀
      · subst hk; simp
      · simp [hk]
    have hdouble_lhs :
        2 * ∑ ε ∈ rademacherCube m, G (idx + 1) ε =
          ∑ ε ∈ rademacherCube m, (G (idx + 1) ε + G (idx + 1) (flip ε)) := by
      rw [two_mul, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_nbij flip (fun ε hε ↦ hflip_mem ε hε)
        (fun ε₁ _ ε₂ _ h ↦ by rw [← hflip_inv ε₁, ← hflip_inv ε₂, h])
        (fun ε hε ↦ ⟨flip ε, Finset.mem_coe.mpr (hflip_mem ε hε), hflip_inv ε⟩)
        (fun ε _ ↦ by rw [hflip_inv])
    have hdouble_rhs :
        2 * ∑ ε ∈ rademacherCube m, G idx ε =
          ∑ ε ∈ rademacherCube m, (G idx ε + G idx (flip ε)) := by
      rw [two_mul, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_nbij flip (fun ε hε ↦ hflip_mem ε hε)
        (fun ε₁ _ ε₂ _ h ↦ by rw [← hflip_inv ε₁, ← hflip_inv ε₂, h])
        (fun ε hε ↦ ⟨flip ε, Finset.mem_coe.mpr (hflip_mem ε hε), hflip_inv ε⟩)
        (fun ε _ ↦ by rw [hflip_inv])
    suffices hpt : ∀ ε ∈ rademacherCube m,
        G (idx + 1) ε + G (idx + 1) (flip ε) ≤ G idx ε + G idx (flip ε) by
      linarith [Finset.sum_le_sum hpt, hdouble_lhs, hdouble_rhs]
    intro ε hε
    let A : (Fin n → ℝ) → ℝ := fun x ↦
      (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < idx), ε k * x (J k) ^ 2) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ idx + 1 ≤ k.1), 4 * ε k * x (J k))
    have hA_bdd : ∃ M : ℝ, ∀ x ∈ X, |A x| ≤ M := by
      refine ⟨(m : ℝ) + 4 * (m : ℝ), ?_⟩
      intro x hx
      dsimp only [A]
      have hε_abs : ∀ k : Fin m, |ε k| = 1 := fun k ↦ by
        rcases (mem_rademacherCube_iff ε).mp hε k with h1 | h1 <;> simp [h1]
      have hx_sq : ∀ k : Fin m, |x (J k) ^ 2| ≤ 1 := fun k ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 := hX x hx (J k)
        nlinarith [sq_abs (x (J k)), abs_nonneg (x (J k))]
      calc
        |(∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < idx), ε k * x (J k) ^ 2) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ idx + 1 ≤ k.1), 4 * ε k * x (J k))|
            ≤ |∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < idx), ε k * x (J k) ^ 2| +
              |∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ idx + 1 ≤ k.1), 4 * ε k * x (J k)| :=
                abs_add_le _ _
        _ ≤ (∑ _k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < idx), (1 : ℝ)) +
            (∑ _k ∈ Finset.univ.filter (fun k : Fin m ↦ idx + 1 ≤ k.1), (4 : ℝ)) := by
              refine add_le_add
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
              · rw [abs_mul, hε_abs, one_mul]; exact hx_sq k
              · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hε_abs, mul_one]
                exact (mul_le_mul_of_nonneg_left (hX x hx (J k)) (by norm_num : (0 : ℝ) ≤ 4)).trans
                  (by norm_num)
        _ ≤ (m : ℝ) + 4 * (m : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
              have hc1 : (#(Finset.univ.filter (fun k : Fin m ↦ k.1 < idx)) : ℝ) ≤ m := by
                exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
              have hc2 : (#(Finset.univ.filter (fun k : Fin m ↦ idx + 1 ≤ k.1)) : ℝ) ≤ m := by
                exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
              linarith
    have hsplit_idx1 : ∀ (ε' : Fin m → ℝ) (x : Fin n → ℝ),
        (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < idx + 1), ε' k * x (J k) ^ 2) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < idx), ε' k * x (J k) ^ 2) +
            ε' r₀ * x (J r₀) ^ 2 := by
      intro ε' x
      have hfilt :
          Finset.univ.filter (fun k : Fin m ↦ k.1 < idx + 1) =
            insert r₀ (Finset.univ.filter (fun k : Fin m ↦ k.1 < idx)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, r₀]
        omega
      rw [hfilt, Finset.sum_insert (by simp [r₀]), add_comm]
    have hsplit_idx0 : ∀ (ε' : Fin m → ℝ) (x : Fin n → ℝ),
        (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ idx ≤ k.1), 4 * ε' k * x (J k)) =
          4 * ε' r₀ * x (J r₀) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ idx + 1 ≤ k.1), 4 * ε' k * x (J k)) := by
      intro ε' x
      have hfilt :
          Finset.univ.filter (fun k : Fin m ↦ idx ≤ k.1) =
            insert r₀ (Finset.univ.filter (fun k : Fin m ↦ idx + 1 ≤ k.1)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, r₀]
        omega
      rw [hfilt, Finset.sum_insert (by simp [r₀])]
    have hlt_upd : ∀ (x : Fin n → ℝ),
        (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < idx),
          Function.update ε r₀ (-ε r₀) k * x (J k) ^ 2) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < idx), ε k * x (J k) ^ 2 := by
      intro x
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (fun hkr ↦ by
        have := (Finset.mem_filter.mp hk).2; rw [hkr] at this; dsimp [r₀] at this; omega)]
    have hge_upd : ∀ (x : Fin n → ℝ),
        (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ idx + 1 ≤ k.1),
          4 * Function.update ε r₀ (-ε r₀) k * x (J k)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ idx + 1 ≤ k.1), 4 * ε k * x (J k) := by
      intro x
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (fun hkr ↦ by
        have := (Finset.mem_filter.mp hk).2; rw [hkr] at this; dsimp [r₀] at this; omega)]
    have hG1_eps : G (idx + 1) ε =
        sSup ((fun x : Fin n → ℝ ↦ A x + ε r₀ * x (J r₀) ^ 2) '' X) := by
      dsimp only [G, A]; congr 2; ext x; rw [hsplit_idx1]; ring
    have hG1_flip : G (idx + 1) (flip ε) =
        sSup ((fun x : Fin n → ℝ ↦ A x - ε r₀ * x (J r₀) ^ 2) '' X) := by
      dsimp only [G, A, flip]; congr 2; ext x
      rw [hsplit_idx1, hlt_upd, hge_upd, Function.update_self]; ring
    have hG0_eps : G idx ε =
        sSup ((fun x : Fin n → ℝ ↦ A x + 4 * ε r₀ * x (J r₀)) '' X) := by
      dsimp only [G, A]; congr 2; ext x; rw [hsplit_idx0]; ring
    have hG0_flip : G idx (flip ε) =
        sSup ((fun x : Fin n → ℝ ↦ A x - 4 * ε r₀ * x (J r₀)) '' X) := by
      dsimp only [G, A, flip]; congr 2; ext x
      rw [hsplit_idx0, hlt_upd, hge_upd, Function.update_self]; ring
    rw [hG1_eps, hG1_flip, hG0_eps, hG0_flip]
    rcases (mem_rademacherCube_iff ε).mp hε r₀ with hr0 | hr0
    · rw [hr0]
      have h1 := rademacher_contraction_sq_step hX J r₀ A hA_bdd
      have hneg1 : ∀ (c : ℝ) (u : ℝ), c + -1 * u = c - u := fun c u ↦ by ring
      have hneg2 : ∀ (c : ℝ) (u : ℝ), c - -1 * u = c + u := fun c u ↦ by ring
      have hneg3 : ∀ (c : ℝ) (u : ℝ), c + 4 * -1 * u = c - 4 * u := fun c u ↦ by ring
      have hneg4 : ∀ (c : ℝ) (u : ℝ), c - 4 * -1 * u = c + 4 * u := fun c u ↦ by ring
      simp_rw [hneg1, hneg2, hneg3, hneg4]
      linarith
    · rw [hr0]
      have h1 := rademacher_contraction_sq_step hX J r₀ A hA_bdd
      simp only [one_mul, mul_one]
      linarith
  have hchain : ∀ k : ℕ, k ≤ m →
      (∫ ε : Fin m → ℝ, G k ε ∂rademacherProductMeasure m) ≤
        ∫ ε : Fin m → ℝ, G 0 ε ∂rademacherProductMeasure m := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hstep k hk).trans (ih (Nat.le_of_succ_le hk))
  have hm_eq : ∀ ε : Fin m → ℝ,
      G m ε = sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * x (J k) ^ 2) '' X) := by
    intro ε
    dsimp only [G]
    congr 2; ext x
    have hlt : Finset.univ.filter (fun k : Fin m ↦ k.1 < m) = Finset.univ := by
      ext k; simp
    have hge : Finset.univ.filter (fun k : Fin m ↦ m ≤ k.1) = ∅ := by
      ext k; simp [not_le.mpr k.2]
    simp only [hlt, hge, Finset.sum_empty, add_zero]
  have h0_eq : ∀ ε : Fin m → ℝ, G 0 ε = 4 * rademacherSup X ε J := by
    intro ε
    rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp [G, rademacherSup_def]
    · dsimp only [G, rademacherSup_def]
      have hlt : Finset.univ.filter (fun k : Fin m ↦ k.1 < 0) = ∅ := by
        ext k; simp
      have hge : Finset.univ.filter (fun k : Fin m ↦ 0 ≤ k.1) = Finset.univ := by
        ext k; simp
      simp only [hlt, hge, Finset.sum_empty, zero_add]
      have hset :
          ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, 4 * ε k * x (J k)) '' X) =
            (fun z : ℝ ↦ 4 * z) ''
              ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * x (J k)) '' X) := by
        ext z
        simp only [Set.image_image, Set.mem_image, Finset.mul_sum]
        refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, ?_⟩⟩
        · convert h using 2; ring
        · convert h using 2; ring
      have hbnd_elt : ∀ z ∈ ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * x (J k)) '' X),
          z ≤ ∑ k : Fin m, |ε k| := by
        rintro _ ⟨x, hx, rfl⟩
        refine Finset.sum_le_sum fun k _ ↦ ?_
        calc
          ε k * x (J k) ≤ |ε k * x (J k)| := le_abs_self _
          _ = |ε k| * |x (J k)| := abs_mul _ _
          _ ≤ |ε k| * 1 := mul_le_mul_of_nonneg_left (hX x hx (J k)) (abs_nonneg _)
          _ = |ε k| := mul_one _
      have hbnd : BddAbove ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * x (J k)) '' X) :=
        ⟨∑ k : Fin m, |ε k|, hbnd_elt⟩
      have hbnd4 : BddAbove ((fun z : ℝ ↦ 4 * z) ''
          ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * x (J k)) '' X)) := by
        refine ⟨4 * ∑ k : Fin m, |ε k|, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        exact mul_le_mul_of_nonneg_left (hbnd_elt z hz) (by norm_num)
      have hne : ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * x (J k)) '' X).Nonempty :=
        ⟨_, ⟨x₀, hx₀, rfl⟩⟩
      rw [hset]
      exact le_antisymm
        (csSup_le (hne.image (fun z : ℝ ↦ 4 * z)) (by
          rintro _ ⟨z, hz, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hbnd hz) (by norm_num)))
        (by
          rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 4)]
          refine csSup_le hne ?_
          intro z hz
          rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 4)]
          exact le_csSup hbnd4 ⟨z, hz, rfl⟩)
  have hmain := hchain m le_rfl
  simp_rw [hm_eq, h0_eq, integral_const_mul] at hmain
  exact hmain

private lemma rademacher_symmetrization_pair {n m : ℕ} [NeZero n]
    {X : Set (Fin n → ℝ)} (hXne : X.Nonempty)
    (g : (Fin n → ℝ) → Fin n → ℝ) (c : (Fin n → ℝ) → ℝ)
    {M : ℝ} (hg_bdd : ∀ x ∈ X, ∀ j : Fin n, |g x j| ≤ M)
    (hg_mean : ∀ x ∈ X, (∫ y : Fin n, g x y ∂unifFinMeasure n) = c x) :
    (∫ J : Fin m → Fin n,
        sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (g x (J k) - c x)) '' X) ∂wrMeasure n m) ≤
      (∫ ε : Fin m → ℝ, ∫ J : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * g x (J k)) '' X)
          ∂wrMeasure n m ∂rademacherProductMeasure m) +
        (∫ ε : Fin m → ℝ, ∫ J : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (-ε k) * g x (J k)) '' X)
          ∂wrMeasure n m ∂rademacherProductMeasure m) := by
  obtain ⟨x₀, hx₀⟩ := hXne
  have hbnd_g : ∀ (s : Fin m → ℝ) (J : Fin m → Fin n),
      BddAbove ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, s k * g x (J k)) '' X) := by
    intro s J
    refine ⟨∑ k : Fin m, |s k| * max M 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc
      s k * g x (J k) ≤ |s k * g x (J k)| := le_abs_self _
      _ = |s k| * |g x (J k)| := abs_mul _ _
      _ ≤ |s k| * max M 0 :=
            mul_le_mul_of_nonneg_left ((hg_bdd x hx (J k)).trans (le_max_left M 0)) (abs_nonneg _)
  have hbnd_diff : ∀ (ε : Fin m → ℝ) (J J' : Fin m → Fin n),
      BddAbove ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * (g x (J k) - g x (J' k))) '' X) := by
    intro ε J J'
    refine ⟨∑ k : Fin m, |ε k| * (2 * max M 0), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdiff : |g x (J k) - g x (J' k)| ≤ 2 * max M 0 := by
      have h1 := (hg_bdd x hx (J k)).trans (le_max_left M 0)
      have h2 := (hg_bdd x hx (J' k)).trans (le_max_left M 0)
      linarith [abs_sub (g x (J k)) (g x (J' k))]
    calc
      ε k * (g x (J k) - g x (J' k)) ≤ |ε k * (g x (J k) - g x (J' k))| := le_abs_self _
      _ = |ε k| * |g x (J k) - g x (J' k)| := abs_mul _ _
      _ ≤ |ε k| * (2 * max M 0) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
  have hpt_jensen : ∀ J : Fin m → Fin n,
      sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (g x (J k) - c x)) '' X) ≤
        ∫ J' : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (1 : ℝ) * (g x (J k) - g x (J' k))) '' X)
          ∂wrMeasure n m := by
    intro J
    refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hint_diff :
        (∫ J' : Fin m → Fin n, ∑ k : Fin m, (1 : ℝ) * (g x (J k) - g x (J' k)) ∂wrMeasure n m) =
          ∑ k : Fin m, (g x (J k) - c x) := by
      rw [integral_finsetSum _ (fun _ _ ↦ integrable_wrMeasure _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [one_mul]
      rw [integral_sub (integrable_wrMeasure _) (integrable_wrMeasure _), integral_const,
        probReal_univ, one_smul]
      have hcoord_c : (∫ J' : Fin m → Fin n, g x (J' k) ∂wrMeasure n m) = c x := by
        rw [integral_wrMeasure]
        have hmean := hg_mean x hx
        rw [integral_unifFinMeasure] at hmean
        have hfib :
            ∑ J' : Fin m → Fin n, g x (J' k) =
              ∑ y : Fin n,
                ∑ _J' ∈ Finset.univ.filter (fun J' : Fin m → Fin n ↦ J' k = y), g x y := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun J' : Fin m → Fin n ↦ J' k) (fun _ _ ↦ Finset.mem_univ _)
            (fun J' ↦ g x (J' k))]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun J' hJ' ↦ ?_
          rw [(Finset.mem_filter.mp hJ').2]
        have hcard_fib : ∀ y : Fin n,
            #(Finset.univ.filter (fun J' : Fin m → Fin n ↦ J' k = y)) = n ^ (m - 1) := by
          intro y
          have hm1 : 1 ≤ m := Nat.one_le_of_lt k.2
          let e : {J' : Fin m → Fin n // J' k = y} ≃ ({i : Fin m // i ≠ k} → Fin n) :=
            { toFun := fun J' r ↦ J'.1 r.1
              invFun := fun h ↦ ⟨fun i ↦ if hi : i = k then y else h ⟨i, hi⟩, by simp⟩
              left_inv := fun J' ↦ by
                ext i
                by_cases hik : i = k <;> simp [hik, J'.2]
              right_inv := fun h ↦ by
                ext r
                simp [r.2] }
          have hcard_eq : Fintype.card {i : Fin m // i = k} = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨k, rfl⟩, fun ⟨i, hi⟩ ↦ Subtype.ext hi⟩
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
            Fintype.card_subtype_compl, hcard_eq]
          simp
        rw [hfib]
        simp_rw [Finset.sum_const, hcard_fib, nsmul_eq_mul, ← Finset.mul_sum]
        have hm1 : 1 ≤ m := Nat.one_le_of_lt k.2
        have hpow : (n : ℝ) ^ m = (n : ℝ) * (n : ℝ) ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
        rw [hpow, Nat.cast_pow, mul_inv]
        calc
          ((n : ℝ)⁻¹ * ((n : ℝ) ^ (m - 1))⁻¹) * ((n : ℝ) ^ (m - 1) * ∑ i, g x i) =
              (((n : ℝ) ^ (m - 1))⁻¹ * (n : ℝ) ^ (m - 1)) * ((n : ℝ)⁻¹ * ∑ i, g x i) := by ring
          _ = 1 * c x := by
              rw [inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))), hmean]
          _ = c x := one_mul _
      rw [hcoord_c]
    dsimp only
    rw [← hint_diff]
    exact integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) fun J' ↦
      le_csSup (hbnd_diff (fun _ ↦ 1) J J') ⟨x, hx, rfl⟩
  have hsymm_eps : ∀ ε ∈ rademacherCube m,
      (∫ J : Fin m → Fin n, ∫ J' : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (1 : ℝ) * (g x (J k) - g x (J' k))) '' X)
          ∂wrMeasure n m ∂wrMeasure n m) =
        ∫ J : Fin m → Fin n, ∫ J' : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * (g x (J k) - g x (J' k))) '' X)
          ∂wrMeasure n m ∂wrMeasure n m := by
    intro ε hε
    simp_rw [integral_wrMeasure]
    congr 1
    let swapPair : (Fin m → Fin n) × (Fin m → Fin n) ≃ (Fin m → Fin n) × (Fin m → Fin n) :=
      { toFun := fun p ↦
          (fun k ↦ if ε k = 1 then p.1 k else p.2 k,
           fun k ↦ if ε k = 1 then p.2 k else p.1 k)
        invFun := fun p ↦
          (fun k ↦ if ε k = 1 then p.1 k else p.2 k,
           fun k ↦ if ε k = 1 then p.2 k else p.1 k)
        left_inv := fun p ↦ by ext k <;> dsimp only <;> split_ifs <;> rfl
        right_inv := fun p ↦ by ext k <;> dsimp only <;> split_ifs <;> rfl }
    have hsum_lhs :
        ∑ J : Fin m → Fin n, ((n : ℝ) ^ m)⁻¹ * ∑ J' : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (1 : ℝ) * (g x (J k) - g x (J' k))) '' X) =
        ((n : ℝ) ^ m)⁻¹ * ∑ p : (Fin m → Fin n) × (Fin m → Fin n),
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (1 : ℝ) * (g x (p.1 k) - g x (p.2 k))) '' X) := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
    have hsum_rhs :
        ∑ J : Fin m → Fin n, ((n : ℝ) ^ m)⁻¹ * ∑ J' : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * (g x (J k) - g x (J' k))) '' X) =
        ((n : ℝ) ^ m)⁻¹ * ∑ p : (Fin m → Fin n) × (Fin m → Fin n),
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * (g x (p.1 k) - g x (p.2 k))) '' X) := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
    rw [hsum_lhs, hsum_rhs]
    congr 1
    rw [← Equiv.sum_comp swapPair]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 2
    ext x
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [swapPair, Equiv.coe_fn_mk]
    rcases (mem_rademacherCube_iff ε).mp hε k with hk | hk
    · rw [hk]; norm_num
    · rw [hk]; simp
  have hsplit_eps : ∀ (ε : Fin m → ℝ) (J J' : Fin m → Fin n),
      sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * (g x (J k) - g x (J' k))) '' X) ≤
        sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * g x (J k)) '' X) +
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (-ε k) * g x (J' k)) '' X) := by
    intro ε J J'
    refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have heq : (∑ k : Fin m, ε k * (g x (J k) - g x (J' k))) =
        (∑ k : Fin m, ε k * g x (J k)) + (∑ k : Fin m, (-ε k) * g x (J' k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    dsimp only
    rw [heq]
    exact add_le_add
      (le_csSup (hbnd_g ε J) ⟨x, hx, rfl⟩)
      (le_csSup (hbnd_g (fun k ↦ -ε k) J') ⟨x, hx, rfl⟩)
  have hstep1 :
      (∫ J : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (g x (J k) - c x)) '' X) ∂wrMeasure n m) ≤
        ∫ J : Fin m → Fin n, ∫ J' : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (1 : ℝ) * (g x (J k) - g x (J' k))) '' X)
          ∂wrMeasure n m ∂wrMeasure n m :=
    integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) hpt_jensen
  have hstep2 :
      (∫ J : Fin m → Fin n, ∫ J' : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (1 : ℝ) * (g x (J k) - g x (J' k))) '' X)
          ∂wrMeasure n m ∂wrMeasure n m) ≤
        (∫ ε : Fin m → ℝ, ∫ J : Fin m → Fin n,
            sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * g x (J k)) '' X)
            ∂wrMeasure n m ∂rademacherProductMeasure m) +
          (∫ ε : Fin m → ℝ, ∫ J : Fin m → Fin n,
            sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (-ε k) * g x (J k)) '' X)
            ∂wrMeasure n m ∂rademacherProductMeasure m) := by
    rw [← integral_add (integrable_rademacherProductMeasure _)
      (integrable_rademacherProductMeasure _)]
    simp_rw [integral_rademacherProductMeasure]
    have hconst :
        (∫ J : Fin m → Fin n, ∫ J' : Fin m → Fin n,
            sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (1 : ℝ) * (g x (J k) - g x (J' k))) '' X)
            ∂wrMeasure n m ∂wrMeasure n m) =
          ((2 : ℝ) ^ m)⁻¹ * ∑ _ε ∈ rademacherCube m,
            ∫ J : Fin m → Fin n, ∫ J' : Fin m → Fin n,
              sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (1 : ℝ) * (g x (J k) - g x (J' k))) '' X)
              ∂wrMeasure n m ∂wrMeasure n m := by
      rw [Finset.sum_const, card_rademacherCube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (by norm_num)), one_mul]
    rw [hconst]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε hε ↦ ?_) (by positivity)
    rw [hsymm_eps ε hε]
    have h1 := integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) fun J ↦
      integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) fun J' ↦
        hsplit_eps ε J J'
    refine h1.trans (le_of_eq ?_)
    have hinner : ∀ J : Fin m → Fin n,
        (∫ J' : Fin m → Fin n,
            (sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * g x (J k)) '' X) +
             sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (-ε k) * g x (J' k)) '' X))
            ∂wrMeasure n m) =
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * g x (J k)) '' X) +
            ∫ J' : Fin m → Fin n,
              sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (-ε k) * g x (J' k)) '' X)
              ∂wrMeasure n m := by
      intro J
      rw [integral_add (integrable_const _) (integrable_wrMeasure _), integral_const,
        probReal_univ, one_smul]
    simp_rw [hinner]
    rw [integral_add (integrable_wrMeasure _) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  exact hstep1.trans hstep2

/-- **Symmetrization and contraction bound (`Remark 2.3`)**: for `X ⊆ [-1, 1]^n` (`X.Nonempty`,
`[NeZero n]`) with row sums `∑ i, x i = 0`,
`E[wrSupSq X] ≤ m * sup_{x ∈ X} coordVariance x + 8 * E[rademacherSup X]`. -/
theorem integral_wrSupSq_le_variance_add_eight_rademacherSup {n m : ℕ} [NeZero n]
    {X : Set (Fin n → ℝ)} (hXne : X.Nonempty)
    (hX : ∀ x ∈ X, ∀ j : Fin n, x j ∈ Set.Icc (-1 : ℝ) 1)
    (hsum0 : ∀ x ∈ X, ∑ i : Fin n, x i = 0) :
    (∫ J : Fin m → Fin n, wrSupSq X J ∂wrMeasure n m) ≤
      (m : ℝ) * sSup (coordVariance '' X) +
        8 * ∫ ε : Fin m → ℝ, ∫ J : Fin m → Fin n, rademacherSup X ε J
          ∂wrMeasure n m ∂rademacherProductMeasure m := by
  obtain ⟨x₀, hx₀⟩ := hXne
  have hM : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ 1 := fun x hx j ↦
    abs_le.mpr ⟨(hX x hx j).1, (hX x hx j).2⟩
  have hvar_eq : ∀ x ∈ X, coordVariance x = (n : ℝ)⁻¹ * ∑ j : Fin n, x j ^ 2 := by
    intro x hx
    simp [coordVariance, hsum0 x hx]
  have hvar_bdd : BddAbove (coordVariance '' X) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hvar_eq x hx]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hsum_le : ∑ j : Fin n, x j ^ 2 ≤ (n : ℝ) := by
      calc
        ∑ j : Fin n, x j ^ 2 ≤ ∑ _j : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 := hM x hx j
          nlinarith [sq_abs (x j), abs_nonneg (x j)]
        _ = (n : ℝ) := by simp
    calc
      (n : ℝ)⁻¹ * ∑ j : Fin n, x j ^ 2 ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  have hg_bdd : ∀ x ∈ X, ∀ j : Fin n, |x j ^ 2| ≤ 1 := fun x hx j ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 := hM x hx j
    nlinarith [sq_abs (x j), abs_nonneg (x j)]
  have hg_mean : ∀ x ∈ X, (∫ y : Fin n, x y ^ 2 ∂unifFinMeasure n) = coordVariance x := by
    intro x hx
    rw [integral_unifFinMeasure, hvar_eq x hx]
  have hpt_decomp : ∀ J : Fin m → Fin n,
      wrSupSq X J ≤
        (m : ℝ) * sSup (coordVariance '' X) +
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (x (J k) ^ 2 - coordVariance x)) '' X) := by
    intro J
    refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have heq : ∑ k : Fin m, x (J k) ^ 2 =
        (m : ℝ) * coordVariance x + ∑ k : Fin m, (x (J k) ^ 2 - coordVariance x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hbnd_f :
        BddAbove ((fun y : Fin n → ℝ ↦ ∑ k : Fin m, (y (J k) ^ 2 - coordVariance y)) '' X) := by
      refine ⟨(m : ℝ) * 2, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      calc
        ∑ k : Fin m, (y (J k) ^ 2 - coordVariance y) ≤ ∑ _k : Fin m, (2 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 := (le_abs_self (y (J k) ^ 2)).trans (hg_bdd y hy (J k))
          have h2 : 0 ≤ coordVariance y := by dsimp only [coordVariance]; positivity
          linarith
        _ = (m : ℝ) * 2 := by simp
    dsimp only
    rw [heq]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_csSup hvar_bdd ⟨x, hx, rfl⟩) (Nat.cast_nonneg m))
      (le_csSup hbnd_f ⟨x, hx, rfl⟩)
  have hint_decomp :
      (∫ J : Fin m → Fin n, wrSupSq X J ∂wrMeasure n m) ≤
        (m : ℝ) * sSup (coordVariance '' X) +
          ∫ J : Fin m → Fin n,
            sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (x (J k) ^ 2 - coordVariance x)) '' X)
            ∂wrMeasure n m := by
    have h1 := integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) hpt_decomp
    rw [integral_add (integrable_const _) (integrable_wrMeasure _), integral_const,
      probReal_univ, one_smul] at h1
    exact h1
  have hsymm := rademacher_symmetrization_pair (m := m) ⟨x₀, hx₀⟩ (fun x j ↦ x j ^ 2) coordVariance
    hg_bdd hg_mean
  have hneg_rad :
      (∫ ε : Fin m → ℝ, ∫ J : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (-ε k) * x (J k) ^ 2) '' X)
          ∂wrMeasure n m ∂rademacherProductMeasure m) =
        ∫ ε : Fin m → ℝ, ∫ J : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * x (J k) ^ 2) '' X)
          ∂wrMeasure n m ∂rademacherProductMeasure m := by
    simp_rw [integral_rademacherProductMeasure]
    congr 1
    refine Finset.sum_nbij (fun (ε : Fin m → ℝ) k ↦ -ε k)
      (fun ε hε ↦ (mem_rademacherCube_iff _).mpr fun k ↦ by
        rcases (mem_rademacherCube_iff ε).mp hε k with h1 | h1 <;> simp [h1])
      (fun ε₁ _ ε₂ _ h ↦ funext fun k ↦ neg_inj.mp (congrFun h k))
      (fun ε hε ↦ ⟨fun k ↦ -ε k,
        Finset.mem_coe.mpr ((mem_rademacherCube_iff _).mpr fun k ↦ by
          rcases (mem_rademacherCube_iff ε).mp hε k with h1 | h1 <;> simp [h1]),
        funext fun k ↦ neg_neg (ε k)⟩)
      (fun _ _ ↦ rfl)
  have hcontract :
      (∫ ε : Fin m → ℝ, ∫ J : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * x (J k) ^ 2) '' X)
          ∂wrMeasure n m ∂rademacherProductMeasure m) ≤
        4 * ∫ ε : Fin m → ℝ, ∫ J : Fin m → Fin n, rademacherSup X ε J
          ∂wrMeasure n m ∂rademacherProductMeasure m := by
    have hcomm : ∀ (F : (Fin m → ℝ) → (Fin m → Fin n) → ℝ),
        (∫ ε : Fin m → ℝ, ∫ J : Fin m → Fin n, F ε J
          ∂wrMeasure n m ∂rademacherProductMeasure m) =
        ∫ J : Fin m → Fin n, ∫ ε : Fin m → ℝ, F ε J
          ∂rademacherProductMeasure m ∂wrMeasure n m := by
      intro F
      simp_rw [integral_rademacherProductMeasure, integral_wrMeasure, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun ε _ ↦ by ring
    rw [hcomm (fun ε J ↦ sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * x (J k) ^ 2) '' X)),
      hcomm (rademacherSup X), ← integral_const_mul]
    exact integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) fun J ↦
      rademacher_contraction_sq hM J
  linarith [hint_decomp, hsymm, hneg_rad, hcontract]

/-- **Desymmetrization for origin-symmetric zero-mean sets (`Remark 2.3`)**: when `X ⊆ [-1, 1]^n`
(`X.Nonempty`, `[NeZero n]`) satisfies `∑ i, x i = 0` and `-x ∈ X` for all `x ∈ X`,
`E[rademacherSup X] ≤ 2 * E[wrSup X]`. -/
theorem integral_rademacherSup_le_two_integral_wrSup_of_symm {n m : ℕ} [NeZero n]
    {X : Set (Fin n → ℝ)} (hXne : X.Nonempty)
    (hX : ∀ x ∈ X, ∀ j : Fin n, x j ∈ Set.Icc (-1 : ℝ) 1)
    (hsum0 : ∀ x ∈ X, ∑ i : Fin n, x i = 0)
    (hsymm : ∀ x ∈ X, -x ∈ X) :
    (∫ ε : Fin m → ℝ, ∫ J : Fin m → Fin n, rademacherSup X ε J
        ∂wrMeasure n m ∂rademacherProductMeasure m) ≤
      2 * ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m := by
  obtain ⟨x₀, hx₀⟩ := hXne
  have hM : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ 1 := fun x hx j ↦
    abs_le.mpr ⟨(hX x hx j).1, (hX x hx j).2⟩
  have hbnd_diff : ∀ (ε : Fin m → ℝ), ε ∈ rademacherCube m → ∀ (J J' : Fin m → Fin n),
      BddAbove ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * (x (J k) - x (J' k))) '' X) := by
    intro ε hε J J'
    refine ⟨(m : ℝ) * 2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    calc
      ∑ k : Fin m, ε k * (x (J k) - x (J' k)) ≤ ∑ _k : Fin m, (2 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hεk : |ε k| = 1 := by
          rcases (mem_rademacherCube_iff ε).mp hε k with hk | hk <;> simp [hk]
        have hdiff : |x (J k) - x (J' k)| ≤ 2 := by
          have h1 := hM x hx (J k)
          have h2 := hM x hx (J' k)
          linarith [abs_sub (x (J k)) (x (J' k))]
        calc
          ε k * (x (J k) - x (J' k)) ≤ |ε k * (x (J k) - x (J' k))| := le_abs_self _
          _ = |ε k| * |x (J k) - x (J' k)| := abs_mul _ _
          _ ≤ 1 * 2 := by rw [hεk]; exact mul_le_mul_of_nonneg_left hdiff zero_le_one
          _ = 2 := one_mul 2
      _ = (m : ℝ) * 2 := by simp
  have hjensen : ∀ (ε : Fin m → ℝ), ε ∈ rademacherCube m → ∀ (J : Fin m → Fin n),
      rademacherSup X ε J ≤
        ∫ J' : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * (x (J k) - x (J' k))) '' X)
          ∂wrMeasure n m := by
    intro ε hε J
    rw [rademacherSup_def]
    refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hint_eq :
        (∫ J' : Fin m → Fin n, ∑ k : Fin m, ε k * (x (J k) - x (J' k)) ∂wrMeasure n m) =
          ∑ k : Fin m, ε k * x (J k) := by
      rw [integral_finsetSum _ (fun _ _ ↦ integrable_wrMeasure _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [mul_sub]
      rw [integral_sub (integrable_const _) (integrable_wrMeasure _), integral_const,
        probReal_univ, one_smul, integral_const_mul]
      have hcoord0 : (∫ J' : Fin m → Fin n, x (J' k) ∂wrMeasure n m) = 0 := by
        rw [integral_wrMeasure]
        have hfib :
            ∑ J' : Fin m → Fin n, x (J' k) =
              ∑ y : Fin n,
                ∑ _J' ∈ Finset.univ.filter (fun J' : Fin m → Fin n ↦ J' k = y), x y := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun J' : Fin m → Fin n ↦ J' k) (fun _ _ ↦ Finset.mem_univ _)
            (fun J' ↦ x (J' k))]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun J' hJ' ↦ ?_
          rw [(Finset.mem_filter.mp hJ').2]
        have hcard_fib : ∀ y : Fin n,
            #(Finset.univ.filter (fun J' : Fin m → Fin n ↦ J' k = y)) = n ^ (m - 1) := by
          intro y
          let e : {J' : Fin m → Fin n // J' k = y} ≃ ({i : Fin m // i ≠ k} → Fin n) :=
            { toFun := fun J' r ↦ J'.1 r.1
              invFun := fun h ↦ ⟨fun i ↦ if hi : i = k then y else h ⟨i, hi⟩, by simp⟩
              left_inv := fun J' ↦ by
                ext i
                by_cases hik : i = k <;> simp [hik, J'.2]
              right_inv := fun h ↦ by
                ext r
                simp [r.2] }
          have hcard_eq : Fintype.card {i : Fin m // i = k} = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨k, rfl⟩, fun ⟨i, hi⟩ ↦ Subtype.ext hi⟩
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
            Fintype.card_subtype_compl, hcard_eq]
          simp
        rw [hfib]
        simp_rw [Finset.sum_const, hcard_fib, nsmul_eq_mul, ← Finset.mul_sum]
        rw [hsum0 x hx, mul_zero, mul_zero]
      rw [hcoord0, mul_zero, sub_zero]
    dsimp only
    rw [← hint_eq]
    exact integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) fun J' ↦
      le_csSup (hbnd_diff ε hε J J') ⟨x, hx, rfl⟩
  have hsymm_eps : ∀ ε ∈ rademacherCube m,
      (∫ J : Fin m → Fin n, ∫ J' : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * (x (J k) - x (J' k))) '' X)
          ∂wrMeasure n m ∂wrMeasure n m) =
        ∫ J : Fin m → Fin n, ∫ J' : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (x (J k) - x (J' k))) '' X)
          ∂wrMeasure n m ∂wrMeasure n m := by
    intro ε hε
    simp_rw [integral_wrMeasure]
    congr 1
    let swapPair : (Fin m → Fin n) × (Fin m → Fin n) ≃ (Fin m → Fin n) × (Fin m → Fin n) :=
      { toFun := fun p ↦
          (fun k ↦ if ε k = 1 then p.1 k else p.2 k,
           fun k ↦ if ε k = 1 then p.2 k else p.1 k)
        invFun := fun p ↦
          (fun k ↦ if ε k = 1 then p.1 k else p.2 k,
           fun k ↦ if ε k = 1 then p.2 k else p.1 k)
        left_inv := fun p ↦ by ext k <;> dsimp only <;> split_ifs <;> rfl
        right_inv := fun p ↦ by ext k <;> dsimp only <;> split_ifs <;> rfl }
    have hsum_lhs :
        ∑ J : Fin m → Fin n, ((n : ℝ) ^ m)⁻¹ * ∑ J' : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * (x (J k) - x (J' k))) '' X) =
        ((n : ℝ) ^ m)⁻¹ * ∑ p : (Fin m → Fin n) × (Fin m → Fin n),
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * (x (p.1 k) - x (p.2 k))) '' X) := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
    have hsum_rhs :
        ∑ J : Fin m → Fin n, ((n : ℝ) ^ m)⁻¹ * ∑ J' : Fin m → Fin n,
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (x (J k) - x (J' k))) '' X) =
        ((n : ℝ) ^ m)⁻¹ * ∑ p : (Fin m → Fin n) × (Fin m → Fin n),
          sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (x (p.1 k) - x (p.2 k))) '' X) := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
    rw [hsum_lhs, hsum_rhs]
    congr 1
    rw [← Equiv.sum_comp swapPair]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 2
    ext x
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [swapPair, Equiv.coe_fn_mk]
    rcases (mem_rademacherCube_iff ε).mp hε k with hk | hk
    · rw [hk]; norm_num
    · rw [hk]; simp
  have hsplit_symm : ∀ (J J' : Fin m → Fin n),
      sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (x (J k) - x (J' k))) '' X) ≤
        wrSup X J + wrSup X J' := by
    intro J J'
    refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have heq : (∑ k : Fin m, (x (J k) - x (J' k))) =
        (∑ k : Fin m, x (J k)) + (∑ k : Fin m, (-x) (J' k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Pi.neg_apply, sub_eq_add_neg]
    dsimp only
    rw [heq]
    exact add_le_add (sum_le_wrSup hM hx J) (sum_le_wrSup hM (hsymm x hx) J')
  have heps_bound : ∀ ε ∈ rademacherCube m,
      (∫ J : Fin m → Fin n, rademacherSup X ε J ∂wrMeasure n m) ≤
        2 * ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m := by
    intro ε hε
    calc
      (∫ J : Fin m → Fin n, rademacherSup X ε J ∂wrMeasure n m) ≤
          ∫ J : Fin m → Fin n, ∫ J' : Fin m → Fin n,
            sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, ε k * (x (J k) - x (J' k))) '' X)
            ∂wrMeasure n m ∂wrMeasure n m :=
        integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) (hjensen ε hε)
      _ = ∫ J : Fin m → Fin n, ∫ J' : Fin m → Fin n,
            sSup ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, (x (J k) - x (J' k))) '' X)
            ∂wrMeasure n m ∂wrMeasure n m := hsymm_eps ε hε
      _ ≤ ∫ J : Fin m → Fin n, ∫ J' : Fin m → Fin n,
            (wrSup X J + wrSup X J') ∂wrMeasure n m ∂wrMeasure n m :=
        integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) fun J ↦
          integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) fun J' ↦
            hsplit_symm J J'
      _ = 2 * ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m := by
        have hinner : ∀ J : Fin m → Fin n,
            (∫ J' : Fin m → Fin n, (wrSup X J + wrSup X J') ∂wrMeasure n m) =
              wrSup X J + ∫ J' : Fin m → Fin n, wrSup X J' ∂wrMeasure n m := by
          intro J
          rw [integral_add (integrable_const _) (integrable_wrMeasure _), integral_const,
            probReal_univ, one_smul]
        simp_rw [hinner]
        rw [integral_add (integrable_wrMeasure _) (integrable_const _), integral_const,
          probReal_univ, one_smul]
        ring
  rw [integral_rademacherProductMeasure]
  calc
    ((2 : ℝ) ^ m)⁻¹ * ∑ ε ∈ rademacherCube m,
        ∫ J : Fin m → Fin n, rademacherSup X ε J ∂wrMeasure n m ≤
      ((2 : ℝ) ^ m)⁻¹ * ∑ _ε ∈ rademacherCube m,
        (2 * ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum heps_bound) (by positivity)
    _ = 2 * ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m := by
      rw [Finset.sum_const, card_rademacherCube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (by norm_num)), one_mul]

/-- **Variance-proxy comparison in the symmetric case (`Remark 2.3`)**: for origin-symmetric
`X ⊆ [-1, 1]^n` (`X.Nonempty`, `[NeZero n]`) with row sums `∑ i, x i = 0`,
`E[wrSupSq X] ≤ m * sup_{x ∈ X} coordVariance x + 16 * E[wrSup X] ≤
8 * (m * sup_{x ∈ X} coordVariance x + 2 * E[wrSup X])`. -/
theorem integral_wrSupSq_le_eight_tbk_proxy_of_symm {n m : ℕ} [NeZero n]
    {X : Set (Fin n → ℝ)} (hXne : X.Nonempty)
    (hX : ∀ x ∈ X, ∀ j : Fin n, x j ∈ Set.Icc (-1 : ℝ) 1)
    (hsum0 : ∀ x ∈ X, ∑ i : Fin n, x i = 0)
    (hsymm : ∀ x ∈ X, -x ∈ X) :
    (∫ J : Fin m → Fin n, wrSupSq X J ∂wrMeasure n m) ≤
        (m : ℝ) * sSup (coordVariance '' X) +
          16 * ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m ∧
      (m : ℝ) * sSup (coordVariance '' X) +
          16 * ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m ≤
        8 * ((m : ℝ) * sSup (coordVariance '' X) +
          2 * ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m) := by
  obtain ⟨x₀, hx₀⟩ := hXne
  have h1 := integral_wrSupSq_le_variance_add_eight_rademacherSup (m := m) ⟨x₀, hx₀⟩ hX hsum0
  have h2 := integral_rademacherSup_le_two_integral_wrSup_of_symm (m := m) ⟨x₀, hx₀⟩ hX hsum0 hsymm
  have hfirst :
      (∫ J : Fin m → Fin n, wrSupSq X J ∂wrMeasure n m) ≤
        (m : ℝ) * sSup (coordVariance '' X) +
          16 * ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m := by
    linarith
  have hvar_nn : 0 ≤ sSup (coordVariance '' X) := by
    have hcv0 : 0 ≤ coordVariance x₀ := by dsimp only [coordVariance]; positivity
    have hvar_bdd : BddAbove (coordVariance '' X) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      simp only [coordVariance, hsum0 x hx, mul_zero, sub_zero]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
      have hsum_le : ∑ j : Fin n, x j ^ 2 ≤ (n : ℝ) := by
        calc
          ∑ j : Fin n, x j ^ 2 ≤ ∑ _j : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hlo := (hX x hx j).1
            have hhi := (hX x hx j).2
            nlinarith
          _ = (n : ℝ) := by simp
      calc
        (n : ℝ)⁻¹ * ∑ j : Fin n, x j ^ 2 ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := inv_mul_cancel₀ hn_pos.ne'
    exact hcv0.trans (le_csSup hvar_bdd ⟨x₀, hx₀, rfl⟩)
  have hZ'_nn : 0 ≤ ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m := by
    refine integral_nonneg fun J ↦ ?_
    have hbnd : BddAbove ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (J k)) '' X) := by
      refine ⟨(m : ℝ), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      calc
        ∑ k : Fin m, x (J k) ≤ ∑ _k : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ (hX x hx (J k)).2
        _ = (m : ℝ) := by simp
    have hsum_neg : (∑ k : Fin m, (-x₀) (J k)) = -(∑ k : Fin m, x₀ (J k)) := by
      simp [Finset.sum_neg_distrib]
    have hle1 := le_csSup hbnd ⟨x₀, hx₀, rfl⟩
    have hle2 := le_csSup hbnd ⟨-x₀, hsymm x₀ hx₀, rfl⟩
    dsimp only at hle1 hle2
    rw [hsum_neg] at hle2
    rw [← wrSup_def] at hle1 hle2
    simp only [Pi.zero_apply]
    linarith
  refine ⟨hfirst, ?_⟩
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

end RademacherComparison

end Papers.arxiv_2301_03096
