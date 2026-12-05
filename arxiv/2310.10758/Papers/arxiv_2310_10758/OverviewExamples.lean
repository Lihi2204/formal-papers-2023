module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Chen, Yeshwanth Cherapanamjeri,
   "Statistical Barriers to Affine-equivariant Estimation", arXiv:2310.10758,
   https://arxiv.org/abs/2310.10758v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10758.Auxiliary
public import PaperLib.Statistics.Depth.HalfspaceDepth.Defs
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import TauCeti.Probability.Moments.Covariance
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 3 Hard Distribution Examples for Tukey Median and Stahel–Donoho

Formalizes Section 3 (`content/proof_overview.tex:6-115`) for
Chen–Cherapanamjeri, *Statistical Barriers to Affine-equivariant Estimation* (`arXiv:2310.10758v1`):

- **Hard distribution `D_γ`**: `overviewDist`, `isProbabilityMeasure_overviewDist`,
  `memLp_id_two_overviewDist`, `integral_id_overviewDist`, `covMatrix_overviewDist`, and
  `posDef_covMatrix_overviewDist`.
- **Distributional Tukey median failure**: `overviewSupport`, `halfspaceDepth_overviewDist_e0`,
  `halfspaceDepth_overviewDist_le_of_ne`, `halfspaceDepth_overviewDist_unique_max`, and
  `mahalanobisDist_overviewDist_e0_ge` via `div_sqrt_inner_le_mahalanobisDist` (`lem:one_d_proj`).
- **Distributional Stahel–Donoho failure**: `distMad`, `distSDOutlyingness1D`,
  `distSDOutlyingness`, `quantile_overviewDist_proj_basis`,
  `quantile_overviewDist_proj_ones`, `distMad_overviewDist_proj_basis_eq_zero`,
  `distMad_overviewDist_proj_ones_eq_zero`, and `distSDOutlyingness_overviewDist_eq_top`
  (reusing `TauCeti`'s `MeasureTheory.Measure.quantile` at `1 / 2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_10758

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory TauCeti
open scoped RealInnerProductSpace BigOperators ENNReal

/-! ### Hard Distribution `D_γ` (`content/proof_overview.tex:6-13`) -/

section HardDistribution

/-- The hard distribution `D_γ` on `ℝ^d` (`content/proof_overview.tex:6-13`), supported on
`{0} ∪ {e_i | i : Fin d}`, assigning mass `1 / (d + 1) + γ` to `e_0` and `1 / (d + 1) - γ / d`
to `0` and to every `e_i` with `i ≠ 0`. -/
noncomputable def overviewDist (d : ℕ) (γ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (1 / ((d : ℝ) + 1) - γ / (d : ℝ)) • Measure.dirac 0 +
    ∑ i : Fin d,
      ENNReal.ofReal (if i.val = 0 then 1 / ((d : ℝ) + 1) + γ
        else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) •
        Measure.dirac (EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding lemma for `overviewDist`. -/
theorem overviewDist_def (d : ℕ) (γ : ℝ) :
    overviewDist d γ =
      ENNReal.ofReal (1 / ((d : ℝ) + 1) - γ / (d : ℝ)) • Measure.dirac 0 +
        ∑ i : Fin d,
          ENNReal.ofReal (if i.val = 0 then 1 / ((d : ℝ) + 1) + γ
            else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) •
            Measure.dirac (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- The support set `S = {0} ∪ {e_i | i : Fin d}` of `overviewDist d γ`. -/
noncomputable def overviewSupport (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {0} ∪ Set.range (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding lemma for `overviewSupport`. -/
theorem overviewSupport_def (d : ℕ) :
    overviewSupport d = {0} ∪ Set.range (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) := by
  rfl

/-- Membership characterization for `overviewSupport`. -/
@[simp]
theorem mem_overviewSupport_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ overviewSupport d ↔ x = 0 ∨ ∃ i : Fin d, x = EuclideanSpace.single i (1 : ℝ) := by
  simp [overviewSupport, eq_comm]

private lemma single_one_ne_zero {d : ℕ} (i : Fin d) : EuclideanSpace.single i (1 : ℝ) ≠ 0 := by
  intro h; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h; simp at hi

private lemma single_one_inj {d : ℕ} {i j : Fin d}
    (h : EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.single j (1 : ℝ)) : i = j := by
  by_contra hne
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h; simp [hne] at hi

private lemma sum_piLp_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

private lemma inner_single_one_right {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪y, EuclideanSpace.single i (1 : ℝ)⟫ = y i := by
  rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]

private lemma inner_single_one_left {d : ℕ} (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪EuclideanSpace.single i (1 : ℝ), y⟫ = y i := by
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma memLp_finset_sum_measure {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure α) {p : ℝ≥0∞} {f : α → F} :
    (∀ i ∈ s, MemLp f p (μ i)) → MemLp f p (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp [MemLp]
  | insert a t ha ih =>
    intro h; rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_measure {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {ι : Type*} (s : Finset ι) (μ : ι → Measure α)
    {f : α → F} : (∀ i ∈ s, Integrable f (μ i)) → Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp [integrable_zero_measure]
  | insert a t ha ih =>
    intro h; rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    (μ : ι → Measure α) {f : α → F} :
    (∀ i ∈ s, Integrable f (μ i)) → ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp [integral_zero_measure]
  | insert a t ha ih =>
    intro h; rw [Finset.sum_insert ha, integral_add_measure (h a (Finset.mem_insert_self a t))
      (integrable_finset_sum_measure t μ fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integrable_smul_ofReal {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {f : α → F} (hf : Integrable f μ) (c : ℝ) :
    Integrable f (ENNReal.ofReal c • μ) := by
  rw [← memLp_one_iff_integrable] at hf ⊢; exact hf.smul_measure ENNReal.ofReal_ne_top

private lemma ofReal_sum_eq {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) : ∑ i ∈ s, ENNReal.ofReal (w i) = ENNReal.ofReal (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha, ← ENNReal.ofReal_add (hw a (Finset.mem_insert_self a t))
      (Finset.sum_nonneg fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))]

private lemma overviewWeight0_nonneg {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1)) : 0 ≤ 1 / ((d : ℝ) + 1) - γ / (d : ℝ) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hdiv : γ / (d : ℝ) ≤ ((d : ℝ) / ((d : ℝ) + 1)) / (d : ℝ) :=
    div_le_div_of_nonneg_right hγ1 hd.le
  rw [div_div_cancel_left₀ hd.ne', ← one_div] at hdiv; linarith

private lemma overviewWeight_sum_eq_one {d : ℕ} [NeZero d] (γ : ℝ) :
    (1 / ((d : ℝ) + 1) - γ / (d : ℝ)) +
      ∑ i : Fin d, (if i = 0 then 1 / ((d : ℝ) + 1) + γ
        else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) = 1 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin d))]
  simp only [↓reduceIte]
  have hc : (∑ i ∈ Finset.univ.erase (0 : Fin d),
      if i = 0 then 1 / ((d : ℝ) + 1) + γ else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) =
      ∑ _i ∈ Finset.univ.erase (0 : Fin d), (1 / ((d : ℝ) + 1) - γ / (d : ℝ)) :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin d)),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos d), Nat.cast_one]
  field_simp [hd.ne']; ring

private lemma overviewDist_apply_eq {d : ℕ} [NeZero d] {γ : ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    overviewDist d γ s =
      ENNReal.ofReal (1 / ((d : ℝ) + 1) - γ / (d : ℝ)) * s.indicator 1 0 +
        ∑ i : Fin d,
          ENNReal.ofReal (if i = 0 then 1 / ((d : ℝ) + 1) + γ
            else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) *
            s.indicator 1 (EuclideanSpace.single i (1 : ℝ)) := by
  rw [overviewDist_def, add_apply, finset_sum_measure_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' 0 hs]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]; simp only [Fin.val_eq_zero_iff]

/-- Under `d ≥ 1` (`[NeZero d]`) and `0 ≤ γ ≤ d / (d + 1)`, `overviewDist d γ` is a probability
measure. -/
theorem isProbabilityMeasure_overviewDist {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1)) :
    IsProbabilityMeasure (overviewDist d γ) := by
  refine ⟨?_⟩
  rw [overviewDist_apply_eq MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  have h0 : 0 ≤ 1 / ((d : ℝ) + 1) - γ / (d : ℝ) := overviewWeight0_nonneg hγ1
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ if i = 0 then 1 / ((d : ℝ) + 1) + γ else 1 / ((d : ℝ) + 1) - γ / (d : ℝ) := fun i _ ↦ by
    split_ifs <;> [positivity; exact h0]
  rw [ofReal_sum_eq _ _ hw, ← ENNReal.ofReal_add h0 (Finset.sum_nonneg hw),
    overviewWeight_sum_eq_one γ, ENNReal.ofReal_one]

/-- Real measure evaluation of `overviewDist d γ` on any measurable set `s`. -/
theorem overviewDist_real_apply {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    (overviewDist d γ).real s =
      s.indicator (fun _ ↦ 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) 0 +
        ∑ i : Fin d, s.indicator
          (fun _ ↦ if i = 0 then 1 / ((d : ℝ) + 1) + γ
            else 1 / ((d : ℝ) + 1) - γ / (d : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) := by
  classical
  have h0 : 0 ≤ 1 / ((d : ℝ) + 1) - γ / (d : ℝ) := overviewWeight0_nonneg hγ1
  have hnt0 : ENNReal.ofReal (1 / ((d : ℝ) + 1) - γ / (d : ℝ)) * s.indicator 1 0 ≠ ⊤ := by
    by_cases h : (0 : EuclideanSpace ℝ (Fin d)) ∈ s <;> simp [h]
  have hnti : ∀ i : Fin d, ENNReal.ofReal (if i = 0 then 1 / ((d : ℝ) + 1) + γ
      else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) * s.indicator 1 (EuclideanSpace.single i 1) ≠ ⊤ :=
    fun i ↦ by by_cases h : EuclideanSpace.single i (1 : ℝ) ∈ s <;> simp [h]
  rw [Measure.real_def, overviewDist_apply_eq hs,
    ENNReal.toReal_add hnt0 (ENNReal.sum_ne_top.mpr fun i _ ↦ hnti i),
    ENNReal.toReal_sum fun i _ ↦ hnti i]
  congr 1
  · by_cases hm : (0 : EuclideanSpace ℝ (Fin d)) ∈ s
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Pi.one_apply, mul_one,
        ENNReal.toReal_ofReal h0]
    · simp [hm]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hm : EuclideanSpace.single i (1 : ℝ) ∈ s
    · simp only [Set.indicator_of_mem hm, Pi.one_apply, mul_one, ENNReal.toReal_ofReal_eq_iff]
      split_ifs <;> [positivity; exact h0]
    · simp [hm]

/-- Every `overviewDist d γ` satisfies `MemLp id 2 (overviewDist d γ)`. -/
theorem memLp_id_two_overviewDist (d : ℕ) (γ : ℝ) : MemLp id 2 (overviewDist d γ) := by
  rw [overviewDist_def]
  exact ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    (memLp_finset_sum_measure Finset.univ _ fun _ _ ↦
      (memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma integrable_overviewDist {d : ℕ} {γ : ℝ} {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin d) → F) : Integrable f (overviewDist d γ) := by
  rw [overviewDist_def]
  exact (integrable_smul_ofReal (integrable_dirac (by simp)) _).add_measure
    (integrable_finset_sum_measure Finset.univ _ fun _ _ ↦
      integrable_smul_ofReal (integrable_dirac (by simp)) _)

private lemma integral_overviewDist {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1)) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ z, f z ∂(overviewDist d γ) =
      (1 / ((d : ℝ) + 1) - γ / (d : ℝ)) • f 0 +
        ∑ i : Fin d,
          (if i = 0 then 1 / ((d : ℝ) + 1) + γ else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) •
            f (EuclideanSpace.single i (1 : ℝ)) := by
  have h0 : 0 ≤ 1 / ((d : ℝ) + 1) - γ / (d : ℝ) := overviewWeight0_nonneg hγ1
  rw [overviewDist_def, integral_add_measure (integrable_smul_ofReal (integrable_dirac (by simp)) _)
    (integrable_finset_sum_measure Finset.univ _ fun _ _ ↦
      integrable_smul_ofReal (integrable_dirac (by simp)) _),
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal h0,
    integral_finset_sum_measure _ _ fun _ _ ↦
      integrable_smul_ofReal (integrable_dirac (by simp)) _]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac]; simp only [Fin.val_eq_zero_iff]
  rw [ENNReal.toReal_ofReal (by split_ifs <;> [positivity; exact h0])]

/-- Exact coordinatewise mean of `overviewDist d γ`: `(μ_γ)_0 = 1 / (d + 1) + γ` and
`(μ_γ)_i = 1 / (d + 1) - γ / d` for `i ≠ 0`. -/
theorem integral_id_overviewDist_apply {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1)) (i : Fin d) :
    (∫ z, z ∂(overviewDist d γ)) i =
      if i = 0 then 1 / ((d : ℝ) + 1) + γ else 1 / ((d : ℝ) + 1) - γ / (d : ℝ) := by
  rw [eval_integral_piLp (q := 2)
    (fun j ↦ integrable_overviewDist (fun z : EuclideanSpace ℝ (Fin d) ↦ z j)) i,
    integral_overviewDist hγ0 hγ1]
  simp only [PiLp.zero_apply, PiLp.single_apply, smul_eq_mul, mul_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact vector mean `μ_γ = ∫ z, z ∂(overviewDist d γ)`. -/
theorem integral_id_overviewDist {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1)) :
    ∫ z, z ∂(overviewDist d γ) =
      WithLp.toLp 2 (fun i : Fin d ↦
        if i = 0 then 1 / ((d : ℝ) + 1) + γ else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) := by
  ext i; exact integral_id_overviewDist_apply hγ0 hγ1 i

/-- Exact entrywise formula for `TauCeti.covMatrix (overviewDist d γ)`. -/
theorem covMatrix_overviewDist_apply {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1)) (i j : Fin d) :
    TauCeti.covMatrix (overviewDist d γ) i j =
      (if i = j then
        (if i = 0 then 1 / ((d : ℝ) + 1) + γ else 1 / ((d : ℝ) + 1) - γ / (d : ℝ))
      else 0) -
        (if i = 0 then 1 / ((d : ℝ) + 1) + γ else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) *
          (if j = 0 then 1 / ((d : ℝ) + 1) + γ else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) := by
  have _ : IsProbabilityMeasure (overviewDist d γ) := isProbabilityMeasure_overviewDist hγ0 hγ1
  have hmem : MemLp id 2 (overviewDist d γ) := memLp_id_two_overviewDist d γ
  have hcoord : ∀ k : Fin d, MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) 2 (overviewDist d γ) :=
    fun k ↦ by simpa only [id_eq, EuclideanSpace.coe_proj] using
      hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hint : ∀ k : Fin d, ∫ z : EuclideanSpace ℝ (Fin d), z k ∂(overviewDist d γ) =
      if k = 0 then 1 / ((d : ℝ) + 1) + γ else 1 / ((d : ℝ) + 1) - γ / (d : ℝ) := fun k ↦ by
    rw [← integral_id_overviewDist_apply hγ0 hγ1 k]
    exact (eval_integral_piLp (q := 2)
      (fun m ↦ integrable_overviewDist (fun z : EuclideanSpace ℝ (Fin d) ↦ z m)) k).symm
  rw [TauCeti.covMatrix_apply, ProbabilityTheory.covariance_eq_sub (hcoord i) (hcoord j),
    hint i, hint j]
  congr 1; change ∫ z : EuclideanSpace ℝ (Fin d), z i * z j ∂(overviewDist d γ) = _
  rw [integral_overviewDist hγ0 hγ1]
  simp only [PiLp.zero_apply, PiLp.single_apply, smul_eq_mul, mul_zero, zero_add]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [Ne.symm hij]
    · simp [hik]

/-- Exact covariance matrix `TauCeti.covMatrix (overviewDist d γ)`. -/
theorem covMatrix_overviewDist {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1)) :
    TauCeti.covMatrix (overviewDist d γ) = Matrix.of (fun i j : Fin d ↦
      (if i = j then
        (if i = 0 then 1 / ((d : ℝ) + 1) + γ else 1 / ((d : ℝ) + 1) - γ / (d : ℝ))
      else 0) -
        (if i = 0 then 1 / ((d : ℝ) + 1) + γ else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) *
          (if j = 0 then 1 / ((d : ℝ) + 1) + γ else 1 / ((d : ℝ) + 1) - γ / (d : ℝ))) := by
  ext i j; exact covMatrix_overviewDist_apply hγ0 hγ1 i j

/-- When `d ≥ 1` (`[NeZero d]`) and `0 ≤ γ < d / (d + 1)`, `TauCeti.covMatrix (overviewDist d γ)`
is strictly positive definite. -/
theorem posDef_covMatrix_overviewDist {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < (d : ℝ) / ((d : ℝ) + 1)) :
    (TauCeti.covMatrix (overviewDist d γ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨TauCeti.isHermitian_covMatrix (overviewDist d γ), fun v hv ↦ ?_⟩
  let q : ℝ := 1 / ((d : ℝ) + 1) - γ / (d : ℝ)
  let w : Fin d → ℝ := fun i ↦
    if i = 0 then 1 / ((d : ℝ) + 1) + γ else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hq_pos : 0 < q := by
    have hdiv : γ / (d : ℝ) < ((d : ℝ) / ((d : ℝ) + 1)) / (d : ℝ) :=
      div_lt_div_of_pos_right hγ1 hd
    rw [div_div_cancel_left₀ hd.ne', ← one_div] at hdiv; dsimp [q]; linarith
  have hw_pos : ∀ i : Fin d, 0 < w i := fun i ↦ by
    dsimp [w]; split_ifs <;> [positivity; exact hq_pos]
  have hsum_w : q + ∑ i : Fin d, w i = 1 := overviewWeight_sum_eq_one γ
  let m : ℝ := ∑ i : Fin d, w i * v i
  have hdot : star v ⬝ᵥ (TauCeti.covMatrix (overviewDist d γ)).mulVec v =
      (∑ i : Fin d, w i * v i ^ 2) - m ^ 2 := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, covMatrix_overviewDist_apply hγ0 hγ1.le]
    change ∑ i : Fin d, v i * ∑ j : Fin d, ((if i = j then w i else 0) - w i * w j) * v j = _
    have hrow : ∀ i : Fin d, v i * ∑ j : Fin d, ((if i = j then w i else 0) - w i * w j) * v j =
        w i * v i ^ 2 - (v i * w i) * m := fun i ↦ by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, mul_sub]
      congr 1
      · ring
      · simp only [m, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrow]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hm_eq : ∑ i : Fin d, v i * w i = m :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) (w i)
    rw [hm_eq, sq]
  have hexp : q * m ^ 2 + ∑ i : Fin d, w i * (v i - m) ^ 2 =
      (∑ i : Fin d, w i * v i ^ 2) - m ^ 2 := by
    have hterm : ∀ i : Fin d, w i * (v i - m) ^ 2 =
        w i * v i ^ 2 - 2 * m * (w i * v i) + w i * m ^ 2 := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    change q * m ^ 2 + ((∑ i : Fin d, w i * v i ^ 2) - 2 * m * m + (∑ i : Fin d, w i) * m ^ 2) =
      (∑ i : Fin d, w i * v i ^ 2) - m ^ 2
    linear_combination (m ^ 2) * hsum_w
  rw [hdot, ← hexp]
  have hnonneg : 0 ≤ q * m ^ 2 + ∑ i : Fin d, w i * (v i - m) ^ 2 :=
    add_nonneg (mul_nonneg hq_pos.le (sq_nonneg m))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le (sq_nonneg _))
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hs_nonneg : 0 ≤ ∑ i : Fin d, w i * (v i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le (sq_nonneg _)
  have hqm : q * m ^ 2 = 0 := by linarith [mul_nonneg hq_pos.le (sq_nonneg m)]
  have hm0 : m = 0 := (mul_eq_zero.mp hqm).elim (fun h ↦ absurd h hq_pos.ne') sq_eq_zero_iff.mp
  have hsum0 : ∑ i : Fin d, w i * (v i - m) ^ 2 = 0 := by linarith
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (hw_pos i).le (sq_nonneg _))).mp hsum0
  apply hv; ext i; simp only [Pi.zero_apply]
  rcases mul_eq_zero.mp (hterms i (Finset.mem_univ i)) with hwi0 | hvi0
  · exact absurd hwi0 (hw_pos i).ne'
  · have hsub : v i - m = 0 := sq_eq_zero_iff.mp hvi0; linarith

end HardDistribution

/-! ### Distributional Tukey Median Failure (`content/proof_overview.tex:31-50`) -/

section TukeyMedianFailure

/-- Exact characterization of the convex hull of `overviewSupport d`: the standard simplex
`{x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}`. -/
theorem mem_convexHull_overviewSupport_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ convexHull ℝ (overviewSupport d) ↔ (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i ≤ 1 := by
  constructor
  · intro hx
    let S : Set (EuclideanSpace ℝ (Fin d)) :=
      {y | (∀ i : Fin d, 0 ≤ y i) ∧ ∑ i : Fin d, y i ≤ 1}
    have hS_conv : Convex ℝ S := by
      intro y hy z hz a b ha hb hab
      refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hy.1 i)) (mul_nonneg hb (hz.1 i)), ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      calc a * ∑ i, y i + b * ∑ i, z i ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hy.2 ha) (mul_le_mul_of_nonneg_left hz.2 hb)
        _ = 1 := by linarith
    have hsub : overviewSupport d ⊆ S := by
      intro y hy; rw [mem_overviewSupport_iff] at hy
      rcases hy with rfl | ⟨i, rfl⟩
      · simp [S]
      · exact ⟨fun j ↦ by simp only [PiLp.single_apply]; split_ifs <;> norm_num,
          by simp [PiLp.single_apply]⟩
    exact convexHull_min hsub hS_conv hx
  · rintro ⟨hx0, hxsum⟩
    let w : Option (Fin d) → ℝ := Option.elim' (1 - ∑ i : Fin d, x i) x
    let z : Option (Fin d) → EuclideanSpace ℝ (Fin d) :=
      Option.elim' 0 (fun i ↦ EuclideanSpace.single i (1 : ℝ))
    have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ w o := fun o _ ↦ by
      rcases o with _ | i <;> [exact sub_nonneg.mpr hxsum; exact hx0 i]
    have hw_sum : ∑ o : Option (Fin d), w o = 1 := by rw [Fintype.sum_option]; simp [w]
    have hz_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))),
        z o ∈ convexHull ℝ (overviewSupport d) := fun o _ ↦ by
      refine subset_convexHull ℝ (overviewSupport d) ?_
      rw [mem_overviewSupport_iff]
      rcases o with _ | i <;> [exact Or.inl rfl; exact Or.inr ⟨i, rfl⟩]
    have hx_eq : ∑ o : Option (Fin d), w o • z o = x := by
      rw [Fintype.sum_option]
      simp only [Option.elim'_none, Option.elim'_some, smul_zero, zero_add, w, z]
      ext j; rw [sum_piLp_apply]; simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hx_eq]; exact (convex_convexHull ℝ (overviewSupport d)).sum_mem hw_nn hw_sum hz_mem

private lemma halfspaceDepth_overviewDist_le_of_witness {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1)) {x u : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) {c : ℝ}
    (hc : (1 / ((d : ℝ) + 1) - γ / (d : ℝ)) * (if ⟪0 - x, u⟫ ≤ 0 then (1 : ℝ) else 0) +
      ∑ i : Fin d, (if i = 0 then 1 / ((d : ℝ) + 1) + γ
        else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) *
        (if ⟪EuclideanSpace.single i (1 : ℝ) - x, u⟫ ≤ 0 then (1 : ℝ) else 0) ≤ c) :
    ProbabilityTheory.halfspaceDepth (overviewDist d γ) x ≤ c := by
  let H : Set (EuclideanSpace ℝ (Fin d)) := {y | ⟪y - x, u⟫ ≤ 0}
  have hH : H ∈ closedHalfspacesThrough x := ⟨u, hu, rfl⟩
  refine (halfspaceDepth_le_of_mem hH).trans ?_
  rw [overviewDist_real_apply hγ0 hγ1 (measurableSet_of_mem_closedHalfspacesThrough hH)]
  refine le_trans (le_of_eq ?_) hc
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, H]
  congr 1
  · split_ifs <;> ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

private noncomputable def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

private lemma onesVec_ne_zero {d : ℕ} [NeZero d] : onesVec d ≠ 0 := by
  intro h; simpa [onesVec] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) h

private lemma inner_onesVec {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ⟪y, onesVec d⟫ = ∑ i : Fin d, y i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, onesVec, one_mul]

/-- Points outside `convexHull ℝ (overviewSupport d)` have zero Tukey halfspace depth under
`overviewDist d γ` (`content/proof_overview.tex:31`). -/
theorem halfspaceDepth_overviewDist_eq_zero_of_notMem_convexHull {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ convexHull ℝ (overviewSupport d)) :
    ProbabilityTheory.halfspaceDepth (overviewDist d γ) x = 0 := by
  rw [mem_convexHull_overviewSupport_iff, not_and_or, not_forall, not_le] at hx
  refine le_antisymm ?_ (halfspaceDepth_nonneg _ x)
  rcases hx with ⟨i, hxi⟩ | hsum
  · rw [not_le] at hxi
    refine halfspaceDepth_overviewDist_le_of_witness hγ0 hγ1 (single_one_ne_zero i) (c := 0) ?_
    have h0_pos : ¬ ⟪(0 : EuclideanSpace ℝ (Fin d)) - x, EuclideanSpace.single i (1 : ℝ)⟫ ≤ 0 := by
      rw [zero_sub, inner_neg_left, inner_single_one_right]; linarith
    have hj_pos : ∀ j : Fin d,
        ¬ ⟪EuclideanSpace.single j (1 : ℝ) - x, EuclideanSpace.single i (1 : ℝ)⟫ ≤ 0 := fun j ↦ by
      rw [inner_sub_left, inner_single_one_right, inner_single_one_right, PiLp.single_apply]
      split_ifs <;> linarith
    simp only [h0_pos, ↓reduceIte, mul_zero, zero_add]
    exact (Finset.sum_eq_zero fun j _ ↦ by simp only [hj_pos j, ↓reduceIte, mul_zero]).le
  · refine halfspaceDepth_overviewDist_le_of_witness hγ0 hγ1
        (neg_ne_zero.mpr (onesVec_ne_zero (d := d))) (c := 0) ?_
    have h0_pos : ¬ ⟪(0 : EuclideanSpace ℝ (Fin d)) - x, -onesVec d⟫ ≤ 0 := by
      rw [zero_sub, inner_neg_left, inner_neg_right, neg_neg, inner_onesVec]; linarith
    have hj_pos : ∀ j : Fin d, ¬ ⟪EuclideanSpace.single j (1 : ℝ) - x, -onesVec d⟫ ≤ 0 :=
      fun j ↦ by
        rw [inner_sub_left, inner_neg_right, inner_neg_right, inner_onesVec, inner_onesVec]
        have he : ∑ i : Fin d, (EuclideanSpace.single j (1 : ℝ)) i = 1 := by
          simp [PiLp.single_apply]
        linarith
    simp only [h0_pos, ↓reduceIte, mul_zero, zero_add]
    exact (Finset.sum_eq_zero fun j _ ↦ by simp only [hj_pos j, ↓reduceIte, mul_zero]).le

/-- Exact Tukey halfspace depth at `e_0` under `overviewDist d γ`:
`halfspaceDepth (overviewDist d γ) e_0 = 1 / (d + 1) + γ`. -/
theorem halfspaceDepth_overviewDist_e0 {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1)) :
    ProbabilityTheory.halfspaceDepth (overviewDist d γ) (EuclideanSpace.single 0 (1 : ℝ)) =
      1 / ((d : ℝ) + 1) + γ := by
  have _ : IsProbabilityMeasure (overviewDist d γ) := isProbabilityMeasure_overviewDist hγ0 hγ1
  have hle : ProbabilityTheory.halfspaceDepth (overviewDist d γ)
      (EuclideanSpace.single 0 (1 : ℝ)) ≤ 1 / ((d : ℝ) + 1) + γ := by
    refine halfspaceDepth_overviewDist_le_of_witness hγ0 hγ1
      (neg_ne_zero.mpr (single_one_ne_zero 0)) ?_
    have h0_pos : ¬ ⟪(0 : EuclideanSpace ℝ (Fin d)) - EuclideanSpace.single 0 (1 : ℝ),
        -EuclideanSpace.single 0 (1 : ℝ)⟫ ≤ 0 := by
      rw [zero_sub, inner_neg_left, inner_neg_right, neg_neg, inner_single_one_right,
        PiLp.single_apply]; norm_num
    have hj_pos : ∀ j : Fin d, j ≠ 0 →
        ¬ ⟪EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single 0 (1 : ℝ),
          -EuclideanSpace.single 0 (1 : ℝ)⟫ ≤ 0 := fun j hj ↦ by
      rw [inner_sub_left, inner_neg_right, inner_neg_right, inner_single_one_right,
        inner_single_one_right, PiLp.single_apply, PiLp.single_apply]; simp [hj.symm]
    simp only [h0_pos, ↓reduceIte, mul_zero, zero_add]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp only [hj_pos j hj, ↓reduceIte, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ (0 : Fin d)) h0
  have hge : 1 / ((d : ℝ) + 1) + γ ≤
      ProbabilityTheory.halfspaceDepth (overviewDist d γ) (EuclideanSpace.single 0 (1 : ℝ)) := by
    refine le_trans (le_of_eq ?_)
      (measureReal_singleton_le_halfspaceDepth (overviewDist d γ) (EuclideanSpace.single 0 (1 : ℝ)))
    rw [overviewDist_real_apply hγ0 hγ1 (MeasurableSet.singleton _)]
    have h0_ne : (0 : EuclideanSpace ℝ (Fin d)) ∉
        ({EuclideanSpace.single 0 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin d))) := by
      simpa using (single_one_ne_zero (0 : Fin d)).symm
    rw [Set.indicator_of_notMem h0_ne, zero_add, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [Set.indicator_of_notMem fun h ↦ hj (single_one_inj (Set.mem_singleton_iff.mp h))]
    · intro h0; exact absurd (Finset.mem_univ (0 : Fin d)) h0
  exact le_antisymm hle hge

/-- Every point `x ≠ e_0` has Tukey halfspace depth at most `1 / (d + 1) - γ / d` under
`overviewDist d γ` (`content/proof_overview.tex:31-39`). -/
theorem halfspaceDepth_overviewDist_le_of_ne {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ EuclideanSpace.single 0 (1 : ℝ)) :
    ProbabilityTheory.halfspaceDepth (overviewDist d γ) x ≤
      1 / ((d : ℝ) + 1) - γ / (d : ℝ) := by
  have h0_nonneg : 0 ≤ 1 / ((d : ℝ) + 1) - γ / (d : ℝ) := overviewWeight0_nonneg hγ1
  by_cases hx_hull : x ∉ convexHull ℝ (overviewSupport d)
  · rw [halfspaceDepth_overviewDist_eq_zero_of_notMem_convexHull hγ0 hγ1 hx_hull]; exact h0_nonneg
  rw [not_not, mem_convexHull_overviewSupport_iff] at hx_hull
  obtain ⟨hx_nonneg, hx_sum⟩ := hx_hull
  by_cases hsum_lt : ∑ i : Fin d, x i < 1
  · refine halfspaceDepth_overviewDist_le_of_witness hγ0 hγ1 (onesVec_ne_zero (d := d)) ?_
    have h0_le : ⟪(0 : EuclideanSpace ℝ (Fin d)) - x, onesVec d⟫ ≤ 0 := by
      rw [zero_sub, inner_neg_left, inner_onesVec]
      exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ hx_nonneg i)
    have hj_pos : ∀ j : Fin d, ¬ ⟪EuclideanSpace.single j (1 : ℝ) - x, onesVec d⟫ ≤ 0 :=
      fun j ↦ by
        rw [inner_sub_left, inner_onesVec, inner_onesVec]
        have he : ∑ i : Fin d, (EuclideanSpace.single j (1 : ℝ)) i = 1 := by
          simp [PiLp.single_apply]
        linarith
    simp only [h0_le, ↓reduceIte, mul_one]
    have hz : ∑ j : Fin d, (if j = 0 then 1 / ((d : ℝ) + 1) + γ
        else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) *
        (if ⟪EuclideanSpace.single j (1 : ℝ) - x, onesVec d⟫ ≤ 0 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp only [hj_pos j, ↓reduceIte, mul_zero]
    linarith
  · have hsum_eq : ∑ i : Fin d, x i = 1 := le_antisymm hx_sum (not_lt.mp hsum_lt)
    have hx0_lt : x 0 < 1 := by
      refine lt_of_le_of_ne
        ((Finset.single_le_sum (fun i _ ↦ hx_nonneg i) (Finset.mem_univ 0)).trans_eq hsum_eq)
        fun h0eq ↦ hx ?_
      ext i; rw [PiLp.single_apply]; split_ifs with hi
      · rw [hi, h0eq]
      · have hr : x i ≤ ∑ j ∈ Finset.univ.erase 0, x j :=
          Finset.single_le_sum (fun j _ ↦ hx_nonneg j)
            (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        have hs : x 0 + ∑ j ∈ Finset.univ.erase 0, x j = 1 := by
          rw [Finset.add_sum_erase Finset.univ x (Finset.mem_univ 0), hsum_eq]
        linarith [hx_nonneg i]
    have hex_i : ∃ i : Fin d, i ≠ 0 ∧ 0 < x i := by
      by_contra hnone; push Not at hnone
      have hs : x 0 + ∑ i ∈ Finset.univ.erase (0 : Fin d), x i = 1 := by
        rw [Finset.add_sum_erase Finset.univ x (Finset.mem_univ 0), hsum_eq]
      have h0 : ∑ i ∈ Finset.univ.erase (0 : Fin d), x i ≤ 0 :=
        Finset.sum_nonpos fun i hi ↦ hnone i (Finset.ne_of_mem_erase hi)
      linarith
    obtain ⟨i, hi0, hxi_pos⟩ := hex_i
    have hxi_le : x i ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ hx_nonneg j) (Finset.mem_univ i)).trans_eq hsum_eq
    refine halfspaceDepth_overviewDist_le_of_witness hγ0 hγ1
      (neg_ne_zero.mpr (single_one_ne_zero i)) ?_
    have h0_pos : ¬ ⟪(0 : EuclideanSpace ℝ (Fin d)) - x, -EuclideanSpace.single i (1 : ℝ)⟫ ≤ 0 := by
      rw [zero_sub, inner_neg_left, inner_neg_right, neg_neg, inner_single_one_right]; linarith
    have hi_le : ⟪EuclideanSpace.single i (1 : ℝ) - x, -EuclideanSpace.single i (1 : ℝ)⟫ ≤ 0 := by
      rw [inner_sub_left, inner_neg_right, inner_neg_right, inner_single_one_right,
        inner_single_one_right, PiLp.single_apply]; simp [hxi_le]
    have hj_pos : ∀ j : Fin d, j ≠ i →
        ¬ ⟪EuclideanSpace.single j (1 : ℝ) - x, -EuclideanSpace.single i (1 : ℝ)⟫ ≤ 0 :=
      fun j hji ↦ by
        rw [inner_sub_left, inner_neg_right, inner_neg_right, inner_single_one_right,
          inner_single_one_right, PiLp.single_apply]; simp [hji.symm, hxi_pos]
    simp only [h0_pos, ↓reduceIte, mul_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · simp only [hi0, ↓reduceIte, hi_le, mul_one, le_rfl]
    · intro j _ hji; simp only [hj_pos j hji, ↓reduceIte, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Strict Tukey depth gap: for `0 < γ ≤ d / (d + 1)`, every `x ≠ e_0` has strictly smaller
halfspace depth than `e_0`. -/
theorem halfspaceDepth_overviewDist_lt_of_ne {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ EuclideanSpace.single 0 (1 : ℝ)) :
    ProbabilityTheory.halfspaceDepth (overviewDist d γ) x <
      ProbabilityTheory.halfspaceDepth (overviewDist d γ) (EuclideanSpace.single 0 (1 : ℝ)) := by
  have hdiv_pos : 0 < γ / (d : ℝ) := div_pos hγ0 (Nat.cast_pos.mpr (NeZero.pos d))
  calc ProbabilityTheory.halfspaceDepth (overviewDist d γ) x
      ≤ 1 / ((d : ℝ) + 1) - γ / (d : ℝ) := halfspaceDepth_overviewDist_le_of_ne hγ0.le hγ1 hx
    _ < 1 / ((d : ℝ) + 1) + γ := by linarith
    _ = ProbabilityTheory.halfspaceDepth (overviewDist d γ) (EuclideanSpace.single 0 (1 : ℝ)) :=
        (halfspaceDepth_overviewDist_e0 hγ0.le hγ1).symm

/-- `e_0` is the unique maximizer of `halfspaceDepth (overviewDist d γ)` whenever `d ≥ 1` and
`0 < γ ≤ d / (d + 1)` (`content/proof_overview.tex:31-39`). -/
theorem halfspaceDepth_overviewDist_unique_max {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ (d : ℝ) / ((d : ℝ) + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    (∀ y : EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.halfspaceDepth (overviewDist d γ) y ≤
        ProbabilityTheory.halfspaceDepth (overviewDist d γ) x) ↔
      x = EuclideanSpace.single 0 (1 : ℝ) := by
  constructor
  · intro hmax; by_contra hne
    linarith [halfspaceDepth_overviewDist_lt_of_ne hγ0 hγ1 hne, hmax (EuclideanSpace.single 0 1)]
  · rintro rfl y; by_cases hy : y = EuclideanSpace.single 0 (1 : ℝ)
    · subst hy; exact le_rfl
    · exact (halfspaceDepth_overviewDist_lt_of_ne hγ0 hγ1 hy).le

/-- **Tukey median Mahalanobis error lower bound (`content/proof_overview.tex:47-50`)**: for
`d ≥ 2` and `0 ≤ γ ≤ 1 / (10 * d)`, the unique Tukey median `e_0` incurs Mahalanobis error at
least `√d / 2` via `div_sqrt_inner_le_mahalanobisDist` (`lem:one_d_proj`) along `e_0`. -/
theorem mahalanobisDist_overviewDist_e0_ge {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / (10 * (d : ℝ))) :
    Real.sqrt (d : ℝ) / 2 ≤
      ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix (overviewDist d γ))
        (∫ z, z ∂(overviewDist d γ)) (EuclideanSpace.single 0 (1 : ℝ)) := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hγ_le20 : γ ≤ 1 / 20 :=
    hγ1.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have h23 : (2 : ℝ) / 3 ≤ (d : ℝ) / ((d : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hγ_lt : γ < (d : ℝ) / ((d : ℝ) + 1) := by linarith
  have hcov : (TauCeti.covMatrix (overviewDist d γ)).PosDef :=
    posDef_covMatrix_overviewDist hγ0 hγ_lt
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
  let μ_γ : EuclideanSpace ℝ (Fin d) := ∫ z, z ∂(overviewDist d γ)
  have hproj := div_sqrt_inner_le_mahalanobisDist hcov (e₀ - μ_γ) (single_one_ne_zero 0)
  rw [show ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix (overviewDist d γ)) μ_γ e₀ =
    ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix (overviewDist d γ)) 0 (e₀ - μ_γ) from by
    simp [ProbabilityTheory.mahalanobisDist_def]]
  refine le_trans ?_ hproj
  let a : ℝ := (d : ℝ) / ((d : ℝ) + 1) - γ
  let b : ℝ := 1 / ((d : ℝ) + 1) + γ
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hnum : |⟪e₀ - μ_γ, e₀⟫| = a := by
    have hμ0 : μ_γ 0 = b := by simpa [μ_γ, b] using integral_id_overviewDist_apply hγ0 hγ_lt.le 0
    have hinner : ⟪e₀ - μ_γ, e₀⟫ = a := by
      rw [inner_sub_left, inner_single_one_right, inner_single_one_right, PiLp.single_apply]
      simp only [↓reduceIte, hμ0]
      dsimp [a, b]; field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]; ring
    rw [hinner, abs_of_pos ha_pos]
  have hden : ⟪e₀, (TauCeti.covMatrix (overviewDist d γ)).toEuclideanLin e₀⟫ = b * a := by
    have hlin : (TauCeti.covMatrix (overviewDist d γ)).toEuclideanLin e₀ =
        WithLp.toLp 2 (fun i : Fin d ↦ TauCeti.covMatrix (overviewDist d γ) i 0) := by
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, e₀,
        PiLp.single_apply]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ (0 : Fin d)) h0
    rw [hlin, inner_single_one_left]
    change TauCeti.covMatrix (overviewDist d γ) 0 0 = b * a
    rw [covMatrix_overviewDist_apply hγ0 hγ_lt.le 0 0]; simp only [↓reduceIte]
    have h1b : 1 - b = a := by dsimp [a, b]; field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]; ring
    calc b - b * b = b * (1 - b) := by ring
      _ = b * a := by rw [h1b]
  rw [hnum, hden, le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hb_pos ha_pos)),
    div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    ← Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_le_left (by positivity)]
  have hdb : (d : ℝ) * b ≤ 4 * a := by
    have hd1 : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hdg : (d : ℝ) * γ ≤ 1 / 10 :=
      (mul_le_mul_of_nonneg_left hγ1 hd_pos.le).trans_eq (by field_simp [hd_pos.ne'])
    have heq : (d : ℝ) * b = (d : ℝ) / ((d : ℝ) + 1) + (d : ℝ) * γ := by dsimp [b]; ring
    linarith
  calc (d : ℝ) * (b * a) = (d : ℝ) * b * a := by ring
    _ ≤ (4 * a) * a := mul_le_mul_of_nonneg_right hdb ha_pos.le
    _ = (a * 2) ^ 2 := by ring

end TukeyMedianFailure

/-! ### Distributional Stahel–Donoho Failure (`content/proof_overview.tex:104-114`) -/

section StahelDonohoFailure

/-- Distributional median absolute deviation `MAD(μ) = Med(y ↦ |y - μ.quantile (1 / 2)|)`. -/
noncomputable def distMad (μ : Measure ℝ) : ℝ :=
  (μ.map fun y ↦ |y - μ.quantile (1 / 2)|).quantile (1 / 2)

/-- Definitional unfolding lemma for `distMad`. -/
theorem distMad_def (μ : Measure ℝ) :
    distMad μ = (μ.map fun y ↦ |y - μ.quantile (1 / 2)|).quantile (1 / 2) := by rfl

/-- Distributional one-dimensional Stahel–Donoho outlyingness
`|y - μ.quantile (1 / 2)| / MAD(μ)` in `ℝ≥0∞`, returning `⊤` when `MAD(μ) = 0` and
`y ≠ μ.quantile (1 / 2)`. -/
noncomputable def distSDOutlyingness1D (μ : Measure ℝ) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |y - μ.quantile (1 / 2)| / ENNReal.ofReal (distMad μ)

/-- Definitional unfolding lemma for `distSDOutlyingness1D`. -/
theorem distSDOutlyingness1D_def (μ : Measure ℝ) (y : ℝ) :
    distSDOutlyingness1D μ y =
      ENNReal.ofReal |y - μ.quantile (1 / 2)| / ENNReal.ofReal (distMad μ) := by rfl

/-- Distributional Stahel–Donoho outlyingness `sup_{v ∈ S^{d-1}} D^1_SD(⟨v, ·⟩_* μ; ⟨v, x⟩)`. -/
noncomputable def distSDOutlyingness {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    distSDOutlyingness1D (μ.map fun z ↦ ⟪(v : EuclideanSpace ℝ (Fin d)), z⟫)
      ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫

/-- Definitional unfolding lemma for `distSDOutlyingness`. -/
theorem distSDOutlyingness_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    distSDOutlyingness μ x =
      ⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        distSDOutlyingness1D (μ.map fun z ↦ ⟪(v : EuclideanSpace ℝ (Fin d)), z⟫)
          ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫ := by rfl

private lemma quantile_half_eq_of_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    (hc : (1 / 2 : ℝ) ≤ μ.real (Set.Iic c))
    (hlt : ∀ m : ℝ, m < c → μ.real (Set.Iic m) < 1 / 2) :
    μ.quantile (1 / 2) = c := by
  have hle : μ.quantile (1 / 2) ≤ c :=
    (Measure.quantile_le_iff μ (by norm_num) (by norm_num)).mpr
      (by rwa [ProbabilityTheory.cdf_eq_real])
  have hge : c ≤ μ.quantile (1 / 2) := by
    by_contra hlt_c
    push Not at hlt_c
    have h1 : μ.real (Set.Iic (μ.quantile (1 / 2))) < 1 / 2 := hlt _ hlt_c
    have h2 : (1 / 2 : ℝ) ≤ cdf μ (μ.quantile (1 / 2)) := Measure.le_cdf_quantile μ (by norm_num)
    rw [ProbabilityTheory.cdf_eq_real] at h2
    linarith
  exact le_antisymm hle hge

private lemma overviewDist_gamma_bounds {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / (10 * (d : ℝ))) :
    γ ≤ (d : ℝ) / ((d : ℝ) + 1) ∧ 1 / ((d : ℝ) + 1) + γ ≤ 23 / 60 ∧
      1 / ((d : ℝ) + 1) - γ / (d : ℝ) ≤ 1 / 3 := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hγ_le20 : γ ≤ 1 / 20 :=
    hγ1.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have hd1 : 1 / ((d : ℝ) + 1) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h23 : (2 : ℝ) / 3 ≤ (d : ℝ) / ((d : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hgd : 0 ≤ γ / (d : ℝ) := div_nonneg hγ0 hd_pos.le
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma overviewDist_proj_basis_mass_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / (10 * (d : ℝ))) (i : Fin d)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (h0s : (0 : EuclideanSpace ℝ (Fin d)) ∈ s)
    (hjs : ∀ j : Fin d, j ≠ i → EuclideanSpace.single j (1 : ℝ) ∈ s) :
    (1 / 2 : ℝ) ≤ (overviewDist d γ).real s := by
  obtain ⟨hγ_lt, hup, _⟩ := overviewDist_gamma_bounds hd hγ0 hγ1
  have h0_nn : 0 ≤ 1 / ((d : ℝ) + 1) - γ / (d : ℝ) := overviewWeight0_nonneg hγ_lt
  rw [overviewDist_real_apply hγ0 hγ_lt hs, Set.indicator_of_mem h0s]
  have hsum_ge : ∑ j ∈ Finset.univ.erase i, (if j = 0 then 1 / ((d : ℝ) + 1) + γ
      else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) ≤
      ∑ j : Fin d, s.indicator (fun _ ↦ if j = 0 then 1 / ((d : ℝ) + 1) + γ
        else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hsi : 0 ≤ s.indicator (fun _ ↦ if i = 0 then 1 / ((d : ℝ) + 1) + γ
        else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) (EuclideanSpace.single i (1 : ℝ)) :=
      Set.indicator_nonneg (fun _ _ ↦ by split_ifs <;> [positivity; exact h0_nn]) _
    have hrest : ∑ j ∈ Finset.univ.erase i, (if j = 0 then 1 / ((d : ℝ) + 1) + γ
        else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) =
        ∑ j ∈ Finset.univ.erase i, s.indicator (fun _ ↦ if j = 0 then 1 / ((d : ℝ) + 1) + γ
          else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) (EuclideanSpace.single j (1 : ℝ)) :=
      Finset.sum_congr rfl fun j hj ↦
        by rw [Set.indicator_of_mem (hjs j (Finset.ne_of_mem_erase hj))]
    linarith
  have hsum_all := overviewWeight_sum_eq_one (d := d) γ
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum_all
  have hwi : (if i = 0 then 1 / ((d : ℝ) + 1) + γ
      else 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) ≤ 23 / 60 := by
    have hgd : 0 ≤ γ / (d : ℝ) := div_nonneg hγ0 (Nat.cast_nonneg d)
    split_ifs <;> linarith
  linarith

private lemma distMad_overviewDist_proj_eq_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / (10 * (d : ℝ)))
    {v : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hmed : ((overviewDist d γ).map fun z ↦ ⟪v, z⟫).quantile (1 / 2) = c)
    (hmass : (1 / 2 : ℝ) ≤ (overviewDist d γ).real {z | ⟪v, z⟫ = c}) :
    distMad ((overviewDist d γ).map fun z ↦ ⟪v, z⟫) = 0 := by
  obtain ⟨hγ_lt, _, _⟩ := overviewDist_gamma_bounds hd hγ0 hγ1
  have _ : IsProbabilityMeasure (overviewDist d γ) := isProbabilityMeasure_overviewDist hγ0 hγ_lt
  rw [distMad_def, hmed]
  have hf : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v, z⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hg : Measurable (fun y : ℝ ↦ |y - c|) := (continuous_id.sub continuous_const).abs.measurable
  rw [Measure.map_map hg hf]
  have _ : IsProbabilityMeasure ((overviewDist d γ).map ((fun y ↦ |y - c|) ∘ fun z ↦ ⟪v, z⟫)) :=
    (Measure.isProbabilityMeasure_map_iff (hg.comp hf).aemeasurable).mpr ‹_›
  refine quantile_half_eq_of_lt ?_ fun m hm ↦ ?_
  · rw [map_measureReal_apply (hg.comp hf) measurableSet_Iic]
    have hpre : ((fun y : ℝ ↦ |y - c|) ∘ fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v, z⟫) ⁻¹'
        Set.Iic 0 = {z | ⟪v, z⟫ = c} := by ext z; simp [sub_eq_zero]
    rwa [hpre]
  · rw [map_measureReal_apply (hg.comp hf) measurableSet_Iic]
    have hempty : ((fun y : ℝ ↦ |y - c|) ∘ fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v, z⟫) ⁻¹'
        Set.Iic m = ∅ := by
      ext z; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Iic,
        Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hm (abs_nonneg _)
    rw [hempty, measureReal_empty]; norm_num

/-- One-dimensional median (quantile at `1 / 2`) of `overviewDist d γ` projected onto basis
vector `e_i` equals `0` (`content/proof_overview.tex:105-110`). -/
theorem quantile_overviewDist_proj_basis {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / (10 * (d : ℝ))) (i : Fin d) :
    ((overviewDist d γ).map fun z ↦ ⟪EuclideanSpace.single i (1 : ℝ), z⟫).quantile (1 / 2) =
      0 := by
  obtain ⟨hγ_lt, _, _⟩ := overviewDist_gamma_bounds hd hγ0 hγ1
  have _ : IsProbabilityMeasure (overviewDist d γ) := isProbabilityMeasure_overviewDist hγ0 hγ_lt
  have hf : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪EuclideanSpace.single i (1 : ℝ), z⟫) :=
    (continuous_const.inner continuous_id).measurable
  have _ : IsProbabilityMeasure
      ((overviewDist d γ).map fun z ↦ ⟪EuclideanSpace.single i (1 : ℝ), z⟫) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr ‹_›
  refine quantile_half_eq_of_lt ?_ fun m hm ↦ ?_
  · rw [map_measureReal_apply hf measurableSet_Iic]
    refine overviewDist_proj_basis_mass_zero hd hγ0 hγ1 i (measurableSet_Iic.preimage hf) ?_ ?_
    · simp
    · intro j hj; simp [inner_single_one_left, hj]
  · rw [map_measureReal_apply hf measurableSet_Iic,
      overviewDist_real_apply hγ0 hγ_lt (measurableSet_Iic.preimage hf)]
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉
        (fun z ↦ ⟪EuclideanSpace.single i (1 : ℝ), z⟫) ⁻¹' Set.Iic m := by simp [hm.not_ge]
    have hj : ∀ j : Fin d, EuclideanSpace.single j (1 : ℝ) ∉
        (fun z ↦ ⟪EuclideanSpace.single i (1 : ℝ), z⟫) ⁻¹' Set.Iic m := fun j ↦ by
      simp only [Set.mem_preimage, Set.mem_Iic, inner_single_one_left, PiLp.single_apply, not_le]
      split_ifs <;> linarith
    rw [Set.indicator_of_notMem h0, Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hj j) _]
    norm_num

private lemma quantile_overviewDist_proj_smul_ones {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / (10 * (d : ℝ))) {c : ℝ} (hc : 0 < c) :
    ((overviewDist d γ).map fun z ↦ ⟪c • onesVec d, z⟫).quantile (1 / 2) = c := by
  obtain ⟨hγ_lt, _, hlow⟩ := overviewDist_gamma_bounds hd hγ0 hγ1
  have _ : IsProbabilityMeasure (overviewDist d γ) := isProbabilityMeasure_overviewDist hγ0 hγ_lt
  have h0_nn : 0 ≤ 1 / ((d : ℝ) + 1) - γ / (d : ℝ) := overviewWeight0_nonneg hγ_lt
  have hf : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪c • onesVec d, z⟫) :=
    (continuous_const.inner continuous_id).measurable
  have _ : IsProbabilityMeasure ((overviewDist d γ).map fun z ↦ ⟪c • onesVec d, z⟫) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr ‹_›
  have hinn : ∀ j : Fin d, ⟪c • onesVec d, EuclideanSpace.single j (1 : ℝ)⟫ = c := fun j ↦ by
    rw [real_inner_smul_left, real_inner_comm, inner_onesVec]; simp [PiLp.single_apply]
  refine quantile_half_eq_of_lt ?_ fun m hm ↦ ?_
  · rw [map_measureReal_apply hf measurableSet_Iic,
      overviewDist_real_apply hγ0 hγ_lt (measurableSet_Iic.preimage hf)]
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈
        (fun z ↦ ⟪c • onesVec d, z⟫) ⁻¹' Set.Iic c := by simp [hc.le]
    have hj : ∀ j : Fin d, EuclideanSpace.single j (1 : ℝ) ∈
        (fun z ↦ ⟪c • onesVec d, z⟫) ⁻¹' Set.Iic c := fun j ↦ by simp [hinn j]
    simp only [Set.indicator_of_mem h0, Set.indicator_of_mem (hj _), overviewWeight_sum_eq_one γ]
    norm_num
  · rw [map_measureReal_apply hf measurableSet_Iic,
      overviewDist_real_apply hγ0 hγ_lt (measurableSet_Iic.preimage hf)]
    have hj : ∀ j : Fin d, EuclideanSpace.single j (1 : ℝ) ∉
        (fun z ↦ ⟪c • onesVec d, z⟫) ⁻¹' Set.Iic m := fun j ↦ by
      simp [Set.mem_preimage, Set.mem_Iic, hinn j, hm.not_ge]
    have h0_ind : ((fun z ↦ ⟪c • onesVec d, z⟫) ⁻¹' Set.Iic m).indicator
        (fun _ ↦ 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) 0 ≤ 1 / ((d : ℝ) + 1) - γ / (d : ℝ) := by
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ (fun z ↦ ⟪c • onesVec d, z⟫) ⁻¹' Set.Iic m
      · rw [Set.indicator_of_mem h0]
      · rw [Set.indicator_of_notMem h0]; exact h0_nn
    rw [Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hj j) _, add_zero]
    linarith

/-- One-dimensional median (quantile at `1 / 2`) of `overviewDist d γ` projected onto the
all-ones vector `1` equals `1` (`content/proof_overview.tex:105-110`). -/
theorem quantile_overviewDist_proj_ones {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / (10 * (d : ℝ))) :
    ((overviewDist d γ).map fun z ↦
      ⟪WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)), z⟫).quantile (1 / 2) = 1 := by
  simpa [onesVec] using quantile_overviewDist_proj_smul_ones hd hγ0 hγ1 (c := 1) one_pos

/-- One-dimensional MAD of `overviewDist d γ` projected onto basis vector `e_i` equals `0`
(`content/proof_overview.tex:112`). -/
theorem distMad_overviewDist_proj_basis_eq_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / (10 * (d : ℝ))) (i : Fin d) :
    distMad ((overviewDist d γ).map fun z ↦ ⟪EuclideanSpace.single i (1 : ℝ), z⟫) = 0 := by
  refine distMad_overviewDist_proj_eq_zero hd hγ0 hγ1
    (quantile_overviewDist_proj_basis hd hγ0 hγ1 i) ?_
  have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin d) |
      ⟪EuclideanSpace.single i (1 : ℝ), z⟫ = 0} :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  refine overviewDist_proj_basis_mass_zero hd hγ0 hγ1 i hs (by simp) fun j hj ↦ ?_
  simp [inner_single_one_left, hj]

private lemma distMad_overviewDist_proj_smul_ones_eq_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / (10 * (d : ℝ))) {c : ℝ} (hc : 0 < c) :
    distMad ((overviewDist d γ).map fun z ↦ ⟪c • onesVec d, z⟫) = 0 := by
  refine distMad_overviewDist_proj_eq_zero hd hγ0 hγ1
    (quantile_overviewDist_proj_smul_ones hd hγ0 hγ1 hc) ?_
  obtain ⟨hγ_lt, _, hlow⟩ := overviewDist_gamma_bounds hd hγ0 hγ1
  have h0_nn : 0 ≤ 1 / ((d : ℝ) + 1) - γ / (d : ℝ) := overviewWeight0_nonneg hγ_lt
  have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | ⟪c • onesVec d, z⟫ = c} :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  rw [overviewDist_real_apply hγ0 hγ_lt hs]
  have hj : ∀ j : Fin d, EuclideanSpace.single j (1 : ℝ) ∈
      {z : EuclideanSpace ℝ (Fin d) | ⟪c • onesVec d, z⟫ = c} := fun j ↦ by
    rw [Set.mem_ofPred_eq, real_inner_smul_left, real_inner_comm, inner_onesVec]
    simp [PiLp.single_apply]
  have h0_ge : 0 ≤ ({z : EuclideanSpace ℝ (Fin d) | ⟪c • onesVec d, z⟫ = c}).indicator
      (fun _ ↦ 1 / ((d : ℝ) + 1) - γ / (d : ℝ)) 0 := Set.indicator_nonneg (fun _ _ ↦ h0_nn) _
  simp only [Set.indicator_of_mem (hj _)]
  have hsum_all := overviewWeight_sum_eq_one (d := d) γ
  linarith

/-- One-dimensional MAD of `overviewDist d γ` projected onto the all-ones vector `1` equals `0`
(`content/proof_overview.tex:112`). -/
theorem distMad_overviewDist_proj_ones_eq_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / (10 * (d : ℝ))) :
    distMad ((overviewDist d γ).map fun z ↦ ⟪WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)), z⟫) =
      0 := by
  simpa [onesVec] using distMad_overviewDist_proj_smul_ones_eq_zero hd hγ0 hγ1 (c := 1) one_pos

/-- **Distributional Stahel–Donoho failure (`content/proof_overview.tex:104-114`)**: for `d ≥ 2`
and `0 ≤ γ ≤ 1 / (10 * d)`, every point `x : ℝ^d` has infinite Stahel–Donoho outlyingness under
`overviewDist d γ`. -/
theorem distSDOutlyingness_overviewDist_eq_top {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / (10 * (d : ℝ))) (x : EuclideanSpace ℝ (Fin d)) :
    distSDOutlyingness (overviewDist d γ) x = ⊤ := by
  rw [eq_top_iff, distSDOutlyingness_def]
  by_cases hx : ∃ i : Fin d, x i ≠ 0
  · obtain ⟨i, hxi⟩ := hx
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simp
    let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨EuclideanSpace.single i (1 : ℝ), hmem⟩
    refine le_trans ?_ (le_iSup (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      distSDOutlyingness1D ((overviewDist d γ).map fun z ↦ ⟪(w : EuclideanSpace ℝ (Fin d)), z⟫)
        ⟪(w : EuclideanSpace ℝ (Fin d)), x⟫) v)
    change ⊤ ≤ distSDOutlyingness1D ((overviewDist d γ).map fun z ↦
        ⟪EuclideanSpace.single i (1 : ℝ), z⟫) ⟪EuclideanSpace.single i (1 : ℝ), x⟫
    rw [distSDOutlyingness1D_def, quantile_overviewDist_proj_basis hd hγ0 hγ1 i,
      distMad_overviewDist_proj_basis_eq_zero hd hγ0 hγ1 i, ENNReal.ofReal_zero,
      inner_single_one_left, sub_zero]
    exact (ENNReal.div_zero (by simpa [ENNReal.ofReal_eq_zero] using abs_pos.mpr hxi)).ge
  · push Not at hx
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    let c : ℝ := (Real.sqrt (d : ℝ))⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hd_pos)
    have hnorm_ones : ‖onesVec d‖ = Real.sqrt (d : ℝ) := by
      rw [EuclideanSpace.norm_eq]; simp [onesVec]
    have hmem : c • onesVec d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hc.le, hnorm_ones]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hd_pos).ne'
    let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨c • onesVec d, hmem⟩
    refine le_trans ?_ (le_iSup (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      distSDOutlyingness1D ((overviewDist d γ).map fun z ↦ ⟪(w : EuclideanSpace ℝ (Fin d)), z⟫)
        ⟪(w : EuclideanSpace ℝ (Fin d)), x⟫) v)
    change ⊤ ≤ distSDOutlyingness1D ((overviewDist d γ).map fun z ↦ ⟪c • onesVec d, z⟫)
      ⟪c • onesVec d, x⟫
    rw [distSDOutlyingness1D_def, quantile_overviewDist_proj_smul_ones hd hγ0 hγ1 hc,
      distMad_overviewDist_proj_smul_ones_eq_zero hd hγ0 hγ1 hc, ENNReal.ofReal_zero]
    have hinner_x : ⟪c • onesVec d, x⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_comm, inner_onesVec]; simp [hx]
    rw [hinner_x, zero_sub, abs_neg, abs_of_pos hc]
    exact (ENNReal.div_zero (by simpa [ENNReal.ofReal_eq_zero] using hc)).ge

end StahelDonohoFailure

end Papers.arxiv_2310_10758
