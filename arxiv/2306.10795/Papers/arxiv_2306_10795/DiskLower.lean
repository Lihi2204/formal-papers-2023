module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhajit Ghosh, "On the number of
   components of random polynomial lemniscates", arXiv:2306.10795,
   https://arxiv.org/abs/2306.10795, DOI: https://doi.org/10.1214/24-ejp1147. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10795.DerivativeBounds
public import Papers.arxiv_2306_10795.RootCriteria
public import TauCeti.Probability.Distributions.CircularLaw

import Papers.arxiv_2306_10795.Moments
import Papers.arxiv_2306_10795.Potentials

/-!
# Disk Expectation Lower Bound and Upper-Bound First-Derivative Estimate

Formalization of the disk expectation lower bound `C₁ * √n ≤ 𝔼[C(\Lambda_n)]` (lower bound of
Theorem 1.1, `main.tex`, lines 465–546) and Lemma 3.1 (`\label{derivative U bound}`, `main.tex`,
lines 599–629) for i.i.d. uniform roots on the open unit disk `Metric.ball (0 : ℂ) 1`.

## Main declarations

- **Disk lower-bound annulus & measure estimate**:
  - `Papers.arxiv_2306_10795.diskLowerAnnulus`
  - `Papers.arxiv_2306_10795.diskLowerAnnulus_def`
  - `Papers.arxiv_2306_10795.mem_diskLowerAnnulus_iff`
  - `Papers.arxiv_2306_10795.measurableSet_diskLowerAnnulus`
  - `Papers.arxiv_2306_10795.diskLowerAnnulus_subset_ball`
  - `Papers.arxiv_2306_10795.inv_sqrt_le_circularLaw_real_diskLowerAnnulus`
- **Theorem 1.1 (Lower bound)**:
  - `Papers.arxiv_2306_10795.disk_expectation_lower_bound`
- **Lemma 3.1**:
  - `Papers.arxiv_2306_10795.diskUpperAnnulus`
  - `Papers.arxiv_2306_10795.diskUpperAnnulus_def`
  - `Papers.arxiv_2306_10795.mem_diskUpperAnnulus_iff`
  - `Papers.arxiv_2306_10795.measurableSet_diskUpperAnnulus`
  - `Papers.arxiv_2306_10795.diskUpperAnnulus_subset_ball`
  - `Papers.arxiv_2306_10795.circularLaw_real_diskUpperAnnulus`
  - `Papers.arxiv_2306_10795.sub_div_sqrt_le_circularLaw_real_diskUpperAnnulus`
  - `Papers.arxiv_2306_10795.cond_real_norm_derivative_le_exp_neg_half_sqrt`
  - `Papers.arxiv_2306_10795.cond_real_norm_derivative_le_exp_neg_half_sqrt_of_one_le`

## Source correspondence

- `main.tex`, lines 498–502 — `Papers.arxiv_2306_10795.diskLowerAnnulus`,
  `Papers.arxiv_2306_10795.inv_sqrt_le_circularLaw_real_diskLowerAnnulus`.
- Theorem 1.1 lower bound (`main.tex`, lines 465–546) —
  `Papers.arxiv_2306_10795.disk_expectation_lower_bound`.
- Lemma 3.1 (`\label{derivative U bound}`, `main.tex`, lines 599–629) —
  `Papers.arxiv_2306_10795.diskUpperAnnulus`,
  `Papers.arxiv_2306_10795.circularLaw_real_diskUpperAnnulus`,
  `Papers.arxiv_2306_10795.sub_div_sqrt_le_circularLaw_real_diskUpperAnnulus`,
  `Papers.arxiv_2306_10795.cond_real_norm_derivative_le_exp_neg_half_sqrt`,
  `Papers.arxiv_2306_10795.cond_real_norm_derivative_le_exp_neg_half_sqrt_of_one_le`.

## Formalization Notes

- In `main.tex`, line 526 (`G_k^c`), the source compares against `P_n'(X_1)` without intersecting
  with `G_1`, which ensures `|P_n'(X_1)| ≥ exp √n > 0` before dividing by `|P_n'(X_1)|` (implicit
  in `main.tex`, line 535).
- In `main.tex`, line 599, the annulus `\mathbb{D}_n` is empty for
  all `1 ≤ n ≤ 118` since `3 / n^{1/4} ≥ 1 - 1 / √n`; it is nonempty with positive `circularLaw`
  measure for all `n ≥ 119` (and explicitly bounded from below by `1 - 11 / √n ≥ 5 / 16 > 0` for
  all `n ≥ 256`).
-/

public section

open Complex Filter MeasureTheory Metric Polynomial ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2306_10795

noncomputable section

/-! ### 1. General probability and circular-law helpers -/

private lemma cond_real_apply_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s t : Set Ω} (hs : NullMeasurableSet s P) :
    (P[|s]).real t = P.real (s ∩ t) / P.real s := by
  rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply, Measure.real,
    Measure.restrict_apply₀' hs, Set.inter_comm t s, ENNReal.toReal_inv, ← Measure.real,
    ← Measure.real, inv_mul_eq_div]

private lemma measureReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} (hs : ∀ᵐ ω ∂P, ω ∈ s) :
    P.real s = 1 := by
  have hcomp : P sᶜ = 0 := ae_iff.mp hs
  have hge : 1 ≤ P s := by
    have hu : P Set.univ ≤ P s + P sᶜ :=
      (le_of_eq (by rw [Set.union_compl_self])).trans (measure_union_le s sᶜ)
    rwa [hcomp, add_zero, measure_univ] at hu
  rw [Measure.real, le_antisymm prob_le_one hge, ENNReal.toReal_one]

private lemma circularLaw_real_singleton_eq_zero (z : ℂ) :
    TauCeti.Probability.circularLaw.real {z} = 0 := by
  have hcb0 : ({z} : Set ℂ) = Metric.closedBall z 0 := by ext; simp
  have hle := circularLaw_real_closedBall_le z le_rfl
  rw [← hcb0, zero_pow two_ne_zero] at hle
  exact le_antisymm hle measureReal_nonneg

private lemma cond_real_inter_ge_sub_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Set Ω}
    (G₁ G₂ : Set Ω) {ι : Type*} (s : Finset ι) (F : ι → Set Ω)
    (h_sub : G₁ ∩ (G₂ ∩ ⋂ i ∈ s, F i)ᶜ ⊆ G₂ᶜ ∪ ⋃ i ∈ s, (G₁ ∩ (F i)ᶜ)) :
    (P[|A]).real G₁ - (P[|A]).real G₂ᶜ - ∑ i ∈ s, (P[|A]).real (G₁ ∩ (F i)ᶜ) ≤
      (P[|A]).real (G₁ ∩ G₂ ∩ ⋂ i ∈ s, F i) := by
  let Q := P[|A]
  have hle_diff : Q.real G₁ ≤
      Q.real (G₁ ∩ (G₂ ∩ ⋂ i ∈ s, F i)) + Q.real (G₁ ∩ (G₂ ∩ ⋂ i ∈ s, F i)ᶜ) := by
    have hunion : G₁ ⊆ (G₁ ∩ (G₂ ∩ ⋂ i ∈ s, F i)) ∪ (G₁ ∩ (G₂ ∩ ⋂ i ∈ s, F i)ᶜ) := by
      intro ω hω
      by_cases hmem : ω ∈ G₂ ∩ ⋂ i ∈ s, F i
      · exact Or.inl ⟨hω, hmem⟩
      · exact Or.inr ⟨hω, hmem⟩
    exact (measureReal_mono hunion).trans (measureReal_union_le _ _)
  have hbad_le : Q.real (G₁ ∩ (G₂ ∩ ⋂ i ∈ s, F i)ᶜ) ≤
      Q.real G₂ᶜ + ∑ i ∈ s, Q.real (G₁ ∩ (F i)ᶜ) := by
    have h1 := measureReal_mono (μ := Q) h_sub
    have h2 := measureReal_union_le (μ := Q) G₂ᶜ (⋃ i ∈ s, (G₁ ∩ (F i)ᶜ))
    have h3 : Q.real (⋃ i ∈ s, (G₁ ∩ (F i)ᶜ)) ≤ ∑ i ∈ s, Q.real (G₁ ∩ (F i)ᶜ) :=
      measureReal_biUnion_finset_le s (fun i ↦ G₁ ∩ (F i)ᶜ)
    linarith
  have heq : G₁ ∩ (G₂ ∩ ⋂ i ∈ s, F i) = G₁ ∩ G₂ ∩ ⋂ i ∈ s, F i := by
    ext ω; simp [and_assoc]
  rw [← heq]
  linarith

/-! ### 2. Disk lower-bound annulus and measure estimate -/

/-- Boundary annulus `{z : ℂ | 1 - 1 / √n < ‖z‖ ∧ ‖z‖ < 1}` near the unit circle inside the open
unit disk. -/
def diskLowerAnnulus (n : ℕ) : Set ℂ :=
  {z : ℂ | 1 - 1 / √(n : ℝ) < ‖z‖ ∧ ‖z‖ < 1}

/-- Definitional unfolding of `diskLowerAnnulus`. -/
theorem diskLowerAnnulus_def (n : ℕ) :
    diskLowerAnnulus n = {z : ℂ | 1 - 1 / √(n : ℝ) < ‖z‖ ∧ ‖z‖ < 1} := by
  rfl

/-- Membership characterization for `diskLowerAnnulus`. -/
@[simp, grind =]
theorem mem_diskLowerAnnulus_iff (n : ℕ) (z : ℂ) :
    z ∈ diskLowerAnnulus n ↔ 1 - 1 / √(n : ℝ) < ‖z‖ ∧ ‖z‖ < 1 := by
  rfl

/-- `diskLowerAnnulus n` is Borel measurable for every `n : ℕ`. -/
theorem measurableSet_diskLowerAnnulus (n : ℕ) : MeasurableSet (diskLowerAnnulus n) := by
  rw [diskLowerAnnulus_def]
  exact ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet

/-- `diskLowerAnnulus n` is contained in the open unit disk `Metric.ball 0 1`. -/
theorem diskLowerAnnulus_subset_ball (n : ℕ) :
    diskLowerAnnulus n ⊆ Metric.ball (0 : ℂ) 1 := by
  intro z hz
  rw [mem_diskLowerAnnulus_iff] at hz
  rw [Metric.mem_ball, dist_zero_right]
  exact hz.2

/-- Circular-law lower bound on `diskLowerAnnulus n`: for every `1 ≤ n`,
`1 / √n ≤ circularLaw.real (diskLowerAnnulus n)`. -/
theorem inv_sqrt_le_circularLaw_real_diskLowerAnnulus {n : ℕ} (hn : 1 ≤ n) :
    1 / √(n : ℝ) ≤ TauCeti.Probability.circularLaw.real (diskLowerAnnulus n) := by
  let r : ℝ := 1 - 1 / √(n : ℝ)
  have hsqrt1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    linarith [div_le_one_of_le₀ hsqrt1 (by positivity)]
  have hr1 : r < 1 := by
    dsimp only [r]
    have hpos : 0 < 1 / √(n : ℝ) := div_pos one_pos (by linarith)
    linarith
  have hdiff : diskLowerAnnulus n = Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) r := by
    ext z
    simp only [mem_diskLowerAnnulus_iff, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
      dist_zero_right, not_le, r]
    exact and_comm
  have hcb_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr1
  have hball1 : TauCeti.Probability.circularLaw.real (Metric.ball (0 : ℂ) 1) = 1 :=
    measureReal_eq_one_of_ae TauCeti.Probability.ae_mem_ball_circularLaw
  have hcb_le : TauCeti.Probability.circularLaw.real (Metric.closedBall (0 : ℂ) r) ≤ r ^ 2 :=
    circularLaw_real_closedBall_le (0 : ℂ) hr0
  rw [hdiff, measureReal_sdiff hcb_sub Metric.isClosed_closedBall.measurableSet, hball1]
  have h1r : 1 - r ^ 2 = 2 / √(n : ℝ) - (1 / √(n : ℝ)) ^ 2 := by
    dsimp only [r]; ring
  have hsq_le : (1 / √(n : ℝ)) ^ 2 ≤ 1 / √(n : ℝ) := by
    have hinv_le : 1 / √(n : ℝ) ≤ 1 := div_le_one_of_le₀ hsqrt1 (by positivity)
    have hinv_nn : 0 ≤ 1 / √(n : ℝ) := by positivity
    nlinarith
  linarith

/-! ### 3. Disk expectation lower bound -/

private lemma nat_choose_cast_le_pow {n k : ℕ} :
    (Nat.choose (n - 1) (k - 1) : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
  have h1 : Nat.choose (n - 1) (k - 1) ≤ (n - 1).descFactorial (k - 1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have h2 : (n - 1).descFactorial (k - 1) ≤ (n - 1) ^ (k - 1) :=
    Nat.descFactorial_le_pow _ _
  have h3 : (n - 1) ^ (k - 1) ≤ n ^ (k - 1) :=
    Nat.pow_le_pow_left (Nat.sub_le n 1) _
  exact_mod_cast h1.trans (h2.trans h3)

private lemma two_mul_pow_six_le_exp_sqrt {n : ℕ} (hn : 2 * Nat.factorial 14 ≤ n) :
    2 * (n : ℝ) ^ 6 ≤ Real.exp √(n : ℝ) := by
  have hpow := Real.pow_div_factorial_le_exp √(n : ℝ) (Real.sqrt_nonneg (n : ℝ)) 14
  have hsqrt14 : (√(n : ℝ)) ^ 14 = (n : ℝ) ^ 7 := by
    rw [show (14 : ℕ) = 2 * 7 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hsqrt14] at hpow
  have hfac : (0 : ℝ) < (Nat.factorial 14 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 14)
  have hn_cast : 2 * (Nat.factorial 14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : 2 * (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 7 / (Nat.factorial 14 : ℝ) := by
    rw [le_div_iff₀ hfac]
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6]
  exact hle.trans hpow

private lemma continuous_sum_finset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] {ι : Type*} (s : Finset ι)
    {f : ι → X → Y} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CommMonoid Y] [ContinuousMul Y] {ι : Type*} (s : Finset ι)
    {f : ι → X → Y} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def goodIsolatedAtZero (n : ℕ) (r : ℝ) (z : Fin n → ℂ) : Prop :=
  Real.exp √(n : ℝ) ≤
      ‖(monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).derivative.eval
        (if hn : 0 < n then z ⟨0, hn⟩ else 0)‖ ∧
    (∀ k ∈ Finset.Icc 2 n,
      ‖(Polynomial.hasseDeriv k
        (monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0))).eval
          (if hn : 0 < n then z ⟨0, hn⟩ else 0)‖ * r ^ (k - 1) ≤
        (1 / (2 * (n : ℝ) ^ 2)) *
          ‖(monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).derivative.eval
            (if hn : 0 < n then z ⟨0, hn⟩ else 0)‖) ∧
    ∀ j : Fin n, j.1 ≠ 0 → r < ‖(if hn : 0 < n then z ⟨0, hn⟩ else 0) - z j‖

private lemma measurableSet_goodIsolatedAtZero (n : ℕ) (r : ℝ) :
    MeasurableSet {z : Fin n → ℂ | goodIsolatedAtZero n r z} := by
  let poly : (Fin n → ℂ) → ℂ[X] :=
    fun z ↦ monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)
  let z₀ : (Fin n → ℂ) → ℂ := fun z ↦ if hn : 0 < n then z ⟨0, hn⟩ else 0
  have hz₀_cont : Continuous z₀ := by
    by_cases hn : 0 < n <;> simp only [z₀, hn, ↓reduceDIte]
    · exact continuous_apply _
    · exact continuous_const
  have hpoly_eval_cont : ∀ (k : ℕ),
      Continuous fun z : Fin n → ℂ ↦ ‖(Polynomial.hasseDeriv k (poly z)).eval (z₀ z)‖ := by
    intro k
    have heq : (fun z : Fin n → ℂ ↦ ‖(Polynomial.hasseDeriv k (poly z)).eval (z₀ z)‖) =
        fun z : Fin n → ℂ ↦
          ‖∑ t ∈ (Finset.range n).powersetCard k,
            ∏ j ∈ Finset.range n \ t, (z₀ z - (if hk : j < n then z ⟨j, hk⟩ else 0))‖ := by
      ext z
      dsimp only [poly]
      rw [monicFromRoots_def, hasseDeriv_prod_sub_C_eval]
    rw [heq]
    refine Continuous.norm (continuous_sum_finset _ fun t _ ↦ continuous_prod_finset _ fun j _ ↦ ?_)
    refine hz₀_cont.sub ?_
    by_cases hj : j < n <;> simp only [hj, ↓reduceDIte]
    · exact continuous_apply _
    · exact continuous_const
  have hderiv_cont : Continuous fun z : Fin n → ℂ ↦ ‖(poly z).derivative.eval (z₀ z)‖ := by
    simpa only [Polynomial.hasseDeriv_one'] using hpoly_eval_cont 1
  have h1 : MeasurableSet {z : Fin n → ℂ | Real.exp √(n : ℝ) ≤ ‖(poly z).derivative.eval (z₀ z)‖} :=
    (isClosed_Ici.preimage hderiv_cont).measurableSet
  have h2 : MeasurableSet {z : Fin n → ℂ | ∀ k ∈ Finset.Icc 2 n,
      ‖(Polynomial.hasseDeriv k (poly z)).eval (z₀ z)‖ * r ^ (k - 1) ≤
        (1 / (2 * (n : ℝ) ^ 2)) * ‖(poly z).derivative.eval (z₀ z)‖} := by
    rw [show {z : Fin n → ℂ | ∀ k ∈ Finset.Icc 2 n,
        ‖(Polynomial.hasseDeriv k (poly z)).eval (z₀ z)‖ * r ^ (k - 1) ≤
          (1 / (2 * (n : ℝ) ^ 2)) * ‖(poly z).derivative.eval (z₀ z)‖} =
        ⋂ k : ℕ, ⋂ (_ : k ∈ Finset.Icc 2 n), {z : Fin n → ℂ |
          ‖(Polynomial.hasseDeriv k (poly z)).eval (z₀ z)‖ * r ^ (k - 1) -
            (1 / (2 * (n : ℝ) ^ 2)) * ‖(poly z).derivative.eval (z₀ z)‖ ≤ 0} by
      ext z; simp]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (isClosed_Iic.preimage (((hpoly_eval_cont k).mul continuous_const).sub
      (continuous_const.mul hderiv_cont))).measurableSet
  have h3 : MeasurableSet {z : Fin n → ℂ | ∀ j : Fin n, j.1 ≠ 0 → r < ‖z₀ z - z j‖} := by
    rw [show {z : Fin n → ℂ | ∀ j : Fin n, j.1 ≠ 0 → r < ‖z₀ z - z j‖} =
        ⋂ j : Fin n, ⋂ (_ : j.1 ≠ 0), {z : Fin n → ℂ | r < ‖z₀ z - z j‖} by
      ext z; simp]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (isOpen_Ioi.preimage (hz₀_cont.sub (continuous_apply j)).norm).measurableSet
  have heq : {z : Fin n → ℂ | goodIsolatedAtZero n r z} =
      {z | Real.exp √(n : ℝ) ≤ ‖(poly z).derivative.eval (z₀ z)‖} ∩
        {z | ∀ k ∈ Finset.Icc 2 n,
          ‖(Polynomial.hasseDeriv k (poly z)).eval (z₀ z)‖ * r ^ (k - 1) ≤
            (1 / (2 * (n : ℝ) ^ 2)) * ‖(poly z).derivative.eval (z₀ z)‖} ∩
        {z | ∀ j : Fin n, j.1 ≠ 0 → r < ‖z₀ z - z j‖} := by
    ext z; simp [goodIsolatedAtZero, poly, z₀, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter h3

/-- Disk expectation lower bound: for i.i.d. uniform roots in the open unit disk
(`TauCeti.Probability.circularLaw`), there exist absolute constants `C₁ > 0` and `N₁ : ℕ` such that
for all `n ≥ N₁`, `C₁ * √n` bounds from below the expected number of connected components of
`(randomRootPoly X n ω).lemniscate 1`. -/
theorem disk_expectation_lower_bound :
    ∃ C₁ > 0, ∃ N₁ : ℕ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℂ}, iIndepFun X P →
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
        P.map (X 0) = TauCeti.Probability.circularLaw →
        ∀ n ≥ N₁, C₁ * √(n : ℝ) ≤
          ∫ ω, (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P := by
  obtain ⟨_, _, C₃, hC₃_pos, hC₃⟩ :=
    exists_bounds_integral_abs_log_norm_sub_rpow_circularLaw (p := 3) (by norm_num)
  obtain ⟨C_inv, hC_inv_pos, hC_inv⟩ :=
    exists_integral_norm_sub_neg_rpow_circularLaw_le (p := 1) zero_le_one (by norm_num)
  let v₀ : ℝ := (1 / 16 : ℝ) * Real.exp (-2)
  have hv₀_pos : 0 < v₀ := by positivity
  let Φ : ℝ := cdf (gaussianReal 0 1) (-(√2 * (1 + 1) / √v₀))
  have hΦ_pos : 0 < Φ := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hden_pos : 0 < Φ * (v₀ * √v₀) := mul_pos hΦ_pos (mul_pos hv₀_pos (Real.sqrt_pos.mpr hv₀_pos))
  obtain ⟨N_be, hN_be⟩ := exists_nat_ge ((48 * C₃ / (Φ * (v₀ * √v₀))) ^ 2 + 1)
  obtain ⟨N_inv, hN_inv⟩ := exists_nat_ge C_inv
  obtain ⟨N_tail, hN_tail⟩ := exists_nat_ge (12 / Φ)
  let N₁ : ℕ := max (max N_be N_inv) (max N_tail (2 * Nat.factorial 14))
  refine ⟨(1 / 4 : ℝ) * Φ, by positivity, N₁, ?_⟩
  intro Ω _ P _ X hind hident hmap0 n hn
  have hn_be : N_be ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_inv : N_inv ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_tail : N_tail ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_exp : 2 * Nat.factorial 14 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 2 * Nat.factorial 14) hn_exp
  have hn1 : 1 ≤ n := by omega
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by positivity
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  let A := diskLowerAnnulus n
  have hA_meas : MeasurableSet A := measurableSet_diskLowerAnnulus n
  have hA_sub : A ⊆ Metric.ball (0 : ℂ) 1 := diskLowerAnnulus_subset_ball n
  have hA_prob : 1 / √(n : ℝ) ≤ P.real {ω | X 0 ω ∈ A} := by
    have hpre : {ω | X 0 ω ∈ A} = X 0 ⁻¹' A := rfl
    rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable (hX_aem 0) hA_meas, hmap0,
      ← Measure.real]
    exact inv_sqrt_le_circularLaw_real_diskLowerAnnulus hn1
  have hA_pos : 0 < P.real {ω | X 0 ω ∈ A} :=
    lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr hn_pos_real)) hA_prob
  have hA_null : NullMeasurableSet {ω | X 0 ω ∈ A} P := (hX_aem 0).nullMeasurable hA_meas
  let r_n : ℝ := ((n : ℝ) ^ 6)⁻¹
  have hr_pos : 0 < r_n := by positivity
  have h2_le_exp : 2 ≤ Real.exp √(n : ℝ) * r_n := by
    have h1 : 2 * (n : ℝ) ^ 6 ≤ Real.exp √(n : ℝ) := two_mul_pow_six_le_exp_sqrt hn_exp
    rwa [← le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 6), div_eq_mul_inv] at h1
  let Q : Measure Ω := P[|{ω | X 0 ω ∈ A}]
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ProbabilityTheory.cond_isProbabilityMeasure ?_
    intro h0
    simp [Measure.real, h0] at hA_pos
  let G₁ : Set Ω := {ω | Real.exp √(n : ℝ) ≤ ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖}
  let G_k : ℕ → Set Ω := fun k ↦
    {ω | ‖(Polynomial.hasseDeriv k (randomRootPoly X n ω)).eval (X 0 ω)‖ * r_n ^ (k - 1) ≤
      (1 / (2 * (n : ℝ) ^ 2)) * ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖}
  let G_sep : Set Ω := {ω | ∀ j ∈ Finset.Ico 1 n, r_n < ‖X 0 ω - X j ω‖}
  have hG1_lb : (1 / 2 : ℝ) * Φ ≤ Q.real G₁ := by
    have hnoatom : ∀ z ∈ A, P.real {ω | X 0 ω = z} = 0 := fun z _ ↦ by
      have hpre : {ω | X 0 ω = z} = X 0 ⁻¹' {z} := rfl
      rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable (hX_aem 0)
        (measurableSet_singleton z), hmap0, ← Measure.real]
      exact circularLaw_real_singleton_eq_zero z
    have hmom3 : ∀ z ∈ A, Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ)) P ∧
        ∫ ω, |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ) ∂P ≤ C₃ := fun z hz ↦ by
      have hm : Measurable (fun x : ℂ ↦ |Real.log ‖z - x‖| ^ (3 : ℝ)) :=
        ((continuous_abs.measurable.comp (Real.measurable_log.comp (continuous_norm.comp
          (continuous_const.sub continuous_id)).measurable)).pow_const 3)
      have hint_P : Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ)) P := by
        refine (integrable_map_measure hm.aestronglyMeasurable (hX_aem 0)).mp ?_
        rw [hmap0]
        exact integrable_abs_log_norm_sub_rpow_circularLaw (p := 3) (by norm_num) z
      have hint_eq : ∫ ω, |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ) ∂P =
          ∫ x : ℂ, |Real.log ‖z - x‖| ^ (3 : ℝ) ∂TauCeti.Probability.circularLaw := by
        rw [← hmap0, integral_map (hX_aem 0) hm.aestronglyMeasurable]
      rw [hint_eq]
      exact ⟨hint_P, (hC₃ z (Metric.ball_subset_closedBall (hA_sub hz))).2⟩
    have hvar : ∀ z ∈ A, v₀ ≤ ∫ ω, (Real.log ‖z - X 0 ω‖ -
        ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P := fun z hz ↦ by
      have hm_log : Measurable (fun x : ℂ ↦ Real.log ‖z - x‖) :=
        Real.measurable_log.comp (continuous_norm.comp
          (continuous_const.sub continuous_id)).measurable
      have hmean_eq : ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P =
          ∫ x : ℂ, Real.log ‖z - x‖ ∂TauCeti.Probability.circularLaw := by
        rw [← hmap0, integral_map (hX_aem 0) hm_log.aestronglyMeasurable]
      have hm_sq : Measurable
          (fun x : ℂ ↦ (Real.log ‖z - x‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2) :=
        (hm_log.sub_const _).pow_const 2
      rw [show ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P =
          ∫ x : ℂ, (Real.log ‖z - x‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2
            ∂TauCeti.Probability.circularLaw from by
          rw [← hmap0, integral_map (hX_aem 0) hm_sq.aestronglyMeasurable], hmean_eq]
      exact circularLaw_variance_log_lower_bound (Metric.ball_subset_closedBall (hA_sub hz))
    have hmean : ∀ z ∈ A, -(1 : ℝ) / √(n : ℝ) ≤ ∫ ω, Real.log ‖z - X 0 ω‖ ∂P := fun z hz ↦ by
      have hm_log : Measurable (fun x : ℂ ↦ Real.log ‖z - x‖) :=
        Real.measurable_log.comp (continuous_norm.comp
          (continuous_const.sub continuous_id)).measurable
      rw [show ∫ ω, Real.log ‖z - X 0 ω‖ ∂P =
          ∫ x : ℂ, Real.log ‖z - x‖ ∂TauCeti.Probability.circularLaw from by
          rw [← hmap0, integral_map (hX_aem 0) hm_log.aestronglyMeasurable],
        integral_log_norm_sub_circularLaw_of_mem_closedBall
          (Metric.ball_subset_closedBall (hA_sub hz))]
      have hz_mem := (mem_diskLowerAnnulus_iff n z).mp hz
      have h1 : 1 - ‖z‖ ≤ 1 / √(n : ℝ) := by linarith [hz_mem.1]
      have h3 : 1 + ‖z‖ ≤ 2 := by linarith [hz_mem.2]
      have hprod : 1 - ‖z‖ ^ 2 ≤ 2 / √(n : ℝ) := by
        rw [show 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) by ring]
        calc (1 - ‖z‖) * (1 + ‖z‖) ≤ (1 / √(n : ℝ)) * 2 :=
              mul_le_mul h1 h3 (by positivity) (by positivity)
          _ = 2 / √(n : ℝ) := by ring
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos_real
      rw [le_div_iff₀ hsqrt_pos] at hprod
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ two_pos hsqrt_pos]
      linarith
    have hN_cond : 48 * C₃ ≤ Φ * (v₀ * √v₀ * √((n : ℝ) - 1)) := by
      have hn_ge : (48 * C₃ / (Φ * (v₀ * √v₀))) ^ 2 + 1 ≤ (n : ℝ) :=
        hN_be.trans (by exact_mod_cast hn_be)
      have hnn : 0 ≤ 48 * C₃ / (Φ * (v₀ * √v₀)) := div_nonneg (by positivity) hden_pos.le
      have hsqrt_le : 48 * C₃ / (Φ * (v₀ * √v₀)) ≤ √((n : ℝ) - 1) := by
        rw [← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt (by linarith)
      have h1 := (div_le_iff₀ hden_pos).mp hsqrt_le
      linarith
    exact cond_real_exp_sqrt_le_norm_derivative_ge hind hident hA_meas hA_pos hv₀_pos zero_le_one
      hnoatom hmom3 hvar hn2 hmean hN_cond
  have hinv_hyp : ∀ z ∈ A, Integrable (fun ω ↦ ‖z - X 0 ω‖⁻¹) P ∧
      ∫ ω, ‖z - X 0 ω‖⁻¹ ∂P ≤ C_inv := fun z _ ↦ by
    have hm : Measurable (fun x : ℂ ↦ ‖z - x‖⁻¹) :=
      (continuous_norm.comp (continuous_const.sub continuous_id)).measurable.inv
    have hrew : (fun x : ℂ ↦ ‖z - x‖⁻¹) = fun x : ℂ ↦ ‖z - x‖ ^ (-1 : ℝ) := by
      ext x; simp [Real.rpow_neg_one]
    have hint_c : Integrable (fun x : ℂ ↦ ‖z - x‖⁻¹) TauCeti.Probability.circularLaw := by
      rw [hrew]; exact (hC_inv z).1
    have hint_P : Integrable (fun ω ↦ ‖z - X 0 ω‖⁻¹) P := by
      refine (integrable_map_measure hm.aestronglyMeasurable (hX_aem 0)).mp ?_
      rwa [hmap0]
    have hint_eq : ∫ ω, ‖z - X 0 ω‖⁻¹ ∂P =
        ∫ x : ℂ, ‖z - x‖⁻¹ ∂TauCeti.Probability.circularLaw := by
      rw [← hmap0, integral_map (hX_aem 0) hm.aestronglyMeasurable]
    rw [hint_eq, hrew]
    exact ⟨hint_P, (hC_inv z).2⟩
  have hGk_ub : ∀ k ∈ Finset.Icc 2 n, Q.real (G₁ ∩ (G_k k)ᶜ) ≤ 2 / (n : ℝ) ^ 2 := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1 : 1 ≤ k := by omega
    have hmom_k := cond_real_norm_hasseDeriv_div_deriv_le hind hident hA_meas hC_inv_pos.le
      hinv_hyp hn1 hk1
    let Yk : Ω → ℝ := fun ω ↦
      ‖(Polynomial.hasseDeriv k (randomRootPoly X n ω)).eval (X 0 ω) /
        (randomRootPoly X n ω).derivative.eval (X 0 ω)‖ * r_n ^ (k - 1)
    have hYk_nn : 0 ≤ᵐ[Q] Yk := Filter.Eventually.of_forall fun ω ↦ by positivity
    have hYk_int : Integrable Yk Q := hmom_k.1.mul_const _
    have hsub_k : G₁ ∩ (G_k k)ᶜ ⊆ {ω | 1 / (2 * (n : ℝ) ^ 2) ≤ Yk ω} := by
      rintro ω ⟨hω1, hωk⟩
      simp only [Set.mem_ofPred_eq, G₁] at hω1
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, G_k, not_le] at hωk
      have hderiv_pos : 0 < ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ :=
        lt_of_lt_of_le (Real.exp_pos _) hω1
      simp only [Set.mem_ofPred_eq, Yk]
      rw [norm_div, div_mul_eq_mul_div, le_div_iff₀ hderiv_pos]
      exact hωk.le
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hYk_nn hYk_int (1 / (2 * (n : ℝ) ^ 2))
    have hYk_int_eq : ∫ ω, Yk ω ∂Q =
        (∫ ω, ‖(Polynomial.hasseDeriv k (randomRootPoly X n ω)).eval (X 0 ω) /
          (randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ∂Q) * r_n ^ (k - 1) :=
      integral_mul_const _ _
    have hprod_le : (1 / (2 * (n : ℝ) ^ 2)) * Q.real (G₁ ∩ (G_k k)ᶜ) ≤
        ((Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1)) * r_n ^ (k - 1) := by
      calc (1 / (2 * (n : ℝ) ^ 2)) * Q.real (G₁ ∩ (G_k k)ᶜ)
          ≤ (1 / (2 * (n : ℝ) ^ 2)) * Q.real {ω | 1 / (2 * (n : ℝ) ^ 2) ≤ Yk ω} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub_k) (by positivity)
        _ ≤ ∫ ω, Yk ω ∂Q := hmarkov
        _ ≤ ((Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1)) * r_n ^ (k - 1) := by
            rw [hYk_int_eq]
            exact mul_le_mul_of_nonneg_right hmom_k.2 (pow_nonneg hr_pos.le _)
    have hC_inv_le_n : C_inv ≤ (n : ℝ) := hN_inv.trans (by exact_mod_cast hn_inv)
    have hbase_le : C_inv * (n : ℝ) * r_n ≤ 1 / (n : ℝ) ^ 4 := by
      have hrew : C_inv * (n : ℝ) * r_n = (C_inv / (n : ℝ)) / (n : ℝ) ^ 4 := by
        dsimp only [r_n]
        field_simp [hn_pos_real.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right ((div_le_one hn_pos_real).mpr hC_inv_le_n) (by positivity)
    have hpow_le : (C_inv * (n : ℝ) * r_n) ^ (k - 1) ≤ 1 / (n : ℝ) ^ 4 := by
      have h1 : (C_inv * (n : ℝ) * r_n) ^ (k - 1) ≤ (1 / (n : ℝ) ^ 4) ^ (k - 1) :=
        pow_le_pow_left₀ (by positivity) hbase_le (k - 1)
      have hn4_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        exact one_le_pow₀ h1n
      have hinv4_le1 : 1 / (n : ℝ) ^ 4 ≤ 1 := div_le_one_of_le₀ hn4_ge1 (by positivity)
      have h2 : (1 / (n : ℝ) ^ 4) ^ (k - 1) ≤ (1 / (n : ℝ) ^ 4) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) hinv4_le1 (by omega : 1 ≤ k - 1)
      simpa only [pow_one] using h1.trans h2
    have hcomb : ((Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1)) * r_n ^ (k - 1) ≤
        1 / (n : ℝ) ^ 4 := by
      calc ((Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1)) * r_n ^ (k - 1)
          ≤ ((n : ℝ) ^ (k - 1) * C_inv ^ (k - 1)) * r_n ^ (k - 1) := by
            gcongr; exact nat_choose_cast_le_pow
        _ = (C_inv * (n : ℝ) * r_n) ^ (k - 1) := by
            rw [mul_pow, mul_pow]; ring
        _ ≤ 1 / (n : ℝ) ^ 4 := hpow_le
    have hmul_le : (1 / (2 * (n : ℝ) ^ 2)) * Q.real (G₁ ∩ (G_k k)ᶜ) ≤ 1 / (n : ℝ) ^ 4 :=
      hprod_le.trans hcomb
    calc Q.real (G₁ ∩ (G_k k)ᶜ)
        = (2 * (n : ℝ) ^ 2) * ((1 / (2 * (n : ℝ) ^ 2)) * Q.real (G₁ ∩ (G_k k)ᶜ)) := by
          field_simp [hn_pos_real.ne']
      _ ≤ (2 * (n : ℝ) ^ 2) * (1 / (n : ℝ) ^ 4) := by gcongr
      _ = 2 / (n : ℝ) ^ 2 := by field_simp [hn_pos_real.ne']
  have hsum_Gk_ub : ∑ k ∈ Finset.Icc 2 n, Q.real (G₁ ∩ (G_k k)ᶜ) ≤ 2 / (n : ℝ) := by
    calc ∑ k ∈ Finset.Icc 2 n, Q.real (G₁ ∩ (G_k k)ᶜ)
        ≤ ∑ _k ∈ Finset.Icc 2 n, (2 / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ hGk_ub k hk
      _ = ((Finset.Icc 2 n).card : ℝ) * (2 / (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 / (n : ℝ) ^ 2) := by
          gcongr
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : n + 1 - 2 ≤ n)
      _ = 2 / (n : ℝ) := by field_simp [hn_pos_real.ne']
  have hGsep_compl : Q.real G_sepᶜ ≤ 1 / (n : ℝ) := by
    have hball : ∀ z ∈ A, 1 - r_n ^ 2 ≤ P.real {ω | r_n < ‖z - X 0 ω‖} := fun z _ ↦ by
      have hset : {ω | r_n < ‖z - X 0 ω‖} = {ω | X 0 ω ∈ Metric.closedBall z r_n}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Metric.mem_closedBall, dist_comm,
          dist_eq_norm, not_le]
      have hcb_meas : MeasurableSet (Metric.closedBall z r_n) :=
        Metric.isClosed_closedBall.measurableSet
      have hle_cb : P.real {ω | X 0 ω ∈ Metric.closedBall z r_n} ≤ r_n ^ 2 := by
        have hpre : {ω | X 0 ω ∈ Metric.closedBall z r_n} = X 0 ⁻¹' Metric.closedBall z r_n := rfl
        rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable (hX_aem 0) hcb_meas, hmap0,
          ← Measure.real]
        exact circularLaw_real_closedBall_le z hr_pos.le
      have hcompl : P.real {ω | X 0 ω ∈ Metric.closedBall z r_n}ᶜ =
          1 - P.real {ω | X 0 ω ∈ Metric.closedBall z r_n} := by
        have hnull : NullMeasurableSet {ω | X 0 ω ∈ Metric.closedBall z r_n} P :=
          (hX_aem 0).nullMeasurable hcb_meas
        have hsum := congrArg ENNReal.toReal (measure_add_measure_compl₀ hnull)
        rw [measure_univ, ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
          ENNReal.toReal_one] at hsum
        rw [Measure.real, Measure.real]
        linarith
      rw [hset, hcompl]
      linarith
    have hr_sq_le : r_n ^ 2 ≤ 1 := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hn1)
      have hr1 : r_n ≤ 1 := by dsimp only [r_n]; exact inv_le_one_of_one_le₀ h1n
      nlinarith
    have hsep_lb : (1 - r_n ^ 2) ^ n ≤ Q.real G_sep :=
      cond_real_forall_lt_norm_sub_ge_pow hind hident hA_meas hA_pos (sq_nonneg r_n) hr_sq_le
        hball n
    have hbern : 1 - (n : ℝ) * r_n ^ 2 ≤ (1 - r_n ^ 2) ^ n := by
      simpa only [← sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (show -2 ≤ -(r_n ^ 2) by linarith) n
    have hnr2_le : (n : ℝ) * r_n ^ 2 ≤ 1 / (n : ℝ) := by
      have hrew : (n : ℝ) * r_n ^ 2 = 1 / (n : ℝ) ^ 11 := by
        dsimp only [r_n]; field_simp [hn_pos_real.ne']
      rw [hrew]
      exact one_div_le_one_div_of_le hn_pos_real
        (le_self_pow₀ (by exact_mod_cast hn1) (by norm_num))
    have hGsep_null_P : NullMeasurableSet G_sep P := by
      rw [show G_sep = ⋂ j : ℕ, ⋂ (_ : j ∈ Finset.Ico 1 n), {ω | r_n < ‖X 0 ω - X j ω‖} by
        ext ω; simp [G_sep]]
      refine NullMeasurableSet.iInter fun j ↦ NullMeasurableSet.iInter fun _ ↦ ?_
      exact ((hX_aem 0).sub (hX_aem j)).nullMeasurable
        (isOpen_Ioi.preimage continuous_norm).measurableSet
    have hGsep_null : NullMeasurableSet G_sep Q :=
      hGsep_null_P.mono_ac ProbabilityTheory.cond_absolutelyContinuous
    have hsum := congrArg ENNReal.toReal (measure_add_measure_compl₀ hGsep_null)
    rw [measure_univ, ENNReal.toReal_add (measure_ne_top Q _) (measure_ne_top Q _),
      ENNReal.toReal_one, ← Measure.real, ← Measure.real] at hsum
    linarith
  let G_all : Set Ω := G₁ ∩ G_sep ∩ ⋂ k ∈ Finset.Icc 2 n, G_k k
  have hGall_lb : (1 / 4 : ℝ) * Φ ≤ Q.real G_all := by
    have hsub_bad : G₁ ∩ (G_sep ∩ ⋂ k ∈ Finset.Icc 2 n, G_k k)ᶜ ⊆
        G_sepᶜ ∪ ⋃ k ∈ Finset.Icc 2 n, (G₁ ∩ (G_k k)ᶜ) := by
      rintro ω ⟨hω1, hωnot⟩
      by_cases hωs : ω ∈ G_sep
      · refine Or.inr ?_
        have hnot_inter : ω ∉ ⋂ k ∈ Finset.Icc 2 n, G_k k := fun hi ↦ hωnot ⟨hωs, hi⟩
        rw [Set.mem_iInter₂] at hnot_inter
        push Not at hnot_inter
        obtain ⟨k, hk, hωk⟩ := hnot_inter
        exact Set.mem_biUnion hk ⟨hω1, hωk⟩
      · exact Or.inl hωs
    have hinter := cond_real_inter_ge_sub_sum (P := P) (A := {ω | X 0 ω ∈ A})
      G₁ G_sep (Finset.Icc 2 n) G_k hsub_bad
    have htail_le : 3 / (n : ℝ) ≤ (1 / 4 : ℝ) * Φ := by
      have h12 : 12 / Φ ≤ (n : ℝ) := hN_tail.trans (by exact_mod_cast hn_tail)
      have h12' : (12 : ℝ) ≤ Φ * (n : ℝ) := by
        have := (div_le_iff₀ hΦ_pos).mp h12
        linarith
      rw [div_le_iff₀ hn_pos_real]
      linarith
    have h12_add : 1 / (n : ℝ) + 2 / (n : ℝ) = 3 / (n : ℝ) := by ring
    change (1 / 4 : ℝ) * Φ ≤ Q.real (G₁ ∩ G_sep ∩ ⋂ k ∈ Finset.Icc 2 n, G_k k)
    dsimp only [Q] at hG1_lb hGsep_compl hsum_Gk_ub ⊢
    linarith
  have hn0 : 0 < n := by omega
  let S_coord : Set (Fin n → ℂ) := {z | goodIsolatedAtZero n r_n z}
  have hS_meas : MeasurableSet S_coord := measurableSet_goodIsolatedAtZero n r_n
  let E : ℕ → Set Ω := fun i ↦
    if hi : i < n then
      {ω | (fun k : Fin n ↦ X (Equiv.swap ⟨0, hn0⟩ ⟨i, hi⟩ k).1 ω) ∈ S_coord}
    else ∅
  have hE_meas : ∀ i < n, NullMeasurableSet (E i) P := fun i hi ↦ by
    simp only [E, hi, ↓reduceDIte]
    have haem : AEMeasurable
        (fun ω (k : Fin n) ↦ X (Equiv.swap ⟨0, hn0⟩ ⟨i, hi⟩ k).1 ω) P :=
      aemeasurable_pi_iff.mpr fun k ↦ hX_aem _
    exact haem.nullMeasurable hS_meas
  have hE_eq : ∀ i < n, P.real (E i) = P.real (E 0) := fun i hi ↦ by
    simp only [E, hi, hn0, ↓reduceDIte]
    rw [measureReal_pi_comp_perm_eq hind (fun j _ ↦ hident j) (Equiv.swap ⟨0, hn0⟩ ⟨i, hi⟩)
      hS_meas]
    simp [Equiv.swap_self]
  have hE0_lb : ((1 / 4 : ℝ) * Φ) * (1 / √(n : ℝ)) ≤ P.real (E 0) := by
    have hGall_sub : {ω | X 0 ω ∈ A} ∩ G_all ⊆ E 0 := by
      rintro ω ⟨_, ⟨hω1, hωs⟩, hωk⟩
      simp only [E, hn0, ↓reduceDIte, Equiv.swap_self, Equiv.refl_apply, Set.mem_ofPred_eq,
        S_coord, goodIsolatedAtZero]
      have hpoly_eq : monicFromRoots n (fun k ↦ if hk : k < n then X k ω else 0) =
          randomRootPoly X n ω := by
        rw [randomRootPoly_def]
        exact monicFromRoots_eq_monicFromRoots_of_lt fun k hk ↦ by simp [hk]
      rw [hpoly_eq]
      refine ⟨hω1, fun k hk ↦ ?_, fun j hj ↦ ?_⟩
      · exact Set.mem_iInter₂.mp hωk k hk
      · exact hωs j.1 (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj, j.2⟩)
    have hcond_eq : Q.real G_all = P.real ({ω | X 0 ω ∈ A} ∩ G_all) / P.real {ω | X 0 ω ∈ A} :=
      cond_real_apply_of_nullMeasurable hA_null
    have hprod_lb : ((1 / 4 : ℝ) * Φ) * (1 / √(n : ℝ)) ≤ P.real ({ω | X 0 ω ∈ A} ∩ G_all) := by
      calc ((1 / 4 : ℝ) * Φ) * (1 / √(n : ℝ))
          ≤ Q.real G_all * P.real {ω | X 0 ω ∈ A} :=
            mul_le_mul hGall_lb hA_prob (by positivity) measureReal_nonneg
        _ = P.real ({ω | X 0 ω ∈ A} ∩ G_all) := by
            rw [hcond_eq, div_mul_cancel₀ _ hA_pos.ne']
    exact hprod_lb.trans (measureReal_mono hGall_sub)
  have hE_le : ∀ ω, (@Finset.filter _ (fun i ↦ ω ∈ E i) (Classical.decPred _)
      (Finset.range n)).card ≤
        Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) := by
    classical
    intro ω
    have hsub_iso : (Finset.range n).filter (fun i ↦ ω ∈ E i) ⊆
        (Finset.range n).filter (IsIsolatedRootAt n (fun j ↦ X j ω)) := by
      intro i hi_f
      obtain ⟨hi_r, hωi⟩ := Finset.mem_filter.mp hi_f
      have hi : i < n := Finset.mem_range.mp hi_r
      refine Finset.mem_filter.mpr ⟨hi_r, ?_⟩
      simp only [E, hi, ↓reduceDIte, Set.mem_ofPred_eq, S_coord, goodIsolatedAtZero] at hωi
      let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn0⟩ ⟨i, hi⟩
      let z' : ℕ → ℂ := fun k ↦ if hk : k < n then X (σ ⟨k, hk⟩).1 ω else 0
      have hz'0 : z' 0 = X i ω := by
        simp [z', hn0, σ]
      have hpoly_perm : monicFromRoots n z' = monicFromRoots n (fun j ↦ X j ω) := by
        rw [monicFromRoots_def, monicFromRoots_def, ← Fin.prod_univ_eq_prod_range,
          ← Fin.prod_univ_eq_prod_range]
        have hl : (∏ k : Fin n, (Polynomial.X - Polynomial.C (z' k.1))) =
            ∏ k : Fin n, (Polynomial.X - Polynomial.C (X (σ k).1 ω)) :=
          Finset.prod_congr rfl fun k _ ↦ by simp [z', k.2]
        exact hl.trans (Equiv.prod_comp σ fun k : Fin n ↦ Polynomial.X - Polynomial.C (X k.1 ω))
      have h1 : Real.exp √(n : ℝ) ≤ ‖(monicFromRoots n z').derivative.eval (z' 0)‖ := by
        simpa only [z', hn0, ↓reduceDIte, σ] using hωi.1
      have hderiv : 2 ≤ ‖(monicFromRoots n z').derivative.eval (z' 0)‖ * r_n :=
        h2_le_exp.trans (mul_le_mul_of_nonneg_right h1 hr_pos.le)
      have hk_bd : ∀ k ∈ Finset.Icc 2 n,
          ‖(Polynomial.hasseDeriv k (monicFromRoots n z')).eval (z' 0)‖ * r_n ^ (k - 1) ≤
            (1 / (2 * (n : ℝ) ^ 2)) * ‖(monicFromRoots n z').derivative.eval (z' 0)‖ := by
        intro k hk
        simpa only [z', hn0, ↓reduceDIte, σ] using hωi.2.1 k hk
      have hsep_z' : ∀ j ∈ Finset.Ico 1 n, r_n < ‖z' 0 - z' j‖ := by
        intro j hj
        obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
        have h := hωi.2.2 ⟨j, hjn⟩ (by dsimp; omega)
        simpa only [z', hn0, hjn, ↓reduceDIte, σ] using h
      obtain ⟨c, r, hr, hball0, hsep0, hsph0⟩ :=
        isIsolatedRootAt_zero_of_taylor_div_sq hr_pos hderiv hk_bd hsep_z'
      refine ⟨c, r, hr, by dsimp; rwa [← hz'0], ?_, fun ζ hζ ↦ hpoly_perm ▸ hsph0 ζ hζ⟩
      intro j hj hji
      have hjn : j < n := Finset.mem_range.mp hj
      let m : Fin n := σ.symm ⟨j, hjn⟩
      have hm0 : m.1 ≠ 0 := by
        intro hm_eq
        have hm_fin : m = ⟨0, hn0⟩ := Fin.ext hm_eq
        have hσm : σ m = ⟨j, hjn⟩ := σ.apply_symm_apply ⟨j, hjn⟩
        rw [hm_fin, Equiv.swap_apply_left] at hσm
        exact hji (congrArg Fin.val hσm).symm
      have hzm : z' m.1 = X j ω := by
        have hσm : σ m = ⟨j, hjn⟩ := σ.apply_symm_apply ⟨j, hjn⟩
        simp [z', m.2, hσm]
      dsimp
      rw [← hzm]
      exact hsep0 m.1 (Finset.mem_range.mpr m.2) hm0
    have hcard_le := Finset.card_le_card hsub_iso
    rw [randomRootPoly_def]
    exact hcard_le.trans (card_filter_isIsolatedRootAt_le n (fun j ↦ X j ω))
  have hexp_lb := mul_measureReal_le_integral_natCard_connectedComponents
    (fun j _ ↦ hX_aem j) hE_meas hE_eq hE_le
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos_real
  calc (1 / 4 : ℝ) * Φ * √(n : ℝ)
      = (n : ℝ) * (((1 / 4 : ℝ) * Φ) * (1 / √(n : ℝ))) := by
        have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos_real.le
        field_simp [hsqrt_pos.ne']
        linarith
    _ ≤ (n : ℝ) * P.real (E 0) := mul_le_mul_of_nonneg_left hE0_lb hn_pos_real.le
    _ ≤ ∫ ω, (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P :=
        hexp_lb

/-! ### 4. Upper-bound annulus and conditional first-derivative upper bound -/

private lemma circularLaw_real_ball_eq_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    TauCeti.Probability.circularLaw.real (Metric.ball (0 : ℂ) r) = r ^ 2 := by
  have hsub : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1
  rw [TauCeti.Probability.circularLaw_eq_smul_restrict, measureReal_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_eq_left.mpr hsub,
    Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul (sq_nonneg r),
    ENNReal.toReal_ofReal (by positivity)]
  field_simp [Real.pi_pos.ne']

private lemma circularLaw_real_closedBall_eq_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TauCeti.Probability.circularLaw.real (Metric.closedBall (0 : ℂ) r) = r ^ 2 := by
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr1
  rw [TauCeti.Probability.circularLaw_eq_smul_restrict, measureReal_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, Set.inter_eq_left.mpr hsub,
    Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul (sq_nonneg r),
    ENNReal.toReal_ofReal (by positivity)]
  field_simp [Real.pi_pos.ne']

/-- Interior annulus `{z : ℂ | 3 / n ^ (1 / 4) < ‖z‖ ∧ ‖z‖ ≤ 1 - 1 / √n}` used in the upper-bound
analysis on the open unit disk. -/
def diskUpperAnnulus (n : ℕ) : Set ℂ :=
  {z : ℂ | 3 / (n : ℝ) ^ (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ ≤ 1 - 1 / √(n : ℝ)}

/-- Definitional unfolding of `diskUpperAnnulus`. -/
theorem diskUpperAnnulus_def (n : ℕ) :
    diskUpperAnnulus n = {z : ℂ | 3 / (n : ℝ) ^ (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ ≤ 1 - 1 / √(n : ℝ)} := by
  rfl

/-- Membership characterization for `diskUpperAnnulus`. -/
@[simp, grind =]
theorem mem_diskUpperAnnulus_iff (n : ℕ) (z : ℂ) :
    z ∈ diskUpperAnnulus n ↔ 3 / (n : ℝ) ^ (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ ≤ 1 - 1 / √(n : ℝ) := by
  rfl

/-- `diskUpperAnnulus n` is Borel measurable for every `n : ℕ`. -/
theorem measurableSet_diskUpperAnnulus (n : ℕ) : MeasurableSet (diskUpperAnnulus n) := by
  rw [diskUpperAnnulus_def]
  exact (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

/-- For every `1 ≤ n`, `diskUpperAnnulus n` is contained in the open unit disk `Metric.ball 0 1`. -/
theorem diskUpperAnnulus_subset_ball {n : ℕ} (hn : 1 ≤ n) :
    diskUpperAnnulus n ⊆ Metric.ball (0 : ℂ) 1 := by
  intro z hz
  rw [mem_diskUpperAnnulus_iff] at hz
  rw [Metric.mem_ball, dist_zero_right]
  have hpos : 0 < 1 / √(n : ℝ) :=
    div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
  linarith [hz.2]

/-- Exact circular-law measure of `diskUpperAnnulus n` whenever `1 ≤ n` and the inner radius does
not exceed the outer radius. -/
theorem circularLaw_real_diskUpperAnnulus {n : ℕ} (hn : 1 ≤ n)
    (hle : 3 / (n : ℝ) ^ (1 / 4 : ℝ) ≤ 1 - 1 / √(n : ℝ)) :
    TauCeti.Probability.circularLaw.real (diskUpperAnnulus n) =
      (1 - 1 / √(n : ℝ)) ^ 2 - (3 / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
  let r₁ : ℝ := 3 / (n : ℝ) ^ (1 / 4 : ℝ)
  let r₂ : ℝ := 1 - 1 / √(n : ℝ)
  have hr₁_nn : 0 ≤ r₁ := by positivity
  have hpos : 0 < 1 / √(n : ℝ) :=
    div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
  have hr₂_lt1 : r₂ < 1 := by dsimp only [r₂]; linarith
  have hr₁_lt1 : r₁ < 1 := lt_of_le_of_lt hle hr₂_lt1
  have hr₂_nn : 0 ≤ r₂ := hr₁_nn.trans hle
  have hdiff : diskUpperAnnulus n =
      Metric.closedBall (0 : ℂ) r₂ \ Metric.closedBall (0 : ℂ) r₁ := by
    ext z
    simp only [mem_diskUpperAnnulus_iff, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right,
      not_le, r₁, r₂]
    exact and_comm
  have hsub : Metric.closedBall (0 : ℂ) r₁ ⊆ Metric.closedBall (0 : ℂ) r₂ :=
    Metric.closedBall_subset_closedBall hle
  rw [hdiff, measureReal_sdiff hsub Metric.isClosed_closedBall.measurableSet,
    circularLaw_real_closedBall_eq_sq hr₂_nn hr₂_lt1,
    circularLaw_real_closedBall_eq_sq hr₁_nn hr₁_lt1]

/-- Quantitative lower bounds on `circularLaw.real (diskUpperAnnulus n)` for all `256 ≤ n`:
`1 - 11 / √n ≤ circularLaw.real (diskUpperAnnulus n)` and
`5 / 16 ≤ circularLaw.real (diskUpperAnnulus n)`. -/
theorem sub_div_sqrt_le_circularLaw_real_diskUpperAnnulus {n : ℕ} (hn : 256 ≤ n) :
    1 - 11 / √(n : ℝ) ≤ TauCeti.Probability.circularLaw.real (diskUpperAnnulus n) ∧
      (5 / 16 : ℝ) ≤ TauCeti.Probability.circularLaw.real (diskUpperAnnulus n) := by
  have hn1 : 1 ≤ n := by omega
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsqrt16 : (16 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_nn]
    exact_mod_cast (show 256 ≤ n from hn)
  have hquarter4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h256 : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h256.symm.trans_le
      (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num))
  have hr₁_le : 3 / (n : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hquarter4
  have hr₂_ge : 15 / 16 ≤ 1 - 1 / √(n : ℝ) := by
    have h1 : 1 / √(n : ℝ) ≤ 1 / 16 :=
      div_le_div_of_nonneg_left one_pos.le (by norm_num) hsqrt16
    linarith
  have hle : 3 / (n : ℝ) ^ (1 / 4 : ℝ) ≤ 1 - 1 / √(n : ℝ) := by linarith
  rw [circularLaw_real_diskUpperAnnulus hn1 hle]
  have hr₁_sq : (3 / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 9 / √(n : ℝ) := by
    rw [div_pow, show (3 : ℝ) ^ 2 = 9 by norm_num, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hn_nn, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hlb1 : 1 - 11 / √(n : ℝ) ≤
      (1 - 1 / √(n : ℝ)) ^ 2 - (3 / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [hr₁_sq]
    have hsq_nn : 0 ≤ (1 / √(n : ℝ)) ^ 2 := sq_nonneg _
    linarith [show (1 - 1 / √(n : ℝ)) ^ 2 = 1 - 2 / √(n : ℝ) + (1 / √(n : ℝ)) ^ 2 by ring,
      show 2 / √(n : ℝ) + 9 / √(n : ℝ) = 11 / √(n : ℝ) by ring]
  have hlb2 : (5 / 16 : ℝ) ≤ 1 - 11 / √(n : ℝ) := by
    have h11 : 11 / √(n : ℝ) ≤ 11 / 16 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt16
    linarith
  exact ⟨hlb1, hlb2.trans hlb1⟩

private lemma integral_exp_neg_mul_one_sub_norm_sq_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    ∫ z : ℂ, Real.exp (-c * (n : ℝ) * (1 - ‖z‖ ^ 2) ^ 2) ∂TauCeti.Probability.circularLaw ≤
      (1 / (1 - Real.exp (-c))) / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let M : ℕ := Nat.ceil √(n : ℝ)
  let q : ℝ := Real.exp (-c)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let S : ℕ → Set ℂ := fun m ↦
    {z : ℂ | ‖z‖ < 1 ∧ (m : ℝ) / √(n : ℝ) ≤ 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 < (m + 1 : ℝ) / √(n : ℝ)}
  have hS_meas : ∀ m : ℕ, MeasurableSet (S m) := fun m ↦ by
    have hcont : Continuous (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) :=
      continuous_const.sub (continuous_norm.pow 2)
    exact (isOpen_lt continuous_norm continuous_const).measurableSet.inter
      ((isClosed_le continuous_const hcont).measurableSet.inter
        (isOpen_lt hcont continuous_const).measurableSet)
  have hS_prob : ∀ m : ℕ, TauCeti.Probability.circularLaw.real (S m) ≤ 1 / √(n : ℝ) := fun m ↦ by
    by_cases hm_gt : 1 < (m : ℝ) / √(n : ℝ)
    · have hempty : S m = ∅ := by
        ext z
        simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hm_le, _⟩
        nlinarith [sq_nonneg ‖z‖]
      rw [hempty, measureReal_empty]
      positivity
    · push Not at hm_gt
      let r₂ : ℝ := √(1 - (m : ℝ) / √(n : ℝ))
      have hr₂_sq_nn : 0 ≤ 1 - (m : ℝ) / √(n : ℝ) := by linarith
      have hr₂_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
      have hr₂_sq : r₂ ^ 2 = 1 - (m : ℝ) / √(n : ℝ) := Real.sq_sqrt hr₂_sq_nn
      have hsub_cb2 : S m ⊆ Metric.closedBall (0 : ℂ) r₂ := fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg z)]
        exact Real.sqrt_le_sqrt (by linarith [hz.2.1])
      by_cases hm1 : 1 - (m + 1 : ℝ) / √(n : ℝ) ≤ 0
      · have hr₂_le : r₂ ^ 2 ≤ 1 / √(n : ℝ) := by
          have hdiff :
              (1 - (m : ℝ) / √(n : ℝ)) - (1 - (m + 1 : ℝ) / √(n : ℝ)) = 1 / √(n : ℝ) := by
            field_simp [hsqrt_pos.ne']
            ring
          linarith
        exact (measureReal_mono hsub_cb2).trans
          ((circularLaw_real_closedBall_le 0 hr₂_nn).trans hr₂_le)
      · push Not at hm1
        let r₁ : ℝ := √(1 - (m + 1 : ℝ) / √(n : ℝ))
        have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
        have hr₁_le1 : r₁ ≤ 1 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by
            have : 0 < (m + 1 : ℝ) / √(n : ℝ) := by positivity
            linarith)
        have hr₁_sq : r₁ ^ 2 = 1 - (m + 1 : ℝ) / √(n : ℝ) := Real.sq_sqrt hm1.le
        have hball_sub_cb : Metric.ball (0 : ℂ) r₁ ⊆ Metric.closedBall (0 : ℂ) r₂ := by
          have hr₁_le_r₂ : r₁ ≤ r₂ := Real.sqrt_le_sqrt (by
            have : (m : ℝ) / √(n : ℝ) ≤ (m + 1 : ℝ) / √(n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le
            linarith)
          exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₁_le_r₂)
        have hsub_sdiff : S m ⊆ Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁ :=
          fun z hz ↦ ⟨hsub_cb2 hz, fun hzb ↦ by
            rw [Metric.mem_ball, dist_zero_right] at hzb
            have hlt_sq : ‖z‖ ^ 2 < r₁ ^ 2 := pow_lt_pow_left₀ hzb (norm_nonneg z) two_ne_zero
            linarith [hz.2.2]⟩
        calc TauCeti.Probability.circularLaw.real (S m)
            ≤ TauCeti.Probability.circularLaw.real
                (Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁) :=
              measureReal_mono hsub_sdiff
          _ = TauCeti.Probability.circularLaw.real (Metric.closedBall (0 : ℂ) r₂) -
                TauCeti.Probability.circularLaw.real (Metric.ball (0 : ℂ) r₁) :=
              measureReal_sdiff hball_sub_cb Metric.isOpen_ball.measurableSet
          _ ≤ r₂ ^ 2 - r₁ ^ 2 := by
              linarith [circularLaw_real_closedBall_le 0 hr₂_nn,
                circularLaw_real_ball_eq_sq hr₁_nn hr₁_le1]
          _ = 1 / √(n : ℝ) := by
              rw [hr₂_sq, hr₁_sq]
              field_simp [hsqrt_pos.ne']
              ring
  let f : ℂ → ℝ := fun z ↦ Real.exp (-c * (n : ℝ) * (1 - ‖z‖ ^ 2) ^ 2)
  let g : ℂ → ℝ := fun z ↦ ∑ m ∈ Finset.range (M + 1), (S m).indicator (fun _ ↦ q ^ m) z
  have hf_int : Integrable f TauCeti.Probability.circularLaw := by
    refine Integrable.of_bound (by dsimp only [f]; fun_prop) 1
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [f]
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity))
  have hg_term_int : ∀ m ∈ Finset.range (M + 1),
      Integrable ((S m).indicator (fun _ ↦ q ^ m)) TauCeti.Probability.circularLaw :=
    fun m _ ↦ (integrable_const (q ^ m)).indicator (hS_meas m)
  have hg_int : Integrable g TauCeti.Probability.circularLaw :=
    integrable_finsetSum _ hg_term_int
  have hpt_ae : ∀ᵐ z ∂TauCeti.Probability.circularLaw, f z ≤ g z := by
    filter_upwards [TauCeti.Probability.ae_mem_ball_circularLaw] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hs_pos : 0 < 1 - ‖z‖ ^ 2 := by
      have hsq : ‖z‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hz (norm_nonneg z) two_ne_zero
      linarith
    have hs_le1 : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
    let x : ℝ := (1 - ‖z‖ ^ 2) * √(n : ℝ)
    have hx_nn : 0 ≤ x := by positivity
    have hx_le_M : x ≤ (M : ℝ) := by
      calc x ≤ 1 * √(n : ℝ) := mul_le_mul_of_nonneg_right hs_le1 hsqrt_pos.le
        _ = √(n : ℝ) := one_mul _
        _ ≤ (M : ℝ) := Nat.le_ceil _
    let m₀ : ℕ := Nat.floor x
    have hm₀_le_M : m₀ ≤ M := Nat.floor_le_of_le hx_le_M
    have hm₀_mem : m₀ ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hz_Sm : z ∈ S m₀ := by
      refine ⟨hz, ?_, ?_⟩
      · rw [div_le_iff₀ hsqrt_pos]
        exact Nat.floor_le hx_nn
      · rw [lt_div_iff₀ hsqrt_pos, ← Nat.cast_one, ← Nat.cast_add]
        exact_mod_cast Nat.lt_floor_add_one x
    have hf_le_qm : f z ≤ q ^ m₀ := by
      dsimp only [f, q]
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hm_div : (m₀ : ℝ) / √(n : ℝ) ≤ 1 - ‖z‖ ^ 2 := hz_Sm.2.1
      have hsq_div : ((m₀ : ℝ) / √(n : ℝ)) ^ 2 ≤ (1 - ‖z‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_div 2
      have hsq_eq : ((m₀ : ℝ) / √(n : ℝ)) ^ 2 = (m₀ : ℝ) ^ 2 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]
      have hm_le_sq : (m₀ : ℝ) ≤ (m₀ : ℝ) ^ 2 := by
        have : m₀ ≤ m₀ * m₀ := Nat.le_mul_self m₀
        simpa only [sq] using (by exact_mod_cast this : (m₀ : ℝ) ≤ (m₀ : ℝ) * (m₀ : ℝ))
      have hmn : (m₀ : ℝ) ≤ (n : ℝ) * (1 - ‖z‖ ^ 2) ^ 2 := by
        have h1 : (m₀ : ℝ) / (n : ℝ) ≤ (1 - ‖z‖ ^ 2) ^ 2 :=
          (div_le_div_of_nonneg_right hm_le_sq hn_pos.le).trans (hsq_eq ▸ hsq_div)
        exact ((div_le_iff₀ hn_pos).mp h1).trans_eq (mul_comm _ _)
      nlinarith
    have hqm_le_g : q ^ m₀ ≤ g z := by
      dsimp only [g]
      have hterm : q ^ m₀ = (S m₀).indicator (fun _ ↦ q ^ m₀) z :=
        (Set.indicator_of_mem hz_Sm (fun _ : ℂ ↦ q ^ m₀)).symm
      rw [hterm]
      exact Finset.single_le_sum (f := fun m ↦ (S m).indicator (fun _ ↦ q ^ m) z)
        (fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) z) hm₀_mem
    exact hf_le_qm.trans hqm_le_g
  have hint_le := integral_mono_ae hf_int hg_int hpt_ae
  have hg_val : ∫ z : ℂ, g z ∂TauCeti.Probability.circularLaw ≤
      (1 / √(n : ℝ)) * ∑ m ∈ Finset.range (M + 1), q ^ m := by
    dsimp only [g]
    rw [integral_finsetSum _ hg_term_int]
    calc ∑ m ∈ Finset.range (M + 1),
            ∫ z : ℂ, (S m).indicator (fun _ ↦ q ^ m) z ∂TauCeti.Probability.circularLaw
        = ∑ m ∈ Finset.range (M + 1), TauCeti.Probability.circularLaw.real (S m) * q ^ m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [integral_indicator (hS_meas m), setIntegral_const, smul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range (M + 1), (1 / √(n : ℝ)) * q ^ m :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hS_prob m) (by positivity)
      _ = (1 / √(n : ℝ)) * ∑ m ∈ Finset.range (M + 1), q ^ m := (Finset.mul_sum _ _ _).symm
  have hgeom_le : ∑ m ∈ Finset.range (M + 1), q ^ m ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq_lt1.ne]
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
    have hrew : (q ^ (M + 1) - 1) / (q - 1) = (1 - q ^ (M + 1)) / (1 - q) := by
      have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt1.ne
      field_simp [h1q.ne', hq1]
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le (M + 1)]) h1q.le
  calc ∫ z : ℂ, f z ∂TauCeti.Probability.circularLaw
      ≤ (1 / √(n : ℝ)) * ∑ m ∈ Finset.range (M + 1), q ^ m := hint_le.trans hg_val
    _ ≤ (1 / √(n : ℝ)) * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom_le (by positivity)
    _ = (1 / (1 - q)) / √(n : ℝ) := by ring

private lemma fiber_log_sum_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℂ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hmap0 : P.map (X 0) = TauCeti.Probability.circularLaw)
    {C₁ C₂ : ℝ} (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂)
    (hC₁₂ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      C₁ ≤ ∫ x : ℂ, |Real.log ‖z - x‖| ^ (2 : ℝ) ∂TauCeti.Probability.circularLaw ∧
        ∫ x : ℂ, |Real.log ‖z - x‖| ^ (2 : ℝ) ∂TauCeti.Probability.circularLaw ≤ C₂)
    {n : ℕ} (hn : 256 ≤ n) {z : ℂ} (hz : z ∈ diskUpperAnnulus n) :
    P.real {ω | -√(n : ℝ) / 2 ≤ ∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖} ≤
      Real.exp (-(((1 / 576 : ℝ) / (2 * C₂ + Real.log 2 / 36)) * (n : ℝ) *
        (1 - ‖z‖ ^ 2) ^ 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 :=
    Metric.ball_subset_closedBall (diskUpperAnnulus_subset_ball hn1 hz)
  have hz_norm_le1 : ‖z‖ ≤ 1 := by simpa using hz_cb
  let b : ℝ := Real.log 2
  have hb_pos : 0 < b := Real.log_pos one_lt_two
  let c : ℝ := (1 / 576 : ℝ) / (2 * C₂ + b / 36)
  let Y : ℕ → Ω → ℝ := fun k ω ↦ Real.log ‖z - X (1 + k) ω‖
  have hm_log : Measurable (fun x : ℂ ↦ Real.log ‖z - x‖) :=
    Real.measurable_log.comp (continuous_norm.comp (continuous_const.sub continuous_id)).measurable
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have hmap_j : ∀ j : ℕ, P.map (X j) = TauCeti.Probability.circularLaw :=
    fun j ↦ (hident j).map_eq.trans hmap0
  have hind_Y : iIndepFun ((Finset.range (n - 1)).restrict Y) P := by
    have hinj : Function.Injective (fun k : Finset.range (n - 1) ↦ 1 + k.1) :=
      fun k₁ k₂ h ↦ Subtype.ext (Nat.add_left_cancel h)
    exact (hind.precomp hinj).comp (fun _ x ↦ Real.log ‖z - x‖) (fun _ ↦ hm_log)
  have hm_sq : Measurable (fun x : ℂ ↦ (Real.log ‖z - x‖) ^ 2) := hm_log.pow_const 2
  have hsq_eq_rpow : (fun x : ℂ ↦ (Real.log ‖z - x‖) ^ 2) =
      fun x : ℂ ↦ |Real.log ‖z - x‖| ^ (2 : ℝ) := by
    ext x; rw [Real.rpow_two, sq_abs]
  have hY_memLp : ∀ k < n - 1, MemLp (Y k) 2 P := fun k _ ↦ by
    have hYk_aem : AEMeasurable (Y k) P := hm_log.comp_aemeasurable (hX_aem (1 + k))
    rw [memLp_two_iff_integrable_sq hYk_aem.aestronglyMeasurable]
    have hint_c : Integrable (fun x : ℂ ↦ (Real.log ‖z - x‖) ^ 2)
        TauCeti.Probability.circularLaw := by
      rw [hsq_eq_rpow]
      exact integrable_abs_log_norm_sub_rpow_circularLaw two_pos z
    refine (integrable_map_measure hm_sq.aestronglyMeasurable (hX_aem (1 + k))).mp ?_
    rwa [hmap_j (1 + k)]
  have hY_sq_bounds : ∀ k < n - 1, C₁ ≤ ∫ ω, Y k ω ^ 2 ∂P ∧ ∫ ω, Y k ω ^ 2 ∂P ≤ C₂ := fun k _ ↦ by
    have heq : ∫ ω, Y k ω ^ 2 ∂P =
        ∫ x : ℂ, |Real.log ‖z - x‖| ^ (2 : ℝ) ∂TauCeti.Probability.circularLaw := by
      change ∫ ω, (fun x : ℂ ↦ (Real.log ‖z - x‖) ^ 2) (X (1 + k) ω) ∂P = _
      rw [← integral_map (hX_aem (1 + k)) hm_sq.aestronglyMeasurable, hmap_j (1 + k), hsq_eq_rpow]
    rw [heq]
    exact hC₁₂ z hz_cb
  have hY_ae_le : ∀ k < n - 1, ∀ᵐ ω ∂P, Y k ω ≤ b := fun k _ ↦ by
    have hae_ball : ∀ᵐ ω ∂P, X (1 + k) ω ∈ Metric.ball (0 : ℂ) 1 := by
      rw [ae_iff]
      have hc0 : TauCeti.Probability.circularLaw (Metric.ball (0 : ℂ) 1)ᶜ = 0 :=
        ae_iff.mp TauCeti.Probability.ae_mem_ball_circularLaw
      have hpre : {ω | X (1 + k) ω ∉ Metric.ball (0 : ℂ) 1} =
          X (1 + k) ⁻¹' (Metric.ball (0 : ℂ) 1)ᶜ := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hX_aem (1 + k))
        Metric.isOpen_ball.measurableSet.compl, hmap_j (1 + k)]
      exact hc0
    filter_upwards [hae_ball] with ω hω
    rw [Metric.mem_ball, dist_zero_right] at hω
    dsimp only [Y, b]
    rcases eq_or_lt_of_le (norm_nonneg (z - X (1 + k) ω)) with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact hb_pos.le
    · refine Real.log_le_log hpos ?_
      exact (norm_sub_le z (X (1 + k) ω)).trans (by linarith)
  have hY_mean : ∀ k < n - 1, ∫ ω, Y k ω ∂P = -(1 - ‖z‖ ^ 2) / 2 := fun k _ ↦ by
    change ∫ ω, (fun x : ℂ ↦ Real.log ‖z - x‖) (X (1 + k) ω) ∂P = _
    rw [← integral_map (hX_aem (1 + k)) hm_log.aestronglyMeasurable, hmap_j (1 + k),
      integral_log_norm_sub_circularLaw_of_mem_closedBall hz_cb]
  let s : ℝ := 1 - ‖z‖ ^ 2
  have hs_le1 : s ≤ 1 := by dsimp only [s]; nlinarith [sq_nonneg ‖z‖]
  have hsqrt16 : (16 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    exact_mod_cast hn
  have hz_ub : ‖z‖ ≤ 1 - 1 / √(n : ℝ) := ((mem_diskUpperAnnulus_iff n z).mp hz).2
  have hs_mul_sqrt : 3 / 2 ≤ s * √(n : ℝ) := by
    have hz_sq_le : ‖z‖ ^ 2 ≤ (1 - 1 / √(n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg z) hz_ub 2
    have hs_ge : 2 / √(n : ℝ) - (1 / √(n : ℝ)) ^ 2 ≤ s := by
      dsimp only [s]
      linarith [show (1 - 1 / √(n : ℝ)) ^ 2 = 1 - 2 / √(n : ℝ) + (1 / √(n : ℝ)) ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_right hs_ge hsqrt_pos.le
    have hsimp : (2 / √(n : ℝ) - (1 / √(n : ℝ)) ^ 2) * √(n : ℝ) = 2 - 1 / √(n : ℝ) := by
      field_simp [hsqrt_pos.ne']
    have hinv16 : 1 / √(n : ℝ) ≤ 1 / 16 :=
      div_le_div_of_nonneg_left one_pos.le (by norm_num) hsqrt16
    linarith
  have hs_pos : 0 < s := by
    by_contra! hs_np
    have : s * √(n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs_np hsqrt_pos.le
    linarith
  let t₀ : ℝ := (1 / 24 : ℝ) * (n : ℝ) * s
  have ht₀_nn : 0 ≤ t₀ := by positivity
  have ht₀_le_shift : t₀ ≤ ((n - 1 : ℕ) : ℝ) * (s / 2) - √(n : ℝ) / 2 := by
    have hsqrt_le : (3 / 2 : ℝ) * √(n : ℝ) ≤ s * (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hs_mul_sqrt hsqrt_pos.le
      rwa [mul_assoc, Real.mul_self_sqrt hn_pos.le] at hm
    have hn1_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      linarith
    have h1 : (3 / 8 : ℝ) * (n : ℝ) * s ≤ ((n - 1 : ℕ) : ℝ) * (s / 2) := by
      have hm := mul_le_mul_of_nonneg_right hn1_ge (show 0 ≤ s / 2 by positivity)
      linarith
    dsimp only [t₀]
    linarith
  have hsub_ev : {ω | -√(n : ℝ) / 2 ≤ ∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖} ⊆
      {ω | t₀ ≤ ∑ k ∈ Finset.range (n - 1), (Y k ω - ∫ ω', Y k ω' ∂P)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Finset.sum_Ico_eq_sum_range (fun j ↦ Real.log ‖z - X j ω‖) 1 n] at hω
    have hsum_sub : ∑ k ∈ Finset.range (n - 1), (Y k ω - ∫ ω', Y k ω' ∂P) =
        (∑ k ∈ Finset.range (n - 1), Y k ω) + ((n - 1 : ℕ) : ℝ) * (s / 2) := by
      rw [Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun k hk ↦ hY_mean k (Finset.mem_range.mp hk), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      dsimp only [s]
      ring
    rw [hsum_sub]
    dsimp only [Y] at *
    linarith
  let ν : ℝ := ∑ k ∈ Finset.range (n - 1), ∫ ω, Y k ω ^ 2 ∂P
  have hν_pos : 0 < ν := by
    have h0_mem : (0 : ℕ) ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
    have h0_ge : C₁ ≤ ∫ ω, Y 0 ω ^ 2 ∂P := (hY_sq_bounds 0 (by omega)).1
    have hle_ν : ∫ ω, Y 0 ω ^ 2 ∂P ≤ ν :=
      Finset.single_le_sum (f := fun k ↦ ∫ ω, Y k ω ^ 2 ∂P)
        (fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) h0_mem
    linarith
  have hν_ub : ν ≤ (n : ℝ) * C₂ := by
    calc ν ≤ ∑ _k ∈ Finset.range (n - 1), C₂ :=
          Finset.sum_le_sum fun k hk ↦ (hY_sq_bounds k (Finset.mem_range.mp hk)).2
      _ = ((n - 1 : ℕ) : ℝ) * C₂ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * C₂ := by
          rw [Nat.cast_sub hn1, Nat.cast_one]
          exact mul_le_mul_of_nonneg_right (by linarith) hC₂_pos.le
  have hben := measureReal_sum_sub_integral_ge_le_exp_bennettRate hind_Y hY_memLp hY_ae_le
    hb_pos ht₀_nn
  have hbern := ProbabilityTheory.exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hν_pos ht₀_nn
  have hexp_dom : Real.exp (-t₀ ^ 2 / (2 * (ν + b * t₀ / 3))) ≤
      Real.exp (-(c * (n : ℝ) * s ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have ht₀_ub : t₀ ≤ (1 / 24 : ℝ) * (n : ℝ) := by
      dsimp only [t₀]
      calc (1 / 24 : ℝ) * (n : ℝ) * s ≤ (1 / 24 : ℝ) * (n : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hs_le1 (by positivity)
        _ = (1 / 24 : ℝ) * (n : ℝ) := mul_one _
    have hden_pos : 0 < 2 * (ν + b * t₀ / 3) := by positivity
    have hden_ub : 2 * (ν + b * t₀ / 3) ≤ (2 * C₂ + b / 36) * (n : ℝ) := by
      have hbt : b * t₀ / 3 ≤ b * ((1 / 24 : ℝ) * (n : ℝ)) / 3 := by gcongr
      linarith
    have hdiv_ge : c * (n : ℝ) * s ^ 2 ≤ t₀ ^ 2 / (2 * (ν + b * t₀ / 3)) := by
      have heq_lhs : c * (n : ℝ) * s ^ 2 = t₀ ^ 2 / ((2 * C₂ + b / 36) * (n : ℝ)) := by
        have hden2 : (2 * C₂ + b / 36 : ℝ) ≠ 0 := by positivity
        dsimp only [c, t₀]
        field_simp [hn_pos.ne', hden2]
        ring
      rw [heq_lhs]
      exact div_le_div_of_nonneg_left (sq_nonneg t₀) hden_pos hden_ub
    rw [neg_div]
    linarith
  exact (measureReal_mono hsub_ev).trans (hben.trans (hbern.trans hexp_dom))

/-- Conditional first-derivative upper bound on `diskUpperAnnulus n`: for i.i.d. uniform roots in
the open unit disk (`TauCeti.Probability.circularLaw`), there exist absolute constants `C > 0` and
`N₀ : ℕ` such that for all `n ≥ N₀`,
`1 - C / √n ≤ (P[|{ω | X 0 ω ∈ diskUpperAnnulus n}]).real
  {ω | ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ≤ exp (-√n / 2)}`. -/
theorem cond_real_norm_derivative_le_exp_neg_half_sqrt :
    ∃ C > 0, ∃ N₀ : ℕ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℂ}, iIndepFun X P →
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
        P.map (X 0) = TauCeti.Probability.circularLaw →
        ∀ n ≥ N₀,
          1 - C / √(n : ℝ) ≤
            (P[|{ω | X 0 ω ∈ diskUpperAnnulus n}]).real
              {ω | ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ≤
                Real.exp (-√(n : ℝ) / 2)} := by
  obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, hC₁₂⟩ :=
    exists_bounds_integral_abs_log_norm_sub_rpow_circularLaw (p := 2) two_pos
  let b : ℝ := Real.log 2
  have hb_pos : 0 < b := Real.log_pos one_lt_two
  let c : ℝ := (1 / 576 : ℝ) / (2 * C₂ + b / 36)
  have hc_pos : 0 < c := by positivity
  have h1mq_pos : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let C : ℝ := (16 / 5 : ℝ) * (1 / (1 - Real.exp (-c)))
  refine ⟨C, by positivity, 256, ?_⟩
  intro Ω _ P _ X hind hident hmap0 n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  let D_n : Set ℂ := diskUpperAnnulus n
  have hD_meas : MeasurableSet D_n := measurableSet_diskUpperAnnulus n
  have hD_prob : (5 / 16 : ℝ) ≤ P.real {ω | X 0 ω ∈ D_n} := by
    have hpre : {ω | X 0 ω ∈ D_n} = X 0 ⁻¹' D_n := rfl
    rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable (hX_aem 0) hD_meas, hmap0,
      ← Measure.real]
    exact (sub_div_sqrt_le_circularLaw_real_diskUpperAnnulus hn).2
  have hD_pos : 0 < P.real {ω | X 0 ω ∈ D_n} := lt_of_lt_of_le (by norm_num) hD_prob
  let E_good : Set Ω :=
    {ω | ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ≤ Real.exp (-√(n : ℝ) / 2)}
  let S_bad : Set (ℂ × (Finset.Ico 1 n → ℂ)) :=
    {p | -√(n : ℝ) / 2 ≤ ∑ j : Finset.Ico 1 n, Real.log ‖p.1 - p.2 j‖}
  have hS_bad_meas : MeasurableSet S_bad := by
    refine measurableSet_le measurable_const ?_
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      Real.measurable_log.comp
        (continuous_norm.comp
          (continuous_fst.sub ((continuous_apply j).comp continuous_snd))).measurable
  have hsub_bad : {ω | X 0 ω ∈ D_n} ∩ E_goodᶜ ⊆
      {ω | X 0 ω ∈ D_n ∧ (X 0 ω, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S_bad} := by
    rintro ω ⟨hωD, hωbad⟩
    refine ⟨hωD, ?_⟩
    simp only [E_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hωbad
    rw [randomRootPoly_def, derivative_monicFromRoots_eval_zero hn1 (fun i ↦ X i ω),
      norm_prod] at hωbad
    have hprod_pos : 0 < ∏ j ∈ Finset.Ico 1 n, ‖X 0 ω - X j ω‖ :=
      lt_trans (Real.exp_pos _) hωbad
    have hfac_ne : ∀ j ∈ Finset.Ico 1 n, ‖X 0 ω - X j ω‖ ≠ 0 := by
      intro j hj h0
      rw [Finset.prod_eq_zero hj h0] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    have hlog_lt := Real.log_lt_log (Real.exp_pos _) hωbad
    rw [Real.log_exp, Real.log_prod hfac_ne] at hlog_lt
    simp only [S_bad, Set.mem_ofPred_eq]
    rw [Finset.sum_coe_sort (Finset.Ico 1 n) (fun j ↦ Real.log ‖X 0 ω - X j ω‖)]
    exact hlog_lt.le
  have hfubini := measureReal_mem_and_prod_eq_setIntegral hind hn1 (fun j _ ↦ hX_aem j)
    hD_meas hS_bad_meas
  rw [hmap0] at hfubini
  let p_bad : ℂ → ℝ := fun z ↦ P.real {ω | (z, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S_bad}
  have hp_aem : AEStronglyMeasurable p_bad TauCeti.Probability.circularLaw := by
    have hY_aem : AEMeasurable (fun ω (j : Finset.Ico 1 n) ↦ X j.1 ω) P :=
      aemeasurable_pi_iff.mpr fun j ↦ hX_aem j.1
    have hfib_eq : ∀ z : ℂ, p_bad z =
        ((P.map (fun ω (j : Finset.Ico 1 n) ↦ X j.1 ω)) {y | (z, y) ∈ S_bad}).toReal := fun z ↦ by
      have hfib : MeasurableSet {y : Finset.Ico 1 n → ℂ | (z, y) ∈ S_bad} :=
        hS_bad_meas.preimage measurable_prodMk_left
      change (P ((fun ω (j : Finset.Ico 1 n) ↦ X j.1 ω) ⁻¹' {y | (z, y) ∈ S_bad})).toReal = _
      rw [Measure.map_apply_of_aemeasurable hY_aem hfib]
    exact (Measurable.ennreal_toReal
      (measurable_measure_prodMk_left hS_bad_meas)).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun z ↦ (hfib_eq z).symm)
  have hp_int : IntegrableOn p_bad D_n TauCeti.Probability.circularLaw :=
    (Integrable.of_bound hp_aem 1 (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)).integrableOn
  let g_ub : ℂ → ℝ := fun z ↦ Real.exp (-c * (n : ℝ) * (1 - ‖z‖ ^ 2) ^ 2)
  have hg_int : Integrable g_ub TauCeti.Probability.circularLaw := by
    refine Integrable.of_bound (by dsimp only [g_ub]; fun_prop) 1
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [g_ub]
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity))
  have hpt_ub : ∀ z ∈ D_n, p_bad z ≤ g_ub z := fun z hz ↦ by
    have hp_eq : p_bad z =
        P.real {ω | -√(n : ℝ) / 2 ≤ ∑ j ∈ Finset.Ico 1 n, Real.log ‖z - X j ω‖} := by
      dsimp only [p_bad, S_bad]
      congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      rw [Finset.sum_coe_sort (Finset.Ico 1 n) (fun j ↦ Real.log ‖z - X j ω‖)]
    rw [hp_eq]
    simpa only [g_ub, c, b, neg_mul] using
      fiber_log_sum_tail_le hind hident hmap0 hC₁_pos hC₂_pos hC₁₂ hn hz
  have hbad_prob : P.real ({ω | X 0 ω ∈ D_n} ∩ E_goodᶜ) ≤
      (1 / (1 - Real.exp (-c))) / √(n : ℝ) := by
    calc P.real ({ω | X 0 ω ∈ D_n} ∩ E_goodᶜ)
        ≤ P.real {ω | X 0 ω ∈ D_n ∧ (X 0 ω, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S_bad} :=
          measureReal_mono hsub_bad
      _ = ∫ z in D_n, p_bad z ∂TauCeti.Probability.circularLaw := hfubini
      _ ≤ ∫ z in D_n, g_ub z ∂TauCeti.Probability.circularLaw :=
          setIntegral_mono_on hp_int hg_int.integrableOn hD_meas hpt_ub
      _ ≤ ∫ z : ℂ, g_ub z ∂TauCeti.Probability.circularLaw :=
          setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
      _ ≤ (1 / (1 - Real.exp (-c))) / √(n : ℝ) :=
          integral_exp_neg_mul_one_sub_norm_sq_le hc_pos hn1
  have hunion : P.real {ω | X 0 ω ∈ D_n} ≤
      P.real ({ω | X 0 ω ∈ D_n} ∩ E_good) + P.real ({ω | X 0 ω ∈ D_n} ∩ E_goodᶜ) := by
    have hcov : {ω | X 0 ω ∈ D_n} ⊆
        ({ω | X 0 ω ∈ D_n} ∩ E_good) ∪ ({ω | X 0 ω ∈ D_n} ∩ E_goodᶜ) := fun ω hω ↦ by
      by_cases h : ω ∈ E_good
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr ⟨hω, h⟩
    exact (measureReal_mono hcov).trans (measureReal_union_le _ _)
  rw [cond_real_apply_of_nullMeasurable (s := {ω | X 0 ω ∈ D_n})
    ((hX_aem 0).nullMeasurable hD_meas), le_div_iff₀ hD_pos]
  have hC_mul : 1 / (1 - Real.exp (-c)) ≤ C * P.real {ω | X 0 ω ∈ D_n} := by
    dsimp only [C]
    nlinarith [div_pos one_pos h1mq_pos]
  calc (1 - C / √(n : ℝ)) * P.real {ω | X 0 ω ∈ D_n}
      = P.real {ω | X 0 ω ∈ D_n} - (C * P.real {ω | X 0 ω ∈ D_n}) / √(n : ℝ) := by ring
    _ ≤ P.real {ω | X 0 ω ∈ D_n} - (1 / (1 - Real.exp (-c))) / √(n : ℝ) := by gcongr
    _ ≤ P.real ({ω | X 0 ω ∈ D_n} ∩ E_good) := by linarith

/-- All-`n ≥ 1` form of the conditional first-derivative upper bound on `diskUpperAnnulus n`. -/
theorem cond_real_norm_derivative_le_exp_neg_half_sqrt_of_one_le :
    ∃ C > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℂ}, iIndepFun X P →
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
        P.map (X 0) = TauCeti.Probability.circularLaw →
        ∀ n : ℕ, 1 ≤ n →
          1 - C / √(n : ℝ) ≤
            (P[|{ω | X 0 ω ∈ diskUpperAnnulus n}]).real
              {ω | ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ≤
                Real.exp (-√(n : ℝ) / 2)} := by
  obtain ⟨C₀, hC₀, N₀, hmain⟩ := cond_real_norm_derivative_le_exp_neg_half_sqrt
  refine ⟨max C₀ √(N₀ : ℝ), lt_of_lt_of_le hC₀ (le_max_left _ _), ?_⟩
  intro Ω _ P _ X hind hident hmap0 n hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  by_cases hn_ge : N₀ ≤ n
  · have h := hmain hind hident hmap0 n hn_ge
    have hc : C₀ / √(n : ℝ) ≤ max C₀ √(N₀ : ℝ) / √(n : ℝ) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hsqrt_pos.le
    linarith
  · have hn_lt : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (not_le.mp hn_ge).le
    have hle1 : √(n : ℝ) ≤ max C₀ √(N₀ : ℝ) :=
      (Real.sqrt_le_sqrt hn_lt).trans (le_max_right _ _)
    have hdiv1 : 1 ≤ max C₀ √(N₀ : ℝ) / √(n : ℝ) := (one_le_div hsqrt_pos).mpr hle1
    linarith [measureReal_nonneg (μ := P[|{ω | X 0 ω ∈ diskUpperAnnulus n}])
      (s := {ω | ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ≤ Real.exp (-√(n : ℝ) / 2)})]

end

end Papers.arxiv_2306_10795
