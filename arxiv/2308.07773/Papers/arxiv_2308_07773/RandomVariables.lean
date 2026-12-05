module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex E. Kossovsky, Wayne M. Lawton, "A
   Mathematical Analysis of Benford's Law and its Generalization", arXiv:2308.07773 (v1),
   https://arxiv.org/abs/2308.07773. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2308_07773.Distributions
public import Papers.arxiv_2308_07773.GeneralLaw
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# General Law for Random Variables, Periodized Log-Densities, and Asymptotic SSD Limit

Formalization of Section 6 of Kossovsky and Lawton (`arXiv:2308.07773v1`) under standard Lean
axioms: strong law of large numbers for empirical rank frequencies and sum-of-squares deviation,
logarithmic bin intervals, periodized log-densities, and Theorem 1 (weighted $L^2$ upper bound,
partition divisibility monotonicity, and asymptotic scaled-SSD limit for $L^2$ and
Riemann-integrable periodized densities).

## Source correspondence (`Benf_11_Aug.tex`, arXiv:2308.07773v1)

* Equations (22)--(23) (`\label{LLN}`, lines 568--580): `rvRankProb`,
  `rvGlorqSSD`, `tendsto_rankFreq_ae_eq_rvRankProb`, `tendsto_glorqSSD_ae_eq_rvGlorqSSD`.
* Equations (25)--(29) (`\label{tildep}`, lines 591--624): `logBin`, `pairwiseDisjoint_logBin`,
  `biUnion_logBin_eq_Ico`,
  `volume_real_logBin_eq`, `integral_exp_logBin_eq`,
  `rankFD_eq_iff_log_mem_logBin_add_zmultiples`, `periodizedLogDensity`,
  `periodizedLogDensity_eq_periodicLatticeSum`, `periodizedLogDensity_periodic`,
  `ae_summable_periodizedLogDensity`, `integrableOn_periodizedLogDensity_Ico`,
  `integral_periodizedLogDensity_Ico`, `densityRankProb`, `densityGlorqSSD`,
  `rvRankProb_eq_densityRankProb`, `rvGlorqSSD_eq_densityGlorqSSD`,
  `periodizedLogDensity_ae_const_glorq`.
* Theorem 1, Equations (30)--(32) (`\label{integral}`, lines 625--658):
  `integral_exp_neg_mul_sq_sub_logBin`,
  `mul_densityGlorqSSD_le_integral`, `mul_rvGlorqSSD_le_integral`,
  `mul_densityGlorqSSD_le_of_dvd`, `mul_rvGlorqSSD_le_of_dvd`,
  `tendsto_mul_densityGlorqSSD_atTop_of_memLp`,
  `tendsto_mul_densityGlorqSSD_atTop_of_isRiemannIntegrableOn`,
  `tendsto_mul_densityGlorqSSD_atTop`, `tendsto_mul_rvGlorqSSD_atTop_of_memLp`,
  `tendsto_mul_rvGlorqSSD_atTop_of_isRiemannIntegrableOn`.
-/

@[expose] public section
namespace Papers.arxiv_2308_07773
open MeasureTheory Filter Topology Finset ProbabilityTheory Real Function
open scoped BigOperators ENNReal NNReal
/-! ### Section 6.1: Random-Variable Rank Probabilities, SSD, and Strong Law of Large Numbers -/
/-- Theoretical probability $\mathrm{Prob}(R_{F,D}(X) = d)$ that a random variable $X$ falls in the
$d$-th Kossovsky rank bin under measure $P$. -/
noncomputable def rvRankProb {Ω : Type*} [MeasurableSpace Ω] (F : ℝ) (D : ℕ) (X : Ω → ℝ)
    (P : Measure Ω) (d : ℕ) : ℝ := P.real {ω | rankFD F D (X ω) = d}
theorem rvRankProb_def {Ω : Type*} [MeasurableSpace Ω] (F : ℝ) (D : ℕ) (X : Ω → ℝ)
    (P : Measure Ω) (d : ℕ) : rvRankProb F D X P d = P.real {ω | rankFD F D (X ω) = d} := rfl
/-- Nonnegativity of `rvRankProb`. -/
theorem rvRankProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (F : ℝ) (D : ℕ) (X : Ω → ℝ)
    (P : Measure Ω) (d : ℕ) : 0 ≤ rvRankProb F D X P d := measureReal_nonneg
/-- Sum of squares deviation
$E_{F,D}(X) = \sum_{d=1}^D (\mathrm{Prob}(R_{F,D}(X) = d) - L_{F,D}(d))^2$
between the rank distribution of a random variable $X$ and the GLORQ distribution $L_{F,D}$. -/
noncomputable def rvGlorqSSD {Ω : Type*} [MeasurableSpace Ω] (F : ℝ) (D : ℕ) (X : Ω → ℝ)
    (P : Measure Ω) : ℝ := ∑ d ∈ Icc 1 D, (rvRankProb F D X P d - glorqProb F D d) ^ 2
theorem rvGlorqSSD_def {Ω : Type*} [MeasurableSpace Ω] (F : ℝ) (D : ℕ) (X : Ω → ℝ)
    (P : Measure Ω) :
    rvGlorqSSD F D X P = ∑ d ∈ Icc 1 D, (rvRankProb F D X P d - glorqProb F D d) ^ 2 := rfl
/-- Nonnegativity of `rvGlorqSSD`. -/
theorem rvGlorqSSD_nonneg {Ω : Type*} [MeasurableSpace Ω] (F : ℝ) (D : ℕ) (X : Ω → ℝ)
    (P : Measure Ω) : 0 ≤ rvGlorqSSD F D X P := sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `rvGlorqSSD F D X P = 0` if and only if `rvRankProb F D X P d = glorqProb F D d` for every
$d \in \{1, \dots, D\}$. -/
theorem rvGlorqSSD_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] (F : ℝ) (D : ℕ) (X : Ω → ℝ)
    (P : Measure Ω) :
    rvGlorqSSD F D X P = 0 ↔ ∀ d ∈ Icc 1 D, rvRankProb F D X P d = glorqProb F D d := by
  rw [rvGlorqSSD_def, sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact forall₂_congr fun _ _ ↦ by rw [sq_eq_zero_iff, sub_eq_zero]
/-- Strong Law of Large Numbers for empirical rank frequencies: for pairwise independent,
identically distributed random variables $X_i$, the empirical rank frequency
$\mathrm{Freq}(R_{F,D}(X_0, \dots, X_{n-1}) = d)$ converges almost surely to
$\mathrm{Prob}(R_{F,D}(X_0) = d)$. -/
theorem tendsto_rankFreq_ae_eq_rvRankProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : ℝ) (D d : ℕ) {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ rankFreq F D (fun j : Fin n ↦ X j ω) d)
      atTop (nhds (rvRankProb F D (X 0) P d)) := by
  let S : Set ℝ := rankFD F D ⁻¹' {d}
  have hS : MeasurableSet S := measurable_rankFD F D (measurableSet_singleton d)
  let φ : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hφ : Measurable φ := measurable_const.indicator hS
  let Y : ℕ → Ω → ℝ := fun i ↦ φ ∘ X i
  have hY0_meas : AEStronglyMeasurable (Y 0) P :=
    (hφ.comp_aemeasurable (hmeas 0)).aestronglyMeasurable
  have hY0_int : Integrable (Y 0) P := by
    refine Integrable.of_bound hY0_meas 1 (.of_forall fun ω ↦ ?_)
    dsimp [Y, φ]; by_cases h : X 0 ω ∈ S <;> simp [h]
  have hlln := strong_law_ae_real Y hY0_int (fun _ _ hij ↦ (hindep hij).comp hφ hφ)
    (fun i ↦ (hident i).comp hφ)
  have hmean : ∫ ω, Y 0 ω ∂P = rvRankProb F D (X 0) P d := by
    have hind : Y 0 = (X 0 ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := rfl
    rw [hind, integral_indicator₀ ((hmeas 0).nullMeasurable hS), setIntegral_const, smul_eq_mul,
      mul_one, rvRankProb_def]; rfl
  rw [hmean] at hlln
  filter_upwards [hlln] with ω hω
  refine hω.congr fun n ↦ ?_
  rw [rankFreq_def, Finset.card_filter, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ Y i ω)]
  congr 1; refine sum_congr rfl fun j _ ↦ ?_
  dsimp [Y, φ, S]; by_cases h : rankFD F D (X j ω) = d <;> simp [h]
/-- Strong Law of Large Numbers for the GLORQ sum-of-squares deviation: for pairwise independent,
identically distributed random variables $X_i$, $E_{F,D}(X_0, \dots, X_{n-1})$ converges almost
surely to $E_{F,D}(X_0)$. -/
theorem tendsto_glorqSSD_ae_eq_rvGlorqSSD {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : ℝ) (D : ℕ) {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ glorqSSD F D (fun j : Fin n ↦ X j ω))
      atTop (nhds (rvGlorqSSD F D (X 0) P)) := by
  have hall : ∀ᵐ ω ∂P, ∀ d ∈ (↑(Icc 1 D) : Set ℕ),
      Tendsto (fun n : ℕ ↦ rankFreq F D (fun j : Fin n ↦ X j ω) d)
        atTop (nhds (rvRankProb F D (X 0) P d)) :=
    (ae_ball_iff (Icc 1 D).countable_toSet).mpr fun d _ ↦
      tendsto_rankFreq_ae_eq_rvRankProb F D d hmeas hindep hident
  filter_upwards [hall] with ω hω
  simp_rw [glorqSSD_def, rvGlorqSSD_def]
  have hsum : ∀ s : Finset ℕ, (∀ d ∈ s,
      Tendsto (fun n : ℕ ↦ (rankFreq F D (fun j : Fin n ↦ X j ω) d - glorqProb F D d) ^ 2)
        atTop (nhds ((rvRankProb F D (X 0) P d - glorqProb F D d) ^ 2))) →
      Tendsto (fun n : ℕ ↦ ∑ d ∈ s,
        (rankFreq F D (fun j : Fin n ↦ X j ω) d - glorqProb F D d) ^ 2)
        atTop (nhds (∑ d ∈ s, (rvRankProb F D (X 0) P d - glorqProb F D d) ^ 2)) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro ht; simp_rw [Finset.sum_insert ha]
      exact (ht a (mem_insert_self a t)).add (ih fun d hd ↦ ht d (mem_insert_of_mem hd))
  exact hsum (Icc 1 D) fun d hd ↦ ((hω d hd).sub tendsto_const_nhds).pow 2
/-! ### Section 6.2: Logarithmic Intervals $I_{F,D}(d)$ and Periodized Log-Density -/
private noncomputable def lNode (F : ℝ) (D k : ℕ) : ℝ := Real.log (1 + (k : ℝ) * (F - 1) / (D : ℝ))
private lemma lNode_zero (F : ℝ) (D : ℕ) : lNode F D 0 = 0 := by simp [lNode]
private lemma lNode_self {F : ℝ} {D : ℕ} (hD : 1 ≤ D) : lNode F D D = Real.log F := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold lNode; rw [mul_div_cancel_left₀ _ hD0, add_sub_cancel]
private lemma lNode_sub_one {F : ℝ} {D d : ℕ} (hd : 1 ≤ d) :
    lNode F D (d - 1) = Real.log (1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ)) := by
  simp [lNode, Nat.cast_sub hd]
private lemma exp_lNode_pos {F : ℝ} (hF : 1 ≤ F) (D k : ℕ) :
    0 < 1 + (k : ℝ) * (F - 1) / (D : ℝ) := by
  linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hF)) (Nat.cast_nonneg D)]
private lemma one_le_exp_lNode {F : ℝ} (hF : 1 ≤ F) (D k : ℕ) :
    1 ≤ 1 + (k : ℝ) * (F - 1) / (D : ℝ) := by
  linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hF)) (Nat.cast_nonneg D)]
private lemma exp_lNode {F : ℝ} (hF : 1 ≤ F) (D k : ℕ) :
    Real.exp (lNode F D k) = 1 + (k : ℝ) * (F - 1) / (D : ℝ) :=
  Real.exp_log (exp_lNode_pos hF D k)
private lemma lNode_monotone {F : ℝ} (hF : 1 ≤ F) (D : ℕ) : Monotone (lNode F D) := fun i j hij ↦ by
  unfold lNode; refine Real.log_le_log (exp_lNode_pos hF D i) ?_
  have := sub_nonneg.mpr hF; gcongr
/-- The $d$-th logarithmic subinterval
$I_{F,D}(d) = [\ln(1 + (d-1)(F-1)/D),\, \ln(1 + d(F-1)/D))$ of $[0, \ln F)$. -/
noncomputable def logBin (F : ℝ) (D d : ℕ) : Set ℝ :=
  Set.Ico (Real.log (1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ)))
    (Real.log (1 + (d : ℝ) * (F - 1) / (D : ℝ)))
theorem logBin_def (F : ℝ) (D d : ℕ) :
    logBin F D d =
      Set.Ico (Real.log (1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ)))
        (Real.log (1 + (d : ℝ) * (F - 1) / (D : ℝ))) := rfl
private lemma logBin_eq_lNode {F : ℝ} {D d : ℕ} (hd : 1 ≤ d) :
    logBin F D d = Set.Ico (lNode F D (d - 1)) (lNode F D d) := by
  rw [logBin_def, lNode_sub_one hd, lNode]
/-- Measurability of `logBin F D d`. -/
theorem measurableSet_logBin (F : ℝ) (D d : ℕ) : MeasurableSet (logBin F D d) := measurableSet_Ico
/-- For $1 \le F$, the logarithmic intervals `logBin F D d` ($d \in \{1, \dots, D\}$) are pairwise
disjoint. -/
theorem pairwiseDisjoint_logBin {F : ℝ} (hF : 1 ≤ F) (D : ℕ) :
    Set.PairwiseDisjoint (↑(Icc 1 D) : Set ℕ) (logBin F D) := by
  intro d₁ hd₁ d₂ hd₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  have hd₁' : 1 ≤ d₁ := (mem_Icc.mp hd₁).1; have hd₂' : 1 ≤ d₂ := (mem_Icc.mp hd₂).1
  rw [logBin_eq_lNode hd₁', Set.mem_Ico] at hx₁; rw [logBin_eq_lNode hd₂', Set.mem_Ico] at hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [lNode_monotone hF D (by omega : d₁ ≤ d₂ - 1)]
  · linarith [lNode_monotone hF D (by omega : d₂ ≤ d₁ - 1)]
private lemma biUnion_Ico_lNode {F : ℝ} (hF : 1 ≤ F) (D k : ℕ) :
    (⋃ d ∈ Icc 1 k, logBin F D d) = Set.Ico (lNode F D 0) (lNode F D k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Icc 1 (k + 1) = Insert.insert (k + 1) (Icc 1 k) by
      ext d; simp only [mem_Icc, mem_insert]; omega,
      Finset.set_biUnion_insert, ih, Set.union_comm, logBin_eq_lNode (Nat.le_add_left 1 k),
      Nat.add_sub_cancel,
      Set.Ico_union_Ico_eq_Ico (lNode_monotone hF D (Nat.zero_le k))
        (lNode_monotone hF D (Nat.le_succ k))]
/-- For $F > 1$ and $D \ge 1$, the logarithmic bins $I_{F,D}(d)$ ($d \in \{1, \dots, D\}$)
partition $[0, \ln F)$. -/
theorem biUnion_logBin_eq_Ico {F : ℝ} {D : ℕ} (hF : 1 < F) (hD : 1 ≤ D) :
    (⋃ d ∈ Icc 1 D, logBin F D d) = Set.Ico 0 (Real.log F) := by
  rw [biUnion_Ico_lNode hF.le D D, lNode_zero, lNode_self hD]
/-- For $F > 1$ and $d \in \{1, \dots, D\}$, `logBin F D d ⊆ Set.Ico 0 (Real.log F)`. -/
theorem logBin_subset_Ico {F : ℝ} {D d : ℕ} (hF : 1 < F) (hd : d ∈ Icc 1 D) :
    logBin F D d ⊆ Set.Ico 0 (Real.log F) := by
  have hD : 1 ≤ D := (mem_Icc.mp hd).1.trans (mem_Icc.mp hd).2
  rw [← biUnion_logBin_eq_Ico hF hD]; exact Set.subset_biUnion_of_mem hd
/-- For $F > 1$ and $d \in \{1, \dots, D\}$, `logBin F D d ⊆ Set.Icc 0 (Real.log F)`. -/
theorem logBin_subset_Icc {F : ℝ} {D d : ℕ} (hF : 1 < F) (hd : d ∈ Icc 1 D) :
    logBin F D d ⊆ Set.Icc 0 (Real.log F) :=
  (logBin_subset_Ico hF hd).trans Set.Ico_subset_Icc_self
/-- The Lebesgue measure of $I_{F,D}(d)$ is $(\ln F) \cdot L_{F,D}(d)$. -/
theorem volume_real_logBin_eq {F : ℝ} {D d : ℕ} (hF : 1 < F) (hd : d ∈ Icc 1 D) :
    volume.real (logBin F D d) = Real.log F * glorqProb F D d := by
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  have hle : lNode F D (d - 1) ≤ lNode F D d := lNode_monotone hF.le D (by omega)
  have hlogF : Real.log F ≠ 0 := (Real.log_pos hF).ne'
  have ha : 0 < 1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ) := by
    simpa [Nat.cast_sub hd1] using exp_lNode_pos hF.le D (d - 1)
  have hb : 0 < 1 + (d : ℝ) * (F - 1) / (D : ℝ) := exp_lNode_pos hF.le D d
  rw [logBin_eq_lNode hd1, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hle),
    glorqProb_def, Real.logb, mul_div_cancel₀ _ hlogF, Real.log_div hb.ne' ha.ne',
    lNode_sub_one hd1, lNode]
/-- The integral of $e^x$ over $I_{F,D}(d)$ equals $(F - 1) / D$. -/
theorem integral_exp_logBin_eq {F : ℝ} {D d : ℕ} (hF : 1 < F) (hd : d ∈ Icc 1 D) :
    ∫ x in logBin F D d, Real.exp x = (F - 1) / (D : ℝ) := by
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  have hle : lNode F D (d - 1) ≤ lNode F D d := lNode_monotone hF.le D (by omega)
  rw [logBin_eq_lNode hd1, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle, integral_exp,
    exp_lNode hF.le D d, exp_lNode hF.le D (d - 1), Nat.cast_sub hd1]; ring
private lemma mem_logBin_iff_exp_mem_mantissaBin {F u : ℝ} {D d : ℕ} (hF : 1 ≤ F) (hd : 1 ≤ d) :
    u ∈ logBin F D d ↔ Real.exp u ∈ mantissaBin F D d := by
  have ha : 0 < 1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ) := by
    simpa [Nat.cast_sub hd] using exp_lNode_pos hF D (d - 1)
  have hb : 0 < 1 + (d : ℝ) * (F - 1) / (D : ℝ) := exp_lNode_pos hF D d
  rw [logBin_def, Set.mem_Ico, mantissaBin_def, Set.mem_Ico,
    Real.log_le_iff_le_exp ha, Real.lt_log_iff_exp_lt hb]
/-- Logarithmic characterization of Kossovsky's rank function: for $F > 1$, $D \ge 1$, $x > 0$,
and $d \in \{1, \dots, D\}$, $R_{F,D}(x) = d$ if and only if $\ln x - j \ln F \in I_{F,D}(d)$ for
some integer $j \in \mathbb{Z}$. -/
theorem rankFD_eq_iff_log_mem_logBin_add_zmultiples {F x : ℝ} {D d : ℕ}
    (hF : 1 < F) (hD : 1 ≤ D) (hx : 0 < x) (hd : d ∈ Icc 1 D) :
    rankFD F D x = d ↔ ∃ j : ℤ, Real.log x - (j : ℝ) * Real.log F ∈ logBin F D d := by
  have hd' := mem_Icc.mp hd; have hF0 : 0 < F := zero_lt_one.trans hF
  rw [rankFD_eq_iff_mem_sigmaFD hF hD hx, sigmaFD_def, ite_eq_left ⟨hd'.1, hd'.2⟩]
  simp only [Set.mem_iUnion, Set.mem_image]
  refine ⟨fun ⟨j, u, hu, hux⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  · rw [mem_logBin_iff_exp_mem_mantissaBin hF.le hd'.1]
    have hu0 : 0 < u := zero_lt_one.trans_le (mantissaBin_subset_Ico hF hd hu).1
    have hlog : Real.log x - (j : ℝ) * Real.log F = Real.log u := by
      rw [← hux, Real.log_mul hu0.ne' (zpow_ne_zero j hF0.ne'), Real.log_zpow, add_sub_cancel_right]
    rwa [hlog, Real.exp_log hu0]
  · refine ⟨j, Real.exp (Real.log x - (j : ℝ) * Real.log F),
      (mem_logBin_iff_exp_mem_mantissaBin hF.le hd'.1).mp hj, ?_⟩
    rw [← Real.log_zpow, Real.exp_sub, Real.exp_log hx, Real.exp_log (zpow_pos hF0 j),
      div_mul_cancel₀ _ (zpow_ne_zero j hF0.ne')]
/-- The $\ln F$-periodized logarithmic density
$\widetilde{p}(x) = \sum_{j \in \mathbb{Z}} p(x + j \ln F)$. -/
noncomputable def periodizedLogDensity (F : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℤ, p (x + (j : ℝ) * Real.log F)
theorem periodizedLogDensity_def (F : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    periodizedLogDensity F p x = ∑' j : ℤ, p (x + (j : ℝ) * Real.log F) := rfl
/-- The periodized log-density `periodizedLogDensity F p` agrees with the canonical lattice
periodization `MeasureTheory.periodicLatticeSum p (Real.log F)`. -/
theorem periodizedLogDensity_eq_periodicLatticeSum (F : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    periodizedLogDensity F p x = MeasureTheory.periodicLatticeSum p (Real.log F) x := by
  rw [periodizedLogDensity_def, MeasureTheory.periodicLatticeSum_def]
/-- The periodized log-density $\widetilde{p}$ has period $\ln F$. -/
theorem periodizedLogDensity_periodic (F : ℝ) (p : ℝ → ℝ) :
    Function.Periodic (periodizedLogDensity F p) (Real.log F) := fun x ↦ by
  rw [periodizedLogDensity_def, periodizedLogDensity_def,
    ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun j : ℤ ↦ p (x + (j : ℝ) * Real.log F))]
  refine tsum_congr fun j ↦ ?_
  change p (x + Real.log F + (j : ℝ) * Real.log F) = p (x + ((j + 1 : ℤ) : ℝ) * Real.log F)
  push_cast; ring_nf
/-- If $p$ is nonnegative everywhere, then $\widetilde{p}$ is nonnegative everywhere. -/
theorem periodizedLogDensity_nonneg {F : ℝ} {p : ℝ → ℝ} (hp : ∀ x, 0 ≤ p x) (x : ℝ) :
    0 ≤ periodizedLogDensity F p x := tsum_nonneg fun _ ↦ hp _
private noncomputable def shiftSet (F : ℝ) (s : Set ℝ) (j : ℤ) : Set ℝ :=
  (fun y : ℝ ↦ y - (j : ℝ) * Real.log F) ⁻¹' s
private lemma measurableSet_shiftSet (F : ℝ) {s : Set ℝ} (hs : MeasurableSet s) (j : ℤ) :
    MeasurableSet (shiftSet F s j) := hs.preimage (measurable_id.sub_const _)
private lemma preimage_add_shiftSet (F : ℝ) (s : Set ℝ) (j : ℤ) :
    (fun x : ℝ ↦ x + (j : ℝ) * Real.log F) ⁻¹' shiftSet F s j = s := by ext x; simp [shiftSet]
private lemma pairwise_disjoint_shiftSet {F : ℝ} (hF : 1 < F) {s : Set ℝ}
    (hsub : s ⊆ Set.Ico 0 (Real.log F)) : Pairwise (Disjoint on shiftSet F s) := by
  have hL : 0 < Real.log F := Real.log_pos hF
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro y hyi hyj
  have hi := Set.mem_Ico.mp (hsub hyi); have hj := Set.mem_Ico.mp (hsub hyj)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith
  · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith
private lemma iUnion_shiftSet_Ico {F : ℝ} (hF : 1 < F) :
    (⋃ j : ℤ, shiftSet F (Set.Ico 0 (Real.log F)) j) = Set.univ := by
  have hL : 0 < Real.log F := Real.log_pos hF
  ext y
  simp only [Set.mem_iUnion, shiftSet, Set.mem_preimage, Set.mem_Ico, Set.mem_univ, iff_true]
  exact ⟨⌊y / Real.log F⌋, by linarith [(le_div_iff₀ hL).mp (Int.floor_le (y / Real.log F))],
    by linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (y / Real.log F))]⟩
private lemma integrableOn_shift {F : ℝ} {p : ℝ → ℝ} {s : Set ℝ}
    (hp : Integrable p volume) (j : ℤ) :
    IntegrableOn (fun x ↦ p (x + (j : ℝ) * Real.log F)) s volume := by
  rw [← preimage_add_shiftSet F s j]
  exact (measurePreserving_add_right volume ((j : ℝ) * Real.log F)).integrableOn_comp_preimage
    (measurableEmbedding_addRight _) |>.mpr hp.integrableOn
private lemma setIntegral_shift {F : ℝ} (p : ℝ → ℝ) (s : Set ℝ) (j : ℤ) :
    (∫ x in s, p (x + (j : ℝ) * Real.log F)) = ∫ y in shiftSet F s j, p y := by
  have hemb := measurableEmbedding_addRight ((j : ℝ) * Real.log F)
  have hmp := measurePreserving_add_right volume ((j : ℝ) * Real.log F)
  simpa [preimage_add_shiftSet] using hmp.setIntegral_preimage_emb hemb p (shiftSet F s j)
private lemma hasSum_setIntegral_shift {F : ℝ} (hF : 1 < F) {p : ℝ → ℝ} (hp : Integrable p volume)
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Set.Ico 0 (Real.log F)) :
    HasSum (fun j : ℤ ↦ ∫ x in s, p (x + (j : ℝ) * Real.log F))
      (∫ y in ⋃ j : ℤ, shiftSet F s j, p y) := by
  simp_rw [setIntegral_shift p s]
  exact hasSum_integral_iUnion (measurableSet_shiftSet F hs) (pairwise_disjoint_shiftSet hF hsub)
    hp.integrableOn
private lemma lintegral_tsum_shift_lt_top {F : ℝ} (hF : 1 < F) {p : ℝ → ℝ}
    (hp : Integrable p volume) {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ico 0 (Real.log F)) :
    (∑' j : ℤ, ∫⁻ x in s, ‖p (x + (j : ℝ) * Real.log F)‖ₑ) < ⊤ := by
  let μ := volume.restrict s
  have hF_int : ∀ j : ℤ, Integrable (fun x ↦ p (x + (j : ℝ) * Real.log F)) μ := fun j ↦
    (integrableOn_shift hp j).integrable
  have hF_sum : Summable (fun j : ℤ ↦ ∫ x, ‖p (x + (j : ℝ) * Real.log F)‖ ∂μ) :=
    (hasSum_setIntegral_shift hF hp.norm hs hsub).summable
  change (∑' j : ℤ, ∫⁻ x, ‖p (x + (j : ℝ) * Real.log F)‖ₑ ∂μ) < ⊤
  simp_rw [fun j ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int j)).symm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
  exact ENNReal.ofReal_lt_top
/-- For $F > 1$ and an integrable density $p$, the series
$\sum_{j \in \mathbb{Z}} p(x + j \ln F)$ is almost everywhere summable on $[0, \ln F)$. -/
theorem ae_summable_periodizedLogDensity {F : ℝ} {p : ℝ → ℝ} (hF : 1 < F)
    (hp_int : Integrable p volume) :
    ∀ᵐ x ∂volume.restrict (Set.Ico 0 (Real.log F)),
      Summable (fun j : ℤ ↦ p (x + (j : ℝ) * Real.log F)) := by
  let μ := volume.restrict (Set.Ico 0 (Real.log F))
  have hF_int : ∀ j : ℤ, Integrable (fun x ↦ p (x + (j : ℝ) * Real.log F)) μ := fun j ↦
    (integrableOn_shift hp_int j).integrable
  have hmeas : AEMeasurable (fun x ↦ ∑' j : ℤ, ‖p (x + (j : ℝ) * Real.log F)‖ₑ) μ :=
    AEMeasurable.tsum fun j ↦ (hF_int j).1.eNorm
  have hlt : (∫⁻ x, (∑' j : ℤ, ‖p (x + (j : ℝ) * Real.log F)‖ₑ) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum fun j ↦ (hF_int j).1.eNorm]
    exact (lintegral_tsum_shift_lt_top hF hp_int measurableSet_Ico Set.Subset.rfl).ne
  filter_upwards [ae_lt_top' hmeas hlt] with x hx
  simp only [eNorm_eq_nnNorm] at hx
  exact Summable.of_norm
    ((ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hx.ne).congr fun _ ↦ coe_nnNorm _)
private lemma integrableOn_periodizedLogDensity_of_subset {F : ℝ} {p : ℝ → ℝ} (hF : 1 < F)
    (hp_int : Integrable p volume) {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ico 0 (Real.log F)) : IntegrableOn (periodizedLogDensity F p) s volume := by
  let μ := volume.restrict s
  have hF_int : ∀ j : ℤ, Integrable (fun x ↦ p (x + (j : ℝ) * Real.log F)) μ := fun j ↦
    (integrableOn_shift hp_int j).integrable
  refine ⟨AEStronglyMeasurable.tsum fun j ↦ (hF_int j).1, ?_⟩
  refine (lintegral_mono fun x ↦ eNorm_tsum_le_tsum_eNorm).trans_lt ?_
  rw [lintegral_tsum fun j ↦ (hF_int j).1.eNorm]
  exact lintegral_tsum_shift_lt_top hF hp_int hs hsub
private lemma setIntegral_periodizedLogDensity_eq_iUnion {F : ℝ} {p : ℝ → ℝ} (hF : 1 < F)
    (hp_int : Integrable p volume) {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ico 0 (Real.log F)) :
    (∫ x in s, periodizedLogDensity F p x) = ∫ y in ⋃ j : ℤ, shiftSet F s j, p y :=
  (hasSum_integral_of_summable_integral_norm
    (fun j ↦ (integrableOn_shift hp_int j).integrable)
    (hasSum_setIntegral_shift hF hp_int.norm hs hsub).summable).unique
    (hasSum_setIntegral_shift hF hp_int hs hsub)
/-- For $F > 1$ and an integrable density $p$, $\widetilde{p}$ is integrable on $[0, \ln F)$. -/
theorem integrableOn_periodizedLogDensity_Ico {F : ℝ} {p : ℝ → ℝ} (hF : 1 < F)
    (hp_int : Integrable p volume) :
    IntegrableOn (periodizedLogDensity F p) (Set.Ico 0 (Real.log F)) volume :=
  integrableOn_periodizedLogDensity_of_subset hF hp_int measurableSet_Ico Set.Subset.rfl
/-- Folding identity $\int_0^{\ln F} \widetilde{p}(x)\,dx = \int_{\mathbb{R}} p(x)\,dx$ for $F > 1$
and integrable $p$. -/
theorem integral_periodizedLogDensity_Ico {F : ℝ} {p : ℝ → ℝ} (hF : 1 < F)
    (hp_int : Integrable p volume) :
    (∫ x in Set.Ico 0 (Real.log F), periodizedLogDensity F p x) = ∫ x, p x := by
  rw [setIntegral_periodizedLogDensity_eq_iUnion hF hp_int measurableSet_Ico Set.Subset.rfl,
    iUnion_shiftSet_Ico hF, Measure.restrict_univ]
/-- If $p$ is a probability density on $\mathbb{R}$ ($\int p = 1$), then the restriction of
$\widetilde{p}$ to $[0, \ln F)$ integrates to $1$. -/
theorem integral_periodizedLogDensity_Ico_eq_one {F : ℝ} {p : ℝ → ℝ} (hF : 1 < F)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    ∫ x in Set.Ico 0 (Real.log F), periodizedLogDensity F p x = 1 := by
  rw [integral_periodizedLogDensity_Ico hF hp_int, hp_one]
/-- The rank probability $\int_{I_{F,D}(d)} \widetilde{p}(x)\,dx$ induced by a log-density $p$. -/
noncomputable def densityRankProb (F : ℝ) (D : ℕ) (p : ℝ → ℝ) (d : ℕ) : ℝ :=
  ∫ x in logBin F D d, periodizedLogDensity F p x
theorem densityRankProb_def (F : ℝ) (D : ℕ) (p : ℝ → ℝ) (d : ℕ) :
    densityRankProb F D p d = ∫ x in logBin F D d, periodizedLogDensity F p x := rfl
/-- The sum-of-squares deviation $\sum_{d=1}^D (\int_{I_{F,D}(d)} \widetilde{p} - L_{F,D}(d))^2$
induced by a log-density $p$. -/
noncomputable def densityGlorqSSD (F : ℝ) (D : ℕ) (p : ℝ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 D, (densityRankProb F D p d - glorqProb F D d) ^ 2
theorem densityGlorqSSD_def (F : ℝ) (D : ℕ) (p : ℝ → ℝ) :
    densityGlorqSSD F D p = ∑ d ∈ Icc 1 D, (densityRankProb F D p d - glorqProb F D d) ^ 2 := rfl
/-- Nonnegativity of `densityGlorqSSD`. -/
theorem densityGlorqSSD_nonneg (F : ℝ) (D : ℕ) (p : ℝ → ℝ) : 0 ≤ densityGlorqSSD F D p :=
  sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `densityGlorqSSD F D p = 0` iff `densityRankProb F D p d = glorqProb F D d` for all
$d \in \{1, \dots, D\}$. -/
theorem densityGlorqSSD_eq_zero_iff (F : ℝ) (D : ℕ) (p : ℝ → ℝ) :
    densityGlorqSSD F D p = 0 ↔ ∀ d ∈ Icc 1 D, densityRankProb F D p d = glorqProb F D d := by
  rw [densityGlorqSSD_def, sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact forall₂_congr fun _ _ ↦ by rw [sq_eq_zero_iff, sub_eq_zero]
/-- If $X$ has positive continuous distribution with log-density $p$ (so that the law of $X$ is the
pushforward under $\exp$ of `volume.withDensity (ENNReal.ofReal ∘ p)`), then
$\mathrm{Prob}(R_{F,D}(X) = d) = \int_{I_{F,D}(d)} \widetilde{p}(x)\,dx$. -/
theorem rvRankProb_eq_densityRankProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {F : ℝ} {D d : ℕ} {p : ℝ → ℝ} (hF : 1 < F) (hd : d ∈ Icc 1 D)
    (hX : AEMeasurable X P) (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hmap : P.map X = (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map Real.exp) :
    rvRankProb F D X P d = densityRankProb F D p d := by
  have hD : 1 ≤ D := (mem_Icc.mp hd).1.trans (mem_Icc.mp hd).2
  have hS : MeasurableSet (rankFD F D ⁻¹' {d}) :=
    measurable_rankFD F D (measurableSet_singleton d)
  have hpre : Real.exp ⁻¹' (rankFD F D ⁻¹' {d}) = ⋃ j : ℤ, shiftSet F (logBin F D d) j := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, shiftSet]
    rw [rankFD_eq_iff_log_mem_logBin_add_zmultiples hF hD (Real.exp_pos y) hd, Real.log_exp]
  have hmeas_union : MeasurableSet (⋃ j : ℤ, shiftSet F (logBin F D d) j) :=
    MeasurableSet.iUnion (measurableSet_shiftSet F (measurableSet_logBin F D d))
  rw [rvRankProb_def, show {ω | rankFD F D (X ω) = d} = X ⁻¹' (rankFD F D ⁻¹' {d}) from rfl,
    Measure.real_def, ← Measure.map_apply_of_aemeasurable hX hS, hmap,
    Measure.map_apply Real.measurable_exp hS, hpre, withDensity_apply _ hmeas_union,
    ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn (ae_of_all _ hp_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hmeas_union fun x _ ↦ hp_nonneg x),
    densityRankProb_def,
    ← setIntegral_periodizedLogDensity_eq_iUnion hF hp_int (measurableSet_logBin F D d)
      (logBin_subset_Ico hF hd)]
/-- Under the hypotheses of `rvRankProb_eq_densityRankProb`, the random-variable sum-of-squares
deviation `rvGlorqSSD F D X P` equals `densityGlorqSSD F D p`. -/
theorem rvGlorqSSD_eq_densityGlorqSSD {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {F : ℝ} {D : ℕ} {p : ℝ → ℝ} (hF : 1 < F)
    (hX : AEMeasurable X P) (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hmap : P.map X = (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map Real.exp) :
    rvGlorqSSD F D X P = densityGlorqSSD F D p := by
  rw [rvGlorqSSD_def, densityGlorqSSD_def]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [rvRankProb_eq_densityRankProb hF hd hX hp_nonneg hp_int hmap]
/-- If $\widetilde{p}$ is almost everywhere equal to a constant $c$ on $[0, \ln F)$ for a
probability density $p$ ($\int p = 1$), then $c = (\ln F)^{-1}$, every rank probability equals
$L_{F,D}(d)$, and the sum-of-squares deviation vanishes for every $D$. -/
theorem periodizedLogDensity_ae_const_glorq {F c : ℝ} {D : ℕ} {p : ℝ → ℝ}
    (hF : 1 < F) (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1)
    (hconst : ∀ᵐ x ∂volume.restrict (Set.Ico 0 (Real.log F)), periodizedLogDensity F p x = c) :
    c = (Real.log F)⁻¹ ∧
      (∀ d ∈ Icc 1 D, densityRankProb F D p d = glorqProb F D d) ∧
      densityGlorqSSD F D p = 0 := by
  have hlogF : 0 < Real.log F := Real.log_pos hF
  have hc : c = (Real.log F)⁻¹ := by
    have h1 := integral_periodizedLogDensity_Ico_eq_one hF hp_int hp_one
    rw [integral_congr_ae hconst, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hlogF.le), sub_zero] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hprob : ∀ d ∈ Icc 1 D, densityRankProb F D p d = glorqProb F D d := fun d hd ↦ by
    have hconst_bin : ∀ᵐ x ∂volume.restrict (logBin F D d), periodizedLogDensity F p x = c :=
      ae_restrict_of_ae_restrict_of_subset (logBin_subset_Ico hF hd) hconst
    rw [densityRankProb_def, integral_congr_ae hconst_bin, setIntegral_const, smul_eq_mul, hc,
      volume_real_logBin_eq hF hd, mul_comm (Real.log F), mul_inv_cancel_right₀ hlogF.ne']
  exact ⟨hc, hprob, (densityGlorqSSD_eq_zero_iff F D p).mpr hprob⟩
/-! ### Section 6.3: Completing the Square and Theorem 1 (Bounds, Divisibility, and Limit) -/
/-- Exact completing-the-square identity on a logarithmic bin $I_{F,D}(d)$: for $F > 1$,
$d \in \{1, \dots, D\}$, and $g$ with $g$ and $x \mapsto e^{-x} g(x)^2$ integrable on $I_{F,D}(d)$,
setting $c = \frac{D}{F - 1} \int_{I_{F,D}(d)} g(x)\,dx$ gives
$\int_{I_{F,D}(d)} e^{-x} (g(x) - c e^x)^2\,dx =
  \int_{I_{F,D}(d)} e^{-x} g(x)^2\,dx - \frac{D}{F - 1} (\int_{I_{F,D}(d)} g(x)\,dx)^2$. -/
theorem integral_exp_neg_mul_sq_sub_logBin {F : ℝ} {D d : ℕ} {g : ℝ → ℝ}
    (hF : 1 < F) (hd : d ∈ Icc 1 D) (hg : IntegrableOn g (logBin F D d) volume)
    (hgsq : IntegrableOn (fun x ↦ Real.exp (-x) * g x ^ 2) (logBin F D d) volume) :
    let c := ((D : ℝ) / (F - 1)) * ∫ x in logBin F D d, g x
    (∫ x in logBin F D d, Real.exp (-x) * (g x - c * Real.exp x) ^ 2) =
      (∫ x in logBin F D d, Real.exp (-x) * g x ^ 2) -
        ((D : ℝ) / (F - 1)) * (∫ x in logBin F D d, g x) ^ 2 := by
  intro c
  have hD : 1 ≤ D := (mem_Icc.mp hd).1.trans (mem_Icc.mp hd).2
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hF1 : F - 1 ≠ 0 := (sub_pos.mpr hF).ne'
  set I := ∫ x in logBin F D d, g x
  have hexp_int : IntegrableOn Real.exp (logBin F D d) volume :=
    Real.continuous_exp.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hsub_int : IntegrableOn (fun x ↦ Real.exp (-x) * g x ^ 2 - (2 * c) * g x)
      (logBin F D d) volume := hgsq.sub (hg.const_mul (2 * c))
  have hpt : (fun x ↦ Real.exp (-x) * (g x - c * Real.exp x) ^ 2) =
      fun x ↦ (Real.exp (-x) * g x ^ 2 - (2 * c) * g x) + c ^ 2 * Real.exp x := by
    ext x
    have h1 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (-x) * Real.exp x ^ 2 = Real.exp x := by rw [sq, ← mul_assoc, h1, one_mul]
    calc Real.exp (-x) * (g x - c * Real.exp x) ^ 2
      _ = Real.exp (-x) * g x ^ 2 - 2 * c * (Real.exp (-x) * Real.exp x) * g x +
            c ^ 2 * (Real.exp (-x) * Real.exp x ^ 2) := by ring
      _ = (Real.exp (-x) * g x ^ 2 - (2 * c) * g x) + c ^ 2 * Real.exp x := by rw [h1, h2]; ring
  rw [hpt, integral_add hsub_int (hexp_int.const_mul (c ^ 2)),
    integral_sub hgsq (hg.const_mul (2 * c)), integral_const_mul, integral_const_mul,
    integral_exp_logBin_eq hF hd]
  change (∫ x in logBin F D d, Real.exp (-x) * g x ^ 2) - 2 * c * I +
      c ^ 2 * ((F - 1) / (D : ℝ)) =
    (∫ x in logBin F D d, Real.exp (-x) * g x ^ 2) - ((D : ℝ) / (F - 1)) * I ^ 2
  dsimp [c, I]; field_simp [hD0, hF1]; ring
private lemma integral_sub_inv_log_logBin {F : ℝ} {D d : ℕ} {p : ℝ → ℝ}
    (hF : 1 < F) (hd : d ∈ Icc 1 D)
    (hp_int : IntegrableOn (periodizedLogDensity F p) (Set.Ico 0 (Real.log F)) volume) :
    (∫ x in logBin F D d, (periodizedLogDensity F p x - (Real.log F)⁻¹)) =
      densityRankProb F D p d - glorqProb F D d := by
  have hlogF : Real.log F ≠ 0 := (Real.log_pos hF).ne'
  have hp_bin : IntegrableOn (periodizedLogDensity F p) (logBin F D d) volume :=
    hp_int.mono_set (logBin_subset_Ico hF hd)
  have hconst_bin : IntegrableOn (fun _ : ℝ ↦ (Real.log F)⁻¹) (logBin F D d) volume :=
    integrableOn_const measure_Ico_lt_top.ne
  rw [integral_sub hp_bin hconst_bin, setIntegral_const, smul_eq_mul,
    volume_real_logBin_eq hF hd, mul_comm (Real.log F), mul_inv_cancel_right₀ hlogF,
    densityRankProb_def]
private lemma sum_completing_square_periodizedLogDensity {F : ℝ} {D : ℕ} {p : ℝ → ℝ}
    (hF : 1 < F) (hD : 1 ≤ D)
    (hp_int : IntegrableOn (periodizedLogDensity F p) (Set.Ico 0 (Real.log F)) volume)
    (hp_sq : IntegrableOn
      (fun x ↦ Real.exp (-x) * (periodizedLogDensity F p x - (Real.log F)⁻¹) ^ 2)
      (Set.Ico 0 (Real.log F)) volume) :
    let g := fun x ↦ periodizedLogDensity F p x - (Real.log F)⁻¹
    let c := fun d ↦ ((D : ℝ) / (F - 1)) * (densityRankProb F D p d - glorqProb F D d)
    (F - 1) * (∫ x in Set.Ico 0 (Real.log F), Real.exp (-x) * g x ^ 2) -
        (D : ℝ) * densityGlorqSSD F D p =
      (F - 1) * ∑ d ∈ Icc 1 D,
        ∫ x in logBin F D d, Real.exp (-x) * (g x - c d * Real.exp x) ^ 2 := by
  intro g c
  have hF1 : F - 1 ≠ 0 := (sub_pos.mpr hF).ne'
  have hg_int : IntegrableOn g (Set.Ico 0 (Real.log F)) volume :=
    hp_int.sub (integrableOn_const measure_Ico_lt_top.ne)
  have hsum_sq : (∫ x in Set.Ico 0 (Real.log F), Real.exp (-x) * g x ^ 2) =
      ∑ d ∈ Icc 1 D, ∫ x in logBin F D d, Real.exp (-x) * g x ^ 2 := by
    rw [← biUnion_logBin_eq_Ico hF hD,
      integral_biUnion_finset (Icc 1 D) (fun d _ ↦ measurableSet_logBin F D d)
        (pairwiseDisjoint_logBin hF.le D)
        (fun d hd ↦ hp_sq.mono_set (logBin_subset_Ico hF hd))]
  have hterm : ∀ d ∈ Icc 1 D,
      (∫ x in logBin F D d, Real.exp (-x) * (g x - c d * Real.exp x) ^ 2) =
        (∫ x in logBin F D d, Real.exp (-x) * g x ^ 2) -
          ((D : ℝ) / (F - 1)) * (densityRankProb F D p d - glorqProb F D d) ^ 2 := by
    intro d hd
    have hcs := integral_exp_neg_mul_sq_sub_logBin hF hd
      (hg_int.mono_set (logBin_subset_Ico hF hd)) (hp_sq.mono_set (logBin_subset_Ico hF hd))
    dsimp only at hcs
    rwa [integral_sub_inv_log_logBin hF hd hp_int] at hcs
  rw [sum_congr rfl hterm, sum_sub_distrib, ← hsum_sq, ← mul_sum, ← densityGlorqSSD_def,
    mul_sub, ← mul_assoc, mul_div_cancel₀ _ hF1]
/-- Weighted $L^2$ upper bound on the scaled sum-of-squares deviation:
$D \cdot E_{F,D}(X) \le (F - 1) \int_0^{\ln F} e^{-x} (\widetilde{p}(x) - (\ln F)^{-1})^2\,dx$. -/
theorem mul_densityGlorqSSD_le_integral {F : ℝ} {D : ℕ} {p : ℝ → ℝ}
    (hF : 1 < F) (hD : 1 ≤ D)
    (hp_int : IntegrableOn (periodizedLogDensity F p) (Set.Ico 0 (Real.log F)) volume)
    (hp_sq : IntegrableOn
      (fun x ↦ Real.exp (-x) * (periodizedLogDensity F p x - (Real.log F)⁻¹) ^ 2)
      (Set.Ico 0 (Real.log F)) volume) :
    (D : ℝ) * densityGlorqSSD F D p ≤
      (F - 1) * ∫ x in Set.Ico 0 (Real.log F),
        Real.exp (-x) * (periodizedLogDensity F p x - (Real.log F)⁻¹) ^ 2 := by
  have hId := sum_completing_square_periodizedLogDensity hF hD hp_int hp_sq
  dsimp only at hId
  have hnonneg : 0 ≤ (F - 1) * ∑ d ∈ Icc 1 D,
      ∫ x in logBin F D d, Real.exp (-x) *
        ((periodizedLogDensity F p x - (Real.log F)⁻¹) -
          (((D : ℝ) / (F - 1)) * (densityRankProb F D p d - glorqProb F D d)) *
            Real.exp x) ^ 2 :=
    mul_nonneg (sub_pos.mpr hF).le (sum_nonneg fun d _ ↦
      setIntegral_nonneg measurableSet_Ico fun x _ ↦
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  linarith
/-- Weighted $L^2$ upper bound on the scaled sum-of-squares deviation for a random variable $X$
whose logarithm has density $p$:
$D \cdot E_{F,D}(X) \le (F - 1) \int_0^{\ln F} e^{-x} (\widetilde{p}(x) - (\ln F)^{-1})^2\,dx$. -/
theorem mul_rvGlorqSSD_le_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {F : ℝ} {D : ℕ} {p : ℝ → ℝ} (hF : 1 < F) (hD : 1 ≤ D)
    (hX : AEMeasurable X P) (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hmap : P.map X = (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map Real.exp)
    (hp_sq : IntegrableOn
      (fun x ↦ Real.exp (-x) * (periodizedLogDensity F p x - (Real.log F)⁻¹) ^ 2)
      (Set.Ico 0 (Real.log F)) volume) :
    (D : ℝ) * rvGlorqSSD F D X P ≤
      (F - 1) * ∫ x in Set.Ico 0 (Real.log F),
        Real.exp (-x) * (periodizedLogDensity F p x - (Real.log F)⁻¹) ^ 2 := by
  rw [rvGlorqSSD_eq_densityGlorqSSD hF hX hp_nonneg hp_int hmap]
  exact mul_densityGlorqSSD_le_integral hF hD
    (integrableOn_periodizedLogDensity_Ico hF hp_int) hp_sq
private lemma lNode_mul_eq {F : ℝ} {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hdvd : D₁ ∣ D₂) (k : ℕ) : lNode F D₂ ((D₂ / D₁) * k) = lNode F D₁ k := by
  have hD₁0 : (D₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmD : (D₂ / D₁) * D₁ = D₂ := Nat.div_mul_cancel hdvd
  have hm0 : ((D₂ / D₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ by simp [h] at hmD; omega
  have hm : ((D₂ / D₁ : ℕ) : ℝ) * (D₁ : ℝ) = (D₂ : ℝ) := by exact_mod_cast hmD
  unfold lNode; rw [← hm, Nat.cast_mul]; congr 1; field_simp [hD₁0, hm0]
private lemma biUnion_Ico_block {F : ℝ} (hF : 1 ≤ F) (D₂ a m : ℕ) :
    (⋃ d ∈ Icc (a + 1) (a + m), logBin F D₂ d) =
      Set.Ico (lNode F D₂ a) (lNode F D₂ (a + m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,
      show Icc (a + 1) (a + m + 1) = Insert.insert (a + m + 1) (Icc (a + 1) (a + m)) by
        ext d; simp only [mem_Icc, mem_insert]; omega,
      Finset.set_biUnion_insert, ih, Set.union_comm, logBin_eq_lNode (by omega),
      Nat.add_sub_cancel,
      Set.Ico_union_Ico_eq_Ico (lNode_monotone hF D₂ (Nat.le_add_right a m))
        (lNode_monotone hF D₂ (Nat.le_succ (a + m)))]
private lemma logBin_eq_biUnion_of_dvd {F : ℝ} {D₁ D₂ d₁ : ℕ}
    (hF : 1 ≤ F) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hdvd : D₁ ∣ D₂) (hd₁ : d₁ ∈ Icc 1 D₁) :
    logBin F D₁ d₁ =
      ⋃ d₂ ∈ Icc ((D₂ / D₁) * (d₁ - 1) + 1) ((D₂ / D₁) * d₁), logBin F D₂ d₂ := by
  have hd₁_ge : 1 ≤ d₁ := (mem_Icc.mp hd₁).1; set m := D₂ / D₁
  have htop : m * d₁ = m * (d₁ - 1) + m := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hd₁_ge]
  rw [htop, biUnion_Ico_block hF D₂ (m * (d₁ - 1)) m, ← htop,
    lNode_mul_eq hD₁ hD₂ hdvd (d₁ - 1), lNode_mul_eq hD₁ hD₂ hdvd d₁, logBin_eq_lNode hd₁_ge]
/-- Partition refinement inequality for periodized log-densities: if $D_1 \mid D_2$, then
$D_1 E_{F,D_1}(p) \le D_2 E_{F,D_2}(p)$. -/
theorem mul_densityGlorqSSD_le_of_dvd {F : ℝ} {D₁ D₂ : ℕ} {p : ℝ → ℝ}
    (hF : 1 < F) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hdvd : D₁ ∣ D₂)
    (hp_int : IntegrableOn (periodizedLogDensity F p) (Set.Ico 0 (Real.log F)) volume) :
    (D₁ : ℝ) * densityGlorqSSD F D₁ p ≤ (D₂ : ℝ) * densityGlorqSSD F D₂ p := by
  refine mul_sum_sq_sub_glorqProb_le_of_dvd hF hD₁ hD₂ hdvd fun d₁ hd₁ ↦ ?_
  have hsub : Icc ((D₂ / D₁) * (d₁ - 1) + 1) ((D₂ / D₁) * d₁) ⊆ Icc 1 D₂ := by
    intro d₂ hd₂; rw [mem_Icc] at hd₁ hd₂ ⊢
    have hmD : (D₂ / D₁) * D₁ = D₂ := Nat.div_mul_cancel hdvd
    have : (D₂ / D₁) * d₁ ≤ D₂ := (Nat.mul_le_mul_left (D₂ / D₁) hd₁.2).trans_eq hmD
    omega
  simp_rw [densityRankProb_def]
  rw [logBin_eq_biUnion_of_dvd hF.le hD₁ hD₂ hdvd hd₁,
    integral_biUnion_finset _ (fun d₂ _ ↦ measurableSet_logBin F D₂ d₂)
      ((pairwiseDisjoint_logBin hF.le D₂).subset hsub)
      (fun d₂ hd₂ ↦ hp_int.mono_set (logBin_subset_Ico hF (hsub hd₂)))]
/-- Partition refinement inequality for arbitrary random variables: if $D_1 \mid D_2$, then
$D_1 E_{F,D_1}(X) \le D_2 E_{F,D_2}(X)$. -/
theorem mul_rvGlorqSSD_le_of_dvd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {F : ℝ} {D₁ D₂ : ℕ}
    (hF : 1 < F) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hdvd : D₁ ∣ D₂) (hX : AEMeasurable X P) :
    (D₁ : ℝ) * rvGlorqSSD F D₁ X P ≤ (D₂ : ℝ) * rvGlorqSSD F D₂ X P := by
  refine mul_sum_sq_sub_glorqProb_le_of_dvd hF hD₁ hD₂ hdvd fun d₁ hd₁ ↦ ?_
  set B := Icc ((D₂ / D₁) * (d₁ - 1) + 1) ((D₂ / D₁) * d₁)
  have hB_sub : B ⊆ Icc 1 D₂ := by
    intro d₂ hd₂; rw [mem_Icc] at hd₁ hd₂ ⊢
    have hmD : (D₂ / D₁) * D₁ = D₂ := Nat.div_mul_cancel hdvd
    have : (D₂ / D₁) * d₁ ≤ D₂ := (Nat.mul_le_mul_left (D₂ / D₁) hd₁.2).trans_eq hmD
    omega
  have heq : {ω | rankFD F D₁ (X ω) = d₁} = ⋃ d₂ ∈ B, {ω | rankFD F D₂ (X ω) = d₂} := by
    ext ω; simp only [Set.mem_iUnion, exists_prop]
    change rankFD F D₁ (X ω) = d₁ ↔ ∃ d₂ ∈ B, rankFD F D₂ (X ω) = d₂
    by_cases hx : 0 < X ω
    · rw [rankFD_eq_iff_log_mem_logBin_add_zmultiples hF hD₁ hx hd₁,
        logBin_eq_biUnion_of_dvd hF.le hD₁ hD₂ hdvd hd₁]
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨j, d₂, hd₂, hj⟩ ↦ ⟨d₂, hd₂, ?_⟩, fun ⟨d₂, hd₂, hrank⟩ ↦ ?_⟩
      · exact (rankFD_eq_iff_log_mem_logBin_add_zmultiples hF hD₂ hx (hB_sub hd₂)).mpr ⟨j, hj⟩
      · obtain ⟨j, hj⟩ :=
          (rankFD_eq_iff_log_mem_logBin_add_zmultiples hF hD₂ hx (hB_sub hd₂)).mp hrank
        exact ⟨j, d₂, hd₂, hj⟩
    · have h1 : rankFD F D₁ (X ω) = 0 := by simp [rankFD_def, hx]
      have h2 : rankFD F D₂ (X ω) = 0 := by simp [rankFD_def, hx]
      have hd₁_pos : 1 ≤ d₁ := (mem_Icc.mp hd₁).1
      rw [h1, h2]; refine ⟨fun h0 ↦ by omega, fun ⟨d₂, hd₂, h0⟩ ↦ ?_⟩
      have hd₂_pos : 1 ≤ d₂ := (mem_Icc.mp (hB_sub hd₂)).1; omega
  have hdisj : Set.Pairwise (↑B)
      (AEDisjoint P on fun d₂ : ℕ ↦ {ω | rankFD F D₂ (X ω) = d₂}) := by
    intro i _ j _ hij; refine Disjoint.aedisjoint ?_
    rw [Set.disjoint_left]; intro ω h1 h2; exact hij (h1.symm.trans h2)
  have hnull : ∀ d₂ ∈ B, NullMeasurableSet {ω | rankFD F D₂ (X ω) = d₂} P := fun d₂ _ ↦
    hX.nullMeasurable (measurable_rankFD F D₂ (measurableSet_singleton d₂))
  simp_rw [rvRankProb_def]; rw [heq, measureReal_biUnion_finset₀ hdisj hnull]
private lemma dist_le_of_mem_logBin {F x y : ℝ} {D d : ℕ}
    (hF : 1 < F) (hd : d ∈ Icc 1 D) (hx : x ∈ logBin F D d) (hy : y ∈ logBin F D d) :
    dist x y ≤ (F - 1) / (D : ℝ) := by
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  rw [logBin_eq_lNode hd1, Set.mem_Ico] at hx hy
  have ha : 1 ≤ 1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ) := by
    simpa [Nat.cast_sub hd1] using one_le_exp_lNode hF.le D (d - 1)
  have ha0 : 0 < 1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ) := zero_lt_one.trans_le ha
  have hb0 : 0 < 1 + (d : ℝ) * (F - 1) / (D : ℝ) := exp_lNode_pos hF.le D d
  have hlen : lNode F D d - lNode F D (d - 1) ≤ (F - 1) / (D : ℝ) := by
    rw [lNode_sub_one hd1, lNode, ← Real.log_div hb0.ne' ha0.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have hsub : (1 + (d : ℝ) * (F - 1) / (D : ℝ)) / (1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ)) - 1 =
        ((F - 1) / (D : ℝ)) / (1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ)) := by
      rw [div_sub_one ha0.ne']; congr 1; ring
    rw [hsub] at hlog
    exact hlog.trans (div_le_self (div_nonneg (sub_pos.mpr hF).le (Nat.cast_nonneg D)) ha)
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
private lemma integral_exp_neg_mul_sq_sub_const_logBin {F : ℝ} {D d : ℕ} {g : ℝ → ℝ}
    (hF : 1 < F) (hd : d ∈ Icc 1 D) (hg : IntegrableOn g (logBin F D d) volume)
    (hgsq : IntegrableOn (fun x ↦ Real.exp (-x) * g x ^ 2) (logBin F D d) volume) (c' : ℝ) :
    IntegrableOn (fun x ↦ Real.exp (-x) * (g x - c' * Real.exp x) ^ 2) (logBin F D d) volume ∧
      (∫ x in logBin F D d, Real.exp (-x) * (g x - c' * Real.exp x) ^ 2) =
        (∫ x in logBin F D d, Real.exp (-x) * g x ^ 2) -
          2 * c' * (∫ x in logBin F D d, g x) + c' ^ 2 * ((F - 1) / (D : ℝ)) := by
  have hexp_int : IntegrableOn Real.exp (logBin F D d) volume :=
    Real.continuous_exp.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hsub_int : IntegrableOn (fun x ↦ Real.exp (-x) * g x ^ 2 - (2 * c') * g x)
      (logBin F D d) volume := hgsq.sub (hg.const_mul (2 * c'))
  have hpt : (fun x ↦ Real.exp (-x) * (g x - c' * Real.exp x) ^ 2) =
      fun x ↦ (Real.exp (-x) * g x ^ 2 - (2 * c') * g x) + c' ^ 2 * Real.exp x := by
    ext x
    have h1 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (-x) * Real.exp x ^ 2 = Real.exp x := by rw [sq, ← mul_assoc, h1, one_mul]
    calc Real.exp (-x) * (g x - c' * Real.exp x) ^ 2
      _ = Real.exp (-x) * g x ^ 2 - 2 * c' * (Real.exp (-x) * Real.exp x) * g x +
            c' ^ 2 * (Real.exp (-x) * Real.exp x ^ 2) := by ring
      _ = (Real.exp (-x) * g x ^ 2 - (2 * c') * g x) + c' ^ 2 * Real.exp x := by rw [h1, h2]; ring
  refine ⟨hpt ▸ hsub_int.add (hexp_int.const_mul (c' ^ 2)), ?_⟩
  rw [hpt, integral_add hsub_int (hexp_int.const_mul (c' ^ 2)),
    integral_sub hgsq (hg.const_mul (2 * c')), integral_const_mul, integral_const_mul,
    integral_exp_logBin_eq hF hd]
private lemma integral_exp_neg_mul_sq_sub_logBin_le {F : ℝ} {D d : ℕ} {g : ℝ → ℝ}
    (hF : 1 < F) (hd : d ∈ Icc 1 D) (hg : IntegrableOn g (logBin F D d) volume)
    (hgsq : IntegrableOn (fun x ↦ Real.exp (-x) * g x ^ 2) (logBin F D d) volume) (c' : ℝ) :
    let c := ((D : ℝ) / (F - 1)) * ∫ x in logBin F D d, g x
    (∫ x in logBin F D d, Real.exp (-x) * (g x - c * Real.exp x) ^ 2) ≤
      ∫ x in logBin F D d, Real.exp (-x) * (g x - c' * Real.exp x) ^ 2 := by
  intro c
  have hD : 1 ≤ D := (mem_Icc.mp hd).1.trans (mem_Icc.mp hd).2
  have hD0 : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hF1 : 0 < F - 1 := sub_pos.mpr hF
  have hlhs := integral_exp_neg_mul_sq_sub_logBin hF hd hg hgsq
  have hrhs := (integral_exp_neg_mul_sq_sub_const_logBin hF hd hg hgsq c').2
  dsimp only at hlhs
  rw [hlhs, hrhs]
  have hdiff : ((∫ x in logBin F D d, Real.exp (-x) * g x ^ 2) -
        2 * c' * (∫ x in logBin F D d, g x) + c' ^ 2 * ((F - 1) / (D : ℝ))) -
      ((∫ x in logBin F D d, Real.exp (-x) * g x ^ 2) -
        ((D : ℝ) / (F - 1)) * (∫ x in logBin F D d, g x) ^ 2) =
      ((F - 1) / (D : ℝ)) * (c' - c) ^ 2 := by
    dsimp [c]; field_simp [hD0.ne', hF1.ne']; ring
  have hnonneg : 0 ≤ ((F - 1) / (D : ℝ)) * (c' - c) ^ 2 := by positivity
  linarith
private lemma tendsto_sum_residual_logBin_of_continuousOn {F : ℝ} {g₀ : ℝ → ℝ}
    (hF : 1 < F) (hg₀_cont : ContinuousOn g₀ (Set.Icc 0 (Real.log F))) :
    Tendsto (fun D : ℕ ↦ (F - 1) * ∑ d ∈ Icc 1 D,
      ∫ x in logBin F D d, Real.exp (-x) *
        (g₀ x - (((D : ℝ) / (F - 1)) * ∫ y in logBin F D d, g₀ y) * Real.exp x) ^ 2)
      atTop (nhds 0) := by
  let h : ℝ → ℝ := fun x ↦ g₀ x * Real.exp (-x)
  have hF1 : 0 < F - 1 := sub_pos.mpr hF
  have h_cont : ContinuousOn h (Set.Icc 0 (Real.log F)) :=
    hg₀_cont.mul (Real.continuous_exp.comp continuous_neg).continuousOn
  have hunif : UniformContinuousOn h (Set.Icc 0 (Real.log F)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous h_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := √(ε / (2 * (F - 1) ^ 2))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε (by positivity))
  have hδ_sq : (F - 1) ^ 2 * δ ^ 2 < ε := by
    dsimp [δ]; rw [Real.sq_sqrt (div_nonneg hε.le (by positivity))]
    have hne : (F - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hF1.ne'
    have hmul : (F - 1) ^ 2 * (ε / (2 * (F - 1) ^ 2)) = ε / 2 := by field_simp [hne]
    linarith
  obtain ⟨r, hr_pos, hr⟩ := hunif δ hδ
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt ((F - 1) / r)
  refine ⟨max D₀ 1, fun D hD ↦ ?_⟩
  have hD1 : 1 ≤ D := (le_max_right D₀ 1).trans hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
  have hmesh : (F - 1) / (D : ℝ) < r := by
    have hD_gt : (F - 1) / r < (D : ℝ) :=
      hD₀.trans_le (Nat.cast_le.mpr ((le_max_left D₀ 1).trans hD))
    exact (div_lt_iff₀ hD_pos).mpr ((div_lt_iff₀ hr_pos).mp hD_gt |>.trans_eq (mul_comm _ _))
  let c : ℕ → ℝ := fun d ↦ ((D : ℝ) / (F - 1)) * ∫ y in logBin F D d, g₀ y
  have hbin_le : ∀ d ∈ Icc 1 D,
      (∫ x in logBin F D d, Real.exp (-x) * (g₀ x - c d * Real.exp x) ^ 2) ≤
        δ ^ 2 * ((F - 1) / (D : ℝ)) := by
    intro d hd
    have hsub_Icc := logBin_subset_Icc hF hd
    have hg_bin : IntegrableOn g₀ (logBin F D d) volume :=
      hg₀_cont.integrableOn_Icc.mono_set hsub_Icc
    have hexp_bin : IntegrableOn Real.exp (logBin F D d) volume :=
      Real.continuous_exp.continuousOn.integrableOn_Icc.mono_set hsub_Icc
    have hpt_le : ∀ x ∈ logBin F D d,
        Real.exp (-x) * (g₀ x - c d * Real.exp x) ^ 2 ≤ δ ^ 2 * Real.exp x := by
      intro x hx
      have hdiff_eq : h x - c d =
          ((D : ℝ) / (F - 1)) * ∫ y in logBin F D d, (h x - h y) * Real.exp y := by
        have hgy : (fun y ↦ (h x - h y) * Real.exp y) = fun y ↦ h x * Real.exp y - g₀ y := by
          ext y; dsimp [h]
          rw [sub_mul, mul_assoc (g₀ y), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        rw [hgy, integral_sub (hexp_bin.const_mul (h x)) hg_bin, integral_const_mul,
          integral_exp_logBin_eq hF hd]
        dsimp [c]; field_simp [hF1.ne', hD_pos.ne']
      have hnorm_le : ‖∫ y in logBin F D d, (h x - h y) * Real.exp y‖ ≤
          ∫ y in logBin F D d, δ * Real.exp y := by
        refine norm_integral_le_of_norm_le (hexp_bin.const_mul δ) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos y)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos y).le
        exact (hr x (hsub_Icc hx) y (hsub_Icc hy)
          ((dist_le_of_mem_logBin hF hd hx hy).trans_lt hmesh)).le
      rw [integral_const_mul, integral_exp_logBin_eq hF hd] at hnorm_le
      have tabs : |h x - c d| ≤ δ := by
        rw [hdiff_eq, abs_mul, abs_of_pos (div_pos hD_pos hF1)]
        calc ((D : ℝ) / (F - 1)) * ‖∫ y in logBin F D d, (h x - h y) * Real.exp y‖
          _ ≤ ((D : ℝ) / (F - 1)) * (δ * ((F - 1) / (D : ℝ))) :=
            mul_le_mul_of_nonneg_left hnorm_le (div_pos hD_pos hF1).le
          _ = δ := by field_simp [hD_pos.ne', hF1.ne']
      have hsq_id : Real.exp (-x) * (g₀ x - c d * Real.exp x) ^ 2 =
          (h x - c d) ^ 2 * Real.exp x := by
        have hgx : g₀ x = h x * Real.exp x := by
          dsimp [h]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        have h1 : Real.exp (-x) * Real.exp x = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc Real.exp (-x) * (g₀ x - c d * Real.exp x) ^ 2
          _ = Real.exp (-x) * ((h x - c d) * Real.exp x) ^ 2 := by rw [sub_mul, ← hgx]
          _ = (h x - c d) ^ 2 * (Real.exp (-x) * Real.exp x) * Real.exp x := by ring
          _ = (h x - c d) ^ 2 * Real.exp x := by rw [h1, mul_one]
      rw [hsq_id]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_of_pos hδ]; exact tabs)) (Real.exp_pos x).le
    have hcont_lhs : ContinuousOn
        (fun x ↦ Real.exp (-x) * (g₀ x - c d * Real.exp x) ^ 2) (Set.Icc 0 (Real.log F)) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.mul
        ((hg₀_cont.sub (continuousOn_const.mul Real.continuous_exp.continuousOn)).pow 2)
    have hint_lhs : IntegrableOn (fun x ↦ Real.exp (-x) * (g₀ x - c d * Real.exp x) ^ 2)
        (logBin F D d) volume :=
      hcont_lhs.integrableOn_Icc.mono_set hsub_Icc
    refine (setIntegral_mono_on hint_lhs (hexp_bin.const_mul (δ ^ 2))
      measurableSet_Ico hpt_le).trans_eq ?_
    rw [integral_const_mul, integral_exp_logBin_eq hF hd]
  have hsum_le : (F - 1) * (∑ d ∈ Icc 1 D,
      ∫ x in logBin F D d, Real.exp (-x) * (g₀ x - c d * Real.exp x) ^ 2) ≤
        (F - 1) ^ 2 * δ ^ 2 := by
    calc (F - 1) * (∑ d ∈ Icc 1 D,
        ∫ x in logBin F D d, Real.exp (-x) * (g₀ x - c d * Real.exp x) ^ 2)
      _ ≤ (F - 1) * ∑ _d ∈ Icc 1 D, δ ^ 2 * ((F - 1) / (D : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hbin_le) hF1.le
      _ = (F - 1) ^ 2 * δ ^ 2 := by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp [hD_pos.ne']
  have hnonneg : 0 ≤ (F - 1) * ∑ d ∈ Icc 1 D,
      ∫ x in logBin F D d, Real.exp (-x) * (g₀ x - c d * Real.exp x) ^ 2 :=
    mul_nonneg hF1.le (sum_nonneg fun _ _ ↦
      setIntegral_nonneg measurableSet_Ico fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hsum_le.trans_lt hδ_sq
/-- Asymptotic limit of the scaled sum-of-squares deviation for square-integrable periodized
log-densities: if $\widetilde{p} \in L^2([0, \ln F))$, then
$\lim_{D \to \infty} D \cdot E_{F,D}(p) =
  (F - 1) \int_0^{\ln F} e^{-x} (\widetilde{p}(x) - (\ln F)^{-1})^2\,dx$. -/
theorem tendsto_mul_densityGlorqSSD_atTop_of_memLp {F : ℝ} {p : ℝ → ℝ}
    (hF : 1 < F)
    (hp_memLp : MemLp (periodizedLogDensity F p) 2
      (volume.restrict (Set.Ico 0 (Real.log F)))) :
    Tendsto (fun D : ℕ ↦ (D : ℝ) * densityGlorqSSD F D p) atTop
      (nhds ((F - 1) * ∫ x in Set.Ico 0 (Real.log F),
        Real.exp (-x) * (periodizedLogDensity F p x - (Real.log F)⁻¹) ^ 2)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ico 0 (Real.log F))
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let g : ℝ → ℝ := fun x ↦ periodizedLogDensity F p x - (Real.log F)⁻¹
  let I : ℝ := (F - 1) * ∫ x in Set.Ico 0 (Real.log F), Real.exp (-x) * g x ^ 2
  have hF1 : 0 < F - 1 := sub_pos.mpr hF
  have hp_int : IntegrableOn (periodizedLogDensity F p) (Set.Ico 0 (Real.log F)) volume :=
    hp_memLp.integrable one_le_two
  have hg_memLp : MemLp g 2 μ := hp_memLp.sub (memLp_const _)
  have hg_int : IntegrableOn g (Set.Ico 0 (Real.log F)) volume := hg_memLp.integrable one_le_two
  have hg_sq_int : IntegrableOn (fun x ↦ g x ^ 2) (Set.Ico 0 (Real.log F)) volume :=
    hg_memLp.integrable_sq
  have hp_sq : IntegrableOn (fun x ↦ Real.exp (-x) * g x ^ 2) (Set.Ico 0 (Real.log F)) volume := by
    refine hg_sq_int.mono'
      ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
        hg_sq_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)
    nlinarith [sq_nonneg (g x)]
  rw [Metric.tendsto_atTop]; intro ε hε
  have hη : 0 < ε / (4 * (F - 1)) := div_pos hε (by positivity)
  have hg_memLp' : MemLp g (ENNReal.ofReal 2) μ := by simpa using hg_memLp
  obtain ⟨g₀, _, hg₀_l2, hg₀_cont, hg₀_memLp⟩ :=
    hg_memLp'.exists_hasCompactSupport_integral_rpow_sub_le (p := (2 : ℝ)) zero_lt_two hη
  have hg₀_sq_eq : (∫ x in Set.Ico 0 (Real.log F), (g x - g₀ x) ^ 2) ≤ ε / (4 * (F - 1)) := by
    refine le_trans (le_of_eq ?_) hg₀_l2
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hdiff_sq_int : IntegrableOn (fun x ↦ (g x - g₀ x) ^ 2) (Set.Ico 0 (Real.log F)) volume := by
    have hsub_mem : MemLp (fun x ↦ g x - g₀ x) 2 μ := hg_memLp.sub (by simpa using hg₀_memLp)
    exact hsub_mem.integrable_sq
  let c₀ : ℕ → ℕ → ℝ := fun D d ↦ ((D : ℝ) / (F - 1)) * ∫ y in logBin F D d, g₀ y
  let R₀ : ℕ → ℝ := fun D ↦ (F - 1) * ∑ d ∈ Icc 1 D,
    ∫ x in logBin F D d, Real.exp (-x) * (g₀ x - c₀ D d * Real.exp x) ^ 2
  have hR₀_tendsto : Tendsto R₀ atTop (nhds 0) :=
    tendsto_sum_residual_logBin_of_continuousOn hF hg₀_cont.continuousOn
  rw [Metric.tendsto_atTop] at hR₀_tendsto
  obtain ⟨D₀, hD₀⟩ := hR₀_tendsto (ε / 4) (by positivity)
  refine ⟨max D₀ 1, fun D hD ↦ ?_⟩
  have hD1 : 1 ≤ D := (le_max_right D₀ 1).trans hD
  have hR₀_lt : R₀ D < ε / 4 := by
    have hdist := hD₀ D ((le_max_left D₀ 1).trans hD)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self (R₀ D)).trans_lt hdist
  let c : ℕ → ℝ := fun d ↦ ((D : ℝ) / (F - 1)) * (densityRankProb F D p d - glorqProb F D d)
  have hId := sum_completing_square_periodizedLogDensity hF hD1 hp_int hp_sq
  dsimp only at hId
  have hbin_le : ∀ d ∈ Icc 1 D,
      (∫ x in logBin F D d, Real.exp (-x) * (g x - c d * Real.exp x) ^ 2) ≤
        2 * (∫ x in logBin F D d, (g x - g₀ x) ^ 2) +
          2 * (∫ x in logBin F D d, Real.exp (-x) * (g₀ x - c₀ D d * Real.exp x) ^ 2) := by
    intro d hd
    have hsub_Ico := logBin_subset_Ico hF hd
    have hsub_Icc := logBin_subset_Icc hF hd
    have hg_bin : IntegrableOn g (logBin F D d) volume := hg_int.mono_set hsub_Ico
    have hgsq_bin : IntegrableOn (fun x ↦ Real.exp (-x) * g x ^ 2) (logBin F D d) volume :=
      hp_sq.mono_set hsub_Ico
    have hc_eq : c d = ((D : ℝ) / (F - 1)) * ∫ y in logBin F D d, g y := by
      dsimp [c]; rw [integral_sub_inv_log_logBin hF hd hp_int]
    have hopt : (∫ x in logBin F D d, Real.exp (-x) * (g x - c d * Real.exp x) ^ 2) ≤
        ∫ x in logBin F D d, Real.exp (-x) * (g x - c₀ D d * Real.exp x) ^ 2 := by
      rw [hc_eq]
      exact integral_exp_neg_mul_sq_sub_logBin_le hF hd hg_bin hgsq_bin (c₀ D d)
    have hint_mid : IntegrableOn (fun x ↦ Real.exp (-x) * (g x - c₀ D d * Real.exp x) ^ 2)
        (logBin F D d) volume :=
      (integral_exp_neg_mul_sq_sub_const_logBin hF hd hg_bin hgsq_bin (c₀ D d)).1
    have hint_diff : IntegrableOn (fun x ↦ (g x - g₀ x) ^ 2) (logBin F D d) volume :=
      hdiff_sq_int.mono_set hsub_Ico
    have hint_g₀ : IntegrableOn
        (fun x ↦ Real.exp (-x) * (g₀ x - c₀ D d * Real.exp x) ^ 2) (logBin F D d) volume :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
        ((hg₀_cont.continuousOn.sub
          (continuousOn_const.mul Real.continuous_exp.continuousOn)).pow 2)).integrableOn_Icc
        |>.mono_set hsub_Icc
    have hpt : ∀ x ∈ logBin F D d,
        Real.exp (-x) * (g x - c₀ D d * Real.exp x) ^ 2 ≤
          2 * (g x - g₀ x) ^ 2 +
            2 * (Real.exp (-x) * (g₀ x - c₀ D d * Real.exp x) ^ 2) := by
      intro x hx
      have hx0 : 0 ≤ x := (hsub_Ico hx).1
      have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos _
      have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0)
      have hsq_le : (g x - c₀ D d * Real.exp x) ^ 2 ≤
          2 * (g x - g₀ x) ^ 2 + 2 * (g₀ x - c₀ D d * Real.exp x) ^ 2 := by
        nlinarith [sq_nonneg ((g x - g₀ x) - (g₀ x - c₀ D d * Real.exp x))]
      have h1 : Real.exp (-x) * (g x - c₀ D d * Real.exp x) ^ 2 ≤
          2 * (Real.exp (-x) * (g x - g₀ x) ^ 2) +
            2 * (Real.exp (-x) * (g₀ x - c₀ D d * Real.exp x) ^ 2) := by nlinarith
      nlinarith [sq_nonneg (g x - g₀ x)]
    have hadd_int : IntegrableOn
        (fun x ↦ 2 * (g x - g₀ x) ^ 2 +
          2 * (Real.exp (-x) * (g₀ x - c₀ D d * Real.exp x) ^ 2)) (logBin F D d) volume :=
      (hint_diff.const_mul 2).add (hint_g₀.const_mul 2)
    have hmono := setIntegral_mono_on hint_mid hadd_int measurableSet_Ico hpt
    rw [integral_add (hint_diff.const_mul 2) (hint_g₀.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    exact hopt.trans hmono
  have hsum_diff : (∑ d ∈ Icc 1 D, ∫ x in logBin F D d, (g x - g₀ x) ^ 2) =
      ∫ x in Set.Ico 0 (Real.log F), (g x - g₀ x) ^ 2 := by
    rw [← biUnion_logBin_eq_Ico hF hD1,
      integral_biUnion_finset (Icc 1 D) (fun d _ ↦ measurableSet_logBin F D d)
        (pairwiseDisjoint_logBin hF.le D)
        (fun d hd ↦ hdiff_sq_int.mono_set (logBin_subset_Ico hF hd))]
  have hsum_le : I - (D : ℝ) * densityGlorqSSD F D p ≤
      2 * (F - 1) * (∫ x in Set.Ico 0 (Real.log F), (g x - g₀ x) ^ 2) + 2 * R₀ D := by
    rw [show I - (D : ℝ) * densityGlorqSSD F D p = (F - 1) * ∑ d ∈ Icc 1 D,
        ∫ x in logBin F D d, Real.exp (-x) * (g x - c d * Real.exp x) ^ 2 from hId]
    calc (F - 1) * ∑ d ∈ Icc 1 D,
          ∫ x in logBin F D d, Real.exp (-x) * (g x - c d * Real.exp x) ^ 2
      _ ≤ (F - 1) * ∑ d ∈ Icc 1 D,
            (2 * (∫ x in logBin F D d, (g x - g₀ x) ^ 2) +
              2 * (∫ x in logBin F D d, Real.exp (-x) * (g₀ x - c₀ D d * Real.exp x) ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hbin_le) hF1.le
      _ = 2 * (F - 1) * (∑ d ∈ Icc 1 D, ∫ x in logBin F D d, (g x - g₀ x) ^ 2) + 2 * R₀ D := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]; dsimp [R₀]; ring
      _ = 2 * (F - 1) * (∫ x in Set.Ico 0 (Real.log F), (g x - g₀ x) ^ 2) + 2 * R₀ D := by
        rw [hsum_diff]
  have hterm1 : 2 * (F - 1) * (∫ x in Set.Ico 0 (Real.log F), (g x - g₀ x) ^ 2) ≤ ε / 2 := by
    calc 2 * (F - 1) * (∫ x in Set.Ico 0 (Real.log F), (g x - g₀ x) ^ 2)
      _ ≤ 2 * (F - 1) * (ε / (4 * (F - 1))) :=
        mul_le_mul_of_nonneg_left hg₀_sq_eq (by positivity)
      _ = ε / 2 := by field_simp [hF1.ne']; ring
  have hnonneg : 0 ≤ I - (D : ℝ) * densityGlorqSSD F D p :=
    sub_nonneg.mpr (mul_densityGlorqSSD_le_integral hF hD1 hp_int hp_sq)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hnonneg]
  linarith
/-- Asymptotic limit of the scaled sum-of-squares deviation for Riemann-integrable periodized
log-densities: if $\widetilde{p}$ is Riemann integrable on $[0, \ln F]$, then
$\lim_{D \to \infty} D \cdot E_{F,D}(p) =
  (F - 1) \int_0^{\ln F} e^{-x} (\widetilde{p}(x) - (\ln F)^{-1})^2\,dx$. -/
theorem tendsto_mul_densityGlorqSSD_atTop_of_isRiemannIntegrableOn {F : ℝ} {p : ℝ → ℝ}
    (hF : 1 < F)
    (hRiem : MeasureTheory.IsRiemannIntegrableOn (periodizedLogDensity F p) 0 (Real.log F)) :
    Tendsto (fun D : ℕ ↦ (D : ℝ) * densityGlorqSSD F D p) atTop
      (nhds ((F - 1) * ∫ x in Set.Ico 0 (Real.log F),
        Real.exp (-x) * (periodizedLogDensity F p x - (Real.log F)⁻¹) ^ 2)) := by
  have hlogF : 0 < Real.log F := Real.log_pos hF
  obtain ⟨C, _, hC⟩ := hRiem.exists_bound_Icc hlogF
  have hmeas : AEStronglyMeasurable (periodizedLogDensity F p)
      (volume.restrict (Set.Ico 0 (Real.log F))) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact hRiem.aestronglyMeasurable_Ioc hlogF
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ico 0 (Real.log F))) := ⟨by simp⟩
  have hp_memLp : MemLp (periodizedLogDensity F p) 2
      (volume.restrict (Set.Ico 0 (Real.log F))) := by
    refine MemLp.of_bound hmeas C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [Real.norm_eq_abs]
    exact hC x (Set.Ico_subset_Icc_self hx)
  exact tendsto_mul_densityGlorqSSD_atTop_of_memLp hF hp_memLp
/-- Asymptotic limit of the scaled sum-of-squares deviation: if $\widetilde{p}$ is continuous on
$[0, \ln F]$, then
$\lim_{D \to \infty} D \cdot E_{F,D}(p) =
  (F - 1) \int_0^{\ln F} e^{-x} (\widetilde{p}(x) - (\ln F)^{-1})^2\,dx$. -/
theorem tendsto_mul_densityGlorqSSD_atTop {F : ℝ} {p : ℝ → ℝ}
    (hF : 1 < F) (hcont : ContinuousOn (periodizedLogDensity F p) (Set.Icc 0 (Real.log F))) :
    Tendsto (fun D : ℕ ↦ (D : ℝ) * densityGlorqSSD F D p) atTop
      (nhds ((F - 1) * ∫ x in Set.Ico 0 (Real.log F),
        Real.exp (-x) * (periodizedLogDensity F p x - (Real.log F)⁻¹) ^ 2)) :=
  tendsto_mul_densityGlorqSSD_atTop_of_isRiemannIntegrableOn hF
    (MeasureTheory.isRiemannIntegrableOn_of_continuousOn hcont)
/-- Asymptotic limit of the scaled sum-of-squares deviation for a random variable $X$ whose
logarithm has density $p$ with $\widetilde{p} \in L^2([0, \ln F))$. -/
theorem tendsto_mul_rvGlorqSSD_atTop_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {F : ℝ} {p : ℝ → ℝ} (hF : 1 < F)
    (hX : AEMeasurable X P) (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hmap : P.map X = (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map Real.exp)
    (hp_memLp : MemLp (periodizedLogDensity F p) 2
      (volume.restrict (Set.Ico 0 (Real.log F)))) :
    Tendsto (fun D : ℕ ↦ (D : ℝ) * rvGlorqSSD F D X P) atTop
      (nhds ((F - 1) * ∫ x in Set.Ico 0 (Real.log F),
        Real.exp (-x) * (periodizedLogDensity F p x - (Real.log F)⁻¹) ^ 2)) := by
  simp_rw [rvGlorqSSD_eq_densityGlorqSSD hF hX hp_nonneg hp_int hmap]
  exact tendsto_mul_densityGlorqSSD_atTop_of_memLp hF hp_memLp
/-- Asymptotic limit of the scaled sum-of-squares deviation for a random variable $X$ whose
logarithm has density $p$ with $\widetilde{p}$ Riemann integrable on $[0, \ln F]$. -/
theorem tendsto_mul_rvGlorqSSD_atTop_of_isRiemannIntegrableOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {F : ℝ} {p : ℝ → ℝ} (hF : 1 < F)
    (hX : AEMeasurable X P) (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hmap : P.map X = (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map Real.exp)
    (hRiem : MeasureTheory.IsRiemannIntegrableOn (periodizedLogDensity F p) 0 (Real.log F)) :
    Tendsto (fun D : ℕ ↦ (D : ℝ) * rvGlorqSSD F D X P) atTop
      (nhds ((F - 1) * ∫ x in Set.Ico 0 (Real.log F),
        Real.exp (-x) * (periodizedLogDensity F p x - (Real.log F)⁻¹) ^ 2)) := by
  simp_rw [rvGlorqSSD_eq_densityGlorqSSD hF hX hp_nonneg hp_int hmap]
  exact tendsto_mul_densityGlorqSSD_atTop_of_isRiemannIntegrableOn hF hRiem
end Papers.arxiv_2308_07773
