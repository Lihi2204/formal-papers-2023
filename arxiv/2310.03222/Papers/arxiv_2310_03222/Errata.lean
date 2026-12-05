module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Wesley Pegden, "The Bright
   Side of Simple Heuristics for the TSP", arXiv:2310.03222, https://arxiv.org/abs/2310.03222v2,
   DOI: https://doi.org/10.37236/12651. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03222.Defs
public import Papers.arxiv_2310_03222.Greedy
public import Papers.arxiv_2310_03222.Warnke

import Mathlib.Probability.ProductMeasure

/-!
# Statement-Discrepancy Counterexamples

This module formalizes three counterexamples documenting omitted hypotheses in the literal
statements of `arXiv:2310.03222v2` (*"The Bright Side of Simple Heuristics for the TSP"* by Alan
Frieze and Wesley Pegden).

## Main declarations

* `Papers.arxiv_2310_03222.counterexample_warnke_missing_c_le_d`
* `Papers.arxiv_2310_03222.CantorQuarter`, `Papers.arxiv_2310_03222.cantorQuarterMeasure`,
  `Papers.arxiv_2310_03222.cantorQuarter_isDiamAhlforsRegularWith`,
  `Papers.arxiv_2310_03222.cantorQuarter_isDiamAhlforsRegular`,
  `Papers.arxiv_2310_03222.instIsAhlforsRegularCantorQuarter`,
  `Papers.arxiv_2310_03222.cantorQuarter_refutes_upper_bound`,
  `Papers.arxiv_2310_03222.counterexample_theorem2_missing_one_lt_d`
* `Papers.arxiv_2310_03222.SheetedSquare`, `Papers.arxiv_2310_03222.sheetedMeasure`,
  `Papers.arxiv_2310_03222.not_isFiniteMeasure_sheetedMeasure`,
  `Papers.arxiv_2310_03222.sheetedSquare_isDiamAhlforsRegularWith`,
  `Papers.arxiv_2310_03222.sheetedSquare_isDiamAhlforsRegular`,
  `Papers.arxiv_2310_03222.sheetedSquare_refutes_upper_bound`,
  `Papers.arxiv_2310_03222.counterexample_theorem2_missing_isFiniteMeasure`

## Source correspondence

* `main.tex` (`arXiv:2310.03222v2`):
  - `main.tex:194-205`: `counterexample_warnke_missing_c_le_d`.
  - `main.tex:172-174`: `counterexample_theorem2_missing_one_lt_d`,
    `counterexample_theorem2_missing_isFiniteMeasure`.

## Formalization Notes

* `main.tex:194-205` (`arXiv:2310.03222v2`): omits `∀ k, c k ≤ d k` from Lutz
  Warnke, *"On the method of typical bounded differences"*, Combinatorics, Probability and
  Computing 25(2) (2016), Theorem 2, p. 272 (`0 < c_k ≤ d_k`); refuted by
  `counterexample_warnke_missing_c_le_d`.
* `main.tex:172-174` (`arXiv:2310.03222v2`): omits `1 < d` (stated in prose at
  `main.tex:148, 156, 243` and used in `main.tex:239-246`); refuted for `d = 1 / 2` on a compact
  probability metric space by `counterexample_theorem2_missing_one_lt_d`.
* `main.tex:172-174` (`arXiv:2310.03222v2`): under `\eqref{e.ahlfors}`, omits
  `[IsFiniteMeasure μ]` (used implicitly in `\eqref{e.ballbound}` at `main.tex:232-236`); refuted
  for `d = 2 > 1` on a bounded Borel metric space by
  `counterexample_theorem2_missing_isFiniteMeasure`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_03222

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Random-Variable Counterexample to Warnke's Bound Without `c ≤ d` -/

/-- **Random-variable counterexample without `∀ k, c k ≤ d k`.**
There exist a probability space `(Ω, P)`, a measurable coordinate space `Λ : Fin 1 → Type`, an
independent measurable family `X : ∀ j, Ω → Λ j`, a measurable event `Γ`, a measurable observable
`f`, parameters `c, d, γ : Fin 1 → ℝ` with `0 < c k`, `0 ≤ d k`, and `γ k ∈ (0, 1)`, and a threshold
`0 < t` satisfying `HasTypicalBoundedDifferences f Γ c d` while strictly violating the concentration
inequality when `c 0 ≤ d 0` is omitted. -/
theorem counterexample_warnke_missing_c_le_d :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Λ : Fin 1 → Type) (_ : ∀ j, MeasurableSpace (Λ j))
      (X : ∀ j, Ω → Λ j) (Γ : Set (∀ j, Λ j)) (f : (∀ j, Λ j) → ℝ)
      (c d γ : Fin 1 → ℝ) (t : ℝ),
      (∀ j, Measurable (X j)) ∧ ProbabilityTheory.iIndepFun X P ∧
      MeasurableSet Γ ∧ Measurable f ∧
      (∀ k, 0 < c k) ∧ (∀ k, 0 ≤ d k) ∧ (∀ k, γ k ∈ Set.Ioo (0 : ℝ) 1) ∧ 0 < t ∧
      HasTypicalBoundedDifferences f Γ c d ∧
      2 * Real.exp (-t ^ 2 / (2 * ∑ k : Fin 1, (c k + γ k * (d k - c k)) ^ 2)) +
        P.real {ω | (fun j ↦ X j ω) ∉ Γ} * ∑ k : Fin 1, (γ k)⁻¹ <
          P.real {ω | t ≤ |f (fun j ↦ X j ω) - ∫ ω', f (fun j ↦ X j ω') ∂P|} := by
  obtain ⟨μ, hprob, Γ, f, c, d, γ, t, hΓ, hf, hc, hd, hlip, hγ, ht_nn, hlt⟩ :=
    exists_counterexample_without_le
  have ht_pos : 0 < t := by
    rcases ht_nn.eq_or_lt with rfl | hpos
    · exfalso
      have hprob_le : (Measure.pi μ).real {x | (0 : ℝ) ≤ |f x - ∫ y, f y ∂Measure.pi μ|} ≤ 1 :=
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      have hbad_nn : 0 ≤ (Measure.pi μ).real Γᶜ * ∑ k : Fin 1, (γ k)⁻¹ :=
        mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hγ k).1.le)
      have hexp0 :
          2 * Real.exp (-(0 : ℝ) ^ 2 / (2 * ∑ k : Fin 1, (c k + γ k * (d k - c k)) ^ 2)) = 2 := by
        simp
      linarith
    · exact hpos
  let Λ : Fin 1 → Type := fun _ ↦ Bool
  exact ⟨∀ j : Fin 1, Λ j, inferInstance, Measure.pi μ, inferInstance, Λ, inferInstance,
    fun j ω ↦ ω j, Γ, f, c, d, γ, t, fun j ↦ measurable_pi_apply j,
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id, hΓ, hf, hc, hd, hγ, ht_pos, hlip, hlt⟩

/-! ### 2. Shared Metric Diameter and Tour-Length Lower-Bound Helpers -/

private lemma diam_univ_eq_of_forall_dist_le {M : Type*} [MetricSpace M] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hle : ∀ x y : M, dist x y ≤ Δ) {x₀ y₀ : M} (hpair : dist x₀ y₀ = Δ) :
    Bornology.IsBounded (Set.univ : Set M) ∧ Metric.diam (Set.univ : Set M) = Δ := by
  have hbd : Bornology.IsBounded (Set.univ : Set M) :=
    Metric.isBounded_iff.mpr ⟨Δ, fun x _ y _ ↦ hle x y⟩
  refine ⟨hbd, le_antisymm (Metric.diam_le_of_forall_dist_le hΔ fun x _ y _ ↦ hle x y) ?_⟩
  exact hpair ▸ Metric.dist_le_diam_of_mem hbd (Set.mem_univ x₀) (Set.mem_univ y₀)

private lemma two_mul_dist_le_euclideanTourLength_add_two {M : Type*} [PseudoMetricSpace M] :
    ∀ (m : ℕ) (pts : Fin (m + 2) → M),
      2 * dist (pts ⟨0, by omega⟩) (pts ⟨1, by omega⟩) ≤ ProbabilityTheory.euclideanTourLength pts
  | 0, pts => (ProbabilityTheory.euclideanTourLength_two pts).symm.le
  | m + 1, pts => by
      have ih := two_mul_dist_le_euclideanTourLength_add_two m
        (pts ∘ (Fin.last (m + 2)).succAbove)
      have hdel := ProbabilityTheory.euclideanTourLength_comp_succAbove_le pts (Fin.last (m + 2))
      have h0 : (Fin.last (m + 2)).succAbove ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
      have h1 : (Fin.last (m + 2)).succAbove ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
      simpa only [Function.comp_apply, h0, h1] using ih.trans hdel

private lemma two_mul_dist_le_cycleTourLength {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (hn : 2 ≤ n) (pts : Fin n → M) (σ : Equiv.Perm (Fin n)) :
    2 * dist (pts ⟨0, by omega⟩) (pts ⟨1, by omega⟩) ≤ ProbabilityTheory.cycleTourLength pts σ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact (two_mul_dist_le_euclideanTourLength_add_two m pts).trans
    (ProbabilityTheory.euclideanTourLength_le_cycleTourLength pts σ)

/-! ### 3. Counterexample Without `1 < d`: Base-`4` Cantor Ultrametric (`d = 1 / 2`) -/

section CantorQuarterCounterexample

/-- The base-`4` Cantor ultrametric space on binary sequences `ℕ → Bool`, where distinct sequences
first differing at index `m` have distance `(1 / 4) ^ m`. -/
@[ext]
structure CantorQuarter where
  /-- Underlying binary sequence of a point in `CantorQuarter`. -/
  seq : ℕ → Bool

/-- Base-`4` Cantor ultrametric distance on `CantorQuarter`: `0` on the diagonal and `(1 / 4) ^ m`
at the least index `m` where `x.seq m ≠ y.seq m`. -/
noncomputable instance instDistCantorQuarter : Dist CantorQuarter where
  dist x y := by
    classical
    exact if h : x = y then 0 else
      (1 / 4 : ℝ) ^ Nat.find (Function.ne_iff.mp (mt CantorQuarter.ext h))

private lemma exists_seq_ne {x y : CantorQuarter} (h : x ≠ y) : ∃ k : ℕ, x.seq k ≠ y.seq k :=
  Function.ne_iff.mp (mt CantorQuarter.ext h)

private lemma cantorDist_self (x : CantorQuarter) : dist x x = 0 := by simp [dist]

private lemma cantorDist_of_ne {x y : CantorQuarter} (h : x ≠ y) :
    dist x y = (1 / 4 : ℝ) ^ Nat.find (exists_seq_ne h) := by simp [dist, h]

private lemma cantorDist_nonneg (x y : CantorQuarter) : 0 ≤ dist x y := by
  by_cases h : x = y
  · simp [h, cantorDist_self]
  · rw [cantorDist_of_ne h]; positivity

private lemma cantorDist_le_max (x y z : CantorQuarter) :
    dist x z ≤ max (dist x y) (dist y z) := by
  by_cases hxz : x = z
  · rw [hxz, cantorDist_self]; exact le_max_of_le_left (cantorDist_nonneg z y)
  · by_cases hxy : x = y
    · rw [← hxy]; exact le_max_right _ _
    · by_cases hyz : y = z
      · rw [hyz]; exact le_max_left _ _
      · rw [cantorDist_of_ne hxz, cantorDist_of_ne hxy, cantorDist_of_ne hyz]
        set mxz := Nat.find (exists_seq_ne hxz)
        set mxy := Nat.find (exists_seq_ne hxy)
        set myz := Nat.find (exists_seq_ne hyz)
        have hmin : min mxy myz ≤ mxz := by
          by_contra hlt; push Not at hlt
          have h1 : x.seq mxz = y.seq mxz := Decidable.not_not.mp
            (Nat.find_min (exists_seq_ne hxy) (lt_of_lt_of_le hlt (min_le_left _ _)))
          have h2 : y.seq mxz = z.seq mxz := Decidable.not_not.mp
            (Nat.find_min (exists_seq_ne hyz) (lt_of_lt_of_le hlt (min_le_right _ _)))
          exact Nat.find_spec (exists_seq_ne hxz) (h1.trans h2)
        rcases min_le_iff.mp hmin with hle | hle
        · exact le_max_of_le_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)
        · exact le_max_of_le_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)

/-- Base-`4` ultrametric `MetricSpace` instance on `CantorQuarter`. -/
noncomputable instance instMetricSpaceCantorQuarter : MetricSpace CantorQuarter where
  dist := dist
  dist_self := by exact cantorDist_self
  dist_comm x y := by
    by_cases h : x = y
    · rw [h]
    · rw [cantorDist_of_ne h, cantorDist_of_ne (Ne.symm h)]
      exact congrArg _ (Nat.find_congr' ne_comm)
  dist_triangle x y z := by
    exact (cantorDist_le_max x y z).trans (max_le
      (le_add_of_nonneg_right (cantorDist_nonneg y z))
      (le_add_of_nonneg_left (cantorDist_nonneg x y)))
  edist x y := ENNReal.ofReal (dist x y)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne; rw [cantorDist_of_ne hne] at h
    linarith [show (0 : ℝ) < (1 / 4 : ℝ) ^ Nat.find (exists_seq_ne hne) by positivity]

/-- Strong triangle (ultrametric) inequality on `CantorQuarter`. -/
theorem dist_cantorQuarter_le_max (x y z : CantorQuarter) :
    dist x z ≤ max (dist x y) (dist y z) :=
  cantorDist_le_max x y z

private def cantorPoint (k : ℕ) : CantorQuarter := ⟨fun m ↦ decide (m + 1 = k)⟩

private lemma cantorPoint_injective : Function.Injective cantorPoint := by
  intro a b hab
  have hseq := congrArg CantorQuarter.seq hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rfl
    · have h := congrFun hseq (b - 1); simp [cantorPoint, Nat.sub_add_cancel hb] at h
  · have h := congrFun hseq (a - 1)
    simp only [cantorPoint, Nat.sub_add_cancel ha, decide_true, true_eq_decide_iff] at h
    omega

private lemma dist_cantorPoint_zero_one : dist (cantorPoint 0) (cantorPoint 1) = 1 := by
  have hne : cantorPoint 0 ≠ cantorPoint 1 := cantorPoint_injective.ne (by decide)
  rw [cantorDist_of_ne hne,
    (Nat.find_eq_zero (exists_seq_ne hne)).mpr (by simp [cantorPoint]), pow_zero]

/-- `CantorQuarter` has at least two distinct points. -/
instance instNontrivialCantorQuarter : Nontrivial CantorQuarter :=
  ⟨cantorPoint 0, cantorPoint 1, cantorPoint_injective.ne (by decide)⟩

/-- `CantorQuarter` is metrically bounded with `Metric.diam Set.univ = 1`. -/
theorem isBounded_and_diam_cantorQuarter :
    Bornology.IsBounded (Set.univ : Set CantorQuarter) ∧
      Metric.diam (Set.univ : Set CantorQuarter) = 1 := by
  refine diam_univ_eq_of_forall_dist_le zero_le_one (fun x y ↦ ?_) dist_cantorPoint_zero_one
  by_cases h : x = y
  · simp [h]
  · rw [cantorDist_of_ne h]; exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma continuous_cantorQuarter_mk : Continuous CantorQuarter.mk := by
  rw [continuous_iff_continuousAt]; intro s; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 4 : ℝ) < 1)
  have hnhds : ((Finset.range (m + 1) : Set ℕ).pi fun k ↦ ({s k} : Set Bool)) ∈ 𝓝 s :=
    set_pi_mem_nhds (Finset.finite_toSet _) fun k _ ↦
      (isOpen_discrete ({s k} : Set Bool)).mem_nhds rfl
  refine Filter.mem_of_superset hnhds fun t ht ↦ ?_
  change dist (CantorQuarter.mk t) (CantorQuarter.mk s) < ε
  by_cases hts : CantorQuarter.mk t = CantorQuarter.mk s
  · simpa [hts] using hε
  · rw [cantorDist_of_ne hts]
    have hge : m + 1 ≤ Nat.find (exists_seq_ne hts) := by
      by_contra hlt; push Not at hlt
      have heq : t (Nat.find (exists_seq_ne hts)) = s (Nat.find (exists_seq_ne hts)) :=
        Set.mem_singleton_iff.mp (ht _ (Finset.mem_range.mpr hlt))
      exact Nat.find_spec (exists_seq_ne hts) heq
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt hm

/-- `CantorQuarter` is compact as the continuous image of `ℕ → Bool`. -/
instance instCompactSpaceCantorQuarter : CompactSpace CantorQuarter :=
  ⟨(Function.Surjective.range_eq (f := CantorQuarter.mk) fun x ↦ ⟨x.seq, rfl⟩) ▸
    isCompact_range continuous_cantorQuarter_mk⟩

/-- Borel `MeasurableSpace` instance on `CantorQuarter`. -/
noncomputable instance instMeasurableSpaceCantorQuarter : MeasurableSpace CantorQuarter :=
  borel CantorQuarter

/-- `BorelSpace` instance on `CantorQuarter`. -/
instance instBorelSpaceCantorQuarter : BorelSpace CantorQuarter := ⟨rfl⟩

private noncomputable def fairCoinNat : ℕ → Measure Bool :=
  fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private instance instIsProbFairCoinNat (k : ℕ) : IsProbabilityMeasure (fairCoinNat k) := by
  dsimp [fairCoinNat]; infer_instance

private lemma fairCoinNat_singleton (k : ℕ) (b : Bool) :
    fairCoinNat k {b} = ENNReal.ofReal (1 / 2) := by
  dsimp [fairCoinNat]
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false) (by decide) rfl,
      ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
    congr 1; ext; simp [unitInterval.coe_symm_eq]; norm_num
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl (by decide),
      ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
    congr 1

/-- Fair product Bernoulli measure on `CantorQuarter`, pushed forward from `ℕ → Bool`. -/
noncomputable def cantorQuarterMeasure : Measure CantorQuarter :=
  (Measure.infinitePi fairCoinNat).map CantorQuarter.mk

/-- `cantorQuarterMeasure` is a Borel probability measure on `CantorQuarter`. -/
instance instIsProbabilityMeasureCantorQuarterMeasure :
    IsProbabilityMeasure cantorQuarterMeasure :=
  (Measure.isProbabilityMeasure_map_iff
    continuous_cantorQuarter_mk.measurable.aemeasurable).mpr inferInstance

private lemma preimage_ball_cantorQuarter (p : CantorQuarter) {r : ℝ} {m : ℕ}
    (hr_low : (1 / 4 : ℝ) ^ (m + 1) < r) (hr_up : r ≤ (1 / 4 : ℝ) ^ m) :
    CantorQuarter.mk ⁻¹' Metric.ball p r =
      (Finset.range (m + 1) : Set ℕ).pi fun k ↦ ({p.seq k} : Set Bool) := by
  ext s
  simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
    Set.mem_singleton_iff]
  refine ⟨fun hdist k hk ↦ ?_, fun hpref ↦ ?_⟩
  · by_contra hne_k
    have hne : CantorQuarter.mk s ≠ p := fun heq ↦
      hne_k (congrFun (congrArg CantorQuarter.seq heq) k)
    rw [cantorDist_of_ne hne] at hdist
    have hfind_le : Nat.find (exists_seq_ne hne) ≤ m :=
      (Nat.find_min' (exists_seq_ne hne) hne_k).trans (by omega)
    linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hfind_le]
  · by_cases hne : CantorQuarter.mk s = p
    · rw [hne, dist_self]; exact lt_of_le_of_lt (by positivity) hr_low
    · rw [cantorDist_of_ne hne]
      have hge : m + 1 ≤ Nat.find (exists_seq_ne hne) := by
        by_contra hlt; push Not at hlt; exact Nat.find_spec (exists_seq_ne hne) (hpref _ hlt)
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hge).trans_lt hr_low

private lemma sqrt_quarter_pow (k : ℕ) : Real.sqrt ((1 / 4 : ℝ) ^ k) = (1 / 2 : ℝ) ^ k := by
  have heq : (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  rw [heq, Real.sqrt_sq (by positivity)]

/-- `cantorQuarterMeasure` is `(1 / 2)`-Ahlfors regular up to diameter with constants `1 / 2`
and `1`. -/
theorem cantorQuarter_isDiamAhlforsRegularWith :
    IsDiamAhlforsRegularWith cantorQuarterMeasure (1 / 2) (1 / 2) 1 := by
  obtain ⟨hbd, hdiam⟩ := isBounded_and_diam_cantorQuarter
  rw [isDiamAhlforsRegularWith_iff_of_isBounded hbd, hdiam]
  refine ⟨by norm_num, by norm_num, fun p r hr0 hr1 ↦ ?_⟩
  classical
  have hex : ∃ k : ℕ, (1 / 4 : ℝ) ^ (k + 1) < r := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr0 (by norm_num : (1 / 4 : ℝ) < 1)
    exact ⟨k, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)).trans_lt hk⟩
  set m : ℕ := Nat.find hex
  have hm_low : (1 / 4 : ℝ) ^ (m + 1) < r := Nat.find_spec hex
  have hm_up : r ≤ (1 / 4 : ℝ) ^ m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmp
    · simpa [hm0] using hr1
    · have hmin : ¬ (1 / 4 : ℝ) ^ (m - 1 + 1) < r := Nat.find_min hex (Nat.sub_lt hmp zero_lt_one)
      rw [Nat.sub_add_cancel hmp] at hmin; exact not_lt.mp hmin
  have hmeas_ball : cantorQuarterMeasure (Metric.ball p r) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
    rw [cantorQuarterMeasure,
      Measure.map_apply continuous_cantorQuarter_mk.measurable Metric.isOpen_ball.measurableSet,
      preimage_ball_cantorQuarter p hm_low hm_up,
      Measure.infinitePi_pi fairCoinNat fun k _ ↦ MeasurableSet.singleton (p.seq k)]
    simp_rw [fairCoinNat_singleton, Finset.prod_const, Finset.card_range,
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hmeas_ball, ← Real.sqrt_eq_rpow]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · have h1 : Real.sqrt r ≤ (1 / 2 : ℝ) ^ m := (sqrt_quarter_pow m) ▸ Real.sqrt_le_sqrt hm_up
    linarith [show (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (m + 1) by ring]
  · have h2 : (1 / 2 : ℝ) ^ (m + 1) ≤ Real.sqrt r :=
      (sqrt_quarter_pow (m + 1)) ▸ Real.sqrt_le_sqrt hm_low.le
    linarith

/-- `cantorQuarterMeasure` satisfies `IsDiamAhlforsRegular cantorQuarterMeasure (1 / 2)`. -/
theorem cantorQuarter_isDiamAhlforsRegular :
    IsDiamAhlforsRegular cantorQuarterMeasure (1 / 2) :=
  cantorQuarter_isDiamAhlforsRegularWith.isDiamAhlforsRegular

/-- Canonical `MeasureTheory.IsAhlforsRegular (1 / 2)` instance for `cantorQuarterMeasure`. -/
instance instIsAhlforsRegularCantorQuarter :
    MeasureTheory.IsAhlforsRegular (1 / 2) cantorQuarterMeasure :=
  cantorQuarter_isDiamAhlforsRegularWith.toMeasureTheory_isAhlforsRegular (by norm_num)
    isBounded_and_diam_cantorQuarter.1

/-- `CantorQuarter` has a second-countable topology. -/
instance instSecondCountableTopologyCantorQuarter : SecondCountableTopology CantorQuarter :=
  cantorQuarter_isDiamAhlforsRegularWith.secondCountableTopology isBounded_and_diam_cantorQuarter.1

/-- On `CantorQuarter` (`d = 1 / 2`), for every `C : ℝ` and `n₀ : ℕ` there exist `n ≥ max n₀ 3` and
an injective `n`-point configuration on which Nearest-Neighbor and Greedy tours exist and **every**
cyclic tour has length at least `2 > C * (n : ℝ) ^ (1 - 1 / (1 / 2 : ℝ))`. -/
theorem cantorQuarter_refutes_upper_bound (C : ℝ) (n₀ : ℕ) :
    ∃ n : ℕ, n₀ ≤ n ∧ 3 ≤ n ∧ ∃ pts : Fin n → CantorQuarter,
      Function.Injective pts ∧
      (∃ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ) ∧
      (∃ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ) ∧
      ∀ σ : Equiv.Perm (Fin n),
        C * (n : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) < ProbabilityTheory.cycleTourLength pts σ := by
  let n : ℕ := max (max n₀ 3) (Nat.floor (max 0 C) + 1)
  have hn₀ : n₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn3 : 3 ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hC_lt : C < (n : ℝ) :=
    (le_max_right 0 C).trans_lt ((Nat.lt_floor_add_one (max 0 C)).trans_le
      (by exact_mod_cast le_max_right (max n₀ 3) (Nat.floor (max 0 C) + 1)))
  let pts : Fin n → CantorQuarter := fun k ↦ cantorPoint k.1
  refine ⟨n, hn₀, hn3, pts, cantorPoint_injective.comp Fin.val_injective,
    exists_isNearestNeighborTour pts, exists_isGreedyTour hn3 pts, fun σ ↦ ?_⟩
  have htour_ge : (2 : ℝ) ≤ ProbabilityTheory.cycleTourLength pts σ := by
    simpa [pts, dist_cantorPoint_zero_one] using two_mul_dist_le_cycleTourLength (by omega) pts σ
  have hbound_lt : C * (n : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) < 1 := by
    rw [show (1 : ℝ) - 1 / (1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (div_lt_one hn_pos).mpr hC_lt
  linarith

/-- **Counterexample without `1 < d`.**
There exist a nontrivial compact second-countable Borel metric space `M`, a Borel probability
measure `μ` on `M`, and a dimension `0 < d < 1` (`d = 1 / 2`) satisfying both
`IsDiamAhlforsRegular μ d` and `MeasureTheory.IsAhlforsRegular d μ`, yet violating the upper bound
`C * (n : ℝ) ^ (1 - 1 / d)` on injective `n`-point configurations for all `C : ℝ` and `n₀ : ℕ`. -/
theorem counterexample_theorem2_missing_one_lt_d :
    ∃ (M : Type) (_ : MetricSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M)
      (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : Nontrivial M)
      (μ : Measure M) (_ : IsProbabilityMeasure μ) (d : ℝ),
      0 < d ∧ d < 1 ∧ Bornology.IsBounded (Set.univ : Set M) ∧
      IsDiamAhlforsRegular μ d ∧ MeasureTheory.IsAhlforsRegular d μ ∧
      ∀ (C : ℝ) (n₀ : ℕ), ∃ n : ℕ, n₀ ≤ n ∧ 3 ≤ n ∧ ∃ pts : Fin n → M,
        Function.Injective pts ∧
        (∃ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ) ∧
        (∃ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ) ∧
        ∀ σ : Equiv.Perm (Fin n),
          C * (n : ℝ) ^ (1 - 1 / d) < ProbabilityTheory.cycleTourLength pts σ :=
  ⟨CantorQuarter, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, cantorQuarterMeasure, inferInstance, 1 / 2, by norm_num, by norm_num,
    isBounded_and_diam_cantorQuarter.1, cantorQuarter_isDiamAhlforsRegular, inferInstance,
    cantorQuarter_refutes_upper_bound⟩

end CantorQuarterCounterexample

/-! ### 4. Counterexample Without `[IsFiniteMeasure μ]`: Sheeted Half-Unit Squares (`d = 2`) -/

section SheetedSquareCounterexample

/-- Countably sheeted metric union `ℕ × [0, 1 / 2]^2`: points on the same sheet have the `L∞`
distance of `[0, 1 / 2]^2` (at most `1 / 2`), and points on distinct sheets have distance `1`. -/
@[ext]
structure SheetedSquare where
  /-- Discrete sheet index in `ℕ`. -/
  sheet : ℕ
  /-- Point in the half-unit square `[0, 1 / 2]^2`. -/
  pt : Fin 2 → Set.Icc (0 : ℝ) (1 / 2)

/-- Metric distance on `SheetedSquare`: `dist a.pt b.pt` on a common sheet and `1` across distinct
sheets. -/
noncomputable instance instDistSheetedSquare : Dist SheetedSquare where
  dist a b := if a.sheet = b.sheet then dist a.pt b.pt else 1

private lemma dist_pt_le_half (x y : Fin 2 → Set.Icc (0 : ℝ) (1 / 2)) : dist x y ≤ 1 / 2 := by
  rw [dist_pi_le_iff (by norm_num)]
  intro c; rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [(x c).2.1, (y c).2.2], by linarith [(x c).2.2, (y c).2.1]⟩

private lemma sheetedDist_nonneg (a b : SheetedSquare) : 0 ≤ dist a b := by
  change 0 ≤ if a.sheet = b.sheet then dist a.pt b.pt else 1
  split_ifs
  · exact dist_nonneg
  · exact zero_le_one

private lemma sheetedDist_le_one (a b : SheetedSquare) : dist a b ≤ 1 := by
  change (if a.sheet = b.sheet then dist a.pt b.pt else 1) ≤ 1
  split_ifs
  · exact (dist_pt_le_half a.pt b.pt).trans (by norm_num)
  · exact le_rfl

/-- `MetricSpace` instance on `SheetedSquare`. -/
noncomputable instance instMetricSpaceSheetedSquare : MetricSpace SheetedSquare where
  dist := dist
  dist_self a := by simp [dist]
  dist_comm a b := by
    change (if a.sheet = b.sheet then dist a.pt b.pt else 1) =
      if b.sheet = a.sheet then dist b.pt a.pt else 1
    by_cases h : a.sheet = b.sheet <;> simp [h, Ne.symm, dist_comm]
  dist_triangle a b c := by
    by_cases hab : a.sheet = b.sheet
    · by_cases hbc : b.sheet = c.sheet
      · change (if a.sheet = c.sheet then dist a.pt c.pt else 1) ≤
          (if a.sheet = b.sheet then dist a.pt b.pt else 1) +
          (if b.sheet = c.sheet then dist b.pt c.pt else 1)
        simp only [hab, hbc, ↓reduceIte]; exact dist_triangle a.pt b.pt c.pt
      · have h1 : dist b c = 1 := by simp [dist, hbc]
        linarith [sheetedDist_le_one a c, sheetedDist_nonneg a b]
    · have h1 : dist a b = 1 := by simp [dist, hab]
      linarith [sheetedDist_le_one a c, sheetedDist_nonneg b c]
  edist a b := ENNReal.ofReal (dist a b)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {a b} h := by
    change (if a.sheet = b.sheet then dist a.pt b.pt else 1) = 0 at h
    by_cases hs : a.sheet = b.sheet
    · simp only [hs, ↓reduceIte, dist_eq_zero] at h; exact SheetedSquare.ext hs h
    · simp [hs] at h

private def sheetOrigin (k : ℕ) : SheetedSquare := ⟨k, fun _ ↦ ⟨0, ⟨le_rfl, by norm_num⟩⟩⟩

private lemma sheetOrigin_injective : Function.Injective sheetOrigin :=
  fun _ _ h ↦ congrArg SheetedSquare.sheet h

/-- `SheetedSquare` has at least two distinct points. -/
instance instNontrivialSheetedSquare : Nontrivial SheetedSquare :=
  ⟨sheetOrigin 0, sheetOrigin 1, sheetOrigin_injective.ne (by decide)⟩

/-- `SheetedSquare` is metrically bounded with `Metric.diam Set.univ = 1`. -/
theorem isBounded_and_diam_sheetedSquare :
    Bornology.IsBounded (Set.univ : Set SheetedSquare) ∧
      Metric.diam (Set.univ : Set SheetedSquare) = 1 :=
  diam_univ_eq_of_forall_dist_le zero_le_one sheetedDist_le_one
    (show dist (sheetOrigin 0) (sheetOrigin 1) = 1 by simp [dist, sheetOrigin])

/-- Homeomorphism between `SheetedSquare` and `ℕ × (Fin 2 → Set.Icc (0 : ℝ) (1 / 2))`. -/
def sheetedSquareHomeomorph : SheetedSquare ≃ₜ ℕ × (Fin 2 → Set.Icc (0 : ℝ) (1 / 2)) where
  toFun a := (a.sheet, a.pt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · rw [continuous_iff_continuousAt]; intro a; rw [ContinuousAt, tendsto_iff_eventually]
      intro p hp
      refine Filter.mem_of_superset (Metric.ball_mem_nhds a (by norm_num : (0 : ℝ) < 1 / 2))
        fun b hb ↦ ?_
      rw [Metric.mem_ball] at hb
      have hbs : b.sheet = a.sheet := by
        by_contra hne; have : dist b a = 1 := by simp [dist, hne]
        linarith
      simpa [hbs] using mem_of_mem_nhds hp
    · rw [Metric.continuous_iff]; intro a ε hε
      refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun b hb ↦ ?_⟩
      have hbs : b.sheet = a.sheet := by
        by_contra hne; have : dist b a = 1 := by simp [dist, hne]
        linarith [min_le_right ε (1 / 2)]
      have hpt : dist b.pt a.pt = dist b a := by simp [dist, hbs]
      exact (hpt.trans_lt hb).trans_le (min_le_left _ _)
  continuous_invFun := by
    rw [continuous_iff_continuousAt]; intro p; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hnhds : ({p.1} : Set ℕ) ×ˢ Metric.ball p.2 ε ∈ 𝓝 p :=
      prod_mem_nhds ((isOpen_discrete ({p.1} : Set ℕ)).mem_nhds rfl) (Metric.ball_mem_nhds p.2 hε)
    refine Filter.mem_of_superset hnhds fun q ⟨hq1, hq2⟩ ↦ ?_
    rw [Set.mem_singleton_iff] at hq1; rw [Metric.mem_ball] at hq2
    change (if q.1 = p.1 then dist q.2 p.2 else 1) < ε; simpa [hq1] using hq2

/-- `SheetedSquare` has a second-countable topology. -/
instance instSecondCountableTopologySheetedSquare : SecondCountableTopology SheetedSquare :=
  sheetedSquareHomeomorph.secondCountableTopology

/-- Borel `MeasurableSpace` instance on `SheetedSquare`. -/
noncomputable instance instMeasurableSpaceSheetedSquare : MeasurableSpace SheetedSquare :=
  borel SheetedSquare

/-- `BorelSpace` instance on `SheetedSquare`. -/
instance instBorelSpaceSheetedSquare : BorelSpace SheetedSquare := ⟨rfl⟩

private noncomputable def halfIccMeasure : Measure (Set.Icc (0 : ℝ) (1 / 2)) :=
  Measure.comap Subtype.val (volume : Measure ℝ)

private lemma measurableEmbedding_halfIcc :
    MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) (1 / 2) → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

private lemma halfIccMeasure_univ : halfIccMeasure Set.univ = ENNReal.ofReal (1 / 2) := by
  rw [halfIccMeasure, measurableEmbedding_halfIcc.comap_apply, Subtype.coe_image_univ,
    Real.volume_Icc]
  norm_num

private instance instIsFiniteMeasureHalfIccMeasure : IsFiniteMeasure halfIccMeasure :=
  ⟨by rw [halfIccMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

private lemma halfIccMeasure_ball_bounds (u : Set.Icc (0 : ℝ) (1 / 2)) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    ENNReal.ofReal (r / 4) ≤ halfIccMeasure (Metric.ball u r) ∧
      halfIccMeasure (Metric.ball u r) ≤ ENNReal.ofReal (2 * r) := by
  have himg : Subtype.val '' Metric.ball u r = Metric.ball (u : ℝ) r ∩ Set.Icc (0 : ℝ) (1 / 2) := by
    ext t; simp only [Set.mem_image, Metric.mem_ball, Set.mem_inter_iff]
    exact ⟨fun ⟨y, hy, hyt⟩ ↦ ⟨hyt ▸ hy, hyt ▸ y.2⟩,
      fun ⟨ht_ball, ht_icc⟩ ↦ ⟨⟨t, ht_icc⟩, ht_ball, rfl⟩⟩
  rw [halfIccMeasure, measurableEmbedding_halfIcc.comap_apply, himg]
  refine ⟨?_, (measure_mono inter_subset_left).trans_eq (Real.volume_ball (u : ℝ) r)⟩
  let a : ℝ := if (u : ℝ) ≤ 1 / 4 then (u : ℝ) else (u : ℝ) - r / 4
  let b : ℝ := if (u : ℝ) ≤ 1 / 4 then (u : ℝ) + r / 4 else (u : ℝ)
  have hba : b - a = r / 4 := by dsimp [a, b]; split_ifs <;> ring
  have hsub : Set.Icc a b ⊆ Metric.ball (u : ℝ) r ∩ Set.Icc (0 : ℝ) (1 / 2) := by
    intro t ht; have hu := u.2; dsimp [a, b] at ht
    split_ifs at ht
    · refine ⟨Metric.mem_ball.mpr ?_, ⟨hu.1.trans ht.1, ht.2.trans (by linarith)⟩⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · refine ⟨Metric.mem_ball.mpr ?_, ⟨by linarith [ht.1], ht.2.trans hu.2⟩⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (show ENNReal.ofReal (r / 4) = volume (Set.Icc a b) by rw [Real.volume_Icc, hba]).trans_le
    (measure_mono hsub)

/-- Infinite Borel measure on `SheetedSquare`, placing `2`-dimensional Lebesgue measure on each
`[0, 1 / 2]^2` sheet summed over `ℕ`. -/
noncomputable def sheetedMeasure : Measure SheetedSquare :=
  ((Measure.count : Measure ℕ).prod (Measure.pi fun _ : Fin 2 ↦ halfIccMeasure)).map
    sheetedSquareHomeomorph.symm

/-- `sheetedMeasure` assigns infinite total mass `⊤` to `SheetedSquare`. -/
theorem sheetedMeasure_univ : sheetedMeasure Set.univ = ⊤ := by
  rw [sheetedMeasure,
    Measure.map_apply sheetedSquareHomeomorph.symm.continuous.measurable MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod, Measure.count_univ,
    ENat.card_eq_top_of_infinite,
    show (Set.univ : Set (Fin 2 → Set.Icc (0 : ℝ) (1 / 2))) = Set.univ.pi fun _ ↦ Set.univ by
      ext; simp,
    Measure.pi_pi]
  simp only [ENat.toENNReal_top, halfIccMeasure_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ENNReal.top_mul (by norm_num)

/-- `sheetedMeasure` is not a finite measure (`¬ IsFiniteMeasure sheetedMeasure`). -/
theorem not_isFiniteMeasure_sheetedMeasure : ¬ IsFiniteMeasure sheetedMeasure :=
  fun h ↦ @measure_ne_top _ _ sheetedMeasure h Set.univ sheetedMeasure_univ

/-- `sheetedMeasure` is `2`-Ahlfors regular up to diameter with constants `1 / 16` and `4`. -/
theorem sheetedSquare_isDiamAhlforsRegularWith :
    IsDiamAhlforsRegularWith sheetedMeasure 2 (1 / 16) 4 := by
  obtain ⟨hbd, hdiam⟩ := isBounded_and_diam_sheetedSquare
  rw [isDiamAhlforsRegularWith_iff_of_isBounded hbd, hdiam]
  refine ⟨by norm_num, by norm_num, fun p r hr0 hr1 ↦ ?_⟩
  have hpre : sheetedSquareHomeomorph.symm ⁻¹' Metric.ball p r =
      ({p.sheet} : Set ℕ) ×ˢ (Set.univ.pi fun c : Fin 2 ↦ Metric.ball (p.pt c) r) := by
    ext q
    simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_pi, Set.mem_univ, forall_true_left]
    change (if q.1 = p.sheet then dist q.2 p.pt else 1) < r ↔
      q.1 = p.sheet ∧ ∀ c : Fin 2, dist (q.2 c) (p.pt c) < r
    by_cases hq : q.1 = p.sheet
    · simp [hq, dist_pi_lt_iff hr0]
    · simp only [hq, ↓reduceIte, false_and, iff_false]; linarith
  have hmeas_ball : sheetedMeasure (Metric.ball p r) =
      ∏ c : Fin 2, halfIccMeasure (Metric.ball (p.pt c) r) := by
    rw [sheetedMeasure,
      Measure.map_apply sheetedSquareHomeomorph.symm.continuous.measurable
        Metric.isOpen_ball.measurableSet,
      hpre, Measure.prod_prod, Measure.count_singleton, one_mul, Measure.pi_pi]
  rw [hmeas_ball, Real.rpow_two]
  have hpow_eq : ∀ s : ℝ, 0 < s →
      (∏ _c : Fin 2, ENNReal.ofReal s) = ENNReal.ofReal (s ^ 2) := fun s hs ↦ by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hs.le]
  refine ⟨?_, ?_⟩
  · refine (le_of_eq ?_).trans
      (Finset.prod_le_prod fun c _ ↦ (halfIccMeasure_ball_bounds (p.pt c) hr0 hr1).1)
    rw [hpow_eq (r / 4) (by positivity)]; congr 1; ring
  · refine (Finset.prod_le_prod fun c _ ↦ (halfIccMeasure_ball_bounds (p.pt c) hr0 hr1).2).trans
      (le_of_eq ?_)
    rw [hpow_eq (2 * r) (by positivity)]; congr 1; ring

/-- `sheetedMeasure` satisfies `IsDiamAhlforsRegular sheetedMeasure 2`. -/
theorem sheetedSquare_isDiamAhlforsRegular : IsDiamAhlforsRegular sheetedMeasure 2 :=
  sheetedSquare_isDiamAhlforsRegularWith.isDiamAhlforsRegular

/-- On `SheetedSquare` (`d = 2 > 1`), for every `C : ℝ` and `n₀ : ℕ` there exist `n ≥ max n₀ 3` and
an injective `n`-point configuration on distinct sheets such that Nearest-Neighbor and Greedy tours
exist and **every** tour has length `n > C * (n : ℝ) ^ (1 - 1 / (2 : ℝ))`. -/
theorem sheetedSquare_refutes_upper_bound (C : ℝ) (n₀ : ℕ) :
    ∃ n : ℕ, n₀ ≤ n ∧ 3 ≤ n ∧ ∃ pts : Fin n → SheetedSquare,
      Function.Injective pts ∧
      (∃ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ) ∧
      (∃ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ) ∧
      ∀ σ : Equiv.Perm (Fin n),
        C * (n : ℝ) ^ (1 - 1 / (2 : ℝ)) < ProbabilityTheory.cycleTourLength pts σ := by
  set B : ℝ := max 0 C ^ (2 : ℕ)
  let n : ℕ := max (max n₀ 3) (Nat.floor B + 1)
  have hn₀ : n₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn3 : 3 ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let pts : Fin n → SheetedSquare := fun k ↦ sheetOrigin k.1
  refine ⟨n, hn₀, hn3, pts, sheetOrigin_injective.comp Fin.val_injective,
    exists_isNearestNeighborTour pts, exists_isGreedyTour hn3 pts, fun σ ↦ ?_⟩
  have htour_eq : ProbabilityTheory.cycleTourLength pts σ = (n : ℝ) := by
    rw [cycleTourLength_eq_sum_cyclicSucc]
    have hstep : ∀ i : Fin n, dist (pts (σ i)) (pts (σ (cyclicSucc i))) = 1 := fun i ↦ by
      have hcyc_ne : cyclicSucc i ≠ i := fun heq ↦ by
        have hval := congrArg Fin.val heq; simp only [cyclicSucc_val] at hval; have := i.2
        by_cases hlt : i.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · rw [show i.1 + 1 = n by omega, Nat.mod_self] at hval; omega
      have hne_σ : (σ i).1 ≠ (σ (cyclicSucc i)).1 := Fin.val_ne_of_ne (σ.injective.ne hcyc_ne.symm)
      simp [dist, pts, sheetOrigin, hne_σ]
    simp [hstep]
  rw [htour_eq]
  have hsq_lt : B < (n : ℝ) :=
    (Nat.lt_floor_add_one B).trans_le
      (by exact_mod_cast le_max_right (max n₀ 3) (Nat.floor B + 1))
  have hC_lt_sqrt : C < Real.sqrt n :=
    ((le_max_right 0 C).trans_eq (Real.sqrt_sq (le_max_left 0 C)).symm).trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt)
  rw [show (1 : ℝ) - 1 / (2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact (mul_lt_mul_of_pos_right hC_lt_sqrt (Real.sqrt_pos.mpr hn_pos)).trans_eq
    (Real.mul_self_sqrt hn_pos.le)

/-- **Counterexample without `[IsFiniteMeasure μ]` (even with `1 < d`).**
There exist a nontrivial bounded second-countable Borel metric space `M`, a Borel measure `μ` on
`M` with `¬ IsFiniteMeasure μ`, and a dimension `1 < d` (`d = 2`) satisfying
`IsDiamAhlforsRegular μ d`, yet violating `C * (n : ℝ) ^ (1 - 1 / d)` on injective `n`-point
configurations for all `C : ℝ` and `n₀ : ℕ`. -/
theorem counterexample_theorem2_missing_isFiniteMeasure :
    ∃ (M : Type) (_ : MetricSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M)
      (_ : SecondCountableTopology M) (_ : Nontrivial M)
      (μ : Measure M) (d : ℝ),
      1 < d ∧ Bornology.IsBounded (Set.univ : Set M) ∧ ¬ IsFiniteMeasure μ ∧
      IsDiamAhlforsRegular μ d ∧
      ∀ (C : ℝ) (n₀ : ℕ), ∃ n : ℕ, n₀ ≤ n ∧ 3 ≤ n ∧ ∃ pts : Fin n → M,
        Function.Injective pts ∧
        (∃ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ) ∧
        (∃ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ) ∧
        ∀ σ : Equiv.Perm (Fin n),
          C * (n : ℝ) ^ (1 - 1 / d) < ProbabilityTheory.cycleTourLength pts σ :=
  ⟨SheetedSquare, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    sheetedMeasure, 2, by norm_num, isBounded_and_diam_sheetedSquare.1,
    not_isFiniteMeasure_sheetedMeasure, sheetedSquare_isDiamAhlforsRegular,
    sheetedSquare_refutes_upper_bound⟩

end SheetedSquareCounterexample

end Papers.arxiv_2310_03222

end
