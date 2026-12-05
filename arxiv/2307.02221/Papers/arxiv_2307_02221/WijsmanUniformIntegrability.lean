module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria del Pilar Romero de la Rosa, "On
   set-convergence statistically modulated", arXiv:2307.02221, https://arxiv.org/abs/2307.02221.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02221.WijsmanConvergence

/-!
# Wijsman Uniform Integrability and Cesàro–Statistical Characterizations

This module formalizes Wijsman uniform integrability (`IsWijsmanUniformlyIntegrable`,
`wijsmanUIClass`) on the hyperspace `TopologicalSpace.NonemptyCloseds X` ($\mathrm{CL}(X)$) of
nonempty closed subsets of a metric or pseudometric space $X$, together with the Section 2
characterization $WN^f = WS^f \cap WI$ for compatible moduli, the repaired converse over metric
spaces admitting an accumulation point, discrete and bounded-modulus sharpness counterexamples, and
an unbounded uniformly integrable non-vacuity witness on $\mathbb{R}$, under standard Lean axioms.

## Main declarations

* **Wijsman uniform integrability (`WI`)**: `IsWijsmanUniformlyIntegrable`, `wijsmanUIClass`,
  `IsWijsmanBounded.isWijsmanUniformlyIntegrable`, `isWijsmanUniformlyIntegrable_const`,
  `isWijsmanUniformlyIntegrable_of_exists`, `isWijsmanUniformlyIntegrable_iff_exists`.
* **Cesàro–statistical UI characterizations (`WN^f = WS^f ∩ WI`)**:
  `IsWijsmanModulusCesaroConv.isWijsmanModulusStatConv_and_ui`,
  `wijsmanModulusCesaroClass_subset_inter`,
  `IsCompatibleModulus.isWijsmanModulusCesaroConv_of_statConv_of_ui`,
  `IsCompatibleModulus.isWijsmanModulusCesaroConv_of_statConv_of_bounded`,
  `IsCompatibleModulus.wijsmanModulusCesaroClass_eq_inter`,
  `isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter`,
  `isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter_real`,
  `isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter_complex`.
* **Errata counterexample, boundedness sharpness, and non-vacuity witness**:
  `wijsmanModulusCesaroClass_twoPointReal_eq_inter`,
  `counterexample_twoPointReal_modulusCesaro_eq_inter`,
  `not_isCompatibleModulus_boundedFracModulus`,
  `wijsmanModulusCesaroClass_boundedFracModulus_eq_inter`, `dyadicSpikeSetSeq`,
  `not_isWijsmanBounded_dyadicSpikeSetSeq`, `isWijsmanCesaroConv_dyadicSpikeSetSeq`,
  `isWijsmanUniformlyIntegrable_dyadicSpikeSetSeq`, `witness_unbounded_wijsmanUI_dyadicSpikeSetSeq`.

## Source correspondence

Corresponds to the uniform-integrability part of Section 2 of Romero de la Rosa
(`arXiv:2307.02221`, `main.tex` lines 313–370):
* Definition and basic properties of $WI$: `IsWijsmanUniformlyIntegrable`, `wijsmanUIClass`,
  `IsWijsmanBounded.isWijsmanUniformlyIntegrable`, `isWijsmanUniformlyIntegrable_iff_exists`.
* Forward inclusion and compatible equivalence $WN^f = WS^f \cap WI$:
  `IsWijsmanModulusCesaroConv.isWijsmanModulusStatConv_and_ui`,
  `IsCompatibleModulus.isWijsmanModulusCesaroConv_of_statConv_of_ui`,
  `IsCompatibleModulus.wijsmanModulusCesaroClass_eq_inter`.
* Repaired converse ($WN^f = WS^f \cap WI \implies f$ compatible):
  `isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter`,
  `isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter_real`,
  `isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter_complex`.

## Formalization Notes

* In Section 2 (`main.tex` lines 347–370), the proof that $WN^f = WS^f \cap WI$ implies
  compatibility of an unbounded modulus $f$ constructs sets at shrinking positive distances
  $r_k \downarrow 0$ from a base point $x_0$, implicitly requiring $x_0$ to be a non-isolated point
  of $X$ (such as $0$ in $\mathbb{R}$ or $\mathbb{C}$). On the nontrivial discrete Euclidean
  subspace `TwoPointReal` ($\{0, 1\} \subseteq \mathbb{R}$), all point-to-set distance differences
  lie in $\{0, 1\}$, so $WN^f = WS^f \cap WI$ holds for every modulus function $f$, including the
  non-compatible unbounded modulus `Filter.logOneAddModulus`
  (`wijsmanModulusCesaroClass_twoPointReal_eq_inter`,
  `counterexample_twoPointReal_modulusCesaro_eq_inter`). Requiring an accumulation point
  `∃ x₀ : X, AccPt x₀ (Filter.principal Set.univ)` restores the general metric converse
  (`isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter`), with unconditional specializations
  for $\mathbb{R}$ and $\mathbb{C}$.
-/

@[expose] public section

open PaperLib
open scoped NNReal Topology ENNReal

namespace Papers.arxiv_2307_02221

/-! ### 1. Wijsman uniform integrability (`WI`) and `WN^f = WS^f ∩ WI` -/

section WijsmanUI

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Wijsman uniform integrability (`WI`): a sequence `A : ℕ → NonemptyCloseds X` is *Wijsman
uniformly integrable* if for every `x : X`, `n ↦ d(x, A_n)` is uniformly integrable. -/
def IsWijsmanUniformlyIntegrable (A : ℕ → TopologicalSpace.NonemptyCloseds X) : Prop :=
  ∀ x : X, IsUniformlyIntegrable (fun n : ℕ ↦ Metric.infDist x (A n : Set X))

/-- Definitional unfolding of `IsWijsmanUniformlyIntegrable`. -/
theorem isWijsmanUniformlyIntegrable_def (A : ℕ → TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanUniformlyIntegrable A =
      ∀ x : X, IsUniformlyIntegrable (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) := rfl

/-- Pointwise characterization of `IsWijsmanUniformlyIntegrable`. -/
@[simp, grind =]
theorem isWijsmanUniformlyIntegrable_iff {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanUniformlyIntegrable A ↔
      ∀ x : X, IsUniformlyIntegrable (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) := Iff.rfl

end PseudoMetric

/-- The class `WI` of Wijsman uniformly integrable sequences in $\mathrm{CL}(X)$. -/
def wijsmanUIClass (X : Type*) [PseudoMetricSpace X] :
    Set (ℕ → TopologicalSpace.NonemptyCloseds X) :=
  {A | IsWijsmanUniformlyIntegrable A}

/-- Definitional unfolding of `wijsmanUIClass`. -/
theorem wijsmanUIClass_def (X : Type*) [PseudoMetricSpace X] :
    wijsmanUIClass X = {A | IsWijsmanUniformlyIntegrable A} := rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Membership characterization for `wijsmanUIClass`. -/
@[simp, grind =]
theorem mem_wijsmanUIClass_iff {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    A ∈ wijsmanUIClass X ↔ IsWijsmanUniformlyIntegrable A := Iff.rfl

/-- Every Wijsman bounded sequence in $\mathrm{CL}(X)$ is Wijsman uniformly integrable. -/
theorem IsWijsmanBounded.isWijsmanUniformlyIntegrable
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} (h : IsWijsmanBounded A) :
    IsWijsmanUniformlyIntegrable A := by
  intro x
  obtain ⟨M, hM⟩ := isWijsmanBounded_iff.mp h x
  refine IsUniformlyIntegrable.of_bounded ⟨M, fun k hk ↦ ?_⟩
  simpa only [Real.norm_of_nonneg Metric.infDist_nonneg] using hM k hk

/-- Every constant sequence in $\mathrm{CL}(X)$ is Wijsman uniformly integrable. -/
theorem isWijsmanUniformlyIntegrable_const (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanUniformlyIntegrable (fun _ ↦ L) :=
  (isWijsmanBounded_const L).isWijsmanUniformlyIntegrable

/-- Single-point invariance of Wijsman uniform integrability: if `k ↦ d(x₀, A_k)` is uniformly
integrable at one point `x₀ : X`, then `A` is Wijsman uniformly integrable. -/
theorem isWijsmanUniformlyIntegrable_of_exists {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {x₀ : X} (hx₀ : IsUniformlyIntegrable (fun n : ℕ ↦ Metric.infDist x₀ (A n : Set X))) :
    IsWijsmanUniformlyIntegrable A := by
  intro x
  rw [isUniformlyIntegrable_iff_forall_pos] at hx₀ ⊢
  intro ε hε
  obtain ⟨C₀, hC₀⟩ := Filter.eventually_atTop.mp (hx₀ (ε / 2) (half_pos hε))
  refine Filter.eventually_atTop.mpr ⟨max (2 * dist x x₀) (2 * C₀), fun c hc n hn ↦ ?_⟩
  have hcx : 2 * dist x x₀ ≤ c := (le_max_left _ _).trans hc
  have hcC : C₀ ≤ c / 2 := by linarith [(le_max_right (2 * dist x x₀) (2 * C₀)).trans hc]
  have hsum_le : ∑ k ∈ (Finset.Icc 1 n).filter
      (fun k ↦ c ≤ ‖Metric.infDist x (A k : Set X)‖), ‖Metric.infDist x (A k : Set X)‖ ≤
      2 * ∑ k ∈ (Finset.Icc 1 n).filter
        (fun k ↦ c / 2 ≤ ‖Metric.infDist x₀ (A k : Set X)‖),
        ‖Metric.infDist x₀ (A k : Set X)‖ := by
    rw [Finset.mul_sum]
    have hpt : ∀ k, c ≤ ‖Metric.infDist x (A k : Set X)‖ →
        ‖Metric.infDist x (A k : Set X)‖ ≤ 2 * ‖Metric.infDist x₀ (A k : Set X)‖ ∧
        c / 2 ≤ ‖Metric.infDist x₀ (A k : Set X)‖ := fun k hk ↦ by
      have htri : Metric.infDist x (A k : Set X) ≤
          Metric.infDist x₀ (A k : Set X) + dist x x₀ :=
        infDist_le_infDist_add_dist (A k) x x₀
      rw [Real.norm_of_nonneg Metric.infDist_nonneg] at hk
      rw [Real.norm_of_nonneg Metric.infDist_nonneg, Real.norm_of_nonneg Metric.infDist_nonneg]
      exact ⟨by linarith, by linarith⟩
    calc ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖Metric.infDist x (A k : Set X)‖),
          ‖Metric.infDist x (A k : Set X)‖
        ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖Metric.infDist x (A k : Set X)‖),
            2 * ‖Metric.infDist x₀ (A k : Set X)‖ :=
          Finset.sum_le_sum fun k hk ↦ (hpt k (Finset.mem_filter.mp hk).2).1
      _ ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c / 2 ≤ ‖Metric.infDist x₀ (A k : Set X)‖),
            2 * ‖Metric.infDist x₀ (A k : Set X)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hk).1, (hpt k (Finset.mem_filter.mp hk).2).2⟩)
            fun _ _ _ ↦ by positivity
  calc (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖Metric.infDist x (A k : Set X)‖),
        ‖Metric.infDist x (A k : Set X)‖) / (n : ℝ)
      ≤ 2 * ((∑ k ∈ (Finset.Icc 1 n).filter
          (fun k ↦ c / 2 ≤ ‖Metric.infDist x₀ (A k : Set X)‖),
          ‖Metric.infDist x₀ (A k : Set X)‖) / (n : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg n)
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left (hC₀ (c / 2) hcC n hn) two_pos
    _ = ε := mul_div_cancel₀ ε two_ne_zero

/-- Over any nonempty pseudometric space `X`, `IsWijsmanUniformlyIntegrable A` holds if and only
if `k ↦ d(x₀, A_k)` is uniformly integrable at some point `x₀ : X`. -/
theorem isWijsmanUniformlyIntegrable_iff_exists [Nonempty X]
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanUniformlyIntegrable A ↔
      ∃ x₀ : X, IsUniformlyIntegrable (fun n : ℕ ↦ Metric.infDist x₀ (A n : Set X)) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hx₀⟩ ↦ isWijsmanUniformlyIntegrable_of_exists hx₀⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨x₀, h x₀⟩

/-- For every modulus function `f`, Wijsman $f$-strong Cesàro convergence implies both Wijsman
$f$-statistical convergence and Wijsman uniform integrability. -/
theorem IsWijsmanModulusCesaroConv.isWijsmanModulusStatConv_and_ui {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} (h : IsWijsmanModulusCesaroConv f A L) :
    IsWijsmanModulusStatConv f A L ∧ IsWijsmanUniformlyIntegrable A :=
  ⟨fun x ↦ (isWijsmanModulusCesaroConv_iff.mp h x).isModulusStatConv hf,
    fun x ↦ (isWijsmanModulusCesaroConv_iff.mp h x).isUniformlyIntegrable hf⟩

/-- For every modulus function `f`,
`wijsmanModulusCesaroClass X f ⊆ wijsmanModulusStatClass X f ∩ wijsmanUIClass X`. -/
theorem wijsmanModulusCesaroClass_subset_inter {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    wijsmanModulusCesaroClass X f ⊆ wijsmanModulusStatClass X f ∩ wijsmanUIClass X :=
  fun _ ⟨L, hL⟩ ↦
    ⟨⟨L, (hL.isWijsmanModulusStatConv_and_ui hf).1⟩, (hL.isWijsmanModulusStatConv_and_ui hf).2⟩

/-- For any compatible modulus function `f`, Wijsman $f$-statistical convergence together with
Wijsman uniform integrability implies Wijsman $f$-strong Cesàro convergence to the same limit. -/
theorem IsCompatibleModulus.isWijsmanModulusCesaroConv_of_statConv_of_ui {f : ℝ≥0 → ℝ≥0}
    (hf : IsCompatibleModulus f) {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X}
    (hstat : IsWijsmanModulusStatConv f A L) (hui : IsWijsmanUniformlyIntegrable A) :
    IsWijsmanModulusCesaroConv f A L :=
  fun x ↦ hf.isModulusCesaroConv_of_isModulusStatConv_of_isUniformlyIntegrable
    (isWijsmanModulusStatConv_iff.mp hstat x) (isWijsmanUniformlyIntegrable_iff.mp hui x)

/-- For any compatible modulus function `f`, Wijsman $f$-statistical convergence together with
Wijsman boundedness implies Wijsman $f$-strong Cesàro convergence to the same limit. -/
theorem IsCompatibleModulus.isWijsmanModulusCesaroConv_of_statConv_of_bounded {f : ℝ≥0 → ℝ≥0}
    (hf : IsCompatibleModulus f) {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X}
    (hstat : IsWijsmanModulusStatConv f A L) (hbdd : IsWijsmanBounded A) :
    IsWijsmanModulusCesaroConv f A L :=
  hf.isWijsmanModulusCesaroConv_of_statConv_of_ui hstat hbdd.isWijsmanUniformlyIntegrable

/-- For any compatible modulus function `f`,
`wijsmanModulusCesaroClass X f = wijsmanModulusStatClass X f ∩ wijsmanUIClass X`. -/
theorem IsCompatibleModulus.wijsmanModulusCesaroClass_eq_inter {f : ℝ≥0 → ℝ≥0}
    (hf : IsCompatibleModulus f) :
    wijsmanModulusCesaroClass X f = wijsmanModulusStatClass X f ∩ wijsmanUIClass X := by
  refine Set.Subset.antisymm (wijsmanModulusCesaroClass_subset_inter hf.isModulusFunction) ?_
  rintro A ⟨⟨L, hstat⟩, hui⟩
  exact ⟨L, hf.isWijsmanModulusCesaroConv_of_statConv_of_ui hstat hui⟩

end PseudoMetric

section ConverseUI

/-- **Repaired Converse Compatibility Theorem for `WN^f = WS^f ∩ WI`**: over any metric space `X`
admitting an accumulation point `x₀` (`AccPt x₀ (Filter.principal Set.univ)`), if `f` is an
unbounded modulus function satisfying `WN^f = WS^f ∩ WI`, then `f` is compatible. -/
theorem isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter {X : Type*} [MetricSpace X]
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsUnboundedModulus f)
    (hacc : ∃ x₀ : X, AccPt x₀ (Filter.principal Set.univ))
    (heq : wijsmanModulusCesaroClass X f = wijsmanModulusStatClass X f ∩ wijsmanUIClass X) :
    IsCompatibleModulus f := by
  classical
  by_contra hnc
  obtain ⟨x₀, hx₀⟩ := hacc
  obtain ⟨y, hy_pos, hy_anti, hy_lim⟩ := exists_seq_dist_pos_strictAnti_tendsto_zero hx₀
  have hy_tend : Filter.Tendsto y Filter.atTop (𝓝 x₀) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_comm] using hy_lim)
  obtain ⟨c, hc_pos, hge⟩ := exists_ge_mul_le_of_not_isCompatibleModulus hf.isModulusFunction hnc
  have hex_m : ∃ m : ℕ → ℕ, 2 ≤ m 0 ∧ (∀ k : ℕ, 4 * m k + 2 ≤ m (k + 1)) ∧
      ∀ k : ℕ, c * (f (m k) : ℝ) ≤
        (f ((m k : ℝ≥0) * Real.toNNReal (dist x₀ (y k) / 2)) : ℝ) := by
    have hex0 : ∃ m0 : ℕ, 2 ≤ m0 ∧
        c * (f m0 : ℝ) ≤ (f ((m0 : ℝ≥0) * Real.toNNReal (dist x₀ (y 0) / 2)) : ℝ) :=
      hge (Real.toNNReal (dist x₀ (y 0) / 2)) (Real.toNNReal_pos.mpr (half_pos (hy_pos 0))) 2
    let step : ∀ (k : ℕ) (prev : ℕ),
        {mk1 : ℕ // 4 * prev + 2 ≤ mk1 ∧
          c * (f mk1 : ℝ) ≤
            (f ((mk1 : ℝ≥0) * Real.toNNReal (dist x₀ (y (k + 1)) / 2)) : ℝ)} := fun k prev ↦
      Classical.indefiniteDescription _
        (hge (Real.toNNReal (dist x₀ (y (k + 1)) / 2))
          (Real.toNNReal_pos.mpr (half_pos (hy_pos (k + 1)))) (4 * prev + 2))
    let m0_sub := Classical.indefiniteDescription _ hex0
    let m : ℕ → ℕ := fun k ↦
      Nat.rec (motive := fun _ ↦ ℕ) m0_sub.1 (fun j prev ↦ (step j prev).1) k
    refine ⟨m, m0_sub.2.1, fun k ↦ (step k (m k)).2.1, fun k ↦ ?_⟩
    cases k with
    | zero => exact m0_sub.2.2
    | succ k => exact (step k (m k)).2.2
  obtain ⟨m, hm0, hm_step, hm_f⟩ := hex_m
  have hm_ge2 : ∀ k : ℕ, 2 ≤ m k := fun k ↦ by
    induction k with
    | zero => exact hm0
    | succ k ih => have := hm_step k; omega
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ by
    have := hm_step k; omega
  let J : ℕ → Set ℕ := fun k ↦ Set.Ioc (m k - (m k + 1) / 2) (m k)
  have hJ_fin : ∀ k : ℕ, (J k).Finite := fun k ↦ Set.finite_Ioc _ _
  have hJ_sub : ∀ k : ℕ, J k ⊆ Set.Icc 1 (m k) := fun k n hn ↦ by
    change n ∈ Set.Ioc (m k - (m k + 1) / 2) (m k) at hn
    rw [Set.mem_Ioc] at hn; have := hm_ge2 k; exact ⟨by omega, hn.2⟩
  have hJ_disj : Pairwise (Function.onFun Disjoint J) := by
    have hdisj_lt : ∀ {a b : ℕ}, a < b → Disjoint (J a) (J b) := fun {a b} hab ↦ by
      rw [Set.disjoint_left]; intro n hna hnb
      change n ∈ Set.Ioc (m a - (m a + 1) / 2) (m a) at hna
      change n ∈ Set.Ioc (m b - (m b + 1) / 2) (m b) at hnb
      rw [Set.mem_Ioc] at hna hnb
      have hma_le : m a ≤ m (b - 1) := hm_strict.monotone (by omega : a ≤ b - 1)
      have hstep_b : 4 * m (b - 1) + 2 ≤ m b := by
        simpa only [show b - 1 + 1 = b by omega] using hm_step (b - 1)
      omega
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hdisj_lt hlt
    · exact (hdisj_lt hgt).symm
  have hJ_card : ∀ k : ℕ, (J k ∩ Set.Icc 1 (m k)).ncard = (m k + 1) / 2 := fun k ↦ by
    rw [Set.inter_eq_left.mpr (hJ_sub k)]
    change (Set.Ioc (m k - (m k + 1) / 2) (m k)).ncard = (m k + 1) / 2
    rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc]
    have := hm_ge2 k; omega
  let B : ℕ → TopologicalSpace.NonemptyCloseds X := blockSingletonSeq x₀ y J
  let P : TopologicalSpace.NonemptyCloseds X := TopologicalSpace.NonemptyCloseds.singleton x₀
  have hB_conv : IsWijsmanConv B P := isWijsmanConv_blockSingletonSeq_of_tendsto hJ_fin hy_tend
  have hB_stat_f : IsWijsmanModulusStatConv f B P := hB_conv.isWijsmanModulusStatConv hf
  have hB_ui : IsWijsmanUniformlyIntegrable B :=
    hB_conv.isWijsmanBounded.isWijsmanUniformlyIntegrable
  have hB_mem : B ∈ wijsmanModulusCesaroClass X f := heq ▸ ⟨⟨P, hB_stat_f⟩, hB_ui⟩
  obtain ⟨L, hBL_f⟩ := hB_mem
  have hLP : L = P := (hBL_f.isWijsmanModulusStatConv_and_ui hf.isModulusFunction).1.unique
    hf.isModulusFunction hB_stat_f
  have hBP_f : IsWijsmanModulusCesaroConv f B P := hLP ▸ hBL_f
  have htend := isModulusCesaroConv_iff.mp (isWijsmanModulusCesaroConv_iff.mp hBP_f x₀)
  have hsub := htend.comp hm_strict.tendsto_atTop
  obtain ⟨k, hk_all⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hsub c hc_pos)
  have hk := hk_all k le_rfl
  change dist ((f (∑ j ∈ Finset.Icc 1 (m k),
    Real.toNNReal (dist (Metric.infDist x₀ (B j : Set X)) (Metric.infDist x₀ (P : Set X)))) : ℝ) /
    (f (m k) : ℝ)) 0 < c at hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  have hsum_ge :
      (m k : ℝ≥0) * Real.toNNReal (dist x₀ (y k) / 2) ≤
      ∑ j ∈ Finset.Icc 1 (m k),
        Real.toNNReal (dist (Metric.infDist x₀ (B j : Set X)) (Metric.infDist x₀ (P : Set X))) := by
    let sJk : Finset ℕ := (Finset.Icc 1 (m k)).filter (fun j ↦ j ∈ J k)
    have hsJk_card : sJk.card = (m k + 1) / 2 := by
      have hset : (sJk : Set ℕ) = J k ∩ Set.Icc 1 (m k) := by
        ext j
        simp only [sJk, Finset.coe_filter, Finset.mem_Icc, Set.mem_inter_iff, Set.mem_Icc,
          Set.mem_ofPred_eq]
        tauto
      have hnc : (J k ∩ Set.Icc 1 (m k)).ncard = sJk.card := by
        rw [← hset, Set.ncard_coe_finset]
      rw [← hnc, hJ_card k]
    have hsJk_sum :
        (((m k + 1) / 2 : ℕ) : ℝ≥0) * Real.toNNReal (dist x₀ (y k)) =
          ∑ j ∈ sJk, Real.toNNReal
            (dist (Metric.infDist x₀ (B j : Set X)) (Metric.infDist x₀ (P : Set X))) := by
      have hterm : ∀ j ∈ sJk,
          Real.toNNReal (dist (Metric.infDist x₀ (B j : Set X))
            (Metric.infDist x₀ (P : Set X))) =
          Real.toNNReal (dist x₀ (y k)) := fun j hj ↦ by
        rw [Real.dist_eq,
          abs_infDist_blockSingletonSeq_sub_self_of_mem hJ_disj (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hsJk_card, nsmul_eq_mul]
    have hmul_le : (m k : ℝ≥0) * Real.toNNReal (dist x₀ (y k) / 2) ≤
        (((m k + 1) / 2 : ℕ) : ℝ≥0) * Real.toNNReal (dist x₀ (y k)) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_natCast, Real.coe_toNNReal _ (half_pos (hy_pos k)).le,
        Real.coe_toNNReal _ (hy_pos k).le]
      have hhalf_le : (m k : ℝ) / 2 ≤ (((m k + 1) / 2 : ℕ) : ℝ) := by
        have hnat_r : (m k : ℝ) ≤ 2 * (((m k + 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m k ≤ 2 * ((m k + 1) / 2))
        linarith
      calc (m k : ℝ) * (dist x₀ (y k) / 2)
          = ((m k : ℝ) / 2) * dist x₀ (y k) := by ring
        _ ≤ (((m k + 1) / 2 : ℕ) : ℝ) * dist x₀ (y k) :=
            mul_le_mul_of_nonneg_right hhalf_le (hy_pos k).le
    calc (m k : ℝ≥0) * Real.toNNReal (dist x₀ (y k) / 2)
        ≤ (((m k + 1) / 2 : ℕ) : ℝ≥0) * Real.toNNReal (dist x₀ (y k)) := hmul_le
      _ = ∑ j ∈ sJk, Real.toNNReal
            (dist (Metric.infDist x₀ (B j : Set X)) (Metric.infDist x₀ (P : Set X))) := hsJk_sum
      _ ≤ ∑ j ∈ Finset.Icc 1 (m k), Real.toNNReal
            (dist (Metric.infDist x₀ (B j : Set X)) (Metric.infDist x₀ (P : Set X))) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hfm_pos : 0 < (f (m k) : ℝ) :=
    hf.isModulusFunction.coe_pos_iff.mpr (Nat.cast_pos.mpr (by have := hm_ge2 k; omega))
  have hf_ge : c ≤
      (f (∑ j ∈ Finset.Icc 1 (m k),
        Real.toNNReal (dist (Metric.infDist x₀ (B j : Set X))
          (Metric.infDist x₀ (P : Set X)))) : ℝ) / (f (m k) : ℝ) :=
    (le_div_iff₀ hfm_pos).mpr
      ((hm_f k).trans (NNReal.coe_le_coe.mpr (hf.isModulusFunction.mono hsum_ge)))
  linarith

/-- Unconditional specialization of `isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter`
to $\mathbb{R}$. -/
theorem isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter_real {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsUnboundedModulus f)
    (heq : wijsmanModulusCesaroClass ℝ f = wijsmanModulusStatClass ℝ f ∩ wijsmanUIClass ℝ) :
    IsCompatibleModulus f :=
  isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter hf ⟨0, accPt_zero_real⟩ heq

/-- Unconditional specialization of `isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter`
to $\mathbb{C}$. -/
theorem isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter_complex {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsUnboundedModulus f)
    (heq : wijsmanModulusCesaroClass ℂ f = wijsmanModulusStatClass ℂ f ∩ wijsmanUIClass ℂ) :
    IsCompatibleModulus f :=
  isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter hf ⟨0, accPt_zero_complex⟩ heq

end ConverseUI

end WijsmanUI

/-! ### 2. Discrete errata counterexample, bounded-modulus sharpness, and non-vacuity witness -/

section CounterexamplesAndWitnesses

private lemma isModulusCesaroConv_of_zero_or_one {f : ℝ≥0 → ℝ≥0} (_hf : Filter.IsModulusFunction f)
    {a : ℕ → ℝ} {L : ℝ} (h01 : ∀ k : ℕ, |a k - L| = 0 ∨ |a k - L| = 1)
    (hstat : IsModulusStatConv f a L) : IsModulusCesaroConv f a L := by
  classical
  rw [isModulusCesaroConv_iff]
  have hhalf := (isModulusStatConv_iff.mp hstat) (1 / 2) (by norm_num)
  rw [Filter.hasModulusDensity_iff] at hhalf
  refine hhalf.congr fun n ↦ ?_
  have hsum : ∑ k ∈ Finset.Icc 1 n, Real.toNNReal (dist (a k) L) =
      (Dynamics.prefixCardIcc {k : ℕ | (1 / 2 : ℝ) < dist (a k) L} n : ℝ≥0) := by
    have hcongr : ∑ k ∈ Finset.Icc 1 n, Real.toNNReal (dist (a k) L) =
        ∑ k ∈ Finset.Icc 1 n, if (1 / 2 : ℝ) < dist (a k) L then (1 : ℝ≥0) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.dist_eq]
      rcases h01 k with h0 | h1
      · rw [h0]; simp
      · rw [h1]; norm_num
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Dynamics.prefixCardIcc_eq_card_filter]
    congr 2
  rw [hsum]

/-- On `TwoPointReal` ($\{0, 1\} \subseteq \mathbb{R}$), `WN^f = WS^f ∩ WI` holds for **every**
modulus function `f` (whether compatible or not, and whether unbounded or not). -/
theorem wijsmanModulusCesaroClass_twoPointReal_eq_inter (f : ℝ≥0 → ℝ≥0)
    (hf : Filter.IsModulusFunction f) :
    wijsmanModulusCesaroClass TwoPointReal f =
      wijsmanModulusStatClass TwoPointReal f ∩ wijsmanUIClass TwoPointReal := by
  refine Set.Subset.antisymm (wijsmanModulusCesaroClass_subset_inter hf) ?_
  rintro A ⟨⟨L, hstat⟩, _⟩
  refine ⟨L, fun x ↦ isModulusCesaroConv_of_zero_or_one hf (fun k ↦ ?_)
    (isWijsmanModulusStatConv_iff.mp hstat x)⟩
  exact abs_infDist_sub_infDist_twoPointReal_eq_zero_or_one (A k) L x

/-- **Errata Counterexample**: `TwoPointReal` ($\{0, 1\} \subseteq \mathbb{R}$) is a nontrivial
metric space on which `Filter.logOneAddModulus` ($x \mapsto \log(1 + x)$) is an unbounded modulus
function satisfying `WN^f = WS^f ∩ WI` yet failing compatibility, witnessing the necessity of a
non-isolated point in `isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter`. -/
theorem counterexample_twoPointReal_modulusCesaro_eq_inter :
    Nontrivial TwoPointReal ∧
      Filter.IsUnboundedModulus Filter.logOneAddModulus ∧
      wijsmanModulusCesaroClass TwoPointReal Filter.logOneAddModulus =
        wijsmanModulusStatClass TwoPointReal Filter.logOneAddModulus ∩
          wijsmanUIClass TwoPointReal ∧
      ¬ IsCompatibleModulus Filter.logOneAddModulus :=
  ⟨instNontrivialTwoPointReal, Filter.isUnboundedModulus_logOneAddModulus,
    wijsmanModulusCesaroClass_twoPointReal_eq_inter Filter.logOneAddModulus
      Filter.isModulusFunction_logOneAddModulus,
    not_isCompatibleModulus_logOneAddModulus⟩

/-- `Filter.boundedFracModulus` ($x \mapsto x / (1 + x)$) is not compatible. -/
theorem not_isCompatibleModulus_boundedFracModulus :
    ¬ IsCompatibleModulus Filter.boundedFracModulus := fun hc ↦
  Filter.not_isUnboundedModulus_boundedFracModulus hc.isUnboundedModulus

private lemma notMem_of_hasModulusDensity_boundedFrac_zero {S : Set ℕ}
    (hS : Filter.HasModulusDensity Filter.boundedFracModulus S 0) {k : ℕ} (hk : 1 ≤ k) :
    k ∉ S := by
  classical
  intro hkS
  rw [Filter.hasModulusDensity_iff, Metric.tendsto_nhds] at hS
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hS (1 / 2) (by norm_num))
  let n : ℕ := max N k
  have hk_le_n : k ≤ n := le_max_right N k
  have hn_pos : 1 ≤ n := hk.trans hk_le_n
  have hcard_ge : 1 ≤ Dynamics.prefixCardIcc S n := by
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    exact Finset.card_pos.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hk_le_n⟩, hkS⟩⟩
  have hf_ge : (1 / 2 : ℝ) ≤ (Filter.boundedFracModulus (Dynamics.prefixCardIcc S n) : ℝ) := by
    have h1_le : (1 : ℝ≥0) ≤ Dynamics.prefixCardIcc S n := by exact_mod_cast hcard_ge
    calc (1 / 2 : ℝ) = (Filter.boundedFracModulus 1 : ℝ) := by
          norm_num [Filter.boundedFracModulus_apply]
      _ ≤ (Filter.boundedFracModulus (Dynamics.prefixCardIcc S n) : ℝ) :=
          NNReal.coe_le_coe.mpr (Filter.isModulusFunction_boundedFracModulus.mono h1_le)
  have hf_den_lt1 : (Filter.boundedFracModulus n : ℝ) < 1 :=
    NNReal.coe_lt_coe.mpr (Filter.boundedFracModulus_lt_one n)
  have hf_den_pos : 0 < (Filter.boundedFracModulus n : ℝ) :=
    Filter.isModulusFunction_boundedFracModulus.coe_pos_iff.mpr (Nat.cast_pos.mpr hn_pos)
  have hratio_gt : (1 / 2 : ℝ) <
      (Filter.boundedFracModulus (Dynamics.prefixCardIcc S n) : ℝ) /
        (Filter.boundedFracModulus n : ℝ) := by
    rw [lt_div_iff₀ hf_den_pos]; nlinarith
  have hlt := hN n (le_max_left N k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  linarith

private lemma eq_of_isModulusStatConv_boundedFrac {Y : Type*} [PseudoMetricSpace Y]
    {a : ℕ → Y} {L : Y} (h : IsModulusStatConv Filter.boundedFracModulus a L)
    {k : ℕ} (hk : 1 ≤ k) : dist (a k) L = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
  have hnot := notMem_of_hasModulusDensity_boundedFrac_zero
    ((isModulusStatConv_iff.mp h) ε hε) hk
  rw [Set.mem_ofPred_eq, not_lt] at hnot
  linarith

/-- For the bounded modulus `Filter.boundedFracModulus`, `WN^f = WS^f ∩ WI` holds on **every**
pseudometric space `X` (in particular on `ℝ`), showing sharpness of the unboundedness hypothesis
`Filter.IsUnboundedModulus f` in `isCompatibleModulus_of_wijsmanModulusCesaroClass_eq_inter`. -/
theorem wijsmanModulusCesaroClass_boundedFracModulus_eq_inter (X : Type*) [PseudoMetricSpace X] :
    wijsmanModulusCesaroClass X Filter.boundedFracModulus =
      wijsmanModulusStatClass X Filter.boundedFracModulus ∩ wijsmanUIClass X := by
  refine Set.Subset.antisymm
    (wijsmanModulusCesaroClass_subset_inter Filter.isModulusFunction_boundedFracModulus) ?_
  rintro A ⟨⟨L, hstat⟩, _⟩
  refine ⟨L, fun x ↦ ?_⟩
  rw [isModulusCesaroConv_iff]
  have hsum_zero : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n,
      Real.toNNReal (dist (Metric.infDist x (A k : Set X)) (Metric.infDist x (L : Set X))) = 0 :=
    fun n ↦ Finset.sum_eq_zero fun k hk ↦ by
      rw [eq_of_isModulusStatConv_boundedFrac (isWijsmanModulusStatConv_iff.mp hstat x)
        (Finset.mem_Icc.mp hk).1, Real.toNNReal_zero]
  simp [hsum_zero, Filter.boundedFracModulus_apply]

/-- Concrete witness sequence in $\mathrm{CL}(\mathbb{R})$ placing $\{2^m\}$ at dyadic square
indices $n = 4^m$ ($m \ge 1$) and $\{0\}$ elsewhere, witnessing a sequence that is Wijsman
uniformly integrable and $f$-strong Cesàro convergent for $f(x) = x + \log(1 + x)$ without being
Wijsman bounded. -/
noncomputable def dyadicSpikeSetSeq (n : ℕ) : TopologicalSpace.NonemptyCloseds ℝ := by
  classical
  exact if ∃ m : ℕ, 1 ≤ m ∧ n = 4 ^ m then
    TopologicalSpace.NonemptyCloseds.singleton (Real.sqrt (n : ℝ))
  else
    TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ)

/-- Definitional unfolding of `dyadicSpikeSetSeq`. -/
theorem dyadicSpikeSetSeq_def (n : ℕ) :
    dyadicSpikeSetSeq n =
      @ite _ (∃ m : ℕ, 1 ≤ m ∧ n = 4 ^ m) (Classical.propDecidable _)
        (TopologicalSpace.NonemptyCloseds.singleton (Real.sqrt (n : ℝ)))
        (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ)) := by
  classical rfl

/-- At `n = 4 ^ m` with `1 ≤ m`, `dyadicSpikeSetSeq (4 ^ m) = singleton (2 ^ m)`. -/
@[simp]
theorem dyadicSpikeSetSeq_four_pow {m : ℕ} (hm : 1 ≤ m) :
    dyadicSpikeSetSeq (4 ^ m) = TopologicalSpace.NonemptyCloseds.singleton ((2 : ℝ) ^ m) := by
  classical
  rw [dyadicSpikeSetSeq_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, hm, rfl⟩ h]
  congr 1
  have h4 : ((4 ^ m : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by
    push_cast; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  rw [h4, Real.sqrt_sq (by positivity)]

/-- When `n` is not of the form `4 ^ m` (`1 ≤ m`), `dyadicSpikeSetSeq n = singleton 0`. -/
theorem dyadicSpikeSetSeq_of_not_pow {n : ℕ} (hn : ¬ ∃ m : ℕ, 1 ≤ m ∧ n = 4 ^ m) :
    dyadicSpikeSetSeq n = TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) := by
  classical
  rw [dyadicSpikeSetSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- `dyadicSpikeSetSeq` is not Wijsman bounded in $\mathrm{CL}(\mathbb{R})$. -/
theorem not_isWijsmanBounded_dyadicSpikeSetSeq : ¬ IsWijsmanBounded dyadicSpikeSetSeq := by
  intro hbdd
  obtain ⟨M, hM⟩ := isWijsmanBounded_iff.mp hbdd 0
  let m : ℕ := ⌈max M 0⌉₊ + 1
  have hle := hM (4 ^ m) (Nat.one_le_pow m 4 (by norm_num))
  rw [dyadicSpikeSetSeq_four_pow (Nat.le_add_left 1 _),
    TopologicalSpace.NonemptyCloseds.coe_singleton, Metric.infDist_singleton, Real.dist_eq,
    zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hle
  have hm_gt_M : M < (m : ℝ) := by
    have hm_coe : (m : ℝ) = (⌈max M 0⌉₊ : ℝ) + 1 := by dsimp [m]; push_cast; rfl
    linarith [Nat.le_ceil (max M 0), le_max_left M 0]
  have hm_lt_pow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
  linarith

private lemma dist_dyadicSpikeSetSeq_le_zero (x : ℝ) (k : ℕ) :
    dist (Metric.infDist x (dyadicSpikeSetSeq k : Set ℝ))
      (Metric.infDist x (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ)) ≤
    dist (Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq k : Set ℝ))
      (Metric.infDist (0 : ℝ) (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ)) := by
  classical
  by_cases hk : ∃ m : ℕ, 1 ≤ m ∧ k = 4 ^ m
  · obtain ⟨m, hm1, rfl⟩ := hk
    rw [dyadicSpikeSetSeq_four_pow hm1]
    simp only [TopologicalSpace.NonemptyCloseds.coe_singleton, Metric.infDist_singleton,
      dist_self, Real.dist_eq, sub_zero]
    have htri : |dist x ((2 : ℝ) ^ m) - dist x 0| ≤ dist 0 ((2 : ℝ) ^ m) := by
      rw [dist_comm x ((2 : ℝ) ^ m), dist_comm x 0, dist_comm 0 ((2 : ℝ) ^ m)]
      exact abs_dist_sub_le ((2 : ℝ) ^ m) 0 x
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)] using htri
  · rw [dyadicSpikeSetSeq_of_not_pow hk, dist_self]
    exact dist_nonneg

private lemma isStrongCesaroConv_dyadicSpikeSetSeq_zero :
    IsStrongCesaroConv
      (fun n : ℕ ↦ Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq n : Set ℝ))
      (Metric.infDist (0 : ℝ) (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ)) := by
  classical
  rw [isStrongCesaroConv_iff, Metric.tendsto_nhds]
  intro ε hε
  let N : ℕ := ⌈(2 / ε) ^ 2⌉₊ + 1
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hN_gt : (2 / ε) ^ 2 < (n : ℝ) := by
    have hN_coe : (N : ℝ) = (⌈(2 / ε) ^ 2⌉₊ : ℝ) + 1 := by dsimp [N]; push_cast; rfl
    linarith [Nat.le_ceil ((2 / ε) ^ 2), show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
  have hn_pos : 1 ≤ n := (Nat.le_add_left 1 _).trans hn
  have hsqrt_gt : 2 / ε < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / ε)]
    exact Real.sqrt_lt_sqrt (by positivity) hN_gt
  have hex_K : ∃ K : ℕ, n < 4 ^ (K + 1) := by
    refine ⟨n, ?_⟩
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
    have h3 : 4 ^ n ≤ 4 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    omega
  let K : ℕ := Nat.find hex_K
  have hK_lt : n < 4 ^ (K + 1) := Nat.find_spec hex_K
  have hK_le : 4 ^ K ≤ n := by
    by_cases hK0 : K = 0
    · simpa [hK0] using hn_pos
    · have hmin : ¬ n < 4 ^ ((K - 1) + 1) :=
        Nat.find_min hex_K (Nat.sub_lt (Nat.pos_of_ne_zero hK0) zero_lt_one)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hK0)] at hmin
      exact not_lt.mp hmin
  let S : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ ∃ m : ℕ, 1 ≤ m ∧ k = 4 ^ m)
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n,
      dist (Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq k : Set ℝ))
        (Metric.infDist (0 : ℝ)
          (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ)) =
      ∑ k ∈ S, Real.sqrt (k : ℝ) := by
    have hcongr : ∑ k ∈ Finset.Icc 1 n,
        dist (Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq k : Set ℝ))
          (Metric.infDist (0 : ℝ)
            (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ)) =
        ∑ k ∈ Finset.Icc 1 n,
          if ∃ m : ℕ, 1 ≤ m ∧ k = 4 ^ m then Real.sqrt (k : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [dyadicSpikeSetSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
        simp [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)]
      · rw [dyadicSpikeSetSeq_of_not_pow hk]; simp
    rw [hcongr, ← Finset.sum_filter]
  have hS_sub : S ⊆ (Finset.Icc 1 K).image (fun m : ℕ ↦ 4 ^ m) := fun k hk ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨_, hkn⟩, m, hm1, rfl⟩ := hk
    refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, ?_⟩, rfl⟩
    by_contra! hKm
    have hle : 4 ^ (K + 1) ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hKm
    omega
  have hsum_le_geom : ∑ k ∈ S, Real.sqrt (k : ℝ) ≤ ∑ m ∈ Finset.Icc 1 K, (2 : ℝ) ^ m :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ Real.sqrt_nonneg _).trans_eq <| by
      rw [Finset.sum_image fun a _ b _ hab ↦ Nat.pow_right_injective (by decide) hab]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h4 : ((4 ^ m : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by
        push_cast; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h4, Real.sqrt_sq (by positivity)]
  have hgeom : ∑ m ∈ Finset.Icc 1 K, (2 : ℝ) ^ m ≤ 2 * (2 : ℝ) ^ K := by
    have hsub_range : Finset.Icc 1 K ⊆ Finset.range (K + 1) := fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
    have hsum_range : ∑ m ∈ Finset.range (K + 1), (2 : ℝ) ^ m = (2 : ℝ) ^ (K + 1) - 1 := by
      have h := geom_sum_mul (2 : ℝ) (K + 1); norm_num at h; linarith
    calc ∑ m ∈ Finset.Icc 1 K, (2 : ℝ) ^ m
        ≤ ∑ m ∈ Finset.range (K + 1), (2 : ℝ) ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ by positivity
      _ = (2 : ℝ) ^ (K + 1) - 1 := hsum_range
      _ ≤ 2 * (2 : ℝ) ^ K := by rw [pow_succ']; linarith
  have h2K_le : (2 : ℝ) ^ K ≤ Real.sqrt (n : ℝ) := by
    have h4K : ((4 ^ K : ℕ) : ℝ) = ((2 : ℝ) ^ K) ^ 2 := by
      push_cast; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) ^ K), ← h4K]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hK_le)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hdiv_le :
      (∑ k ∈ Finset.Icc 1 n,
        dist (Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq k : Set ℝ))
          (Metric.infDist (0 : ℝ)
            (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ))) / (n : ℝ) ≤
        2 / Real.sqrt (n : ℝ) := by
    rw [hsum_eq]
    have hnum_le : ∑ k ∈ S, Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (n : ℝ) :=
      hsum_le_geom.trans (hgeom.trans (by linarith))
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    calc (∑ k ∈ S, Real.sqrt (k : ℝ)) / (n : ℝ)
        ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hnum_le hn_pos_r.le
      _ = 2 / Real.sqrt (n : ℝ) := by
          rw [div_eq_div_iff hn_pos_r.ne' hsqrt_pos.ne']
          linarith [Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have h2_div_lt : 2 / Real.sqrt (n : ℝ) < ε := (div_lt_iff₀ hsqrt_pos).mpr <| by
    have h := (div_lt_iff₀ hε).mp hsqrt_gt; linarith [mul_comm (Real.sqrt (n : ℝ)) ε]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    (Nat.cast_nonneg n))]
  exact hdiv_le.trans_lt h2_div_lt

/-- `dyadicSpikeSetSeq` is Wijsman strong Cesàro convergent to `{0}` in
$\mathrm{CL}(\mathbb{R})$. -/
theorem isWijsmanCesaroConv_dyadicSpikeSetSeq :
    IsWijsmanCesaroConv dyadicSpikeSetSeq
      (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ)) := by
  intro x
  rw [isStrongCesaroConv_iff]
  refine squeeze_zero (fun n ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    (Nat.cast_nonneg n)) (fun n ↦ ?_)
    (isStrongCesaroConv_iff.mp isStrongCesaroConv_dyadicSpikeSetSeq_zero)
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun k _ ↦ dist_dyadicSpikeSetSeq_le_zero x k) (Nat.cast_nonneg n)

/-- `dyadicSpikeSetSeq` is Wijsman uniformly integrable in $\mathrm{CL}(\mathbb{R})$. -/
theorem isWijsmanUniformlyIntegrable_dyadicSpikeSetSeq :
    IsWijsmanUniformlyIntegrable dyadicSpikeSetSeq :=
  isWijsmanUniformlyIntegrable_of_exists
    isStrongCesaroConv_dyadicSpikeSetSeq_zero.isUniformlyIntegrable

/-- `dyadicSpikeSetSeq` is Wijsman $f$-strong Cesàro convergent to `{0}` for the compatible modulus
$f(x) = x + \log(1 + x)$ (`rpowAddLogModulus 1`). -/
theorem isWijsmanModulusCesaroConv_dyadicSpikeSetSeq :
    IsWijsmanModulusCesaroConv (rpowAddLogModulus 1) dyadicSpikeSetSeq
      (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ)) :=
  (isCompatibleModulus_rpowAddLogModulus
    ⟨zero_lt_one, le_rfl⟩).isWijsmanModulusCesaroConv_iff_isWijsmanCesaroConv.mpr
    isWijsmanCesaroConv_dyadicSpikeSetSeq

/-- `dyadicSpikeSetSeq` is Wijsman $f$-statistically convergent to `{0}` for the compatible
modulus $f(x) = x + \log(1 + x)$ (`rpowAddLogModulus 1`). -/
theorem isWijsmanModulusStatConv_dyadicSpikeSetSeq :
    IsWijsmanModulusStatConv (rpowAddLogModulus 1) dyadicSpikeSetSeq
      (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ)) :=
  (isWijsmanModulusCesaroConv_dyadicSpikeSetSeq.isWijsmanModulusStatConv_and_ui
    (isModulusFunction_rpowAddLogModulus ⟨zero_lt_one, le_rfl⟩)).1

/-- Joint intended-domain non-vacuity witness on $\mathbb{R}$ for $f(x) = x + \log(1 + x)$
(`rpowAddLogModulus 1`): `f` is compatible, while `dyadicSpikeSetSeq` is **not** Wijsman bounded
yet belongs to `WI`, `WS^f`, and `WN^f` with limit `{0}`. -/
theorem witness_unbounded_wijsmanUI_dyadicSpikeSetSeq :
    IsCompatibleModulus (rpowAddLogModulus 1) ∧
      ¬ IsWijsmanBounded dyadicSpikeSetSeq ∧
      IsWijsmanUniformlyIntegrable dyadicSpikeSetSeq ∧
      IsWijsmanModulusStatConv (rpowAddLogModulus 1) dyadicSpikeSetSeq
        (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ)) ∧
      IsWijsmanModulusCesaroConv (rpowAddLogModulus 1) dyadicSpikeSetSeq
        (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ)) :=
  ⟨isCompatibleModulus_rpowAddLogModulus ⟨zero_lt_one, le_rfl⟩,
    not_isWijsmanBounded_dyadicSpikeSetSeq,
    isWijsmanUniformlyIntegrable_dyadicSpikeSetSeq,
    isWijsmanModulusStatConv_dyadicSpikeSetSeq,
    isWijsmanModulusCesaroConv_dyadicSpikeSetSeq⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2307_02221
