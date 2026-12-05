module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2306_16553.MkvDynamics

/-!
# Linear Mean-Field Model, Frobenius Contraction, and Explicit Trajectory Formula

This module formalizes the Section 4.0 linear mean-field specification of `arXiv:2306.16553v1`
(`h = 1`, class-dependent nonnegative influencer weights, uniform `[0, 1]` thresholds independent
of communities, and sub-unit row sums), proving the linear macro-scale formula
$\boldsymbol{\phi}(p, x^0) = C p + C^0 x^0$, the Lipschitz bound $(\mathbf{H}_\phi)$ with
$K_\phi = \max_{k, \ell} c_{k, \ell}$, the strict Frobenius contraction $\|C\|_F < 1$,
invertibility of $I_K - C$ with Neumann series $(I_K - C)^{-1} = \sum_{n=0}^\infty C^n$, and the
explicit trajectory formula `\eqref{eq-attraction}` for $\mathbf{P}^{\mathrm{MKV}}(t)$.

## Main declarations

* `Papers.«arxiv-2306.16553».IsLinearMeanFieldSetup`: Section 4 standing assumptions on `(c, c0)`
  and the single-agent feature law.
* `Papers.«arxiv-2306.16553».communityMassDiag`,
  `Papers.«arxiv-2306.16553».linearPeerMatrix`,
  `Papers.«arxiv-2306.16553».linearInfluencerMatrix`,
  `Papers.«arxiv-2306.16553».weightedInfluencerProcess`: matrices $M_K$, $C = M_K c$,
  $C^0 = M_K c^0$, and weighted influencer process $\mathbf{P}^0(t) = C^0 \mathbf{X}^0(t)$.
* `Papers.«arxiv-2306.16553».meanInfluence_eq_linear`,
  `Papers.«arxiv-2306.16553».isLipschitzMeanInfluence_of_linearSetup`: linear form of
  `meanInfluence` on `communitySimplex K` and verification of $(\mathbf{H}_\phi)$.
* `Papers.«arxiv-2306.16553».frobenius_norm_linearPeerMatrix_lt_one`,
  `Papers.«arxiv-2306.16553».isUnit_one_sub_linearPeerMatrix`,
  `Papers.«arxiv-2306.16553».geom_sum_linearPeerMatrix_eq`: Frobenius norm contraction
  $\|C\|_F < 1$, invertibility of $1 - C$, and finite geometric sum identity.
* `Papers.«arxiv-2306.16553».linearMkvProcess`,
  `Papers.«arxiv-2306.16553».linearMkvProcess_eq_add_sum`,
  `Papers.«arxiv-2306.16553».mkvPublicOpinion_ae_eq_linearMkvProcess`: pathwise linear
  McKean--Vlasov recurrence `\eqref{PMKVlinmulti}`, closed form `\eqref{eq-attraction}`, and
  almost sure identification with `mkvPublicOpinion` when $h = 1$.

## Source correspondence

* Section 4 (`\label{sec-Linear}`, lines 898--964): linear macro-scale function, Frobenius norm
  invertibility of $I_K - C$, `\eqref{PMKVlinmulti}`, and `\eqref{eq-attraction}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

/-! ### Section 4 standing linear mean-field setup and macro-scale function -/

section LinearMeanField

/-- Standing assumptions for the Section 4 linear mean-field model: nonnegative peer and
class-level influencer matrices `c` and `c0` with nonzero rows of `c0`, row sums
$\sum_\ell c_{k,\ell} + \sum_m c^0_{k,m} \le 1$, class-determined influencer weights, and uniform
`[0, 1]` thresholds independent of community membership. -/
structure IsLinearMeanFieldSetup {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ) (c0 : Matrix (Fin K) (Fin M₀) ℝ)
    (f₀ : Ω → AgentFeatures K M₀) : Prop where
  /-- Measurability of the single-agent feature vector `f₀`. -/
  measurable_features : Measurable f₀
  /-- Nonnegativity of peer-influence entries $c_{k,\ell} \ge 0$. -/
  c_nonneg : ∀ k l, 0 ≤ c k l
  /-- Nonnegativity of class-influencer entries $c^0_{k,m} \ge 0$. -/
  c0_nonneg : ∀ k m, 0 ≤ c0 k m
  /-- Every community row $c^0_k$ of the influencer weight matrix is nonzero. -/
  c0_row_nonzero : ∀ k, ∃ m, c0 k m ≠ 0
  /-- Total row weight bound $\sum_\ell c_{k,\ell} + \sum_m c^0_{k,m} \le 1$ for every class `k`. -/
  row_sum_le_one : ∀ k, (∑ l, c k l) + (∑ m, c0 k m) ≤ 1
  /-- Influencer weights depend on individuals solely through their class $\kappa_0$. -/
  influencerWeight_ae_eq : ∀ᵐ ω ∂P, ∀ m, (f₀ ω).influencerWeight m = c0 (f₀ ω).community m
  /-- Personal thresholds follow the uniform law on `[0, 1]`. -/
  hasLaw_threshold : HasLaw (fun ω ↦ (f₀ ω).threshold) (TauCeti.Probability.uniformMeasure 0 1) P
  /-- Thresholds are independent of community membership. -/
  indep_threshold_community : IndepFun (fun ω ↦ (f₀ ω).threshold) (fun ω ↦ (f₀ ω).community) P

/-- Strict sub-unit peer row sum $\sum_\ell c_{k,\ell} < 1$ implied by `c0_row_nonzero` and
`row_sum_le_one` (Section 4, line 905). -/
theorem IsLinearMeanFieldSetup.peer_row_sum_lt_one {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀) (k : Fin K) :
    ∑ l : Fin K, c k l < 1 := by
  obtain ⟨m₀, hm₀⟩ := hlin.c0_row_nonzero k
  have hm₀_pos : 0 < c0 k m₀ := lt_of_le_of_ne (hlin.c0_nonneg k m₀) hm₀.symm
  have hc0_pos : 0 < ∑ m : Fin M₀, c0 k m :=
    lt_of_lt_of_le hm₀_pos (Finset.single_le_sum (fun m _ ↦ hlin.c0_nonneg k m) (Finset.mem_univ _))
  linarith [hlin.row_sum_le_one k]

/-- Diagonal matrix $M_K = \mathrm{diag}(\mu_1, \dots, \mu_K)$ of community probabilities
$\mu_k = \mathbb{P}(\kappa_0 = k)$. -/
def communityMassDiag {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (f₀ : Ω → AgentFeatures K M₀) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal fun k ↦ P.real {ω | (f₀ ω).community = k}

/-- Rescaled peer-influence matrix $\mathbf{C} = M_K c$. -/
def linearPeerMatrix {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    (f₀ : Ω → AgentFeatures K M₀) : Matrix (Fin K) (Fin K) ℝ :=
  communityMassDiag P f₀ * c

/-- Rescaled major-influencer weight matrix $\mathbf{C}^0 = M_K c^0$. -/
def linearInfluencerMatrix {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c0 : Matrix (Fin K) (Fin M₀) ℝ)
    (f₀ : Ω → AgentFeatures K M₀) : Matrix (Fin K) (Fin M₀) ℝ :=
  communityMassDiag P f₀ * c0

/-- Weighted major-influencer opinion process $\mathbf{P}^0(t) = \mathbf{C}^0 \mathbf{X}^0(t)$. -/
def weightedInfluencerProcess {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c0 : Matrix (Fin K) (Fin M₀) ℝ)
    (f₀ : Ω → AgentFeatures K M₀) (X0 : ℕ → Ω → Fin M₀ → Fin 2)
    (t : ℕ) (ω : Ω) : Fin K → ℝ :=
  (linearInfluencerMatrix P c0 f₀).mulVec fun m ↦ opinionVal (X0 t ω m)

@[simp, grind =] lemma linearPeerMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    (f₀ : Ω → AgentFeatures K M₀) (k l : Fin K) :
    linearPeerMatrix P c f₀ k l = P.real {ω | (f₀ ω).community = k} * c k l := by
  simp [linearPeerMatrix, communityMassDiag]

@[simp, grind =] lemma linearInfluencerMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c0 : Matrix (Fin K) (Fin M₀) ℝ)
    (f₀ : Ω → AgentFeatures K M₀) (k : Fin K) (m : Fin M₀) :
    linearInfluencerMatrix P c0 f₀ k m = P.real {ω | (f₀ ω).community = k} * c0 k m := by
  simp [linearInfluencerMatrix, communityMassDiag]

lemma weightedInfluencerProcess_def {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c0 : Matrix (Fin K) (Fin M₀) ℝ)
    (f₀ : Ω → AgentFeatures K M₀) (X0 : ℕ → Ω → Fin M₀ → Fin 2)
    (t : ℕ) (ω : Ω) :
    weightedInfluencerProcess P c0 f₀ X0 t ω =
      (linearInfluencerMatrix P c0 f₀).mulVec fun m ↦ opinionVal (X0 t ω m) := rfl

lemma sum_community_probReal_eq_one {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {f₀ : Ω → AgentFeatures K M₀} (hf₀ : Measurable f₀) :
    ∑ k : Fin K, P.real {ω | (f₀ ω).community = k} = 1 := by
  have hm (k : Fin K) : MeasurableSet {ω | (f₀ ω).community = k} :=
    measurableSet_eq_fun (AgentFeatures.measurable_community.comp hf₀) measurable_const
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K))
      (fun k ↦ {ω | (f₀ ω).community = k}) := by
    intro k₁ _ k₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  rw [← measureReal_biUnion_finset hdisj fun k _ ↦ hm k]
  have huniv : (⋃ k ∈ (Finset.univ : Finset (Fin K)), {ω | (f₀ ω).community = k}) = Set.univ := by
    ext ω; simp
  rw [huniv, probReal_univ]

/-- Under `IsLinearMeanFieldSetup`, the macro-scale influence function `meanInfluence` takes the
exact affine-linear form $\boldsymbol{\phi}(p, x^0) = \mathbf{C} p + \mathbf{C}^0 x^0$ on
`communitySimplex K` (Section 4, line 914). -/
theorem meanInfluence_eq_linear {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω}
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀)
    {p : Fin K → ℝ} (hp : p ∈ communitySimplex K) (x0 : Fin M₀ → Fin 2) :
    meanInfluence P c f₀ p x0 =
      (linearPeerMatrix P c f₀).mulVec p +
        (linearInfluencerMatrix P c0 f₀).mulVec (fun m ↦ opinionVal (x0 m)) := by
  ext k
  let u : ℝ := (∑ l : Fin K, c k l * p l) + ∑ m : Fin M₀, c0 k m * opinionVal (x0 m)
  have hu0 : 0 ≤ u :=
    add_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hlin.c_nonneg k l) (hp.1 l))
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hlin.c0_nonneg k m) (opinionVal_nonneg _))
  have hu1 : u ≤ 1 := by
    calc
      u ≤ (∑ l : Fin K, c k l * 1) + ∑ m : Fin M₀, c0 k m * 1 :=
        add_le_add
          (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
            (coord_le_one_of_mem_communitySimplex hp l) (hlin.c_nonneg k l))
          (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (opinionVal_le_one (x0 m)) (hlin.c0_nonneg k m))
      _ = (∑ l : Fin K, c k l) + ∑ m : Fin M₀, c0 k m := by simp
      _ ≤ 1 := hlin.row_sum_le_one k
  have hae_set :
      ({ω | opinionScore c (f₀ ω) p x0 > (f₀ ω).threshold ∧ (f₀ ω).community = k} : Set Ω) =ᵐ[P]
        ({ω | (f₀ ω).threshold < u} ∩ {ω | (f₀ ω).community = k} : Set Ω) := by
    filter_upwards [hlin.influencerWeight_ae_eq] with ω hwt
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hsc, hκ⟩ ↦ ⟨?_, hκ⟩, fun ⟨hlt, hκ⟩ ↦ ⟨?_, hκ⟩⟩
    · simpa [opinionScore_def, hwt, hκ, u, gt_iff_lt] using hsc
    · simpa [opinionScore_def, hwt, hκ, u, gt_iff_lt] using hlt
  rw [meanInfluence_def, measureReal_congr hae_set]
  have hind_inter := hlin.indep_threshold_community.measure_inter_preimage_eq_mul
    (Set.Iio u) {k} measurableSet_Iio (measurableSet_singleton k)
  have hinter_eq : ({ω | (f₀ ω).threshold < u} ∩ {ω | (f₀ ω).community = k} : Set Ω) =
      ((fun ω ↦ (f₀ ω).threshold) ⁻¹' Set.Iio u) ∩ ((fun ω ↦ (f₀ ω).community) ⁻¹' {k}) := rfl
  rw [hinter_eq, measureReal_def, hind_inter, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def]
  have hprob_u : P.real ((fun ω ↦ (f₀ ω).threshold) ⁻¹' Set.Iio u) = u := by
    change P.real {ω | (f₀ ω).threshold < u} = u
    rw [hlin.hasLaw_threshold.measureReal_eq measurableSet_Iio, measureReal_def,
      show ({x : ℝ | x < u} : Set ℝ) = Set.Iio u from rfl,
      TauCeti.Probability.uniformMeasure_Iio zero_lt_one hu1]
    simp [ENNReal.toReal_ofReal hu0]
  rw [hprob_u]
  have hprob_k : P.real ((fun ω ↦ (f₀ ω).community) ⁻¹' {k}) =
      P.real {ω | (f₀ ω).community = k} := rfl
  rw [hprob_k]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, linearPeerMatrix_apply,
    linearInfluencerMatrix_apply, u, add_mul, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Under `IsLinearMeanFieldSetup` with a positive upper bound `K_φ` on the entries of `c`
(in particular $K_\phi = \max_{k,\ell} c_{k,\ell}$ whenever $c \neq 0$), `meanInfluence` satisfies
`IsLipschitzMeanInfluence` with constant `K_φ` (Section 4, line 917). -/
theorem isLipschitzMeanInfluence_of_linearSetup {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀)
    {K_φ : ℝ} (hK_pos : 0 < K_φ) (hK_bound : ∀ k l, c k l ≤ K_φ) :
    IsLipschitzMeanInfluence P c f₀ K_φ := by
  refine ⟨hK_pos, fun p hp q hq x0 ↦ ?_⟩
  rw [meanInfluence_eq_linear hlin hp x0, meanInfluence_eq_linear hlin hq x0]
  cases K with
  | zero => simp
  | succ K' =>
      let _ : NeZero (K' + 1) := ⟨Nat.succ_ne_zero K'⟩
      have hterm (k : Fin (K' + 1)) :
          |((linearPeerMatrix P c f₀).mulVec p +
              (linearInfluencerMatrix P c0 f₀).mulVec (fun m ↦ opinionVal (x0 m))) k -
            ((linearPeerMatrix P c f₀).mulVec q +
              (linearInfluencerMatrix P c0 f₀).mulVec (fun m ↦ opinionVal (x0 m))) k| ≤
            P.real {ω | (f₀ ω).community = k} * (K_φ * ∑ l, |p l - q l|) := by
        have hsub : ((linearPeerMatrix P c f₀).mulVec p +
              (linearInfluencerMatrix P c0 f₀).mulVec (fun m ↦ opinionVal (x0 m))) k -
            ((linearPeerMatrix P c f₀).mulVec q +
              (linearInfluencerMatrix P c0 f₀).mulVec (fun m ↦ opinionVal (x0 m))) k =
            P.real {ω | (f₀ ω).community = k} * ∑ l, c k l * (p l - q l) := by
          simp only [Pi.add_apply, add_sub_add_right_eq_sub, Matrix.mulVec, dotProduct,
            linearPeerMatrix_apply, Finset.mul_sum]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hsub, abs_mul, abs_of_nonneg measureReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        calc
          |∑ l, c k l * (p l - q l)| ≤ ∑ l, |c k l * (p l - q l)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ l, c k l * |p l - q l| :=
            Finset.sum_congr rfl fun l _ ↦ by
              rw [abs_mul, abs_of_nonneg (hlin.c_nonneg k l)]
          _ ≤ ∑ l, K_φ * |p l - q l| :=
            Finset.sum_le_sum fun l _ ↦
              mul_le_mul_of_nonneg_right (hK_bound k l) (abs_nonneg _)
          _ = K_φ * ∑ l, |p l - q l| := by rw [← Finset.mul_sum]
      calc
        ∑ k, |((linearPeerMatrix P c f₀).mulVec p +
              (linearInfluencerMatrix P c0 f₀).mulVec (fun m ↦ opinionVal (x0 m))) k -
            ((linearPeerMatrix P c f₀).mulVec q +
              (linearInfluencerMatrix P c0 f₀).mulVec (fun m ↦ opinionVal (x0 m))) k| ≤
            ∑ k, P.real {ω | (f₀ ω).community = k} * (K_φ * ∑ l, |p l - q l|) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (∑ k, P.real {ω | (f₀ ω).community = k}) * (K_φ * ∑ l, |p l - q l|) := by
          rw [← Finset.sum_mul]
        _ = K_φ * ∑ l, |p l - q l| := by
          rw [sum_community_probReal_eq_one P hlin.measurable_features, one_mul]

/-- Strict Frobenius-norm contraction $\|\mathbf{C}\|_F < 1$ of `linearPeerMatrix`
(Section 4, lines 960--963). -/
theorem frobenius_norm_linearPeerMatrix_lt_one {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀) :
    ‖linearPeerMatrix P c f₀‖ < 1 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  cases K with
  | zero => simp
  | succ K' =>
      let _ : NeZero (K' + 1) := ⟨Nat.succ_ne_zero K'⟩
      have hsq_lt : ∑ k : Fin (K' + 1), ∑ l : Fin (K' + 1),
          ‖linearPeerMatrix P c f₀ k l‖ ^ (2 : ℝ) < 1 := by
        have h1 : ∑ k : Fin (K' + 1), ∑ l : Fin (K' + 1),
            ‖linearPeerMatrix P c f₀ k l‖ ^ (2 : ℝ) ≤
            ∑ k : Fin (K' + 1), P.real {ω | (f₀ ω).community = k} *
              ∑ l : Fin (K' + 1), c k l := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have hμ0 : 0 ≤ P.real {ω | (f₀ ω).community = k} := measureReal_nonneg
          have hμ1 : P.real {ω | (f₀ ω).community = k} ≤ 1 :=
            (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
          have hc0' : 0 ≤ c k l := hlin.c_nonneg k l
          have hc1 : c k l ≤ 1 :=
            (Finset.single_le_sum (fun j _ ↦ hlin.c_nonneg k j) (Finset.mem_univ l)).trans
              (hlin.peer_row_sum_lt_one k).le
          have hprod0 : 0 ≤ P.real {ω | (f₀ ω).community = k} * c k l := mul_nonneg hμ0 hc0'
          have hprod1 : P.real {ω | (f₀ ω).community = k} * c k l ≤ 1 :=
            (mul_le_mul_of_nonneg_left hc1 hμ0).trans (by linarith)
          rw [linearPeerMatrix_apply, Real.norm_eq_abs, abs_of_nonneg hprod0, Real.rpow_two]
          nlinarith [mul_nonneg hprod0 (sub_nonneg.mpr hprod1)]
        have hsum1 := sum_community_probReal_eq_one P hlin.measurable_features
        have hex_pos : ∃ k₀ : Fin (K' + 1), 0 < P.real {ω | (f₀ ω).community = k₀} := by
          by_contra! hall
          have hzero : ∑ k : Fin (K' + 1), P.real {ω | (f₀ ω).community = k} ≤ 0 :=
            Finset.sum_nonpos fun k _ ↦ hall k
          linarith
        obtain ⟨k₀, hk₀⟩ := hex_pos
        have hstrict : ∑ k : Fin (K' + 1), P.real {ω | (f₀ ω).community = k} *
              (∑ l : Fin (K' + 1), c k l) <
            ∑ k : Fin (K' + 1), P.real {ω | (f₀ ω).community = k} * 1 :=
          Finset.sum_lt_sum
            (fun k _ ↦ mul_le_mul_of_nonneg_left (hlin.peer_row_sum_lt_one k).le measureReal_nonneg)
            ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left (hlin.peer_row_sum_lt_one k₀) hk₀⟩
        simp only [mul_one, hsum1] at hstrict
        exact h1.trans_lt hstrict
      exact (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) hsq_lt).trans_eq Real.sqrt_one

/-- Submultiplicative Frobenius bound $\|\mathbf{C}^n\|_F \le \|\mathbf{C}\|_F^n$, converging to
`0` as $n \to \infty$. -/
theorem tendsto_linearPeerMatrix_pow_atTop_zero {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀) :
    Tendsto (fun n : ℕ ↦ linearPeerMatrix P c f₀ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (frobenius_norm_linearPeerMatrix_lt_one hlin)

/-- Invertibility of $I_K - \mathbf{C}$ under `IsLinearMeanFieldSetup` (Section 4, line 960). -/
theorem isUnit_one_sub_linearPeerMatrix {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀) :
    IsUnit (1 - linearPeerMatrix P c f₀) :=
  (Units.oneSub (linearPeerMatrix P c f₀) (frobenius_norm_linearPeerMatrix_lt_one hlin)).isUnit

theorem mul_one_sub_linearPeerMatrix_inv {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀) :
    (1 - linearPeerMatrix P c f₀) * (1 - linearPeerMatrix P c f₀)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_linearPeerMatrix hlin))

theorem one_sub_linearPeerMatrix_inv_mul {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀) :
    (1 - linearPeerMatrix P c f₀)⁻¹ * (1 - linearPeerMatrix P c f₀) = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_linearPeerMatrix hlin))

/-- Neumann series $(I_K - \mathbf{C})^{-1} = \sum_{n=0}^\infty \mathbf{C}^n$. -/
theorem one_sub_linearPeerMatrix_inv_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀) :
    (1 - linearPeerMatrix P c f₀)⁻¹ = ∑' n : ℕ, linearPeerMatrix P c f₀ ^ n := by
  rw [Matrix.nonsing_inv_eq_ringInverse,
    NormedRing.inverse_one_sub _ (frobenius_norm_linearPeerMatrix_lt_one hlin)]
  rfl

/-- Finite matrix geometric sum $\sum_{s=0}^{d-1} \mathbf{C}^s =
(I_K - \mathbf{C}^d)(I_K - \mathbf{C})^{-1}$. -/
theorem geom_sum_linearPeerMatrix_eq {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀) (d : ℕ) :
    (∑ s ∈ Finset.range d, linearPeerMatrix P c f₀ ^ s) =
      (1 - linearPeerMatrix P c f₀ ^ d) * (1 - linearPeerMatrix P c f₀)⁻¹ := by
  let C := linearPeerMatrix P c f₀
  have hmul : (∑ s ∈ Finset.range d, C ^ s) * (1 - C) = 1 - C ^ d := by
    induction d with
    | zero => simp
    | succ d ih =>
        rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
        abel
  calc
    ∑ s ∈ Finset.range d, C ^ s =
        ((∑ s ∈ Finset.range d, C ^ s) * (1 - C)) * (1 - C)⁻¹ := by
      rw [Matrix.mul_assoc, mul_one_sub_linearPeerMatrix_inv hlin, Matrix.mul_one]
    _ = (1 - C ^ d) * (1 - C)⁻¹ := by rw [hmul]

/-- Pathwise solution of the linear mean-field recurrence `\eqref{PMKVlinmulti}`
$\mathbf{P}(t + 1) = \mathbf{C}\mathbf{P}(t) + \mathbf{P}^0(t)$ starting from `p0`. -/
def linearMkvProcess {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    (p0 : Fin K → ℝ) (P0 : ℕ → Fin K → ℝ) : ℕ → Fin K → ℝ
  | 0 => p0
  | t + 1 => C.mulVec (linearMkvProcess C p0 P0 t) + P0 t

@[simp, grind =] lemma linearMkvProcess_zero {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    (p0 : Fin K → ℝ) (P0 : ℕ → Fin K → ℝ) :
    linearMkvProcess C p0 P0 0 = p0 := rfl

@[simp, grind =] lemma linearMkvProcess_succ {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    (p0 : Fin K → ℝ) (P0 : ℕ → Fin K → ℝ) (t : ℕ) :
    linearMkvProcess C p0 P0 (t + 1) =
      C.mulVec (linearMkvProcess C p0 P0 t) + P0 t := rfl

/-- Explicit variation-of-constants formula `\eqref{eq-attraction}`:
$\mathbf{P}(t) = \mathbf{C}^t \mathbf{P}(0) +
\sum_{s=0}^{t-1} \mathbf{C}^s \mathbf{P}^0(t - 1 - s)$. -/
theorem linearMkvProcess_eq_add_sum {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    (p0 : Fin K → ℝ) (P0 : ℕ → Fin K → ℝ) (t : ℕ) :
    linearMkvProcess C p0 P0 t =
      (C ^ t).mulVec p0 + ∑ s ∈ Finset.range t, (C ^ s).mulVec (P0 (t - 1 - s)) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [linearMkvProcess_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
        Matrix.mulVec_sum]
      have hshift :
          (∑ s ∈ Finset.range (t + 1), (C ^ s).mulVec (P0 (t - s))) =
            P0 t + ∑ s ∈ Finset.range t, C.mulVec ((C ^ s).mulVec (P0 (t - 1 - s))) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Matrix.one_mulVec, Nat.sub_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Matrix.mulVec_mulVec, ← pow_succ', show t - (s + 1) = t - 1 - s by omega]
      simp only [Nat.add_sub_cancel]
      rw [hshift]
      abel

/-- Addition formula stepping `linearMkvProcess` forward by `d` steps from any base time `σ`:
$\mathbf{P}(\sigma + d) = \mathbf{C}^d \mathbf{P}(\sigma) +
\sum_{s=0}^{d-1} \mathbf{C}^s \mathbf{P}^0(\sigma + d - 1 - s)$. -/
theorem linearMkvProcess_add {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    (p0 : Fin K → ℝ) (P0 : ℕ → Fin K → ℝ) (σ d : ℕ) :
    linearMkvProcess C p0 P0 (σ + d) =
      (C ^ d).mulVec (linearMkvProcess C p0 P0 σ) +
        ∑ s ∈ Finset.range d, (C ^ s).mulVec (P0 (σ + d - 1 - s)) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← Nat.add_assoc, linearMkvProcess_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        ← pow_succ', Matrix.mulVec_sum]
      have hshift :
          (∑ s ∈ Finset.range (d + 1), (C ^ s).mulVec (P0 (σ + d - s))) =
            P0 (σ + d) + ∑ s ∈ Finset.range d, C.mulVec ((C ^ s).mulVec (P0 (σ + d - 1 - s))) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Matrix.one_mulVec, Nat.sub_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Matrix.mulVec_mulVec, ← pow_succ', show σ + d - (s + 1) = σ + d - 1 - s by omega]
      simp only [Nat.add_sub_cancel]
      rw [hshift]
      abel

/-- Under `IsLinearMeanFieldSetup` and synchronized updates `h = 1`, `mkvPublicOpinion` coincides
almost surely at every time `t` with `linearMkvProcess` (`\eqref{PMKVlinmulti}`). -/
theorem mkvPublicOpinion_ae_eq_linearMkvProcess {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P c c0 (χ 0)) (t : ℕ) :
    ∀ᵐ ω ∂P, mkvPublicOpinion P c χ X0 B t ω =
      linearMkvProcess (linearPeerMatrix P c (χ 0))
        (fun k ↦ P.real {ω' | (χ 0 ω').initOpinion = 1 ∧ (χ 0 ω').community = k})
        (fun s ↦ weightedInfluencerProcess P c0 (χ 0) X0 s ω) t := by
  induction t with
  | zero =>
      filter_upwards [mkvPublicOpinion_zero_ae_eq c hiid hclocks] with ω hω
      ext k; exact hω k
  | succ t ih =>
      filter_upwards [ih, mkvPublicOpinion_succ_ae_eq c hiid hclocks t,
        mkvPublicOpinion_ae_mem_communitySimplex c hiid hclocks t] with ω hih hrec hmem
      have hphi := meanInfluence_eq_linear hlin hmem (X0 t ω)
      ext k
      rw [hrec k, sub_self, zero_mul, zero_add, one_mul, hphi, hih, linearMkvProcess_succ]
      rfl

/-- Concrete intended-domain check: `fadsFeatureMeasure p₁` with `fadsMatrix` satisfies
`IsLinearMeanFieldSetup`. -/
theorem isLinearMeanFieldSetup_fadsFeatureMeasure (p₁ : unitInterval) :
    IsLinearMeanFieldSetup (fadsFeatureMeasure p₁) fadsMatrix
      (Matrix.of fun k _ ↦ if k = 0 then (1 / 2 : ℝ) else 1 / 3) id := by
  let μκ : Measure (Fin 2) := bernoulliMeasure (0 : Fin 2) 1 p₁
  let μs : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let emb : Fin 2 × ℝ → AgentFeatures 2 1 := fun q ↦ ⟨0, q.1, fadsInfluencerWeight q.1, q.2⟩
  have hw_m : Measurable (fun q : Fin 2 × ℝ ↦ fadsInfluencerWeight q.1) :=
    (Measurable.of_discrete (f := fadsInfluencerWeight)).comp measurable_fst
  have hemb_m : Measurable emb :=
    AgentFeatures.measurable_mk measurable_const measurable_fst hw_m measurable_snd
  have hmp : MeasurePreserving emb (μκ.prod μs) (fadsFeatureMeasure p₁) := ⟨hemb_m, rfl⟩
  let c0_fads : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun k _ ↦ if k = 0 then (1 / 2 : ℝ) else 1 / 3
  refine ⟨measurable_id, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k l; fin_cases k <;> fin_cases l <;> simp
  · intro k m; fin_cases k <;> fin_cases m <;> norm_num
  · intro k; refine ⟨0, ?_⟩; fin_cases k <;> norm_num
  · intro k; fin_cases k <;> simp [Fin.sum_univ_two] <;> norm_num
  · change ∀ᵐ ω ∂(fadsFeatureMeasure p₁), ∀ m : Fin 1, ω.influencerWeight m = c0_fads ω.community m
    rw [← hmp.map_eq]
    have hms : MeasurableSet {ω : AgentFeatures 2 1 |
        ∀ m : Fin 1, ω.influencerWeight m = c0_fads ω.community m} := by
      have hset : ({ω : AgentFeatures 2 1 |
          ∀ m : Fin 1, ω.influencerWeight m = c0_fads ω.community m} : Set (AgentFeatures 2 1)) =
          ⋂ m : Fin 1, {ω | ω.influencerWeight m = c0_fads ω.community m} := by ext; simp
      rw [hset]
      refine MeasurableSet.iInter fun m ↦ measurableSet_eq_fun
        ((measurable_pi_apply m).comp AgentFeatures.measurable_influencerWeight)
        ((Measurable.of_discrete (f := fun k : Fin 2 ↦ c0_fads k m)).comp
          AgentFeatures.measurable_community)
    rw [ae_map_iff hemb_m.aemeasurable hms]
    exact Filter.Eventually.of_forall fun ⟨k, s⟩ m ↦ by simp [emb, c0_fads]
  · refine ⟨AgentFeatures.measurable_threshold.aemeasurable, ?_⟩
    change (fadsFeatureMeasure p₁).map AgentFeatures.threshold = μs
    rw [← hmp.map_eq, Measure.map_map AgentFeatures.measurable_threshold hemb_m]
    exact measurePreserving_snd.map_eq
  · change IndepFun AgentFeatures.threshold AgentFeatures.community (fadsFeatureMeasure p₁)
    rw [← hmp.map_eq,
      indepFun_iff_map_prod_eq_prod_map_map AgentFeatures.measurable_threshold.aemeasurable
        AgentFeatures.measurable_community.aemeasurable,
      Measure.map_map (AgentFeatures.measurable_threshold.prodMk
        AgentFeatures.measurable_community) hemb_m,
      Measure.map_map AgentFeatures.measurable_threshold hemb_m,
      Measure.map_map AgentFeatures.measurable_community hemb_m]
    have h1 : (AgentFeatures.threshold ∘ emb) = Prod.snd := rfl
    have h2 : (AgentFeatures.community ∘ emb) = Prod.fst := rfl
    have h12 : ((fun f ↦ (f.threshold, f.community)) ∘ emb) = Prod.swap := rfl
    rw [h1, h2, h12, measurePreserving_snd.map_eq, measurePreserving_fst.map_eq]
    exact Measure.prod_swap

end LinearMeanField

end Papers.arxiv_2306_16553
