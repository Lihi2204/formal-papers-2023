module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Normed.Lp.Basic

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Core Definitions for Orthogonality of Invariant Measures of Weighted Shifts

Foundational carriers, operators, invariant-measure predicates, Shields' similarity criterion,
centered isotropic Gaussian measures on `RCLike` scalar fields, product measures on
$\ell_p(\mathbb{N}, \mathbb{K})$, and natural-density / frequent-hypercyclicity definitions for
Grivaux, Matheron, and Menet (*arXiv:2312.13920v1*).

## Main declarations

- `instMeasurableSpaceLp`, `instBorelSpaceLp`, `polishSpace_lp`, `standardBorelSpace_lp`,
  `coordCLM`, `coordZeroKer`, `lpSet`, `measurableSet_lpSet`, `measurableEmbedding_lpCoe`.
- `weightProd`, `IsWeightSeq`, `weightedShiftSeq`, `weightedShiftCLM`.
- `AreSimilarCLM`, `areSimilarCLM_weightedShift_iff`,
  `areSimilarCLM_weightedShift_iff_liminf_limsup_enorm`.
- `IsInvariantProbMeasure`, `IsNonTrivialInvariantProbMeasure`, `removeZeroAtom`,
  `AreOrthogonalWRT`, `AreOrthogonalOps`,
  `areOrthogonalOps_iff_pos_zero_of_not_mutuallySingular`,
  `areOrthogonalOps_iff_eq_dirac_of_ac_both`.
- `centeredIsoGaussian`, `IsProductMeasureOnLp`, `IsGaussianProductMeasureOnSeq`,
  `IsGaussianProductMeasureOnLp`.
- `returnSet`, `lowerNaturalDensity`, `HasPositiveLowerDensity`, `HasPositiveDensity`,
  `IsFrequentlyHypercyclicVector`, `IsFrequentlyHypercyclic`.

## Source correspondence

Corresponds to `Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
(`arXiv:2312.13920v1`): `Intro` (`defortho`), `Sec2`, `Sec3` (`sim`), `Sec5` (Sections 5.1 & 5.3),
and Section 6.3.
-/

@[expose] public section
noncomputable section

open scoped ENNReal NNReal Topology Pointwise
open Filter MeasureTheory

namespace Papers.arxiv_2312_13920

/-! ### 1. Borel, Polish, and Standard Borel Structure on `lp` -/

section LpMeasurable

/-- Equip $\ell_p(E)$ ($1 \le p$) with the Borel $\sigma$-algebra of its norm topology. -/
scoped instance instMeasurableSpaceLp {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] : MeasurableSpace (lp E p) := borel (lp E p)

/-- The measurable space on $\ell_p(E)$ ($1 \le p$) is the Borel $\sigma$-algebra of its norm
topology. -/
scoped instance instBorelSpaceLp {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] : BorelSpace (lp E p) := ⟨rfl⟩

private lemma continuous_apply_lp {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (k : ℕ) : Continuous (fun x : lp E p ↦ x k) :=
  (lp.lipschitzWith_one_eval p k).continuous

/-- The hyperplane $\Lambda_{e_0^*} = \ker(e_0^*) = \{x \in \ell_p(\mathbb{N}, \mathbb{K}) \mid
x_0 = 0\}$. -/
def coordZeroKer (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) : Set (lp (fun _ : ℕ ↦ 𝕜) p) :=
  {x | x 0 = 0}
lemma coordZeroKer_def (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) :
    coordZeroKer 𝕜 p = {x | x 0 = 0} := rfl
@[simp, grind =] lemma mem_coordZeroKer_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜] {p : ℝ≥0∞}
    {x : lp (fun _ : ℕ ↦ 𝕜) p} : x ∈ coordZeroKer 𝕜 p ↔ x 0 = 0 := Iff.rfl

/-- The subset $\{x \in \mathbb{K}^{\mathbb{N}} \mid \mathrm{Mem\ell p}\ x\ p\}$ inside
$\mathbb{K}^{\mathbb{N}}$. -/
def lpSet (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) : Set (ℕ → 𝕜) := {x | Memℓp x p}
lemma lpSet_def (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) : lpSet 𝕜 p = {x | Memℓp x p} := rfl
@[simp, grind =] lemma mem_lpSet_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜] {p : ℝ≥0∞} {x : ℕ → 𝕜} :
    x ∈ lpSet 𝕜 p ↔ Memℓp x p := Iff.rfl
@[simp] lemma range_lpCoe {𝕜 : Type*} [NormedAddCommGroup 𝕜] {p : ℝ≥0∞} :
    Set.range (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) = lpSet 𝕜 p := by
  ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- For $1 \le p < \infty$, `lpSet 𝕜 p` is a Borel measurable subset of $\mathbb{K}^{\mathbb{N}}$.
-/
theorem measurableSet_lpSet {𝕜 : Type*} [NormedAddCommGroup 𝕜] [MeasurableSpace 𝕜]
    [OpensMeasurableSpace 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    MeasurableSet (lpSet 𝕜 p) := by
  have hp : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  have heq : lpSet 𝕜 p =
      ⋃ M : ℕ, ⋂ N : ℕ, {x : ℕ → 𝕜 | ∑ k ∈ Finset.range N, ‖x k‖ ^ p.toReal ≤ (M : ℝ)} := by
    ext x
    simp only [mem_lpSet_iff, memℓp_gen_iff'' hp, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨C, _, hC⟩ ↦ ⟨⌈C⌉₊, fun N ↦ (hC (Finset.range N)).trans (Nat.le_ceil C)⟩, ?_⟩
    rintro ⟨M, hM⟩; refine ⟨M, Nat.cast_nonneg M, fun s ↦ ?_⟩
    have hsub : s ⊆ Finset.range (s.sup id + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (hM (s.sup id + 1))
  rw [heq]
  refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun N ↦
    measurableSet_le (Finset.measurable_sum (Finset.range N) fun k _ ↦
      (continuous_norm.measurable.comp (measurable_pi_apply k)).pow_const p.toReal) measurable_const

end LpMeasurable

section LpRCLike

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For $1 \le p < \infty$ and `RCLike 𝕜`, $\ell_p(\mathbb{N}, \mathbb{K})$ is Polish. -/
theorem polishSpace_lp (hp_top : p ≠ ∞) : PolishSpace (lp (fun _ : ℕ ↦ 𝕜) p) := by
  have := lp.separableSpace (E := fun _ : ℕ ↦ 𝕜) hp_top; infer_instance

/-- For $1 \le p < \infty$ and `RCLike 𝕜`, $\ell_p(\mathbb{N}, \mathbb{K})$ is standard Borel. -/
theorem standardBorelSpace_lp (hp_top : p ≠ ∞) : StandardBorelSpace (lp (fun _ : ℕ ↦ 𝕜) p) := by
  have := polishSpace_lp (𝕜 := 𝕜) hp_top; infer_instance

/-- The $k$-th coordinate functional $e_k^* : \ell_p(\mathbb{N}, \mathbb{K}) \to_L[\mathbb{K}]
\mathbb{K}$. -/
def coordCLM (k : ℕ) : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] 𝕜 := lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p k
lemma coordCLM_def (k : ℕ) : coordCLM (𝕜 := 𝕜) (p := p) k = lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p k :=
  rfl
@[simp, grind =] lemma coordCLM_apply (k : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) : coordCLM k x = x k := rfl

/-- $\Lambda_{e_0^*}$ is a closed Borel subset of $\ell_p(\mathbb{N}, \mathbb{K})$. -/
theorem measurableSet_coordZeroKer : MeasurableSet (coordZeroKer 𝕜 p) :=
  (isClosed_singleton.preimage (continuous_apply_lp 0)).measurableSet

/-- By Lusin–Suslin (`Continuous.measurableEmbedding`), the canonical inclusion
$\ell_p(\mathbb{N}, \mathbb{K}) \hookrightarrow \mathbb{K}^{\mathbb{N}}$ is a measurable embedding
for $1 \le p < \infty$. -/
theorem measurableEmbedding_lpCoe (hp_top : p ≠ ∞) :
    MeasurableEmbedding (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) := by
  have := polishSpace_lp (𝕜 := 𝕜) hp_top
  exact (continuous_pi fun k ↦ continuous_apply_lp k).measurableEmbedding fun _ _ h ↦ lp.ext h

end LpRCLike

/-! ### 2. Weight Sequences and Weighted Backward Shifts -/

section WeightProd

/-- Prefix product $\prod_{k = 0}^{n - 1} w_k$ of a 0-indexed weight sequence (representing
$w_1 \cdots w_n$ in 1-indexed paper notation, with empty product $1$ at $n = 0$). -/
def weightProd {𝕜 : Type*} [CommMonoid 𝕜] (w : ℕ → 𝕜) (n : ℕ) : 𝕜 := ∏ k ∈ Finset.range n, w k
lemma weightProd_def {𝕜 : Type*} [CommMonoid 𝕜] (w : ℕ → 𝕜) (n : ℕ) :
    weightProd w n = ∏ k ∈ Finset.range n, w k := rfl
@[simp, grind =] lemma weightProd_zero {𝕜 : Type*} [CommMonoid 𝕜] (w : ℕ → 𝕜) :
    weightProd w 0 = 1 := Finset.prod_range_zero w
@[simp, grind =] lemma weightProd_succ {𝕜 : Type*} [CommMonoid 𝕜] (w : ℕ → 𝕜) (n : ℕ) :
    weightProd w (n + 1) = weightProd w n * w n := Finset.prod_range_succ w n

/-- Prefix product addition law. -/
theorem weightProd_add {𝕜 : Type*} [CommMonoid 𝕜] (w : ℕ → 𝕜) (k n : ℕ) :
    weightProd w (k + n) = weightProd w k * ∏ j ∈ Finset.range n, w (k + j) :=
  Finset.prod_range_add w k n

/-- Prefix product of a sequence nonzero on `[0, n)` is nonzero. -/
theorem weightProd_ne_zero {𝕜 : Type*} [CommMonoidWithZero 𝕜] [NoZeroDivisors 𝕜] [Nontrivial 𝕜]
    {w : ℕ → 𝕜} {n : ℕ} (hw : ∀ k < n, w k ≠ 0) : weightProd w n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k hk ↦ hw k (Finset.mem_range.mp hk)

@[simp] theorem norm_weightProd {𝕜 : Type*} [NormedField 𝕜] (w : ℕ → 𝕜) (n : ℕ) :
    ‖weightProd w n‖ = ∏ k ∈ Finset.range n, ‖w k‖ := map_prod normHom w (Finset.range n)

/-- Quotient of prefix products as the product of termwise quotients. -/
theorem weightProd_div_weightProd {𝕜 : Type*} [Field 𝕜] (u v : ℕ → 𝕜) (n : ℕ) :
    weightProd u n / weightProd v n = ∏ k ∈ Finset.range n, (u k / v k) := by
  simp only [weightProd_def, Finset.prod_div_distrib]

end WeightProd

section IsWeightSeq

variable {𝕜 : Type*} [NormedField 𝕜]

/-- A sequence $w : \mathbb{N} \to \mathbb{K}$ is a weight sequence if every entry is nonzero and
$\sup_{n \in \mathbb{N}} \|w_n\| < \infty$. -/
def IsWeightSeq (w : ℕ → 𝕜) : Prop := (∀ n, w n ≠ 0) ∧ BddAbove (Set.range fun n ↦ ‖w n‖)
lemma isWeightSeq_def (w : ℕ → 𝕜) :
    IsWeightSeq w = ((∀ n, w n ≠ 0) ∧ BddAbove (Set.range fun n ↦ ‖w n‖)) := rfl
@[simp, grind =] lemma isWeightSeq_iff {w : ℕ → 𝕜} :
    IsWeightSeq w ↔ (∀ n, w n ≠ 0) ∧ BddAbove (Set.range fun n ↦ ‖w n‖) := Iff.rfl

/-- Every term of a weight sequence is nonzero. -/
theorem IsWeightSeq.ne_zero {w : ℕ → 𝕜} (hw : IsWeightSeq w) (n : ℕ) : w n ≠ 0 := hw.1 n

/-- Every prefix product `weightProd w n` of a weight sequence is nonzero. -/
theorem IsWeightSeq.weightProd_ne_zero {w : ℕ → 𝕜} (hw : IsWeightSeq w) (n : ℕ) :
    weightProd w n ≠ 0 := Papers.arxiv_2312_13920.weightProd_ne_zero fun k _ ↦ hw.ne_zero k

private lemma IsWeightSeq.norm_weightProd_pos {w : ℕ → 𝕜} (hw : IsWeightSeq w) (n : ℕ) :
    0 < ‖weightProd w n‖ := norm_pos_iff.mpr (hw.weightProd_ne_zero n)

/-- Shifted block product expressed as a ratio of prefix products. -/
theorem IsWeightSeq.prod_range_add_eq_div {w : ℕ → 𝕜} (hw : IsWeightSeq w) (k n : ℕ) :
    (∏ j ∈ Finset.range n, w (k + j)) = weightProd w (k + n) / weightProd w k := by
  rw [weightProd_add, mul_div_cancel_left₀ _ (hw.weightProd_ne_zero k)]

/-- Every weight sequence admits a nonnegative uniform norm bound $M \ge 0$. -/
theorem IsWeightSeq.exists_norm_le {w : ℕ → 𝕜} (hw : IsWeightSeq w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖w n‖ ≤ M := by
  obtain ⟨M, hM⟩ := hw.2
  exact ⟨max M 0, le_max_right M 0, fun n ↦ (hM ⟨n, rfl⟩).trans (le_max_left M 0)⟩

end IsWeightSeq

section WeightedShiftSeq

/-- The weighted backward shift $B_{\pmb w} : \mathbb{K}^{\mathbb{N}} \to \mathbb{K}^{\mathbb{N}}$
sending $(x_k)_{k \ge 0}$ to $(w_k x_{k + 1})_{k \ge 0}$. -/
def weightedShiftSeq {𝕜 : Type*} [Mul 𝕜] (w : ℕ → 𝕜) (x : ℕ → 𝕜) : ℕ → 𝕜 :=
  fun k ↦ w k * x (k + 1)
lemma weightedShiftSeq_def {𝕜 : Type*} [Mul 𝕜] (w : ℕ → 𝕜) (x : ℕ → 𝕜) :
    weightedShiftSeq w x = fun k ↦ w k * x (k + 1) := rfl
@[simp, grind =] lemma weightedShiftSeq_apply {𝕜 : Type*} [Mul 𝕜] (w : ℕ → 𝕜) (x : ℕ → 𝕜)
    (k : ℕ) : weightedShiftSeq w x k = w k * x (k + 1) := rfl

/-- `weightedShiftSeq w` is continuous for the product topology. -/
theorem continuous_weightedShiftSeq {𝕜 : Type*} [Mul 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜]
    (w : ℕ → 𝕜) : Continuous (weightedShiftSeq w) :=
  continuous_pi fun k ↦ continuous_const.mul (continuous_apply (k + 1))

/-- `weightedShiftSeq w` is measurable for the product $\sigma$-algebra. -/
theorem measurable_weightedShiftSeq {𝕜 : Type*} [Mul 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (w : ℕ → 𝕜) : Measurable (weightedShiftSeq w) :=
  measurable_pi_iff.mpr fun k ↦
    ((continuous_const.mul continuous_id).measurable).comp (measurable_pi_apply (k + 1))

/-- Coordinate formula for the $n$-th iterate of `weightedShiftSeq w`. -/
theorem weightedShiftSeq_iterate_apply {𝕜 : Type*} [CommMonoid 𝕜] (w : ℕ → 𝕜) (n : ℕ)
    (x : ℕ → 𝕜) (k : ℕ) :
    (weightedShiftSeq w)^[n] x k = (∏ j ∈ Finset.range n, w (k + j)) * x (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, weightedShiftSeq_apply, ← mul_assoc,
      Finset.prod_range_succ, Nat.add_assoc]

/-- Zeroth coordinate of the $n$-th iterate of `weightedShiftSeq w`. -/
theorem weightedShiftSeq_iterate_zero_apply {𝕜 : Type*} [CommMonoid 𝕜] (w : ℕ → 𝕜) (n : ℕ)
    (x : ℕ → 𝕜) : (weightedShiftSeq w)^[n] x 0 = weightProd w n * x n := by
  simpa only [zero_add, weightProd_def] using weightedShiftSeq_iterate_apply w n x 0

private lemma memℓp_weighted_comp {𝕜 : Type*} [NormedField 𝕜] {p : ℝ≥0∞} {w : ℕ → 𝕜} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ n, ‖w n‖ ≤ M) (σ : ℕ ↪ ℕ) {x : ℕ → 𝕜} (hx : Memℓp x p) :
    Memℓp (fun k ↦ w k * x (σ k)) p := by
  rcases p.trichotomy with rfl | rfl | hp
  · exact memℓp_zero (((memℓp_zero_iff.mp hx).preimage σ.injective.injOn).subset
      fun k hk hx0 ↦ hk (by simp [hx0]))
  · obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hx
    refine memℓp_infty ⟨M * max C 0, ?_⟩; rintro _ ⟨k, rfl⟩
    simpa only [norm_mul] using
      mul_le_mul (hM k) ((hC ⟨σ k, rfl⟩).trans (le_max_left C 0)) (norm_nonneg _) hM0
  · refine memℓp_gen <| Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((((memℓp_gen_iff hp).mp hx).comp_injective σ.injective).mul_left (M ^ p.toReal))
    dsimp only [Function.comp_apply]
    rw [norm_mul, ← Real.mul_rpow hM0 (norm_nonneg _)]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)) hp.le

/-- `weightedShiftSeq w` preserves membership in $\ell_p(\mathbb{N}, \mathbb{K})$. -/
theorem Memℓp.weightedShiftSeq {𝕜 : Type*} [NormedField 𝕜] {p : ℝ≥0∞} {w : ℕ → 𝕜}
    (hw : IsWeightSeq w) {x : ℕ → 𝕜} (hx : Memℓp x p) : Memℓp (weightedShiftSeq w x) p :=
  let ⟨_, hM0, hM⟩ := hw.exists_norm_le
  memℓp_weighted_comp hM0 hM ⟨(· + 1), add_left_injective 1⟩ hx

end WeightedShiftSeq

section WeightedShiftCLM

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def weightedCompCLM (w : ℕ → 𝕜) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ n, ‖w n‖ ≤ M)
    (σ : ℕ ↪ ℕ) : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ w k * x (σ k), memℓp_weighted_comp hM0 hM σ x.2⟩
      map_add' := fun x y ↦ by ext k; exact mul_add (w k) (x (σ k)) (y (σ k))
      map_smul' := fun c x ↦ by ext k; exact mul_left_comm (w k) c (x (σ k)) }
    M
    (fun x ↦ by
      have hC : 0 ≤ M * ‖x‖ := mul_nonneg hM0 (norm_nonneg x)
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      rcases eq_or_ne p ∞ with rfl | hp_top
      · refine lp.norm_le_of_forall_le hC fun k ↦ ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [norm_mul]
        exact mul_le_mul (hM k) (lp.norm_apply_le_norm hp0 x (σ k)) (norm_nonneg _) hM0
      · have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
        refine lp.norm_le_of_forall_sum_le hp hC fun s ↦ ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        calc ∑ k ∈ s, ‖w k * x (σ k)‖ ^ p.toReal
            ≤ ∑ k ∈ s, (M ^ p.toReal * ‖x (σ k)‖ ^ p.toReal) := Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, ← Real.mul_rpow hM0 (norm_nonneg _)]
              exact Real.rpow_le_rpow (by positivity)
                (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)) hp.le
          _ = M ^ p.toReal * ∑ j ∈ s.map σ, ‖x j‖ ^ p.toReal := by
              rw [Finset.sum_map, ← Finset.mul_sum]
          _ ≤ (M * ‖x‖) ^ p.toReal := by
              rw [Real.mul_rpow hM0 (norm_nonneg x)]
              exact mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hp x _) (by positivity))

/-- The weighted backward shift $B_{\pmb w} : \ell_p(\mathbb{N}, \mathbb{K}) \to_L[\mathbb{K}]
\ell_p(\mathbb{N}, \mathbb{K})$ associated with a weight sequence $w$. -/
@[no_expose] def weightedShiftCLM (w : ℕ → 𝕜) (hw : IsWeightSeq w) :
    lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  weightedCompCLM w hw.exists_norm_le.choose_spec.1 hw.exists_norm_le.choose_spec.2
    ⟨(· + 1), add_left_injective 1⟩

@[simp, grind =] theorem weightedShiftCLM_apply (w : ℕ → 𝕜) (hw : IsWeightSeq w)
    (x : lp (fun _ : ℕ ↦ 𝕜) p) (k : ℕ) : weightedShiftCLM w hw x k = w k * x (k + 1) := (rfl)

/-- `weightedShiftCLM w hw` intertwines $\ell_p \hookrightarrow \mathbb{K}^{\mathbb{N}}$ with
`weightedShiftSeq w`. -/
theorem coe_weightedShiftCLM (w : ℕ → 𝕜) (hw : IsWeightSeq w) (x : lp (fun _ : ℕ ↦ 𝕜) p) :
    ⇑(weightedShiftCLM w hw x) = weightedShiftSeq w ⇑x := (rfl)

/-- Coordinate formula for the $n$-th operator power $(B_{\pmb w}^n x)_k$. -/
theorem weightedShiftCLM_pow_apply (w : ℕ → 𝕜) (hw : IsWeightSeq w) (n : ℕ)
    (x : lp (fun _ : ℕ ↦ 𝕜) p) (k : ℕ) :
    ((weightedShiftCLM w hw) ^ n) x k = (∏ j ∈ Finset.range n, w (k + j)) * x (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    rw [Dynamics.clm_pow_apply_eq_iterate, Function.iterate_succ_apply,
      ← Dynamics.clm_pow_apply_eq_iterate, ih, weightedShiftCLM_apply, ← mul_assoc,
      Finset.prod_range_succ, Nat.add_assoc]

/-- Zeroth coordinate formula $\langle e_0^*, B_{\pmb w}^n x \rangle = w_1 \cdots w_n x_n$. -/
theorem weightedShiftCLM_pow_zero_apply (w : ℕ → 𝕜) (hw : IsWeightSeq w) (n : ℕ)
    (x : lp (fun _ : ℕ ↦ 𝕜) p) : ((weightedShiftCLM w hw) ^ n) x 0 = weightProd w n * x n := by
  simpa only [zero_add, weightProd_def] using weightedShiftCLM_pow_apply w hw n x 0

@[simp] theorem weightedShiftCLM_single_zero (w : ℕ → 𝕜) (hw : IsWeightSeq w) (c : 𝕜) :
    weightedShiftCLM w hw (lp.single p 0 c) = 0 := by ext k; simp [lp.single_apply]

@[simp] theorem weightedShiftCLM_single_succ (w : ℕ → 𝕜) (hw : IsWeightSeq w) (n : ℕ) (c : 𝕜) :
    weightedShiftCLM w hw (lp.single p (n + 1) c) = w n • lp.single p n c := by
  ext k
  simp only [weightedShiftCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
    Pi.single_apply, Nat.add_right_cancel_iff]
  by_cases h : k = n
  · subst h; simp
  · simp [h]

private lemma weightedShiftCLM_pow_single_self (w : ℕ → 𝕜) (hw : IsWeightSeq w) (n : ℕ) :
    ((weightedShiftCLM w hw) ^ n) (lp.single p n (1 : 𝕜)) =
      weightProd w n • lp.single p 0 (1 : 𝕜) := by
  ext k
  rw [weightedShiftCLM_pow_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
    lp.single_apply, Pi.single_apply, Pi.single_apply]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [weightProd_def]
  · simp [hk]

end WeightedShiftCLM

/-! ### 3. Operator Similarity and Shields' Similarity Criterion -/

section Similarity

/-- Two continuous linear operators $T_1, T_2 : X \to_L[\mathbb{K}] X$ are similar if
$T_1 = J T_2 J^{-1}$ for some continuous linear isomorphism $J : X \simeq_L[\mathbb{K}] X$. -/
def AreSimilarCLM {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]
    (T₁ T₂ : X →L[𝕜] X) : Prop :=
  ∃ J : X ≃L[𝕜] X, T₁ = J.toContinuousLinearMap.comp (T₂.comp J.symm.toContinuousLinearMap)
lemma areSimilarCLM_def {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace X] [AddCommMonoid X]
    [Module 𝕜 X] (T₁ T₂ : X →L[𝕜] X) : AreSimilarCLM T₁ T₂ =
      (∃ J : X ≃L[𝕜] X, T₁ = J.toContinuousLinearMap.comp (T₂.comp J.symm.toContinuousLinearMap)) :=
  rfl
@[simp, grind =] lemma areSimilarCLM_iff {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace X]
    [AddCommMonoid X] [Module 𝕜 X] {T₁ T₂ : X →L[𝕜] X} : AreSimilarCLM T₁ T₂ ↔
      ∃ J : X ≃L[𝕜] X, T₁ = J.toContinuousLinearMap.comp (T₂.comp J.symm.toContinuousLinearMap) :=
  Iff.rfl

/-- Symmetry of `AreSimilarCLM`. -/
theorem AreSimilarCLM.symm {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace X] [AddCommMonoid X]
    [Module 𝕜 X] {T₁ T₂ : X →L[𝕜] X} (h : AreSimilarCLM T₁ T₂) : AreSimilarCLM T₂ T₁ := by
  obtain ⟨J, hJ⟩ := h; exact ⟨J.symm, by ext x; simp [hJ]⟩

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma similar_weightedShift_lower_bound {u v : ℕ → 𝕜} (hu : IsWeightSeq u)
    (hv : IsWeightSeq v)
    (hsim : AreSimilarCLM (weightedShiftCLM (p := p) u hu) (weightedShiftCLM (p := p) v hv)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ ‖weightProd u n / weightProd v n‖ := by
  obtain ⟨J, hJ⟩ := hsim
  let Bu := weightedShiftCLM (p := p) u hu
  let Bv := weightedShiftCLM (p := p) v hv
  have hintertwine : ∀ n : ℕ, ∀ x : lp (fun _ : ℕ ↦ 𝕜) p, (Bu ^ n) (J x) = J ((Bv ^ n) x) := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      simp only [Dynamics.clm_pow_apply_eq_iterate, Function.iterate_succ_apply'] at ih ⊢
      rw [ih]; dsimp only [Bu, Bv]; rw [hJ]; simp
  let e₀ : lp (fun _ : ℕ ↦ 𝕜) p := lp.single p 0 1
  have hBuJe0 : Bu (J e₀) = 0 := by simpa [Bu, Bv, e₀] using hintertwine 1 e₀
  have hJe0_succ : ∀ k : ℕ, (J e₀) (k + 1) = 0 := fun k ↦ by
    have hk : u k * (J e₀) (k + 1) = 0 := by
      simpa only [Bu, weightedShiftCLM_apply, lp.coeFn_zero, Pi.zero_apply] using
        congrArg (fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ y k) hBuJe0
    exact (mul_eq_zero.mp hk).resolve_left (hu.ne_zero k)
  have hJe0_eq : J e₀ = ((J e₀) 0) • e₀ := by
    ext m; rcases m with _ | k
    · simp [e₀]
    · simp [e₀, hJe0_succ k]
  have he0_ne : e₀ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : 𝕜) ≠ 0)
    (by simpa [e₀] using congrArg (fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ y 0) h0)
  have hα_pos : 0 < ‖(J e₀) 0‖ := norm_pos_iff.mpr fun h0 ↦
    J.injective.ne he0_ne (by rw [map_zero, hJe0_eq, h0, zero_smul])
  have hp_pos : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hnorm_le : ∀ n : ℕ, ‖(J (lp.single p n 1)) n‖ ≤ ‖J.toContinuousLinearMap‖ := fun n ↦
    (lp.norm_apply_le_norm hp_pos.ne' (J (lp.single p n (1 : 𝕜))) n).trans
      ((J.toContinuousLinearMap.le_opNorm _).trans_eq (by simp [lp.norm_single hp_pos]))
  have hJ_pos : 0 < ‖J.toContinuousLinearMap‖ := hα_pos.trans_le (hnorm_le 0)
  refine ⟨‖(J e₀) 0‖ / ‖J.toContinuousLinearMap‖, div_pos hα_pos hJ_pos, fun n ↦ ?_⟩
  have heq0 := congrArg (fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ y 0) (hintertwine n (lp.single p n 1))
  rw [weightedShiftCLM_pow_zero_apply, weightedShiftCLM_pow_single_self, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul] at heq0
  have hnorm_eq : ‖weightProd u n‖ * ‖(J (lp.single p n 1)) n‖ = ‖weightProd v n‖ * ‖(J e₀) 0‖ := by
    simpa only [norm_mul] using congrArg norm heq0
  rw [norm_div, div_le_div_iff₀ hJ_pos (hv.norm_weightProd_pos n)]
  nlinarith [hnorm_le n, hu.norm_weightProd_pos n]

/-- **Shields' similarity criterion** for weighted backward shifts on $\ell_p(\mathbb{N},
\mathbb{K})$ ($1 \le p$). -/
theorem areSimilarCLM_weightedShift_iff {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v) :
    AreSimilarCLM (weightedShiftCLM (p := p) u hu) (weightedShiftCLM (p := p) v hv) ↔
      ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ,
        c ≤ ‖weightProd u n / weightProd v n‖ ∧ ‖weightProd u n / weightProd v n‖ ≤ C := by
  constructor
  · intro hsim
    obtain ⟨c, hc_pos, hc⟩ := similar_weightedShift_lower_bound hu hv hsim
    obtain ⟨c', hc'_pos, hc'⟩ := similar_weightedShift_lower_bound hv hu hsim.symm
    refine ⟨c, c'⁻¹, hc_pos, fun n ↦ ⟨hc n, ?_⟩⟩
    rw [le_inv_comm₀ (hc_pos.trans_le (hc n)) hc'_pos]
    simpa only [norm_div, inv_div] using hc' n
  · rintro ⟨c, C, hc_pos, hbounds⟩
    have hC0 : 0 ≤ C := (hc_pos.le.trans (hbounds 0).1).trans (hbounds 0).2
    let d : ℕ → 𝕜 := fun n ↦ weightProd v n / weightProd u n
    let dinv : ℕ → 𝕜 := fun n ↦ weightProd u n / weightProd v n
    have hd_le : ∀ n, ‖d n‖ ≤ c⁻¹ := fun n ↦ by
      simpa only [d, norm_div, inv_div] using inv_anti₀ hc_pos (hbounds n).1
    let Jf := weightedCompCLM (p := p) d (inv_nonneg.mpr hc_pos.le) hd_le (.refl ℕ)
    let Jg := weightedCompCLM (p := p) dinv hC0 (fun n ↦ (hbounds n).2) (.refl ℕ)
    have hJf : ∀ (x : lp (fun _ : ℕ ↦ 𝕜) p) n, Jf x n = d n * x n := fun _ _ ↦ rfl
    have hJg : ∀ (x : lp (fun _ : ℕ ↦ 𝕜) p) n, Jg x n = dinv n * x n := fun _ _ ↦ rfl
    have hfg : ∀ x, Jg (Jf x) = x := fun x ↦ by
      ext n; rw [hJg, hJf, ← mul_assoc]
      have hmul : dinv n * d n = 1 := by
        dsimp only [d, dinv]; field_simp [hu.weightProd_ne_zero n, hv.weightProd_ne_zero n]
      rw [hmul, one_mul]
    have hgf : ∀ x, Jf (Jg x) = x := fun x ↦ by
      ext n; rw [hJf, hJg, ← mul_assoc]
      have hmul : d n * dinv n = 1 := by
        dsimp only [d, dinv]; field_simp [hu.weightProd_ne_zero n, hv.weightProd_ne_zero n]
      rw [hmul, one_mul]
    refine ⟨ContinuousLinearEquiv.equivOfInverse Jf Jg hfg hgf, ?_⟩
    ext x k
    change weightedShiftCLM u hu x k = Jf (weightedShiftCLM v hv (Jg x)) k
    rw [weightedShiftCLM_apply, hJf, weightedShiftCLM_apply, hJg]
    have hrel : d k * (v k * dinv (k + 1)) = u k := by
      simp only [d, dinv, weightProd_succ]
      have := hu.weightProd_ne_zero k; have := hv.weightProd_ne_zero k; have := hv.ne_zero k
      field_simp
    rw [← mul_assoc (v k), ← mul_assoc (d k), hrel]

/-- Extended-norm `Filter.liminf` / `Filter.limsup` form of Shields' similarity criterion (`sim`).
-/
theorem areSimilarCLM_weightedShift_iff_liminf_limsup_enorm {u v : ℕ → 𝕜} (hu : IsWeightSeq u)
    (hv : IsWeightSeq v) :
    AreSimilarCLM (weightedShiftCLM (p := p) u hu) (weightedShiftCLM (p := p) v hv) ↔
      0 < Filter.liminf (fun n ↦ ‖weightProd u n / weightProd v n‖ₑ) Filter.atTop ∧
        Filter.limsup (fun n ↦ ‖weightProd u n / weightProd v n‖ₑ) Filter.atTop < ∞ := by
  rw [areSimilarCLM_weightedShift_iff]
  let r : ℕ → ℝ := fun n ↦ ‖weightProd u n / weightProd v n‖
  have hr_enorm : ∀ n, ‖weightProd u n / weightProd v n‖ₑ = ENNReal.ofReal (r n) :=
    fun n ↦ (ofReal_norm _).symm
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by
    dsimp only [r]; rw [norm_div]
    exact div_pos (hu.norm_weightProd_pos n) (hv.norm_weightProd_pos n)
  simp_rw [hr_enorm]
  constructor
  · rintro ⟨c, C, hc_pos, hbounds⟩
    exact ⟨(ENNReal.ofReal_pos.mpr hc_pos).trans_le
      (Filter.le_liminf_of_le (by isBoundedDefault)
        (Filter.Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (hbounds n).1)),
      (Filter.limsup_le_of_le (by isBoundedDefault)
        (Filter.Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (hbounds n).2)).trans_lt
        ENNReal.ofReal_lt_top⟩
  · rintro ⟨hliminf, hlimsup⟩
    obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧
        ENNReal.ofReal ε < Filter.liminf (fun n ↦ ENNReal.ofReal (r n)) Filter.atTop := by
      rcases eq_or_ne (Filter.liminf (fun n ↦ ENNReal.ofReal (r n)) Filter.atTop) ∞ with htop | hne
      · exact ⟨1, zero_lt_one, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
      · let L := (Filter.liminf (fun n ↦ ENNReal.ofReal (r n)) Filter.atTop).toReal
        have hpos : 0 < L := ENNReal.toReal_pos hliminf.ne' hne
        have hhalf := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
        rw [ENNReal.ofReal_toReal hne] at hhalf; exact ⟨L / 2, half_pos hpos, hhalf⟩
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hε_lt)
    let M : ℝ := (Filter.limsup (fun n ↦ ENNReal.ofReal (r n)) Filter.atTop).toReal + 1
    have hM_gt : Filter.limsup (fun n ↦ ENNReal.ofReal (r n)) Filter.atTop < ENNReal.ofReal M := by
      have hlt : ENNReal.ofReal (M - 1) < ENNReal.ofReal M :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      simpa only [M, add_sub_cancel_right, ENNReal.ofReal_toReal hlimsup.ne] using hlt
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hM_gt)
    refine ⟨min ε ((Finset.range (N₁ + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₁)⟩ r),
      max M ((Finset.range (N₂ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₂)⟩ r),
      lt_min hε_pos ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hr_pos k), fun n ↦ ⟨?_, ?_⟩⟩
    · by_cases hn : N₁ ≤ n
      · exact (min_le_left _ _).trans
          ((ENNReal.ofReal_lt_ofReal_iff (hr_pos n)).mp (hN₁ n hn)).le
      · exact (min_le_right _ _).trans (Finset.inf'_le r (Finset.mem_range.mpr (by omega)))
    · by_cases hn : N₂ ≤ n
      · exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hN₂ n hn)).le.trans
          (le_max_left _ _)
      · exact (Finset.le_sup' r (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

/-- Negated Shields criterion via `Filter.liminf` / `Filter.limsup` in `ℝ≥0∞`. -/
theorem not_areSimilarCLM_weightedShift_iff_enorm {u v : ℕ → 𝕜} (hu : IsWeightSeq u)
    (hv : IsWeightSeq v) :
    ¬ AreSimilarCLM (weightedShiftCLM (p := p) u hu) (weightedShiftCLM (p := p) v hv) ↔
      Filter.liminf (fun n ↦ ‖weightProd u n / weightProd v n‖ₑ) Filter.atTop = 0 ∨
        Filter.limsup (fun n ↦ ‖weightProd u n / weightProd v n‖ₑ) Filter.atTop = ∞ := by
  rw [areSimilarCLM_weightedShift_iff_liminf_limsup_enorm, not_and_or]; simp [pos_iff_ne_zero]

end Similarity

/-! ### 4. Invariant Probability Measures, Removing $\delta_0$, and Orthogonality -/

section InvariantGeneral

variable {X : Type*} [MeasurableSpace X]

/-- A measure $m$ on $X$ is a $T$-invariant probability measure (`m ∈ P_T(X)`). -/
def IsInvariantProbMeasure (T : X → X) (m : Measure X) : Prop :=
  IsProbabilityMeasure m ∧ MeasurePreserving T m m
lemma isInvariantProbMeasure_def (T : X → X) (m : Measure X) :
    IsInvariantProbMeasure T m = (IsProbabilityMeasure m ∧ MeasurePreserving T m m) := rfl
@[simp, grind =] lemma isInvariantProbMeasure_iff {T : X → X} {m : Measure X} :
    IsInvariantProbMeasure T m ↔ IsProbabilityMeasure m ∧ MeasurePreserving T m m := Iff.rfl
lemma IsInvariantProbMeasure.isProbabilityMeasure {T : X → X} {m : Measure X}
    (hm : IsInvariantProbMeasure T m) : IsProbabilityMeasure m := hm.1
lemma IsInvariantProbMeasure.measurePreserving {T : X → X} {m : Measure X}
    (hm : IsInvariantProbMeasure T m) : MeasurePreserving T m m := hm.2
lemma IsInvariantProbMeasure.measurable {T : X → X} {m : Measure X}
    (hm : IsInvariantProbMeasure T m) : Measurable T := hm.2.measurable
lemma IsInvariantProbMeasure.measure_preimage {T : X → X} {m : Measure X}
    (hm : IsInvariantProbMeasure T m) {s : Set X} (hs : MeasurableSet s) :
    m (T ⁻¹' s) = m s := hm.2.measure_preimage hs.nullMeasurableSet

/-- Two maps $T_1, T_2 : X \to X$ are orthogonal with respect to measures satisfying `P` if any
$T_1$-invariant and $T_2$-invariant probability measures satisfying `P` are mutually singular. -/
def AreOrthogonalWRT (P : Measure X → Prop) (T₁ T₂ : X → X) : Prop :=
  ∀ m₁ m₂ : Measure X,
    IsInvariantProbMeasure T₁ m₁ → IsInvariantProbMeasure T₂ m₂ → P m₁ → P m₂ → m₁ ⟂ₘ m₂
lemma areOrthogonalWRT_def (P : Measure X → Prop) (T₁ T₂ : X → X) :
    AreOrthogonalWRT P T₁ T₂ = (∀ m₁ m₂ : Measure X,
      IsInvariantProbMeasure T₁ m₁ → IsInvariantProbMeasure T₂ m₂ → P m₁ → P m₂ → m₁ ⟂ₘ m₂) := rfl
@[simp, grind =] lemma areOrthogonalWRT_iff {P : Measure X → Prop} {T₁ T₂ : X → X} :
    AreOrthogonalWRT P T₁ T₂ ↔ ∀ m₁ m₂ : Measure X,
      IsInvariantProbMeasure T₁ m₁ → IsInvariantProbMeasure T₂ m₂ → P m₁ → P m₂ → m₁ ⟂ₘ m₂ :=
  Iff.rfl
lemma AreOrthogonalWRT.symm {P : Measure X → Prop} {T₁ T₂ : X → X}
    (h : AreOrthogonalWRT P T₁ T₂) : AreOrthogonalWRT P T₂ T₁ :=
  fun m₁ m₂ hm₁ hm₂ hp₁ hp₂ ↦ (h m₂ m₁ hm₂ hm₁ hp₂ hp₁).symm

end InvariantGeneral

section InvariantZero

variable {X : Type*} [Zero X] [MeasurableSpace X]

/-- A measure $m$ on $X$ is a non-trivial $T$-invariant probability measure if $m \ne \delta_0$. -/
def IsNonTrivialInvariantProbMeasure (T : X → X) (m : Measure X) : Prop :=
  IsInvariantProbMeasure T m ∧ m ≠ Measure.dirac 0
lemma isNonTrivialInvariantProbMeasure_def (T : X → X) (m : Measure X) :
    IsNonTrivialInvariantProbMeasure T m = (IsInvariantProbMeasure T m ∧ m ≠ Measure.dirac 0) := rfl
@[simp, grind =] lemma isNonTrivialInvariantProbMeasure_iff {T : X → X} {m : Measure X} :
    IsNonTrivialInvariantProbMeasure T m ↔ IsInvariantProbMeasure T m ∧ m ≠ Measure.dirac 0 :=
  Iff.rfl

/-- Normalized restriction `(m {0}ᶜ)⁻¹ • m.restrict {0}ᶜ` removing the $\delta_0$-part of $m$. -/
def removeZeroAtom (m : Measure X) : Measure X := (m {0}ᶜ)⁻¹ • m.restrict {0}ᶜ
lemma removeZeroAtom_def (m : Measure X) : removeZeroAtom m = (m {0}ᶜ)⁻¹ • m.restrict {0}ᶜ := rfl

/-- Two maps $T_1, T_2 : X \to X$ are orthogonal (`defortho`) if they are orthogonal with respect
to invariant probability measures not charging $\{0\}$. -/
def AreOrthogonalOps (T₁ T₂ : X → X) : Prop := AreOrthogonalWRT (fun m ↦ m {0} = 0) T₁ T₂
lemma areOrthogonalOps_def (T₁ T₂ : X → X) :
    AreOrthogonalOps T₁ T₂ = AreOrthogonalWRT (fun m ↦ m {0} = 0) T₁ T₂ := rfl
@[simp, grind =] lemma areOrthogonalOps_iff {T₁ T₂ : X → X} :
    AreOrthogonalOps T₁ T₂ ↔ ∀ m₁ m₂ : Measure X,
      IsInvariantProbMeasure T₁ m₁ → IsInvariantProbMeasure T₂ m₂ →
      m₁ {0} = 0 → m₂ {0} = 0 → m₁ ⟂ₘ m₂ := Iff.rfl
lemma AreOrthogonalOps.symm {T₁ T₂ : X → X} (h : AreOrthogonalOps T₁ T₂) :
    AreOrthogonalOps T₂ T₁ := AreOrthogonalWRT.symm h

variable [MeasurableSingletonClass X]

private lemma restrict_singleton_eq_smul_dirac {Y : Type*} [MeasurableSpace Y]
    (m : Measure Y) (y : Y) :
    m.restrict {y} = m {y} • Measure.dirac y := by
  ext t ht
  rw [Measure.restrict_apply ht, smul_apply, smul_eq_mul, Measure.dirac_apply' y ht]
  by_cases hy : y ∈ t
  · rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hy)]; simp [hy]
  · rw [(Set.disjoint_singleton_right.mpr hy).inter_eq]; simp [hy]

/-- A probability measure on a measurable-singleton space equals $\delta_y$ iff $m(\{y\}) = 1$. -/
theorem probMeasure_eq_dirac_iff {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {m : Measure Y} [IsProbabilityMeasure m] {y : Y} : m = Measure.dirac y ↔ m {y} = 1 := by
  refine ⟨by rintro rfl; simp, fun hy ↦ ?_⟩
  have hcompl : m {y}ᶜ = 0 := by
    rw [measure_compl (measurableSet_singleton y) (measure_ne_top m _), measure_univ, hy, tsub_self]
  conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := m) (measurableSet_singleton y),
    restrict_singleton_eq_smul_dirac, Measure.restrict_eq_zero.mpr hcompl, hy, one_smul, add_zero]

/-- Equivalence between `IsNonTrivialInvariantProbMeasure T m` and `m {0} < 1`. -/
theorem isNonTrivialInvariantProbMeasure_iff_measure_zero_lt_one {T : X → X} {m : Measure X} :
    IsNonTrivialInvariantProbMeasure T m ↔ IsInvariantProbMeasure T m ∧ m {0} < 1 :=
  ⟨fun ⟨hm, hne⟩ ↦ ⟨hm, by
      have := hm.isProbabilityMeasure
      exact lt_of_le_of_ne prob_le_one (mt probMeasure_eq_dirac_iff.mpr hne)⟩,
    fun ⟨hm, hlt⟩ ↦ ⟨hm, by
      have := hm.isProbabilityMeasure
      exact fun heq ↦ hlt.ne (probMeasure_eq_dirac_iff.mp heq)⟩⟩

@[simp] theorem removeZeroAtom_zero (m : Measure X) : removeZeroAtom m {0} = 0 := by
  simp [removeZeroAtom_def, Measure.restrict_apply (measurableSet_singleton (0 : X))]

/-- If $T(0) = 0$ and $m$ is a $T$-invariant probability measure, $m|_{\{0\}^c}$ is $T$-invariant.
-/
theorem measurePreserving_restrict_compl_zero {T : X → X} (hT0 : T 0 = 0) {m : Measure X}
    (hm : IsInvariantProbMeasure T m) :
    MeasurePreserving T (m.restrict {0}ᶜ) (m.restrict {0}ᶜ) := by
  have := hm.isProbabilityMeasure
  have hT : Measurable T := hm.measurable
  have hnull : m (T ⁻¹' {0} \ {0}) = 0 := by
    rw [measure_sdiff (Set.singleton_subset_iff.mpr hT0)
      (measurableSet_singleton 0).nullMeasurableSet (measure_ne_top m _),
      hm.measure_preimage (measurableSet_singleton 0), tsub_self]
  refine ⟨hT, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hT hs, Measure.restrict_apply (hs.preimage hT), Measure.restrict_apply hs]
  have hsub : T ⁻¹' s ∩ T ⁻¹' {0}ᶜ ⊆ T ⁻¹' s ∩ {0}ᶜ :=
    Set.inter_subset_inter_right _ fun x hx hx0 ↦ hx (by simp [Set.mem_singleton_iff.mp hx0, hT0])
  have hdiff_null : m ((T ⁻¹' s ∩ {0}ᶜ) \ (T ⁻¹' s ∩ T ⁻¹' {0}ᶜ)) = 0 := by
    refine measure_mono_null ?_ hnull; rintro x ⟨⟨hxs, hx0⟩, hxnot⟩
    exact ⟨by_contra fun hTx ↦ hxnot ⟨hxs, hTx⟩, hx0⟩
  have hmeas_diff : MeasurableSet ((T ⁻¹' s ∩ {0}ᶜ) \ (T ⁻¹' s ∩ T ⁻¹' {0}ᶜ)) :=
    ((hs.preimage hT).inter (measurableSet_singleton 0).compl).diff
      ((hs.preimage hT).inter ((measurableSet_singleton 0).compl.preimage hT))
  rw [← Set.union_sdiff_cancel hsub, measure_union disjoint_sdiff_self_right hmeas_diff,
    hdiff_null, add_zero, ← Set.preimage_inter,
    hm.measure_preimage (hs.inter (measurableSet_singleton 0).compl)]

/-- Removing the $\delta_0$-part of a non-trivial $T$-invariant probability measure ($T(0) = 0$,
$m(\{0\}) < 1$) yields a $T$-invariant probability measure not charging $\{0\}$. -/
theorem isInvariantProbMeasure_removeZeroAtom {T : X → X} (hT0 : T 0 = 0) {m : Measure X}
    (hm : IsInvariantProbMeasure T m) (hm0 : m {0} < 1) :
    IsInvariantProbMeasure T (removeZeroAtom m) := by
  have := hm.isProbabilityMeasure
  have hc_ne_zero : m {0}ᶜ ≠ 0 := by
    rw [measure_compl (measurableSet_singleton 0) (measure_ne_top m _), measure_univ]
    exact (tsub_pos_iff_lt.mpr hm0).ne'
  have hprob : IsProbabilityMeasure (removeZeroAtom m) :=
    ⟨by rw [removeZeroAtom_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hc_ne_zero (measure_ne_top m _)]⟩
  have hmp_res := measurePreserving_restrict_compl_zero hT0 hm
  exact ⟨hprob, hmp_res.measurable, by
    rw [removeZeroAtom_def, Measure.map_smul _ hmp_res.measurable.aemeasurable, hmp_res.map_eq]⟩

private lemma mutuallySingular_of_zero_left {T₁ T₂ : X → X} (hortho : AreOrthogonalOps T₁ T₂)
    (hT₂ : T₂ 0 = 0) {m₁ m₂ : Measure X} (hm₁ : IsInvariantProbMeasure T₁ m₁)
    (hm₂ : IsInvariantProbMeasure T₂ m₂) (hm₁0 : m₁ {0} = 0) : m₁ ⟂ₘ m₂ := by
  have := hm₂.isProbabilityMeasure
  have hdirac : m₁ ⟂ₘ Measure.dirac 0 := ⟨{0}, measurableSet_singleton 0, hm₁0, by simp⟩
  by_cases hm₂_eq : m₂ {0} = 1
  · rwa [probMeasure_eq_dirac_iff.mpr hm₂_eq]
  · have hm₂_lt : m₂ {0} < 1 := lt_of_le_of_ne prob_le_one hm₂_eq
    have hc_ne_zero : m₂ {0}ᶜ ≠ 0 := by
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top m₂ _), measure_univ]
      exact (tsub_pos_iff_lt.mpr hm₂_lt).ne'
    have hdecomp : m₂ = m₂ {0} • Measure.dirac 0 + m₂ {0}ᶜ • removeZeroAtom m₂ := by
      conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := m₂) (measurableSet_singleton 0),
        restrict_singleton_eq_smul_dirac]
      rw [removeZeroAtom_def, smul_smul, ENNReal.mul_inv_cancel hc_ne_zero (measure_ne_top m₂ _),
        one_smul]
    rw [hdecomp]
    refine Measure.MutuallySingular.add_right
      (Measure.MutuallySingular.smul (m₂ {0}) hdirac.symm).symm ?_
    have hms := hortho m₁ (removeZeroAtom m₂) hm₁
      (isInvariantProbMeasure_removeZeroAtom hT₂ hm₂ hm₂_lt) hm₁0 (removeZeroAtom_zero m₂)
    exact (Measure.MutuallySingular.smul (m₂ {0}ᶜ) hms.symm).symm

/-- First reformulation of `AreOrthogonalOps` (Section 1.2). -/
theorem areOrthogonalOps_iff_pos_zero_of_not_mutuallySingular {T₁ T₂ : X → X}
    (hT₁ : T₁ 0 = 0) (hT₂ : T₂ 0 = 0) :
    AreOrthogonalOps T₁ T₂ ↔
      ∀ m₁ m₂ : Measure X, IsInvariantProbMeasure T₁ m₁ → IsInvariantProbMeasure T₂ m₂ →
        ¬ (m₁ ⟂ₘ m₂) → 0 < m₁ {0} ∧ 0 < m₂ {0} :=
  ⟨fun hortho _ _ hm₁ hm₂ hnot ↦
    ⟨pos_iff_ne_zero.mpr fun hz₁ ↦ hnot (mutuallySingular_of_zero_left hortho hT₂ hm₁ hm₂ hz₁),
      pos_iff_ne_zero.mpr fun hz₂ ↦
        hnot (mutuallySingular_of_zero_left hortho.symm hT₁ hm₂ hm₁ hz₂).symm⟩,
    fun h m₁ m₂ hm₁ hm₂ hz₁ _ ↦ by_contra fun hnot ↦ (h m₁ m₂ hm₁ hm₂ hnot).1.ne' hz₁⟩

/-- Second reformulation of `AreOrthogonalOps` (Section 1.2). -/
theorem areOrthogonalOps_iff_eq_dirac_of_ac_both {T₁ T₂ : X → X}
    (hT₁ : T₁ 0 = 0) (hT₂ : T₂ 0 = 0) :
    AreOrthogonalOps T₁ T₂ ↔
      ∀ μ m₁ m₂ : Measure X, IsProbabilityMeasure μ →
        IsInvariantProbMeasure T₁ m₁ → IsInvariantProbMeasure T₂ m₂ →
        μ ≪ m₁ → μ ≪ m₂ → μ = Measure.dirac 0 := by
  constructor
  · intro hortho μ m₁ m₂ hμ hm₁ hm₂ hac₁ hac₂
    have := hm₁.isProbabilityMeasure
    have hsing_res : m₁.restrict {0}ᶜ ⟂ₘ m₂.restrict {0}ᶜ := by
      by_cases hm₁_eq : m₁ {0} = 1
      · have h0 : m₁ {0}ᶜ = 0 := by
          rw [measure_compl (measurableSet_singleton 0) (measure_ne_top m₁ _), measure_univ,
            hm₁_eq, tsub_self]
        rw [Measure.restrict_eq_zero.mpr h0]; exact Measure.MutuallySingular.zero_left
      · have hm₁_lt : m₁ {0} < 1 := lt_of_le_of_ne prob_le_one hm₁_eq
        have hc_ne_zero : m₁ {0}ᶜ ≠ 0 := by
          rw [measure_compl (measurableSet_singleton 0) (measure_ne_top m₁ _), measure_univ]
          exact (tsub_pos_iff_lt.mpr hm₁_lt).ne'
        have hres_eq : m₁.restrict {0}ᶜ = m₁ {0}ᶜ • removeZeroAtom m₁ := by
          rw [removeZeroAtom_def, smul_smul,
            ENNReal.mul_inv_cancel hc_ne_zero (measure_ne_top m₁ _), one_smul]
        have hms := mutuallySingular_of_zero_left hortho hT₂
          (isInvariantProbMeasure_removeZeroAtom hT₁ hm₁ hm₁_lt) hm₂ (removeZeroAtom_zero m₁)
        rw [hres_eq]
        exact Measure.MutuallySingular.smul (m₁ {0}ᶜ)
          (hms.mono_ac .rfl Measure.restrict_le_self.absolutelyContinuous)
    have hres_zero : μ.restrict {0}ᶜ = 0 := (Measure.MutuallySingular.self_iff _).mp
      (hsing_res.mono_ac (hac₁.restrict {0}ᶜ) (hac₂.restrict {0}ᶜ))
    have hcompl_zero : μ {0}ᶜ = 0 := by
      simpa using congrArg (fun ν : Measure X ↦ ν Set.univ) hres_zero
    exact probMeasure_eq_dirac_iff.mpr
      (by simpa [hcompl_zero] using measure_add_measure_compl (μ := μ) (measurableSet_singleton 0))
  · intro h m₁ m₂ hm₁ hm₂ hz₁ _
    by_contra hnot
    have := hm₁.isProbabilityMeasure; have := hm₂.isProbabilityMeasure
    let ν : Measure X := m₂.withDensity (m₁.rnDeriv m₂)
    have hdecomp : m₁ = m₁.singularPart m₂ + ν := Measure.haveLebesgueDecomposition_add m₁ m₂
    have hν_ne : ν ≠ 0 := fun hν0 ↦ by
      rw [hν0, add_zero] at hdecomp
      exact hnot (hdecomp ▸ Measure.mutuallySingular_singularPart m₁ m₂)
    have hν_le : ν ≤ m₁ := fun s ↦ by rw [hdecomp]; exact le_add_self
    let μ : Measure X := (ν Set.univ)⁻¹ • ν
    have hμ_prob : IsProbabilityMeasure μ :=
      ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel
        (mt Measure.measure_univ_eq_zero.mp hν_ne)
        ((hν_le Set.univ).trans_lt (measure_lt_top m₁ Set.univ)).ne]⟩
    have hμ_ac_ν : μ ≪ ν := Measure.AbsolutelyContinuous.rfl.smul_left _
    have hμ_eq := h μ m₁ m₂ hμ_prob hm₁ hm₂ (hμ_ac_ν.trans hν_le.absolutelyContinuous)
      (hμ_ac_ν.trans (withDensity_absolutelyContinuous m₂ _))
    exact one_ne_zero ((by simp [hμ_eq] : μ {0} = 1).symm.trans
      ((hμ_ac_ν.trans hν_le.absolutelyContinuous) hz₁))

end InvariantZero

/-! ### 5. Centered Isotropic Gaussian and Product Measures on `lp` -/

section CenteredIsoGaussian

/-- `ℝ≥0∞`-valued Lebesgue density of $\mathcal{N}(0, \sigma^2 I_{\mathbb{K}})$ on $\mathbb{K}$. -/
def centeredIsoGaussianPDF (𝕜 : Type*) [RCLike 𝕜] (σ : ℝ) (t : 𝕜) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ 𝕜 : ℝ) / 2) *
    Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)))

/-- Centered isotropic Gaussian measure $\mathcal{N}(0, \sigma^2 I_{\mathbb{K}})$ on $\mathbb{K}$,
defined via `volume.withDensity` for $\sigma > 0$ and $\delta_0$ for $\sigma \le 0$. -/
def centeredIsoGaussian (𝕜 : Type*) [RCLike 𝕜] (σ : ℝ) : Measure 𝕜 :=
  if 0 < σ then volume.withDensity (centeredIsoGaussianPDF 𝕜 σ) else Measure.dirac 0
lemma centeredIsoGaussian_def (𝕜 : Type*) [RCLike 𝕜] (σ : ℝ) :
    centeredIsoGaussian 𝕜 σ =
      if 0 < σ then volume.withDensity (centeredIsoGaussianPDF 𝕜 σ) else Measure.dirac 0 := rfl

private def gaussDensReal (𝕜 : Type*) [RCLike 𝕜] (σ : ℝ) (t : 𝕜) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ 𝕜 : ℝ) / 2) * Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2))

variable {𝕜 : Type*} [RCLike 𝕜]

theorem centeredIsoGaussian_of_pos {σ : ℝ} (hσ : 0 < σ) :
    centeredIsoGaussian 𝕜 σ = volume.withDensity (centeredIsoGaussianPDF 𝕜 σ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hσ h

theorem centeredIsoGaussian_of_nonpos {σ : ℝ} (hσ : σ ≤ 0) :
    centeredIsoGaussian 𝕜 σ = Measure.dirac 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hσ)

private lemma centeredIsoGaussianPDF_eq (σ : ℝ) (t : 𝕜) :
    centeredIsoGaussianPDF 𝕜 σ t = ENNReal.ofReal (gaussDensReal 𝕜 σ t) := rfl

@[fun_prop] private lemma measurable_gaussDensReal (σ : ℝ) : Measurable (gaussDensReal 𝕜 σ) := by
  unfold gaussDensReal; fun_prop

@[fun_prop] private lemma measurable_centeredIsoGaussianPDF (σ : ℝ) :
    Measurable (centeredIsoGaussianPDF 𝕜 σ) :=
  (measurable_gaussDensReal (𝕜 := 𝕜) σ).ennreal_ofReal

private lemma gaussDensReal_comp_orthonormal {σ : ℝ} (hσ : 0 < σ)
    (x : Fin (Module.finrank ℝ 𝕜) → ℝ) :
    gaussDensReal 𝕜 σ ((stdOrthonormalBasis ℝ 𝕜).repr.symm (WithLp.toLp 2 x)) =
      ∏ i : Fin (Module.finrank ℝ 𝕜),
        ProbabilityTheory.gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x i) := by
  let d := Module.finrank ℝ 𝕜
  let A : ℝ := 2 * Real.pi * σ ^ 2
  have hA : 0 < A := by positivity
  have hnorm : ‖(stdOrthonormalBasis ℝ 𝕜).repr.symm (WithLp.toLp 2 x)‖ ^ 2 = ∑ i : Fin d, x i ^ 2 :=
    by rw [LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
  change A ^ (-(d : ℝ) / 2) *
    Real.exp (-‖(stdOrthonormalBasis ℝ 𝕜).repr.symm (WithLp.toLp 2 x)‖ ^ 2 / (2 * σ ^ 2)) = _
  rw [hnorm]
  have hterm : ∀ i : Fin d, ProbabilityTheory.gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x i) =
      (√A)⁻¹ * Real.exp (-(x i ^ 2 / (2 * σ ^ 2))) := fun i ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_def]; simp [A, sub_zero, neg_div]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hA.le, ← Real.rpow_natCast _ d,
      ← Real.rpow_mul hA.le]
    congr 1; ring
  · congr 1; rw [neg_div, Finset.sum_div, Finset.sum_neg_distrib]

private lemma integrable_and_integral_gaussDensReal {σ : ℝ} (hσ : 0 < σ) :
    Integrable (gaussDensReal 𝕜 σ) (volume : Measure 𝕜) ∧
      ∫ t : 𝕜, gaussDensReal 𝕜 σ t = 1 := by
  let d := Module.finrank ℝ 𝕜
  let b := stdOrthonormalBasis ℝ 𝕜
  let v : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h0)
  let e : 𝕜 ≃ᵐ (Fin d → ℝ) := b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he_mp : MeasurePreserving e (volume : Measure 𝕜) (volume : Measure (Fin d → ℝ)) :=
    (PiLp.volume_preserving_ofLp (Fin d)).comp b.measurePreserving_measurableEquiv
  refine ⟨?_, ?_⟩
  · rw [← he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding]
    exact (Integrable.fintype_prod fun _ : Fin d ↦
      ProbabilityTheory.integrable_gaussianPDFReal 0 v).congr
      (ae_of_all _ fun x ↦ (gaussDensReal_comp_orthonormal hσ x).symm)
  · rw [← he_mp.symm.integral_comp']
    have hcongr : ∫ x : Fin d → ℝ, gaussDensReal 𝕜 σ (e.symm x) =
        ∫ x : Fin d → ℝ, ∏ i : Fin d, ProbabilityTheory.gaussianPDFReal 0 v (x i) :=
      integral_congr_ae (ae_of_all _ fun x ↦ gaussDensReal_comp_orthonormal (𝕜 := 𝕜) hσ x)
    rw [hcongr, integral_fintype_prod_volume_eq_pow,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv, one_pow]

variable (𝕜) in
/-- `centeredIsoGaussian 𝕜 σ` is a Borel probability measure on $\mathbb{K}$ for every $\sigma$. -/
instance instIsProbabilityMeasureCenteredIsoGaussian (σ : ℝ) :
    IsProbabilityMeasure (centeredIsoGaussian 𝕜 σ) where
  measure_univ := by
    by_cases hσ : 0 < σ
    · obtain ⟨hint, h1⟩ := integrable_and_integral_gaussDensReal (𝕜 := 𝕜) hσ
      rw [centeredIsoGaussian_of_pos hσ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
      change ∫⁻ t : 𝕜, ENNReal.ofReal (gaussDensReal 𝕜 σ t) = 1
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun t ↦ by unfold gaussDensReal; positivity), h1, ENNReal.ofReal_one]
    · rw [centeredIsoGaussian_of_nonpos (not_lt.mp hσ)]; exact measure_univ

/-- For $\sigma > 0$, `centeredIsoGaussian 𝕜 σ` is positive on nonempty open sets. -/
theorem isOpenPosMeasure_centeredIsoGaussian {σ : ℝ} (hσ : 0 < σ) :
    (centeredIsoGaussian 𝕜 σ).IsOpenPosMeasure := by
  have hac : (volume : Measure 𝕜) ≪ centeredIsoGaussian 𝕜 σ := by
    rw [centeredIsoGaussian_of_pos hσ]
    exact withDensity_absolutelyContinuous' (measurable_centeredIsoGaussianPDF σ).aemeasurable
      (ae_of_all _ fun t ↦ (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  exact hac.isOpenPosMeasure

/-- For $\sigma > 0$, `centeredIsoGaussian 𝕜 σ` has full support $\mathrm{supp}(\mu) = \mathbb{K}$.
-/
@[simp] theorem support_centeredIsoGaussian {σ : ℝ} (hσ : 0 < σ) :
    (centeredIsoGaussian 𝕜 σ).support = Set.univ := by
  have := isOpenPosMeasure_centeredIsoGaussian (𝕜 := 𝕜) hσ; exact Measure.support_eq_univ

@[simp] theorem centeredIsoGaussian_singleton {σ : ℝ} (hσ : 0 < σ) (x : 𝕜) :
    centeredIsoGaussian 𝕜 σ {x} = 0 := by
  rw [centeredIsoGaussian_of_pos hσ]; exact measure_singleton x

/-- Finite $r$-th moments: for $\sigma > 0$ and $r \ge 0$, $t \mapsto \|t\|^r$ is integrable with
respect to `centeredIsoGaussian 𝕜 σ`. -/
theorem integrable_norm_rpow_centeredIsoGaussian {σ : ℝ} (hσ : 0 < σ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun t : 𝕜 ↦ ‖t‖ ^ r) (centeredIsoGaussian 𝕜 σ) := by
  rw [centeredIsoGaussian_of_pos hσ,
    integrable_withDensity_iff (measurable_centeredIsoGaussianPDF σ)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hσ2 : 0 < Real.sqrt 2 * σ := by positivity
  let a : ℝ := (4 * σ ^ 2)⁻¹
  have ha_pos : 0 < a := by positivity
  let m : ℕ := ⌈r⌉₊
  let C₀ : ℝ := 1 + a⁻¹ ^ m * (Nat.factorial m : ℝ)
  let K : ℝ := C₀ * (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ 𝕜 : ℝ) / 2) /
    (2 * Real.pi * (Real.sqrt 2 * σ) ^ 2) ^ (-(Module.finrank ℝ 𝕜 : ℝ) / 2)
  refine ((integrable_and_integral_gaussDensReal (𝕜 := 𝕜) hσ2).1.const_mul K).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t ↦ ?_)
  have hg_nn : 0 ≤ gaussDensReal 𝕜 σ t := by unfold gaussDensReal; positivity
  rw [centeredIsoGaussianPDF_eq, ENNReal.toReal_ofReal hg_nn, mul_comm (‖t‖ ^ r),
    Real.norm_of_nonneg (mul_nonneg hg_nn (Real.rpow_nonneg (norm_nonneg t) r))]
  have hpow_bound : ‖t‖ ^ r ≤ C₀ * Real.exp (a * ‖t‖ ^ 2) := by
    have h1 : ‖t‖ ^ r ≤ 1 + ‖t‖ ^ (2 * m) := by
      by_cases ht1 : ‖t‖ ≤ 1
      · linarith [Real.rpow_le_one (norm_nonneg t) ht1 hr,
          pow_nonneg (norm_nonneg t) (2 * m)]
      · push Not at ht1
        have hrm : r ≤ ((2 * m : ℕ) : ℝ) := by have := Nat.le_ceil r; push_cast; linarith
        linarith [Real.rpow_le_rpow_of_exponent_le ht1.le hrm, Real.rpow_natCast ‖t‖ (2 * m)]
    have h2 : ‖t‖ ^ (2 * m) ≤ a⁻¹ ^ m * ((Nat.factorial m : ℝ) * Real.exp (a * ‖t‖ ^ 2)) := by
      have heq : ‖t‖ ^ (2 * m) = a⁻¹ ^ m * (a * ‖t‖ ^ 2) ^ m := by
        rw [pow_mul, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha_pos.ne', one_pow, one_mul]
      rw [heq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← div_le_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos m))]
      exact Real.pow_div_factorial_le_exp (a * ‖t‖ ^ 2) (by positivity) m
    dsimp only [C₀]; nlinarith [Real.one_le_exp (show 0 ≤ a * ‖t‖ ^ 2 by positivity)]
  have hexp_split : Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (a * ‖t‖ ^ 2) =
      Real.exp (-‖t‖ ^ 2 / (2 * (Real.sqrt 2 * σ) ^ 2)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [a]
    rw [mul_pow, Real.sq_sqrt zero_le_two]; field_simp; ring
  have hden_pos :
      0 < (2 * Real.pi * (Real.sqrt 2 * σ) ^ 2) ^ (-(Module.finrank ℝ 𝕜 : ℝ) / 2) := by positivity
  calc gaussDensReal 𝕜 σ t * ‖t‖ ^ r
      ≤ (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ 𝕜 : ℝ) / 2) *
          (Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) * (C₀ * Real.exp (a * ‖t‖ ^ 2))) := by
        unfold gaussDensReal; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow_bound (Real.exp_nonneg _)) (by positivity)
    _ = K * gaussDensReal 𝕜 (Real.sqrt 2 * σ) t := by
        unfold gaussDensReal; dsimp only [K]
        have hcomm : Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) * (C₀ * Real.exp (a * ‖t‖ ^ 2)) =
            C₀ * (Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (a * ‖t‖ ^ 2)) := by ring
        rw [hcomm, hexp_split]; field_simp [hden_pos.ne']

/-- Haar measure scaling on an `RCLike` scalar field $\mathbb{K}$. -/
theorem map_smul_volume_rclike {c : 𝕜} (hc : c ≠ 0) :
    (volume : Measure 𝕜).map (c • ·) =
      ENNReal.ofReal ((‖c‖ ^ Module.finrank ℝ 𝕜)⁻¹) • (volume : Measure 𝕜) := by
  have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcast_ne : (‖c‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hnorm_pos.ne'
  let u : 𝕜 := (‖c‖ : 𝕜)⁻¹ * c
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnorm_pos,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  let rot : 𝕜 ≃ₗᵢ[ℝ] 𝕜 :=
    { toFun := fun t ↦ u * t
      invFun := fun t ↦ u⁻¹ * t
      left_inv := fun t ↦ inv_mul_cancel_left₀ hu_ne t
      right_inv := fun t ↦ mul_inv_cancel_left₀ hu_ne t
      map_add' := fun x y ↦ mul_add u x y
      map_smul' := fun r x ↦ by simp [Algebra.smul_def, mul_left_comm]
      norm_map' := fun x ↦ by rw [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_mul,
        hu_norm, one_mul] }
  have hcomp : (fun t : 𝕜 ↦ c • t) = (fun t : 𝕜 ↦ ‖c‖ • t) ∘ rot := by
    ext t; change c * t = ‖c‖ • (u * t)
    rw [RCLike.real_smul_eq_coe_mul, ← mul_assoc]
    dsimp only [u]; rw [mul_inv_cancel_left₀ hcast_ne]
  rw [hcomp, ← Measure.map_map (by fun_prop) rot.continuous.measurable,
    rot.measurePreserving.map_eq, Measure.map_addHaar_smul volume hnorm_pos.ne',
    abs_of_pos (inv_pos.mpr (pow_pos hnorm_pos _))]

/-- Scaling law for `centeredIsoGaussian` under $t \mapsto c \cdot t$ ($c \ne 0$). -/
theorem centeredIsoGaussian_map_smul {σ : ℝ} (hσ : 0 < σ) {c : 𝕜} (hc : c ≠ 0) :
    (centeredIsoGaussian 𝕜 σ).map (c • ·) = centeredIsoGaussian 𝕜 (‖c‖ * σ) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcσ_pos : 0 < ‖c‖ * σ := mul_pos hc_pos hσ
  let f : 𝕜 ≃ᵐ 𝕜 := (Homeomorph.mulLeft₀ c hc).toMeasurableEquiv
  have hf_coe : (⇑f : 𝕜 → 𝕜) = (c • ·) := rfl
  rw [centeredIsoGaussian_of_pos hσ, centeredIsoGaussian_of_pos hcσ_pos, ← hf_coe]
  ext s hs
  rw [Measure.map_apply f.measurable hs, withDensity_apply _ (hs.preimage f.measurable),
    withDensity_apply _ hs]
  let g : 𝕜 → ℝ≥0∞ := fun y ↦ centeredIsoGaussianPDF 𝕜 σ (f.symm y)
  have hg_meas : Measurable g := (measurable_centeredIsoGaussianPDF σ).comp f.symm.measurable
  calc ∫⁻ t in f ⁻¹' s, centeredIsoGaussianPDF 𝕜 σ t ∂volume
      = ∫⁻ t, Set.indicator s g (f t) ∂volume := by
        rw [← lintegral_indicator (hs.preimage f.measurable)]
        refine lintegral_congr fun t ↦ ?_
        by_cases hts : f t ∈ s
        · have ht_pre : t ∈ f ⁻¹' s := hts
          rw [Set.indicator_of_mem ht_pre, Set.indicator_of_mem hts]
          dsimp only [g]; rw [MeasurableEquiv.symm_apply_apply]
        · have ht_pre : t ∉ f ⁻¹' s := hts
          rw [Set.indicator_of_notMem ht_pre, Set.indicator_of_notMem hts]
    _ = ∫⁻ y, Set.indicator s g y ∂((volume : Measure 𝕜).map f) :=
        (lintegral_map (hg_meas.indicator hs) f.measurable).symm
    _ = ENNReal.ofReal ((‖c‖ ^ Module.finrank ℝ 𝕜)⁻¹) * ∫⁻ y in s, g y ∂volume := by
        rw [hf_coe, map_smul_volume_rclike hc, lintegral_smul_measure, smul_eq_mul,
          lintegral_indicator hs]
    _ = ∫⁻ y in s, ENNReal.ofReal ((‖c‖ ^ Module.finrank ℝ 𝕜)⁻¹) * g y ∂volume := by
        rw [← lintegral_const_mul _ hg_meas]
    _ = ∫⁻ y in s, centeredIsoGaussianPDF 𝕜 (‖c‖ * σ) y ∂volume := by
        refine setLIntegral_congr_fun hs fun y _ ↦ ?_
        dsimp only [g]
        rw [centeredIsoGaussianPDF_eq, centeredIsoGaussianPDF_eq,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hsymm : f.symm y = c⁻¹ * y := rfl
        rw [hsymm]; unfold gaussDensReal
        have hexp_eq : -‖c⁻¹ * y‖ ^ 2 / (2 * σ ^ 2) = -‖y‖ ^ 2 / (2 * (‖c‖ * σ) ^ 2) := by
          rw [norm_mul, norm_inv, mul_pow, inv_pow, mul_pow]; field_simp [hc_pos.ne', hσ.ne']
        rw [hexp_eq, ← mul_assoc]; congr 1
        let d := Module.finrank ℝ 𝕜
        let A : ℝ := 2 * Real.pi * σ ^ 2
        have hA_pos : 0 < A := by positivity
        have h1 : 2 * Real.pi * (‖c‖ * σ) ^ 2 = ‖c‖ ^ 2 * A := by dsimp only [A]; ring
        rw [h1, Real.mul_rpow (by positivity) hA_pos.le]; congr 1
        rw [← Real.rpow_natCast ‖c‖ 2, ← Real.rpow_mul hc_pos.le]
        have hexp_d : ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) := by push_cast; ring
        rw [hexp_d, Real.rpow_neg hc_pos.le, Real.rpow_natCast]

/-- Over $\mathbb{K} = \mathbb{R}$ and $\sigma \ge 0$, `centeredIsoGaussian ℝ σ` coincides with
`ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩`. -/
theorem centeredIsoGaussian_real_eq {σ : ℝ} (hσ : 0 ≤ σ) :
    centeredIsoGaussian ℝ σ = ProbabilityTheory.gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) := by
  rcases eq_or_lt_of_le hσ with rfl | hpos
  · have h0 : (NNReal.mk (0 ^ 2) (sq_nonneg 0)) = 0 := by ext; simp
    rw [centeredIsoGaussian_of_nonpos le_rfl, h0, ProbabilityTheory.gaussianReal_zero_var]
  · let v : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
    have hv : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hpos).ne' (congrArg NNReal.toReal h0)
    rw [centeredIsoGaussian_of_pos hpos, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv]
    congr 1; ext t; rw [centeredIsoGaussianPDF, ProbabilityTheory.gaussianPDF]; congr 1
    rw [ProbabilityTheory.gaussianPDFReal, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs,
      sq_abs, sub_zero, NNReal.coe_mk]
    congr 1
    have h2pi_pos : 0 < 2 * Real.pi * σ ^ 2 := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul h2pi_pos.le]; ring_nf

end CenteredIsoGaussian

section ProductMeasures

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma lpCoe_comap_iff_map (hp_top : p ≠ ∞) {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    {μ : Measure (ℕ → 𝕜)} [IsProbabilityMeasure μ] :
    (μ (lpSet 𝕜 p) = 1 ∧ m = μ.comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))) ↔
      m.map (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) = μ := by
  have hemb := measurableEmbedding_lpCoe (𝕜 := 𝕜) hp_top
  refine ⟨fun ⟨hlp1, hm⟩ ↦ ?_, fun hmap ↦ ⟨?_, by rw [← hmap, hemb.comap_map]⟩⟩
  · rw [hm, hemb.map_comap, range_lpCoe]
    have hcompl : μ (lpSet 𝕜 p)ᶜ = 0 := by
      rw [measure_compl (measurableSet_lpSet hp_top) (measure_ne_top _ _), measure_univ, hlp1,
        tsub_self]
    exact Measure.restrict_eq_self_of_ae_mem hcompl
  · have huniv : m Set.univ = 1 := by
      simpa only [Measure.map_apply hemb.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ] using congrArg (fun ν ↦ ν Set.univ) hmap
    rw [← hmap, Measure.map_apply hemb.measurable (measurableSet_lpSet hp_top),
      ← range_lpCoe, Set.preimage_range, huniv]

/-- A measure $m$ on $\ell_p(\mathbb{N}, \mathbb{K})$ is a product measure on $\ell_p$ if $m$ is
the restriction of an infinite product probability measure $\mu$ on $\mathbb{K}^{\mathbb{N}}$ with
$\mu(\ell_p) = 1$. -/
def IsProductMeasureOnLp (m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)) : Prop :=
  ∃ ν : ℕ → Measure 𝕜, (∀ n, IsProbabilityMeasure (ν n)) ∧
    Measure.infinitePi ν (lpSet 𝕜 p) = 1 ∧
    m = (Measure.infinitePi ν).comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))
lemma isProductMeasureOnLp_def (m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)) :
    IsProductMeasureOnLp m = (∃ ν : ℕ → Measure 𝕜, (∀ n, IsProbabilityMeasure (ν n)) ∧
      Measure.infinitePi ν (lpSet 𝕜 p) = 1 ∧
      m = (Measure.infinitePi ν).comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))) := rfl
@[simp, grind =] lemma isProductMeasureOnLp_iff {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} :
    IsProductMeasureOnLp m ↔ ∃ ν : ℕ → Measure 𝕜, (∀ n, IsProbabilityMeasure (ν n)) ∧
      Measure.infinitePi ν (lpSet 𝕜 p) = 1 ∧
      m = (Measure.infinitePi ν).comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) := Iff.rfl

/-- Every product measure on $\ell_p$ ($1 \le p < \infty$) is a Borel probability measure. -/
theorem IsProductMeasureOnLp.isProbabilityMeasure (hp_top : p ≠ ∞)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} (hm : IsProductMeasureOnLp m) : IsProbabilityMeasure m :=
  let ⟨_, _, hlp1, hm_eq⟩ := hm
  ⟨by rw [hm_eq, (measurableEmbedding_lpCoe (𝕜 := 𝕜) hp_top).comap_apply, Set.image_univ,
    range_lpCoe, hlp1]⟩

/-- Pushforward characterization of `IsProductMeasureOnLp` for $1 \le p < \infty$. -/
theorem isProductMeasureOnLp_iff_map (hp_top : p ≠ ∞) {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} :
    IsProductMeasureOnLp m ↔ ∃ ν : ℕ → Measure 𝕜, (∀ n, IsProbabilityMeasure (ν n)) ∧
      m.map (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) = Measure.infinitePi ν :=
  ⟨fun ⟨ν, hprob, h1, hm⟩ ↦
    have := hprob; ⟨ν, hprob, (lpCoe_comap_iff_map hp_top).mp ⟨h1, hm⟩⟩,
    fun ⟨ν, hprob, hmap⟩ ↦
    have := hprob; ⟨ν, hprob, (lpCoe_comap_iff_map hp_top).mpr hmap⟩⟩

/-- A measure $\mu$ on $\mathbb{K}^{\mathbb{N}}$ is a Gaussian product measure if
$\mu = \bigotimes_{n \ge 0} \mathcal{N}(0, \sigma_n^2 I_{\mathbb{K}})$ with $\sigma_n > 0$. -/
def IsGaussianProductMeasureOnSeq (μ : Measure (ℕ → 𝕜)) : Prop :=
  ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧ μ = Measure.infinitePi (fun n ↦ centeredIsoGaussian 𝕜 (σ n))
lemma isGaussianProductMeasureOnSeq_def (μ : Measure (ℕ → 𝕜)) :
    IsGaussianProductMeasureOnSeq μ = (∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧
      μ = Measure.infinitePi (fun n ↦ centeredIsoGaussian 𝕜 (σ n))) := rfl
@[simp, grind =] lemma isGaussianProductMeasureOnSeq_iff {μ : Measure (ℕ → 𝕜)} :
    IsGaussianProductMeasureOnSeq μ ↔ ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧
      μ = Measure.infinitePi (fun n ↦ centeredIsoGaussian 𝕜 (σ n)) := Iff.rfl
lemma IsGaussianProductMeasureOnSeq.isProbabilityMeasure {μ : Measure (ℕ → 𝕜)}
    (hμ : IsGaussianProductMeasureOnSeq μ) : IsProbabilityMeasure μ := by
  obtain ⟨σ, _, rfl⟩ := hμ; infer_instance

/-- A measure $m$ on $\ell_p(\mathbb{N}, \mathbb{K})$ is a Gaussian product measure if it is the
restriction to $\ell_p$ of a Gaussian product measure $\mu$ on $\mathbb{K}^{\mathbb{N}}$ with
$\mu(\ell_p) = 1$. -/
def IsGaussianProductMeasureOnLp (m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)) : Prop :=
  ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧
    Measure.infinitePi (fun n ↦ centeredIsoGaussian 𝕜 (σ n)) (lpSet 𝕜 p) = 1 ∧
    m = (Measure.infinitePi (fun n ↦ centeredIsoGaussian 𝕜 (σ n))).comap
      (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))
lemma isGaussianProductMeasureOnLp_def (m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)) :
    IsGaussianProductMeasureOnLp m = (∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧
      Measure.infinitePi (fun n ↦ centeredIsoGaussian 𝕜 (σ n)) (lpSet 𝕜 p) = 1 ∧
      m = (Measure.infinitePi (fun n ↦ centeredIsoGaussian 𝕜 (σ n))).comap
        (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))) := rfl
@[simp, grind =] lemma isGaussianProductMeasureOnLp_iff {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} :
    IsGaussianProductMeasureOnLp m ↔ ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧
      Measure.infinitePi (fun n ↦ centeredIsoGaussian 𝕜 (σ n)) (lpSet 𝕜 p) = 1 ∧
      m = (Measure.infinitePi (fun n ↦ centeredIsoGaussian 𝕜 (σ n))).comap
        (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) := Iff.rfl

/-- Every Gaussian product measure on $\ell_p$ is a product measure on $\ell_p$. -/
theorem IsGaussianProductMeasureOnLp.isProductMeasureOnLp
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} (hm : IsGaussianProductMeasureOnLp m) :
    IsProductMeasureOnLp m :=
  let ⟨σ, _, hlp1, hm_eq⟩ := hm
  ⟨fun n ↦ centeredIsoGaussian 𝕜 (σ n), fun _ ↦ inferInstance, hlp1, hm_eq⟩

/-- Every Gaussian product measure on $\ell_p$ ($1 \le p < \infty$) is a probability measure. -/
theorem IsGaussianProductMeasureOnLp.isProbabilityMeasure (hp_top : p ≠ ∞)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} (hm : IsGaussianProductMeasureOnLp m) :
    IsProbabilityMeasure m := hm.isProductMeasureOnLp.isProbabilityMeasure hp_top

/-- Pushforward characterization of `IsGaussianProductMeasureOnLp` for $1 \le p < \infty$. -/
theorem isGaussianProductMeasureOnLp_iff_map (hp_top : p ≠ ∞)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} :
    IsGaussianProductMeasureOnLp m ↔
      IsGaussianProductMeasureOnSeq (m.map (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))) :=
  ⟨fun ⟨σ, hσ, h1, hm⟩ ↦ ⟨σ, hσ, (lpCoe_comap_iff_map hp_top).mp ⟨h1, hm⟩⟩,
    fun ⟨σ, hσ, hmap⟩ ↦ ⟨σ, hσ, (lpCoe_comap_iff_map hp_top).mpr hmap⟩⟩

/-- Every Gaussian product measure on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) assigns
measure $0$ to $\{0\}$. -/
theorem IsGaussianProductMeasureOnLp.measure_zero_eq_zero (hp_top : p ≠ ∞)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} (hm : IsGaussianProductMeasureOnLp m) : m {0} = 0 := by
  obtain ⟨σ, hσ, _, rfl⟩ := hm
  rw [(measurableEmbedding_lpCoe (𝕜 := 𝕜) hp_top).comap_apply]
  have hsub : (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) '' {0} ⊆
      Set.pi ({0} : Finset ℕ) (fun _ ↦ ({0} : Set 𝕜)) := by rintro _ ⟨x, rfl, rfl⟩ _ _; rfl
  refine measure_mono_null hsub ?_
  rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton (0 : 𝕜))]
  simp [centeredIsoGaussian_singleton (hσ 0)]

end ProductMeasures

/-! ### 6. Return Sets, Lower Natural Density, and Frequent Hypercyclicity -/

section ReturnSetsAndDensity

/-- The visit-time (return) set $\mathcal{N}_T(x, A) = \{n \in \mathbb{N} \mid T^{[n]}(x) \in A\}$.
-/
def returnSet {X : Type*} (T : X → X) (x : X) (A : Set X) : Set ℕ := {n : ℕ | T^[n] x ∈ A}
lemma returnSet_def {X : Type*} (T : X → X) (x : X) (A : Set X) :
    returnSet T x A = {n : ℕ | T^[n] x ∈ A} := rfl
@[simp, grind =] lemma mem_returnSet_iff {X : Type*} {T : X → X} {x : X} {A : Set X} {n : ℕ} :
    n ∈ returnSet T x A ↔ T^[n] x ∈ A := Iff.rfl

/-- For $T : X \to_L[\mathbb{K}] X$, `returnSet (⇑T) x A` equals `{n : ℕ | (T ^ n) x ∈ A}`. -/
lemma returnSet_clm_eq {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (x : X) (A : Set X) :
    returnSet (⇑T) x A = {n : ℕ | (T ^ n) x ∈ A} := by
  ext n; simp [Dynamics.clm_pow_apply_eq_iterate]

/-- Lower natural density $\underline{d}(A) = \liminf_{N \to \infty} \frac{|A \cap [0, N]|}{N + 1}$
of $A \subseteq \mathbb{N}$, defined via `Dynamics.prefixCard A (N + 1)`. -/
def lowerNaturalDensity (A : Set ℕ) : ℝ :=
  Filter.liminf (fun N : ℕ ↦ (Dynamics.prefixCard A (N + 1) : ℝ) / (N + 1)) Filter.atTop
lemma lowerNaturalDensity_def (A : Set ℕ) : lowerNaturalDensity A =
    Filter.liminf (fun N : ℕ ↦ (Dynamics.prefixCard A (N + 1) : ℝ) / (N + 1)) Filter.atTop := rfl

/-- Lower-boundedness guard on `ℝ` for the prefix ratios in `lowerNaturalDensity`. -/
theorem isBoundedUnder_ge_prefixCard_succ_div (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (Dynamics.prefixCard A (N + 1) : ℝ) / (N + 1)) :=
  Filter.isBoundedUnder_of ⟨0, fun N ↦ by
    simpa only [Nat.cast_add, Nat.cast_one] using Dynamics.prefixCard_div_nonneg A (N + 1)⟩

/-- Coboundedness guard on `ℝ` for the prefix ratios in `lowerNaturalDensity`. -/
theorem isCoboundedUnder_ge_prefixCard_succ_div (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (Dynamics.prefixCard A (N + 1) : ℝ) / (N + 1)) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop fun N ↦ by
    simpa only [Nat.cast_add, Nat.cast_one] using Dynamics.prefixCard_div_le_one A (N + 1)

/-- `lowerNaturalDensity A` coincides with `Filter.liminf (fun n ↦ prefixCard A n / n) atTop`. -/
theorem lowerNaturalDensity_eq_liminf_prefixCard (A : Set ℕ) :
    lowerNaturalDensity A =
      Filter.liminf (fun n : ℕ ↦ (Dynamics.prefixCard A n : ℝ) / (n : ℝ)) Filter.atTop := by
  let f : ℕ → ℝ := fun n ↦ (Dynamics.prefixCard A n : ℝ) / (n : ℝ)
  have hcomp : (fun N : ℕ ↦ (Dynamics.prefixCard A (N + 1) : ℝ) / (N + 1)) =
      fun N : ℕ ↦ f (N + 1) := by ext N; simp [f]
  rw [lowerNaturalDensity_def, hcomp, Filter.liminf_eq, Filter.liminf_eq]
  congr 1; ext a; simp only [Set.mem_ofPred_eq, Filter.eventually_atTop]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨N + 1, fun m hm ↦ by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      rw [hm1]; exact hN (m - 1) (by omega)⟩,
    fun ⟨N, hN⟩ ↦ ⟨N, fun m hm ↦ hN (m + 1) (by omega)⟩⟩

/-- Lower natural density is nonnegative for every $A \subseteq \mathbb{N}$. -/
theorem lowerNaturalDensity_nonneg (A : Set ℕ) : 0 ≤ lowerNaturalDensity A :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_prefixCard_succ_div A)
    (Filter.Eventually.of_forall fun N ↦ by
      simpa only [Nat.cast_add, Nat.cast_one] using Dynamics.prefixCard_div_nonneg A (N + 1))

/-- Lower natural density never exceeds upper natural density. -/
theorem lowerNaturalDensity_le_upperNaturalDensity (A : Set ℕ) :
    lowerNaturalDensity A ≤ Dynamics.upperNaturalDensity A := by
  rw [lowerNaturalDensity_eq_liminf_prefixCard, Dynamics.upperNaturalDensity_eq_limsup_prefixCard]
  exact Filter.liminf_le_limsup (Dynamics.isBoundedUnder_prefixCard_div A)
    (Filter.isBoundedUnder_of ⟨0, Dynamics.prefixCard_div_nonneg A⟩)

/-- Eventual inclusion $A \subseteq^* B$ preserves lower natural density bounds. -/
theorem lowerNaturalDensity_le_of_eventually_mem {A B : Set ℕ}
    (h : ∀ᶠ n : ℕ in Filter.atTop, n ∈ A → n ∈ B) :
    lowerNaturalDensity A ≤ lowerNaturalDensity B := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h
  have herr : Filter.Tendsto (fun N : ℕ ↦ (N₀ : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (N₀ : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)).congr
      fun N ↦ by simp
  have hle_card : ∀ N : ℕ,
      Dynamics.prefixCard A (N + 1) ≤ Dynamics.prefixCard B (N + 1) + N₀ := fun N ↦ by
    have hsub : A ∩ Set.Iio (N + 1) ⊆ (B ∩ Set.Iio (N + 1)) ∪ Set.Iio N₀ := fun k ⟨hkA, hkN⟩ ↦
      if hk0 : N₀ ≤ k then Or.inl ⟨hN₀ k hk0 hkA, hkN⟩ else Or.inr (Nat.lt_of_not_ge hk0)
    have hcard_Iio : (Set.Iio N₀).ncard = N₀ := by
      rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    calc Dynamics.prefixCard A (N + 1)
        ≤ ((B ∩ Set.Iio (N + 1)) ∪ Set.Iio N₀).ncard :=
          Set.ncard_le_ncard hsub
            (((Set.finite_Iio (N + 1)).subset Set.inter_subset_right).union (Set.finite_Iio N₀))
      _ ≤ (B ∩ Set.Iio (N + 1)).ncard + (Set.Iio N₀).ncard := Set.ncard_union_le _ _
      _ = Dynamics.prefixCard B (N + 1) + N₀ := by rw [Dynamics.prefixCard_def, hcard_Iio]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hevA := Filter.eventually_lt_of_lt_liminf (sub_lt_self (lowerNaturalDensity A) (half_pos hε))
    (isBoundedUnder_ge_prefixCard_succ_div A)
  have hevE := herr.eventually (gt_mem_nhds (half_pos hε))
  have hevB : ∀ᶠ N : ℕ in Filter.atTop, lowerNaturalDensity A - ε ≤
      (Dynamics.prefixCard B (N + 1) : ℝ) / (N + 1) :=
    (hevA.and hevE).mono fun N ⟨hA, hE⟩ ↦ by
      have hstep : (Dynamics.prefixCard A (N + 1) : ℝ) / ((N : ℝ) + 1) ≤
          (Dynamics.prefixCard B (N + 1) : ℝ) / ((N : ℝ) + 1) + (N₀ : ℝ) / ((N : ℝ) + 1) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle_card N) (by positivity)
      linarith
  linarith [show lowerNaturalDensity A - ε ≤ lowerNaturalDensity B from
    Filter.le_liminf_of_le (isCoboundedUnder_ge_prefixCard_succ_div B) hevB]

/-- A subset $A \subseteq \mathbb{N}$ has positive lower natural density if $\underline{d}(A) > 0$.
-/
def HasPositiveLowerDensity (A : Set ℕ) : Prop := 0 < lowerNaturalDensity A
lemma hasPositiveLowerDensity_def (A : Set ℕ) :
    HasPositiveLowerDensity A = (0 < lowerNaturalDensity A) := rfl
@[simp, grind =] lemma hasPositiveLowerDensity_iff {A : Set ℕ} :
    HasPositiveLowerDensity A ↔ 0 < lowerNaturalDensity A := Iff.rfl

/-- Every set of positive lower natural density has positive upper natural density. -/
theorem HasPositiveLowerDensity.upperNaturalDensity_pos {A : Set ℕ}
    (hA : HasPositiveLowerDensity A) : 0 < Dynamics.upperNaturalDensity A :=
  hA.trans_le (lowerNaturalDensity_le_upperNaturalDensity A)

/-- Every set of positive lower natural density is infinite. -/
theorem HasPositiveLowerDensity.infinite {A : Set ℕ} (hA : HasPositiveLowerDensity A) :
    A.Infinite := Dynamics.infinite_of_upperNaturalDensity_pos hA.upperNaturalDensity_pos

/-- Positive lower natural density is preserved under eventual inclusion $A \subseteq^* B$. -/
theorem HasPositiveLowerDensity.of_eventually_mem {A B : Set ℕ}
    (hA : HasPositiveLowerDensity A) (h : ∀ᶠ n : ℕ in Filter.atTop, n ∈ A → n ∈ B) :
    HasPositiveLowerDensity B := hA.trans_le (lowerNaturalDensity_le_of_eventually_mem h)

/-- A subset $A \subseteq \mathbb{N}$ has positive natural density if the prefix ratios
$\frac{|A \cap [0, N]|}{N + 1}$ converge to a strictly positive limit $d > 0$. -/
def HasPositiveDensity (A : Set ℕ) : Prop :=
  ∃ d > 0, Filter.Tendsto
    (fun N : ℕ ↦ (Dynamics.prefixCard A (N + 1) : ℝ) / (N + 1)) Filter.atTop (nhds d)
lemma hasPositiveDensity_def (A : Set ℕ) : HasPositiveDensity A = (∃ d > 0, Filter.Tendsto
    (fun N : ℕ ↦ (Dynamics.prefixCard A (N + 1) : ℝ) / (N + 1)) Filter.atTop (nhds d)) := rfl
@[simp, grind =] lemma hasPositiveDensity_iff {A : Set ℕ} : HasPositiveDensity A ↔
    ∃ d > 0, Filter.Tendsto
      (fun N : ℕ ↦ (Dynamics.prefixCard A (N + 1) : ℝ) / (N + 1)) Filter.atTop (nhds d) := Iff.rfl

/-- Every set of positive natural density has positive lower natural density. -/
theorem HasPositiveDensity.hasPositiveLowerDensity {A : Set ℕ} (hA : HasPositiveDensity A) :
    HasPositiveLowerDensity A := by
  obtain ⟨d, hd_pos, hlim⟩ := hA
  rwa [hasPositiveLowerDensity_iff, lowerNaturalDensity_def, hlim.liminf_eq]

/-- Every set of positive natural density has positive upper natural density. -/
theorem HasPositiveDensity.upperNaturalDensity_pos {A : Set ℕ} (hA : HasPositiveDensity A) :
    0 < Dynamics.upperNaturalDensity A := hA.hasPositiveLowerDensity.upperNaturalDensity_pos

/-- A point $x \in X$ is frequently hypercyclic for $T : X \to X$ if for every nonempty open set
$U \subseteq X$, `returnSet T x U` has positive lower natural density. -/
def IsFrequentlyHypercyclicVector {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → HasPositiveLowerDensity (returnSet T x U)
lemma isFrequentlyHypercyclicVector_def {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) :
    IsFrequentlyHypercyclicVector T x =
      (∀ U : Set X, IsOpen U → U.Nonempty → HasPositiveLowerDensity (returnSet T x U)) := rfl
@[simp, grind =] lemma isFrequentlyHypercyclicVector_iff {X : Type*} [TopologicalSpace X]
    {T : X → X} {x : X} : IsFrequentlyHypercyclicVector T x ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → HasPositiveLowerDensity (returnSet T x U) := Iff.rfl

/-- A map $T : X \to X$ is frequently hypercyclic if it admits a frequently hypercyclic vector. -/
def IsFrequentlyHypercyclic {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∃ x : X, IsFrequentlyHypercyclicVector T x
lemma isFrequentlyHypercyclic_def {X : Type*} [TopologicalSpace X] (T : X → X) :
    IsFrequentlyHypercyclic T = (∃ x : X, IsFrequentlyHypercyclicVector T x) := rfl
@[simp, grind =] lemma isFrequentlyHypercyclic_iff {X : Type*} [TopologicalSpace X] {T : X → X} :
    IsFrequentlyHypercyclic T ↔ ∃ x : X, IsFrequentlyHypercyclicVector T x := Iff.rfl

end ReturnSetsAndDensity

end Papers.arxiv_2312_13920
