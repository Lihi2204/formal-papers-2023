module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2312_13920.ShiftOrthogonality

/-!
# Non-Orthogonality via Periodic Points

This module formalizes Section 4 (`Sec4`) of Grivaux, Matheron, and Menet, *Orthogonality of
invariant measures for weighted shifts* (`arXiv:2312.13920v1`): non-orthogonality of operators
sharing a non-zero periodic point via uniform orbit measures, the three-way characterization of
weighted shifts sharing a non-zero periodic point on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p <
\infty$), the explicit constant-versus-perturbed weight example (`u = (2, 2, 2, ...)` and
`v = (3, 2, 2, ...)`), the explicit pair of non-orthogonal yet non-similar weighted shifts
(`non`), and the deduction that bounded-below weighted shifts sharing a non-zero periodic point
must be similar.

## Main declarations

- `periodicOrbitMeasure`, `isInvariantProbMeasure_periodicOrbitMeasure`,
  `periodicOrbitMeasure_zero_eq_zero`, `not_areOrthogonalOps_of_common_periodicPoint`,
  `not_areOrthogonalOps_clm_of_common_periodicPoint`: non-orthogonality from a shared non-zero
  periodic point (`per`).
- `exists_blockProd_eq_of_common_periodicPoint`,
  `exists_weightProd_eq_const_mul_of_blockProd_eq`,
  `exists_common_periodicPoint_same_period_of_weightProd_eq_const_mul`,
  `exists_common_periodicPoint_of_weightProd_eq_const_mul`,
  `blockProd_eq_iff_weightProd_eq_const_mul`, `common_periodicPoint_iff_blockProd_eq`,
  `common_periodicPoint_iff_weightProd_eq_const_mul`, `common_periodicPoint_weightedShift_tfae`:
  characterization of shared non-zero periodic points for weighted shifts (`pershift`).
- `not_areOrthogonalOps_weightedShift_of_weightProd_eq_const_mul`: non-orthogonality corollary.
- `exampleFixedU`, `exampleFixedV`, `eq_zero_of_fixedPoint_exampleFixed`,
  `not_exists_nonzero_common_fixedPoint_exampleFixed`, `exists_periodicPoint_two_exampleFixed`,
  `not_areOrthogonalOps_exampleFixed`, `areSimilarCLM_exampleFixed`: analysis of the weights
  $u = (2, 2, 2, \dots)$ and $v = (3, 2, 2, \dots)$ (uniqueness of $0$ as a common fixed point,
  existence of a non-zero common period-$2$ point, non-orthogonality, and similarity).
- `exampleNonR`, `exampleNonU`, `exampleNonV`, `isWeightSeq_exampleNonU`,
  `isWeightSeq_exampleNonV`, `summable_inv_weightProd_exampleNonU`,
  `summable_inv_weightProd_exampleNonV`, `weightProd_exampleNon_five_mul`,
  `exists_periodicPoint_five_exampleNon`, `not_areOrthogonalOps_exampleNon`,
  `liminf_weightProd_div_exampleNon`, `limsup_weightProd_div_exampleNon`,
  `not_areSimilarCLM_exampleNon`: non-orthogonal, non-similar weighted shifts (`non`).
- `areSimilarCLM_of_bddBelow_of_common_periodicPoint`: bounded-below weighted shifts sharing a
  non-zero periodic point are similar.

## Source correspondence

Corresponds to `Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
(`arXiv:2312.13920v1`), Section 4 (`Sec4`, lines 582–659):
- `per` (lines 583–587): `not_areOrthogonalOps_of_common_periodicPoint`,
  `not_areOrthogonalOps_clm_of_common_periodicPoint`.
- `pershift` (lines 589–617): `common_periodicPoint_weightedShift_tfae` and pairwise equivalences.
- Non-orthogonality corollary (lines 619–620):
  `not_areOrthogonalOps_weightedShift_of_weightProd_eq_const_mul`.
- Perturbed constant-shift example (lines 623–624): `eq_zero_of_fixedPoint_exampleFixed`,
  `exists_periodicPoint_two_exampleFixed`, `not_areOrthogonalOps_exampleFixed`,
  `areSimilarCLM_exampleFixed`.
- `non` (lines 627–654): `exists_periodicPoint_five_exampleNon`,
  `not_areOrthogonalOps_exampleNon`, `liminf_weightProd_div_exampleNon`,
  `limsup_weightProd_div_exampleNon`, `not_areSimilarCLM_exampleNon`.
- Bounded-below similarity remark (lines 656–658):
  `areSimilarCLM_of_bddBelow_of_common_periodicPoint`.

## Formalization notes

In the example at lines 623–624 (`arXiv:2312.13920v1`), for $u_j = 2$ ($j \ge 1$), $v_1 = 3$, and
$v_j = 2$ ($j \ge 2$), $B_{\pmb u} x = x$ and $B_{\pmb v} x = x$ force $2 x_1 = x_0 = 3 x_1$, hence
$x = 0$ (`eq_zero_of_fixedPoint_exampleFixed`), so $B_{\pmb u}$ and $B_{\pmb v}$ do not share a
non-zero fixed point ($d = 1$); rather, with $d = 2$, $j = 1$, and $C = 2 / 3$ in `pershift`, they
share a non-zero periodic point of period $2$ (`exists_periodicPoint_two_exampleFixed`) and are
therefore not orthogonal (`not_areOrthogonalOps_exampleFixed`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13920

/-! ### 1. Non-Orthogonality from Shared Periodic Points (`per`) -/

section PeriodicOrbitMeasure

/-- The uniform empirical measure $\frac{1}{d} \sum_{n=0}^{d-1} \delta_{T^{[n]}(x)}$ along the
first $d$ iterates of $x$ under $T$. -/
def periodicOrbitMeasure {X : Type*} [MeasurableSpace X] (T : X → X) (x : X) (d : ℕ) :
    Measure X :=
  (d : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range d, Measure.dirac (T^[n] x)

lemma periodicOrbitMeasure_def {X : Type*} [MeasurableSpace X] (T : X → X) (x : X) (d : ℕ) :
    periodicOrbitMeasure T x d =
      (d : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range d, Measure.dirac (T^[n] x) := rfl

/-- If $T$ is measurable, $d \ge 1$, and $T^{[d]}(x) = x$, then `periodicOrbitMeasure T x d` is a
$T$-invariant Borel probability measure. -/
theorem isInvariantProbMeasure_periodicOrbitMeasure {X : Type*} [MeasurableSpace X] {T : X → X}
    (hT : Measurable T) {x : X} {d : ℕ} (hd : 1 ≤ d) (hper : T^[d] x = x) :
    IsInvariantProbMeasure T (periodicOrbitMeasure T x d) := by
  have hd_pos : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_top : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  have hprob : IsProbabilityMeasure (periodicOrbitMeasure T x d) := ⟨by
    simp only [periodicOrbitMeasure_def, smul_apply, sum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hd_pos hd_top⟩
  refine ⟨hprob, hT, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hT hs]
  simp only [periodicOrbitMeasure_def, smul_apply, sum_apply, smul_eq_mul]
  congr 1
  have hterm : ∀ n : ℕ, Measure.dirac (T^[n] x) (T ⁻¹' s) = Measure.dirac (T^[n + 1] x) s :=
    fun n ↦ by
      rw [Measure.dirac_apply' _ (hs.preimage hT), Measure.dirac_apply' _ hs,
        Function.iterate_succ_apply']
      rfl
  simp_rw [hterm]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ' _ k, hper, Function.iterate_zero_apply]

/-- If $T(0) = 0$ and $x \neq 0$ satisfies $T^{[d]}(x) = x$, then `periodicOrbitMeasure T x d`
assigns mass $0$ to $\{0\}$. -/
theorem periodicOrbitMeasure_zero_eq_zero {X : Type*} [Zero X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : X → X} (hT0 : T 0 = 0) {x : X} (hx0 : x ≠ 0) {d : ℕ}
    (hper : T^[d] x = x) :
    periodicOrbitMeasure T x d {0} = 0 := by
  have hiter0 : ∀ k : ℕ, T^[k] (0 : X) = 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hT0]
  simp only [periodicOrbitMeasure_def, smul_apply, sum_apply, smul_eq_mul, mul_eq_zero]
  refine Or.inr (Finset.sum_eq_zero fun n hn ↦ ?_)
  have hn_lt : n < d := Finset.mem_range.mp hn
  have hne : T^[n] x ≠ 0 := fun h0 ↦ hx0 <| by
    calc x = T^[d] x := hper.symm
      _ = T^[(d - n) + n] x := by rw [Nat.sub_add_cancel hn_lt.le]
      _ = T^[d - n] (T^[n] x) := Function.iterate_add_apply T (d - n) n x
      _ = 0 := by rw [h0, hiter0]
  rw [Measure.dirac_apply' _ (measurableSet_singleton 0),
    indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]

private lemma periodicOrbitMeasure_self_pos {X : Type*} [MeasurableSpace X]
    (T : X → X) (x : X) {d : ℕ} (hd : 1 ≤ d) :
    0 < periodicOrbitMeasure T x d {x} := by
  simp only [periodicOrbitMeasure_def, smul_apply, sum_apply, smul_eq_mul]
  have hle : (d : ℝ≥0∞)⁻¹ * Measure.dirac (T^[0] x) {x} ≤
      (d : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.range d, Measure.dirac (T^[n] x) {x} :=
    mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun n ↦ Measure.dirac (T^[n] x) {x}) (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr (by omega)))
      bot_le
  rw [Function.iterate_zero_apply, Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one] at hle
  exact (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top d)).trans_le hle

/-- Two measurable maps fixing $0$ on a measurable-singleton space that share a non-zero periodic
point are not orthogonal (`per`). -/
theorem not_areOrthogonalOps_of_common_periodicPoint {X : Type*} [Zero X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {T₁ T₂ : X → X} (hT₁ : Measurable T₁) (hT₂ : Measurable T₂)
    (hT₁0 : T₁ 0 = 0) (hT₂0 : T₂ 0 = 0)
    (hper : ∃ x : X, x ≠ 0 ∧ (∃ d₁ ≥ 1, T₁^[d₁] x = x) ∧ (∃ d₂ ≥ 1, T₂^[d₂] x = x)) :
    ¬ AreOrthogonalOps T₁ T₂ := by
  obtain ⟨x, hx0, ⟨d₁, hd₁, hper₁⟩, ⟨d₂, hd₂, hper₂⟩⟩ := hper
  let m₁ := periodicOrbitMeasure T₁ x d₁
  let m₂ := periodicOrbitMeasure T₂ x d₂
  intro hortho
  obtain ⟨S, _, hm₁S, hm₂Sc⟩ := hortho m₁ m₂
    (isInvariantProbMeasure_periodicOrbitMeasure hT₁ hd₁ hper₁)
    (isInvariantProbMeasure_periodicOrbitMeasure hT₂ hd₂ hper₂)
    (periodicOrbitMeasure_zero_eq_zero hT₁0 hx0 hper₁)
    (periodicOrbitMeasure_zero_eq_zero hT₂0 hx0 hper₂)
  by_cases hxS : x ∈ S
  · exact (periodicOrbitMeasure_self_pos T₁ x hd₁).ne'
      (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hxS)).trans_eq hm₁S) bot_le)
  · exact (periodicOrbitMeasure_self_pos T₂ x hd₂).ne'
      (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hxS)).trans_eq hm₂Sc) bot_le)

/-- Continuous linear operator form of `per`: if $T_1, T_2 \in \mathcal{L}(X)$ on a $T_1$ Borel
topological module (in particular on any Polish topological vector space) share a non-zero periodic
point, then $T_1$ and $T_2$ are not orthogonal. -/
theorem not_areOrthogonalOps_clm_of_common_periodicPoint {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] [MeasurableSpace X]
    [BorelSpace X] (T₁ T₂ : X →L[𝕜] X)
    (hper : ∃ x : X, x ≠ 0 ∧ (∃ d₁ ≥ 1, (T₁ ^ d₁) x = x) ∧ (∃ d₂ ≥ 1, (T₂ ^ d₂) x = x)) :
    ¬ AreOrthogonalOps (⇑T₁) (⇑T₂) := by
  refine not_areOrthogonalOps_of_common_periodicPoint T₁.continuous.measurable
    T₂.continuous.measurable (map_zero T₁) (map_zero T₂) ?_
  obtain ⟨x, hx0, ⟨d₁, hd₁, h1⟩, ⟨d₂, hd₂, h2⟩⟩ := hper
  rw [Dynamics.clm_pow_apply_eq_iterate] at h1 h2
  exact ⟨x, hx0, ⟨d₁, hd₁, h1⟩, ⟨d₂, hd₂, h2⟩⟩

end PeriodicOrbitMeasure

/-! ### 2. Characterization of Shared Periodic Points for Weighted Shifts (`pershift`) -/

section Pershift

private lemma clm_pow_mul_eq_self {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] {T : X →L[𝕜] X} {x : X} {d : ℕ} (h : (T ^ d) x = x) :
    ∀ q : ℕ, (T ^ (d * q)) x = x
  | 0 => by simp
  | q + 1 => by
    rw [Dynamics.clm_pow_apply_eq_iterate] at h ⊢
    rw [Nat.mul_succ, Function.iterate_add_apply, h, ← Dynamics.clm_pow_apply_eq_iterate]
    exact clm_pow_mul_eq_self (by rwa [Dynamics.clm_pow_apply_eq_iterate]) q

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Implication $(1) \implies (2)$ of `pershift` (valid for all $1 \le p \le \infty$ without
summability): if $B_{\pmb u}$ and $B_{\pmb v}$ share a non-zero periodic point, then there exist
$d \ge 1$ and $j < d$ such that $\prod_{k=0}^{d m - 1} u_{j+k} = \prod_{k=0}^{d m - 1} v_{j+k}$
for every $m \ge 1$. -/
theorem exists_blockProd_eq_of_common_periodicPoint {u v : ℕ → 𝕜} (hu : IsWeightSeq u)
    (hv : IsWeightSeq v)
    (hper : ∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
      (∃ d₁ ≥ 1, ((weightedShiftCLM (p := p) u hu) ^ d₁) x = x) ∧
      (∃ d₂ ≥ 1, ((weightedShiftCLM (p := p) v hv) ^ d₂) x = x)) :
    ∃ d ≥ 1, ∃ j < d, ∀ m ≥ 1,
      (∏ k ∈ Finset.range (d * m), u (j + k)) = ∏ k ∈ Finset.range (d * m), v (j + k) := by
  obtain ⟨x, hx0, ⟨d₁, hd₁, hper₁⟩, ⟨d₂, hd₂, hper₂⟩⟩ := hper
  let Bu := weightedShiftCLM (p := p) u hu
  let Bv := weightedShiftCLM (p := p) v hv
  let d : ℕ := d₁ * d₂
  have hd : 1 ≤ d := Nat.mul_pos hd₁ hd₂
  have hBu_d : (Bu ^ d) x = x := clm_pow_mul_eq_self hper₁ d₂
  have hBv_d : (Bv ^ d) x = x := by
    change (Bv ^ (d₁ * d₂)) x = x
    rw [Nat.mul_comm]; exact clm_pow_mul_eq_self hper₂ d₁
  obtain ⟨j, hj_lt, hxj⟩ : ∃ j < d, x j ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hx0 (lp.ext <| funext fun k ↦ ?_)
    let r : ℕ := k % d
    let q : ℕ := k / d
    have hr_lt : r < d := Nat.mod_lt k (by omega)
    have hxr : x r = 0 := hall r hr_lt
    have hiter : ((Bu ^ (d * q)) x) r = x r := by rw [clm_pow_mul_eq_self hBu_d q]
    rw [weightedShiftCLM_pow_apply, hxr] at hiter
    have hprod_ne : (∏ i ∈ Finset.range (d * q), u (r + i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu.ne_zero (r + i)
    have hzero : x (r + d * q) = 0 := (mul_eq_zero.mp hiter).resolve_left hprod_ne
    have hrq : r + d * q = k := by
      dsimp only [r, q]; rw [Nat.add_comm, Nat.div_add_mod]
    rwa [hrq] at hzero
  refine ⟨d, hd, j, hj_lt, fun m _ ↦ ?_⟩
  have h1 : ((Bu ^ (d * m)) x) j = x j := by rw [clm_pow_mul_eq_self hBu_d m]
  have h2 : ((Bv ^ (d * m)) x) j = x j := by rw [clm_pow_mul_eq_self hBv_d m]
  rw [weightedShiftCLM_pow_apply] at h1 h2
  have hxjm : x (j + d * m) ≠ 0 := fun h0 ↦ hxj (by simp [h0] at h1; exact h1.symm)
  exact mul_right_cancel₀ hxjm (h1.trans h2.symm)

/-- Implication $(2) \implies (3)$ of `pershift`: equal shifted block products along multiples of
$d$ yield proportionality of prefix products `weightProd` along $d m + j$ for all $m \ge 0$. -/
theorem exists_weightProd_eq_const_mul_of_blockProd_eq {u v : ℕ → 𝕜} (hu : IsWeightSeq u)
    (hv : IsWeightSeq v)
    (hblock : ∃ d ≥ 1, ∃ j < d, ∀ m ≥ 1,
      (∏ k ∈ Finset.range (d * m), u (j + k)) = ∏ k ∈ Finset.range (d * m), v (j + k)) :
    ∃ d ≥ 1, ∃ j < d, ∃ C : 𝕜, C ≠ 0 ∧ ∀ m : ℕ,
      weightProd u (d * m + j) = C * weightProd v (d * m + j) := by
  obtain ⟨d, hd, j, hj, hprod⟩ := hblock
  let C : 𝕜 := weightProd u j / weightProd v j
  have hC : C ≠ 0 := div_ne_zero (hu.weightProd_ne_zero j) (hv.weightProd_ne_zero j)
  have hm0 : weightProd u j = C * weightProd v j :=
    (div_mul_cancel₀ _ (hv.weightProd_ne_zero j)).symm
  refine ⟨d, hd, j, hj, C, hC, fun m ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm_ne
  · simpa using hm0
  · rw [Nat.add_comm (d * m) j, weightProd_add u j (d * m), weightProd_add v j (d * m),
      hm0, hprod m (Nat.one_le_iff_ne_zero.mpr hm_ne), mul_assoc]

private lemma exists_common_periodicPoint_same_period_aux (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal))
    {d j : ℕ} (hj : j < d) {C : 𝕜} (hC : C ≠ 0)
    (hprod : ∀ m : ℕ, weightProd u (d * m + j) = C * weightProd v (d * m + j)) :
    ∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
      ((weightedShiftCLM (p := p) u hu) ^ d) x = x ∧
      ((weightedShiftCLM (p := p) v hv) ^ d) x = x := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  let f : ℕ → 𝕜 := fun k ↦ if k % d = j then (weightProd u k)⁻¹ else 0
  have hf_lp : Memℓp f p := by
    refine memℓp_gen <| Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_u
    dsimp only [f]
    split_ifs with hmod
    · rw [norm_inv, Real.inv_rpow (norm_nonneg _), one_div]
    · rw [norm_zero, Real.zero_rpow hp.ne']
      positivity
  let x : lp (fun _ : ℕ ↦ 𝕜) p := ⟨f, hf_lp⟩
  have hxj : x j = (weightProd u j)⁻¹ := by
    change f j = _
    simp [f, Nat.mod_eq_of_lt hj]
  have hx_ne : x ≠ 0 := fun h0 ↦ inv_ne_zero (hu.weightProd_ne_zero j) <| by
    simpa [hxj] using congrArg (fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ y j) h0
  refine ⟨x, hx_ne, ?_, ?_⟩
  · ext k
    rw [weightedShiftCLM_pow_apply]
    change (∏ i ∈ Finset.range d, u (k + i)) * f (k + d) = f k
    dsimp only [f]
    rw [Nat.add_mod_right]
    split_ifs with hmod
    · rw [weightProd_add u k d, mul_inv_rev]
      have hp_ne : (∏ i ∈ Finset.range d, u (k + i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu.ne_zero (k + i)
      rw [mul_inv_cancel_left₀ hp_ne]
    · exact mul_zero _
  · ext k
    rw [weightedShiftCLM_pow_apply]
    change (∏ i ∈ Finset.range d, v (k + i)) * f (k + d) = f k
    dsimp only [f]
    rw [Nat.add_mod_right]
    split_ifs with hmod
    · let m : ℕ := k / d
      have hk_eq : k = d * m + j := by
        dsimp only [m]; rw [← hmod, Nat.div_add_mod]
      have hkd_eq : k + d = d * (m + 1) + j := by rw [hk_eq]; ring
      have hu_k : weightProd u k = C * weightProd v k := by rw [hk_eq]; exact hprod m
      have hu_kd : weightProd u (k + d) = C * weightProd v (k + d) := by
        rw [hkd_eq]; exact hprod (m + 1)
      have hp_ne : (∏ i ∈ Finset.range d, v (k + i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hv.ne_zero (k + i)
      have hv_ne : weightProd v k ≠ 0 := hv.weightProd_ne_zero k
      rw [hu_kd, hu_k, weightProd_add v k d]
      field_simp [hC, hp_ne, hv_ne]
    · exact mul_zero _

/-- Exact-period construction for `pershift`: under summability of $n \mapsto
\|u_1 \cdots u_n\|^{-p}$ or $n \mapsto \|v_1 \cdots v_n\|^{-p}$ on $\ell_p(\mathbb{N}, \mathbb{K})$
($1 \le p < \infty$), if $u_1 \cdots u_{d m + j} = C\, v_1 \cdots v_{d m + j}$ for all $m \ge 0$
with $j < d$ and $C \neq 0$, then $B_{\pmb u}$ and $B_{\pmb v}$ share a non-zero periodic point of
period $d$. -/
theorem exists_common_periodicPoint_same_period_of_weightProd_eq_const_mul (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) ∨
      Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal))
    {d j : ℕ} (hj : j < d) {C : 𝕜} (hC : C ≠ 0)
    (hprod : ∀ m : ℕ, weightProd u (d * m + j) = C * weightProd v (d * m + j)) :
    ∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
      ((weightedShiftCLM (p := p) u hu) ^ d) x = x ∧
      ((weightedShiftCLM (p := p) v hv) ^ d) x = x := by
  rcases hsum with hsum_u | hsum_v
  · exact exists_common_periodicPoint_same_period_aux hp_top hu hv hsum_u hj hC hprod
  · have hprod' : ∀ m : ℕ, weightProd v (d * m + j) = C⁻¹ * weightProd u (d * m + j) :=
      fun m ↦ by rw [hprod m, inv_mul_cancel_left₀ hC]
    obtain ⟨x, hx0, hxv, hxu⟩ := exists_common_periodicPoint_same_period_aux hp_top hv hu
      hsum_v hj (inv_ne_zero hC) hprod'
    exact ⟨x, hx0, hxu, hxv⟩

/-- Implication $(3) \implies (1)$ of `pershift`: under summability of
$n \mapsto \|u_1 \cdots u_n\|^{-p}$ or $n \mapsto \|v_1 \cdots v_n\|^{-p}$ ($1 \le p < \infty$),
condition $(3)$ implies that $B_{\pmb u}$ and $B_{\pmb v}$ share a non-zero periodic point. -/
theorem exists_common_periodicPoint_of_weightProd_eq_const_mul (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) ∨
      Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal))
    (hcond : ∃ d ≥ 1, ∃ j < d, ∃ C : 𝕜, C ≠ 0 ∧ ∀ m : ℕ,
      weightProd u (d * m + j) = C * weightProd v (d * m + j)) :
    ∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
      (∃ d₁ ≥ 1, ((weightedShiftCLM (p := p) u hu) ^ d₁) x = x) ∧
      (∃ d₂ ≥ 1, ((weightedShiftCLM (p := p) v hv) ^ d₂) x = x) := by
  obtain ⟨d, hd, j, hj, C, hC, hprod⟩ := hcond
  obtain ⟨x, hx0, hxu, hxv⟩ :=
    exists_common_periodicPoint_same_period_of_weightProd_eq_const_mul hp_top hu hv hsum
      hj hC hprod
  exact ⟨x, hx0, ⟨d, hd, hxu⟩, ⟨d, hd, hxv⟩⟩

/-- Equivalence $(2) \iff (3)$ of `pershift` (valid for any weight sequences $\pmb u, \pmb v$). -/
theorem blockProd_eq_iff_weightProd_eq_const_mul {u v : ℕ → 𝕜} (hu : IsWeightSeq u)
    (hv : IsWeightSeq v) :
    (∃ d ≥ 1, ∃ j < d, ∀ m ≥ 1,
      (∏ k ∈ Finset.range (d * m), u (j + k)) = ∏ k ∈ Finset.range (d * m), v (j + k)) ↔
      (∃ d ≥ 1, ∃ j < d, ∃ C : 𝕜, C ≠ 0 ∧ ∀ m : ℕ,
        weightProd u (d * m + j) = C * weightProd v (d * m + j)) := by
  refine ⟨exists_weightProd_eq_const_mul_of_blockProd_eq hu hv, ?_⟩
  rintro ⟨d, hd, j, hj, C, hC, hprod⟩
  refine ⟨d, hd, j, hj, fun m _ ↦ ?_⟩
  have h0 : weightProd u j = C * weightProd v j := by simpa using hprod 0
  have hm : weightProd u (j + d * m) = C * weightProd v (j + d * m) := by
    rw [Nat.add_comm]; exact hprod m
  rw [hu.prod_range_add_eq_div, hv.prod_range_add_eq_div, hm, h0,
    mul_div_mul_left _ _ hC]

/-- Equivalence $(1) \iff (2)$ of `pershift` on $\ell_p(\mathbb{N}, \mathbb{K})$
($1 \le p < \infty$). -/
theorem common_periodicPoint_iff_blockProd_eq (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) ∨
      Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal)) :
    (∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
      (∃ d₁ ≥ 1, ((weightedShiftCLM (p := p) u hu) ^ d₁) x = x) ∧
      (∃ d₂ ≥ 1, ((weightedShiftCLM (p := p) v hv) ^ d₂) x = x)) ↔
      (∃ d ≥ 1, ∃ j < d, ∀ m ≥ 1,
        (∏ k ∈ Finset.range (d * m), u (j + k)) = ∏ k ∈ Finset.range (d * m), v (j + k)) :=
  ⟨exists_blockProd_eq_of_common_periodicPoint hu hv,
    fun h ↦ exists_common_periodicPoint_of_weightProd_eq_const_mul hp_top hu hv hsum
      (exists_weightProd_eq_const_mul_of_blockProd_eq hu hv h)⟩

/-- Equivalence $(1) \iff (3)$ of `pershift` on $\ell_p(\mathbb{N}, \mathbb{K})$
($1 \le p < \infty$). -/
theorem common_periodicPoint_iff_weightProd_eq_const_mul (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) ∨
      Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal)) :
    (∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
      (∃ d₁ ≥ 1, ((weightedShiftCLM (p := p) u hu) ^ d₁) x = x) ∧
      (∃ d₂ ≥ 1, ((weightedShiftCLM (p := p) v hv) ^ d₂) x = x)) ↔
      (∃ d ≥ 1, ∃ j < d, ∃ C : 𝕜, C ≠ 0 ∧ ∀ m : ℕ,
        weightProd u (d * m + j) = C * weightProd v (d * m + j)) :=
  (common_periodicPoint_iff_blockProd_eq hp_top hu hv hsum).trans
    (blockProd_eq_iff_weightProd_eq_const_mul hu hv)

/-- Full three-way equivalence (`pershift`) on $\ell_p(\mathbb{N}, \mathbb{K})$
($1 \le p < \infty$): under summability of $n \mapsto \|u_1 \cdots u_n\|^{-p}$ or
$n \mapsto \|v_1 \cdots v_n\|^{-p}$ (in particular when both hold), conditions $(1)$, $(2)$, and
$(3)$ are equivalent. -/
theorem common_periodicPoint_weightedShift_tfae (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) ∨
      Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal)) :
    List.TFAE
      [∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
          (∃ d₁ ≥ 1, ((weightedShiftCLM (p := p) u hu) ^ d₁) x = x) ∧
          (∃ d₂ ≥ 1, ((weightedShiftCLM (p := p) v hv) ^ d₂) x = x),
        ∃ d ≥ 1, ∃ j < d, ∀ m ≥ 1,
          (∏ k ∈ Finset.range (d * m), u (j + k)) = ∏ k ∈ Finset.range (d * m), v (j + k),
        ∃ d ≥ 1, ∃ j < d, ∃ C : 𝕜, C ≠ 0 ∧ ∀ m : ℕ,
          weightProd u (d * m + j) = C * weightProd v (d * m + j)] := by
  tfae_have 1 → 2 := exists_blockProd_eq_of_common_periodicPoint hu hv
  tfae_have 2 → 3 := exists_weightProd_eq_const_mul_of_blockProd_eq hu hv
  tfae_have 3 → 1 := exists_common_periodicPoint_of_weightProd_eq_const_mul hp_top hu hv hsum
  tfae_finish

/-- Non-orthogonality corollary to `pershift`: on $\ell_p(\mathbb{N}, \mathbb{K})$
($1 \le p < \infty$), if $n \mapsto \|u_1 \cdots u_n\|^{-p}$ or
$n \mapsto \|v_1 \cdots v_n\|^{-p}$ is summable and $u_1 \cdots u_{d m + j} =
C\, v_1 \cdots v_{d m + j}$ holds for all $m \ge 0$ with $d \ge 1$, $j < d$, and $C \neq 0$, then
$B_{\pmb u}$ and $B_{\pmb v}$ are not orthogonal. -/
theorem not_areOrthogonalOps_weightedShift_of_weightProd_eq_const_mul (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) ∨
      Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal))
    (hcond : ∃ d ≥ 1, ∃ j < d, ∃ C : 𝕜, C ≠ 0 ∧ ∀ m : ℕ,
      weightProd u (d * m + j) = C * weightProd v (d * m + j)) :
    ¬ AreOrthogonalOps (⇑(weightedShiftCLM (p := p) u hu))
      (⇑(weightedShiftCLM (p := p) v hv)) :=
  not_areOrthogonalOps_clm_of_common_periodicPoint _ _
    (exists_common_periodicPoint_of_weightProd_eq_const_mul hp_top hu hv hsum hcond)

end Pershift

/-! ### 3. Perturbed Constant-Shift Example ($u = (2, 2, \dots)$, $v = (3, 2, \dots)$) -/

section ExampleFixed

/-- The constant weight sequence $u_j = 2$ for all $j \ge 0$. -/
def exampleFixedU (𝕜 : Type*) [RCLike 𝕜] : ℕ → 𝕜 := fun _ ↦ 2

lemma exampleFixedU_def (𝕜 : Type*) [RCLike 𝕜] : exampleFixedU 𝕜 = fun _ ↦ (2 : 𝕜) := rfl

@[simp, grind =] lemma exampleFixedU_apply (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    exampleFixedU 𝕜 n = 2 := rfl

/-- The perturbed weight sequence $v_0 = 3$ and $v_j = 2$ for $j \ge 1$ ($v_1 = 3$, $v_j = 2$ for
$j \ge 2$ in 1-indexed notation). -/
def exampleFixedV (𝕜 : Type*) [RCLike 𝕜] : ℕ → 𝕜 := fun j ↦ if j = 0 then 3 else 2

lemma exampleFixedV_def (𝕜 : Type*) [RCLike 𝕜] :
    exampleFixedV 𝕜 = fun j ↦ if j = 0 then (3 : 𝕜) else 2 := rfl

@[simp, grind =] lemma exampleFixedV_zero (𝕜 : Type*) [RCLike 𝕜] : exampleFixedV 𝕜 0 = 3 := rfl

@[simp, grind =] lemma exampleFixedV_succ (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    exampleFixedV 𝕜 (n + 1) = 2 := rfl

/-- `exampleFixedU 𝕜` is a weight sequence. -/
theorem isWeightSeq_exampleFixedU (𝕜 : Type*) [RCLike 𝕜] : IsWeightSeq (exampleFixedU 𝕜) := by
  refine ⟨fun _ ↦ two_ne_zero, ⟨2, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  simp

/-- `exampleFixedV 𝕜` is a weight sequence. -/
theorem isWeightSeq_exampleFixedV (𝕜 : Type*) [RCLike 𝕜] : IsWeightSeq (exampleFixedV 𝕜) := by
  refine ⟨fun j ↦ ?_, ⟨3, ?_⟩⟩
  · rcases j with _ | n <;> norm_num [exampleFixedV_def]
  · rintro _ ⟨j, rfl⟩
    rcases j with _ | n
    · simp
    · simp; norm_num

/-- Prefix products of `exampleFixedU 𝕜`: `weightProd (exampleFixedU 𝕜) n = 2 ^ n`. -/
@[simp] theorem weightProd_exampleFixedU (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    weightProd (exampleFixedU 𝕜) n = (2 : 𝕜) ^ n := by
  simp [weightProd_def]

/-- Non-empty prefix products of `exampleFixedV 𝕜`:
`weightProd (exampleFixedV 𝕜) (n + 1) = 3 * 2 ^ n`. -/
theorem weightProd_exampleFixedV_succ (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    weightProd (exampleFixedV 𝕜) (n + 1) = 3 * (2 : 𝕜) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [weightProd_succ, ih, exampleFixedV_succ, mul_assoc, ← pow_succ]

section ExampleFixedLp

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Summability of $n \mapsto \|u_1 \cdots u_n\|^{-p}$ for `exampleFixedU 𝕜` ($1 \le p < \infty$).
-/
theorem summable_inv_weightProd_exampleFixedU (hp_top : p ≠ ∞) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd (exampleFixedU 𝕜) n‖ ^ p.toReal) := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  have h2p_gt : 1 < (2 : ℝ) ^ p.toReal := Real.one_lt_rpow (by norm_num) hp
  have hq_lt : ((2 : ℝ) ^ p.toReal)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2p_gt
  have heq : (fun n : ℕ ↦ 1 / ‖weightProd (exampleFixedU 𝕜) n‖ ^ p.toReal) =
      fun n : ℕ ↦ (((2 : ℝ) ^ p.toReal)⁻¹) ^ n := by
    ext n
    rw [weightProd_exampleFixedU, norm_pow, RCLike.norm_ofNat, ← Real.rpow_natCast 2 n,
      ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ), Real.rpow_mul (by positivity),
      Real.rpow_natCast, one_div, inv_pow]
  rw [heq]
  exact summable_geometric_of_lt_one (by positivity) hq_lt

/-- Summability of $n \mapsto \|v_1 \cdots v_n\|^{-p}$ for `exampleFixedV 𝕜` ($1 \le p < \infty$).
-/
theorem summable_inv_weightProd_exampleFixedV (hp_top : p ≠ ∞) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd (exampleFixedV 𝕜) n‖ ^ p.toReal) := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_inv_weightProd_exampleFixedU (𝕜 := 𝕜) hp_top)
  have hle_norm : ‖weightProd (exampleFixedU 𝕜) n‖ ≤ ‖weightProd (exampleFixedV 𝕜) n‖ := by
    rcases n with _ | m
    · simp
    · rw [weightProd_exampleFixedU, weightProd_exampleFixedV_succ, norm_mul, norm_pow, norm_pow,
        RCLike.norm_ofNat, show ‖(3 : 𝕜)‖ = 3 by norm_num, pow_succ']
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
  have hu_pos : 0 < ‖weightProd (exampleFixedU 𝕜) n‖ ^ p.toReal :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr ((isWeightSeq_exampleFixedU 𝕜).weightProd_ne_zero n)) _
  exact one_div_le_one_div_of_le hu_pos
    (Real.rpow_le_rpow (norm_nonneg _) hle_norm hp.le)

/-- Counterexample to the fixed-point claim for $u = (2, 2, 2, \dots)$ and $v = (3, 2, 2, \dots)$:
any common fixed point $x \in \ell_p(\mathbb{N}, \mathbb{K})$ satisfying $B_{\pmb u} x = x$ and
$B_{\pmb v} x = x$ necessarily equals $0$. -/
theorem eq_zero_of_fixedPoint_exampleFixed {x : lp (fun _ : ℕ ↦ 𝕜) p}
    (hfu : weightedShiftCLM (p := p) (exampleFixedU 𝕜) (isWeightSeq_exampleFixedU 𝕜) x = x)
    (hfv : weightedShiftCLM (p := p) (exampleFixedV 𝕜) (isWeightSeq_exampleFixedV 𝕜) x = x) :
    x = 0 := by
  have hu0 : (2 : 𝕜) * x 1 = x 0 := by
    simpa using congrArg (fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ y 0) hfu
  have hv0 : (3 : 𝕜) * x 1 = x 0 := by
    simpa using congrArg (fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ y 0) hfv
  have hx1 : x 1 = 0 := by
    have hdiff : ((3 : 𝕜) - 2) * x 1 = 0 := by rw [sub_mul, hv0, hu0, sub_self]
    have h32 : (3 : 𝕜) - 2 = 1 := by norm_num
    simpa [h32] using hdiff
  have hx0 : x 0 = 0 := by rw [← hu0, hx1, mul_zero]
  have hall : ∀ k : ℕ, x k = 0 := fun k ↦ by
    induction k with
    | zero => exact hx0
    | succ k ih =>
      have huk : (2 : 𝕜) * x (k + 1) = x k := by
        simpa using congrArg (fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ y k) hfu
      rw [ih] at huk
      exact (mul_eq_zero.mp huk).resolve_left two_ne_zero
  exact lp.ext (funext hall)

/-- $B_{\pmb u}$ and $B_{\pmb v}$ for $u = (2, 2, 2, \dots)$ and $v = (3, 2, 2, \dots)$ admit no
non-zero common fixed point on $\ell_p(\mathbb{N}, \mathbb{K})$. -/
theorem not_exists_nonzero_common_fixedPoint_exampleFixed :
    ¬ ∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
      weightedShiftCLM (p := p) (exampleFixedU 𝕜) (isWeightSeq_exampleFixedU 𝕜) x = x ∧
      weightedShiftCLM (p := p) (exampleFixedV 𝕜) (isWeightSeq_exampleFixedV 𝕜) x = x := by
  rintro ⟨x, hx0, hfu, hfv⟩
  exact hx0 (eq_zero_of_fixedPoint_exampleFixed hfu hfv)

/-- Repaired periodic-point statement for $u = (2, 2, 2, \dots)$ and $v = (3, 2, 2, \dots)$: on
$\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$), $B_{\pmb u}$ and $B_{\pmb v}$ share a
non-zero periodic point of period $2$ (via $d = 2$, $j = 1$, $C = 2 / 3$). -/
theorem exists_periodicPoint_two_exampleFixed (hp_top : p ≠ ∞) :
    ∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
      ((weightedShiftCLM (p := p) (exampleFixedU 𝕜) (isWeightSeq_exampleFixedU 𝕜)) ^ 2) x = x ∧
      ((weightedShiftCLM (p := p) (exampleFixedV 𝕜) (isWeightSeq_exampleFixedV 𝕜)) ^ 2) x = x := by
  have h3_ne : (3 : 𝕜) ≠ 0 := by norm_num
  have hC_ne : ((2 : 𝕜) / 3) ≠ 0 := div_ne_zero two_ne_zero h3_ne
  refine exists_common_periodicPoint_same_period_of_weightProd_eq_const_mul hp_top
    (isWeightSeq_exampleFixedU 𝕜) (isWeightSeq_exampleFixedV 𝕜)
    (.inl (summable_inv_weightProd_exampleFixedU hp_top))
    (by omega : 1 < 2) hC_ne fun m ↦ ?_
  rw [weightProd_exampleFixedU, weightProd_exampleFixedV_succ (𝕜 := 𝕜) (2 * m), pow_succ']
  field_simp [h3_ne]

/-- For $u = (2, 2, 2, \dots)$ and $v = (3, 2, 2, \dots)$ on $\ell_p(\mathbb{N}, \mathbb{K})$
($1 \le p < \infty$), $B_{\pmb u}$ and $B_{\pmb v}$ are not orthogonal. -/
theorem not_areOrthogonalOps_exampleFixed (hp_top : p ≠ ∞) :
    ¬ AreOrthogonalOps
      (⇑(weightedShiftCLM (p := p) (exampleFixedU 𝕜) (isWeightSeq_exampleFixedU 𝕜)))
      (⇑(weightedShiftCLM (p := p) (exampleFixedV 𝕜) (isWeightSeq_exampleFixedV 𝕜))) := by
  obtain ⟨x, hx0, hpu, hpv⟩ := exists_periodicPoint_two_exampleFixed (𝕜 := 𝕜) (p := p) hp_top
  exact not_areOrthogonalOps_clm_of_common_periodicPoint _ _
    ⟨x, hx0, ⟨2, by omega, hpu⟩, ⟨2, by omega, hpv⟩⟩

/-- For $u = (2, 2, 2, \dots)$ and $v = (3, 2, 2, \dots)$ on $\ell_p(\mathbb{N}, \mathbb{K})$,
$B_{\pmb u}$ and $B_{\pmb v}$ are similar. -/
theorem areSimilarCLM_exampleFixed :
    AreSimilarCLM
      (weightedShiftCLM (p := p) (exampleFixedU 𝕜) (isWeightSeq_exampleFixedU 𝕜))
      (weightedShiftCLM (p := p) (exampleFixedV 𝕜) (isWeightSeq_exampleFixedV 𝕜)) := by
  rw [areSimilarCLM_weightedShift_iff]
  refine ⟨2 / 3, 1, by norm_num, fun n ↦ ?_⟩
  rcases n with _ | m
  · simp; norm_num
  · rw [weightProd_exampleFixedU, weightProd_exampleFixedV_succ, pow_succ']
    have h2m_ne : (2 : 𝕜) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    rw [mul_div_mul_right _ _ h2m_ne, norm_div, RCLike.norm_ofNat,
      show ‖(3 : 𝕜)‖ = 3 by norm_num]
    exact ⟨le_rfl, by norm_num⟩

end ExampleFixedLp

end ExampleFixed

/-! ### 4. Non-Orthogonal, Non-Similar Weighted Shifts (`non`) -/

section ExampleNon

/-- Fast-growing sequence $r_k = 4^k$ ($k \ge 1$) used in `non`. -/
def exampleNonR (k : ℕ) : ℕ := 4 ^ k

lemma exampleNonR_def (k : ℕ) : exampleNonR k = 4 ^ k := rfl

/-- `exampleNonR` is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_exampleNonR : StrictMono exampleNonR :=
  fun _ _ hab ↦ Nat.pow_lt_pow_right (by norm_num : 1 < 4) hab

private def blockPairWeight (𝕜 : Type*) [RCLike 𝕜] (r₁ r₂ : ℕ) (n : ℕ) : 𝕜 :=
  let k := Nat.log 4 (n / 5)
  if 1 ≤ k ∧ 4 ^ k = n / 5 ∧ (n % 5 = r₁ ∨ n % 5 = r₂) then (k : 𝕜)⁻¹ else 2

/-- First weight sequence of `non` (0-indexed $n$ representing 1-indexed $j = n + 1$): equal to
$1 / k$ at $n = 5 r_k$ and $n = 5 r_k + 3$ ($j = 5 r_k + 1$ and $j = 5 r_k + 4$, $k \ge 1$) for
$r_k = 4^k$, and $2$ elsewhere. -/
def exampleNonU (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : 𝕜 :=
  let k := Nat.log 4 (n / 5)
  if 1 ≤ k ∧ 4 ^ k = n / 5 ∧ (n % 5 = 0 ∨ n % 5 = 3) then (k : 𝕜)⁻¹ else 2

lemma exampleNonU_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    exampleNonU 𝕜 n = (let k := Nat.log 4 (n / 5)
      if 1 ≤ k ∧ 4 ^ k = n / 5 ∧ (n % 5 = 0 ∨ n % 5 = 3) then (k : 𝕜)⁻¹ else 2) := rfl

/-- Second weight sequence of `non` (0-indexed $n$ representing 1-indexed $j = n + 1$): equal to
$1 / k$ at $n = 5 r_k + 1$ and $n = 5 r_k + 2$ ($j = 5 r_k + 2$ and $j = 5 r_k + 3$, $k \ge 1$)
for $r_k = 4^k$, and $2$ elsewhere. -/
def exampleNonV (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : 𝕜 :=
  let k := Nat.log 4 (n / 5)
  if 1 ≤ k ∧ 4 ^ k = n / 5 ∧ (n % 5 = 1 ∨ n % 5 = 2) then (k : 𝕜)⁻¹ else 2

lemma exampleNonV_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    exampleNonV 𝕜 n = (let k := Nat.log 4 (n / 5)
      if 1 ≤ k ∧ 4 ^ k = n / 5 ∧ (n % 5 = 1 ∨ n % 5 = 2) then (k : 𝕜)⁻¹ else 2) := rfl

private lemma exampleNonU_eq_blockPair (𝕜 : Type*) [RCLike 𝕜] :
    exampleNonU 𝕜 = blockPairWeight 𝕜 0 3 := rfl

private lemma exampleNonV_eq_blockPair (𝕜 : Type*) [RCLike 𝕜] :
    exampleNonV 𝕜 = blockPairWeight 𝕜 1 2 := rfl

private lemma blockPairWeight_five_add {𝕜 : Type*} [RCLike 𝕜] {r₁ r₂ q i : ℕ} (hi : i < 5) :
    blockPairWeight 𝕜 r₁ r₂ (5 * q + i) =
      if 1 ≤ Nat.log 4 q ∧ 4 ^ Nat.log 4 q = q ∧ (i = r₁ ∨ i = r₂) then
        (Nat.log 4 q : 𝕜)⁻¹
      else 2 := by
  have hdiv : (5 * q + i) / 5 = q := by omega
  have hmod : (5 * q + i) % 5 = i := by omega
  simp only [blockPairWeight, hdiv, hmod]

/-- Piecewise evaluation of `exampleNonU 𝕜` at $5 r_k$ and $5 r_k + 3$ ($k \ge 1$). -/
theorem exampleNonU_at_special {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) :
    exampleNonU 𝕜 (5 * exampleNonR k) = (k : 𝕜)⁻¹ ∧
      exampleNonU 𝕜 (5 * exampleNonR k + 3) = (k : 𝕜)⁻¹ := by
  have hlog : Nat.log 4 (4 ^ k) = k := Nat.log_pow (by norm_num : 1 < 4) k
  rw [exampleNonU_eq_blockPair]
  refine ⟨?_, ?_⟩
  · simpa [exampleNonR_def, hlog, hk] using
      blockPairWeight_five_add (𝕜 := 𝕜) (r₁ := 0) (r₂ := 3) (q := 4 ^ k) (i := 0) (by omega)
  · simpa [exampleNonR_def, hlog, hk] using
      blockPairWeight_five_add (𝕜 := 𝕜) (r₁ := 0) (r₂ := 3) (q := 4 ^ k) (i := 3) (by omega)

/-- Piecewise evaluation of `exampleNonV 𝕜` at $5 r_k + 1$ and $5 r_k + 2$ ($k \ge 1$). -/
theorem exampleNonV_at_special {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) :
    exampleNonV 𝕜 (5 * exampleNonR k + 1) = (k : 𝕜)⁻¹ ∧
      exampleNonV 𝕜 (5 * exampleNonR k + 2) = (k : 𝕜)⁻¹ := by
  have hlog : Nat.log 4 (4 ^ k) = k := Nat.log_pow (by norm_num : 1 < 4) k
  rw [exampleNonV_eq_blockPair]
  refine ⟨?_, ?_⟩
  · simpa [exampleNonR_def, hlog, hk] using
      blockPairWeight_five_add (𝕜 := 𝕜) (r₁ := 1) (r₂ := 2) (q := 4 ^ k) (i := 1) (by omega)
  · simpa [exampleNonR_def, hlog, hk] using
      blockPairWeight_five_add (𝕜 := 𝕜) (r₁ := 1) (r₂ := 2) (q := 4 ^ k) (i := 2) (by omega)

private lemma isWeightSeq_blockPairWeight (𝕜 : Type*) [RCLike 𝕜] (r₁ r₂ : ℕ) :
    IsWeightSeq (blockPairWeight 𝕜 r₁ r₂) := by
  refine ⟨fun n ↦ ?_, ⟨2, ?_⟩⟩
  · dsimp only [blockPairWeight]
    split_ifs with h
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    · exact two_ne_zero
  · rintro _ ⟨n, rfl⟩
    dsimp only [blockPairWeight]
    split_ifs with h
    · rw [norm_inv, RCLike.norm_natCast]
      have hk1 : (1 : ℝ) ≤ (Nat.log 4 (n / 5) : ℝ) := mod_cast h.1
      exact (inv_le_one_of_one_le₀ hk1).trans (by norm_num)
    · simp

/-- `exampleNonU 𝕜` is a weight sequence. -/
theorem isWeightSeq_exampleNonU (𝕜 : Type*) [RCLike 𝕜] : IsWeightSeq (exampleNonU 𝕜) :=
  isWeightSeq_blockPairWeight 𝕜 0 3

/-- `exampleNonV 𝕜` is a weight sequence. -/
theorem isWeightSeq_exampleNonV (𝕜 : Type*) [RCLike 𝕜] : IsWeightSeq (exampleNonV 𝕜) :=
  isWeightSeq_blockPairWeight 𝕜 1 2

private lemma four_mul_quad_le_five_mul_four_pow :
    ∀ K : ℕ, 1 ≤ K → 4 * (K * (K + 1)) ≤ 5 * 4 ^ K
  | 0, h => by omega
  | 1, _ => by norm_num
  | k + 2, _ => by
    have ih : 4 * ((k + 1) * (k + 2)) ≤ 5 * 4 ^ (k + 1) :=
      four_mul_quad_le_five_mul_four_pow (k + 1) (by omega)
    have hpow : k + 1 ≤ 4 ^ (k + 1) :=
      (k + 1).lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by norm_num) _)
    have h4 : 4 ≤ 4 ^ (k + 1) := by
      rw [pow_succ]
      have := Nat.one_le_pow k 4 (by norm_num)
      omega
    calc 4 * ((k + 2) * (k + 3))
        = 4 * ((k + 1) * (k + 2)) + 8 * (k + 1) + 8 := by ring
      _ ≤ 5 * 4 ^ (k + 1) + 15 * 4 ^ (k + 1) := by omega
      _ = 5 * 4 ^ (k + 2) := by rw [pow_succ]; ring

private lemma norm_weightProd_blockPair_ge {𝕜 : Type*} [RCLike 𝕜] {r₁ r₂ : ℕ}
    (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 5) (n : ℕ) :
    (2 : ℝ) ^ (n / 2) ≤ ‖weightProd (blockPairWeight 𝕜 r₁ r₂) n‖ := by
  let w := blockPairWeight 𝕜 r₁ r₂
  let pen : ℕ → ℝ := fun i ↦
    if i < n ∧ 1 ≤ Nat.log 4 (i / 5) ∧ 4 ^ Nat.log 4 (i / 5) = i / 5 ∧
        (i % 5 = r₁ ∨ i % 5 = r₂) then
      (1 / 2 : ℝ) ^ (Nat.log 4 (i / 5) + 1)
    else 1
  have hpen_pos : ∀ i, 0 < pen i := fun i ↦ by dsimp [pen]; split_ifs <;> positivity
  have hpen_le_one : ∀ i, pen i ≤ 1 := fun i ↦ by
    dsimp [pen]
    split_ifs
    · exact pow_le_one₀ (by norm_num) (by norm_num)
    · exact le_rfl
  have hterm_ge : ∀ i ∈ Finset.range n, 2 * pen i ≤ ‖w i‖ := fun i hi ↦ by
    have hi_lt : i < n := Finset.mem_range.mp hi
    dsimp only [w, blockPairWeight, pen]
    by_cases hcond : 1 ≤ Nat.log 4 (i / 5) ∧ 4 ^ Nat.log 4 (i / 5) = i / 5 ∧
        (i % 5 = r₁ ∨ i % 5 = r₂)
    · simp only [hi_lt, hcond, and_self, ↓reduceIte, norm_inv, RCLike.norm_natCast]
      let k := Nat.log 4 (i / 5)
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := mod_cast k.lt_two_pow_self.le
      rw [one_div_pow, pow_succ', mul_div_assoc', mul_one,
        div_le_iff₀ (mul_pos zero_lt_two (pow_pos zero_lt_two k))]
      calc (2 : ℝ) = (k : ℝ)⁻¹ * (2 * (k : ℝ)) := by field_simp [hk_pos.ne']
        _ ≤ (k : ℝ)⁻¹ * (2 * (2 : ℝ) ^ k) := by gcongr
    · simp [hcond]
  have hprod1 : (2 : ℝ) ^ n * (∏ i ∈ Finset.range n, pen i) ≤ ‖weightProd w n‖ := by
    have h2n : (2 : ℝ) ^ n = ∏ _i ∈ Finset.range n, (2 : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [norm_weightProd, h2n, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ ↦ by have := hpen_pos i; positivity) hterm_ge
  let K : ℕ := Nat.log 4 (n / 5)
  let f₁ : ℕ ↪ ℕ := ⟨fun k ↦ 5 * 4 ^ k + r₁, fun a b hab ↦ by
    dsimp at hab
    have h4 : (4 : ℕ) ^ a = 4 ^ b := by omega
    exact Nat.pow_right_injective (by norm_num) h4⟩
  let f₂ : ℕ ↪ ℕ := ⟨fun k ↦ 5 * 4 ^ k + r₂, fun a b hab ↦ by
    dsimp at hab
    have h4 : (4 : ℕ) ^ a = 4 ^ b := by omega
    exact Nat.pow_right_injective (by norm_num) h4⟩
  let S₁ : Finset ℕ := (Finset.Icc 1 K).map f₁
  let S₂ : Finset ℕ := (Finset.Icc 1 K).map f₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_map.mp hi₁
    obtain ⟨k₂, _, heq⟩ := Finset.mem_map.mp hi₂
    change 5 * 4 ^ k₂ + r₂ = 5 * 4 ^ k₁ + r₁ at heq
    omega
  have hsub : {i ∈ Finset.range n | pen i ≠ 1} ⊆ S₁ ∪ S₂ := fun i hi ↦ by
    obtain ⟨hi_mem, hne⟩ := Finset.mem_filter.mp hi
    have hi_lt : i < n := Finset.mem_range.mp hi_mem
    dsimp only [pen] at hne
    split_ifs at hne with hcond
    · obtain ⟨_, hk1, hpow, hrem⟩ := hcond
      let k := Nat.log 4 (i / 5)
      have hk_le : k ≤ K := Nat.log_mono_right (Nat.div_le_div_right hi_lt.le)
      have hk_mem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk1, hk_le⟩
      have hi_decomp : i = 5 * 4 ^ k + i % 5 := by
        have := (Nat.div_add_mod i 5).symm
        rwa [← hpow] at this
      rcases hrem with hr1 | hr2
      · refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨k, hk_mem, ?_⟩)
        change 5 * 4 ^ k + r₁ = i; omega
      · refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨k, hk_mem, ?_⟩)
        change 5 * 4 ^ k + r₂ = i; omega
    · exact absurd rfl hne
  have hpen_ge_S : (∏ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ (k + 1)) ^ 2 ≤
      ∏ i ∈ Finset.range n, pen i := by
    let T : Finset ℕ := {i ∈ Finset.range n | pen i ≠ 1}
    have hle_S : ∏ i ∈ S₁ ∪ S₂, pen i ≤ ∏ i ∈ T, pen i := by
      rw [← Finset.union_sdiff_of_subset hsub,
        Finset.prod_union Finset.disjoint_sdiff]
      have hsdiff_le : ∏ i ∈ (S₁ ∪ S₂) \ T, pen i ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ ↦ (hpen_pos i).le) (fun i _ ↦ hpen_le_one i)
      have hT_nn : 0 ≤ ∏ i ∈ T, pen i :=
        Finset.prod_nonneg fun i _ ↦ (hpen_pos i).le
      nlinarith
    have hT_eq : ∏ i ∈ T, pen i = ∏ i ∈ Finset.range n, pen i :=
      Finset.prod_filter_ne_one (s := Finset.range n) (f := pen)
    rw [← hT_eq]
    refine le_trans ?_ hle_S
    rw [Finset.prod_union hdisj, sq, Finset.prod_map, Finset.prod_map]
    have hpt₁ : ∀ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ (k + 1) ≤ pen (f₁ k) := fun k _ ↦ by
      change (1 / 2 : ℝ) ^ (k + 1) ≤ pen (5 * 4 ^ k + r₁)
      dsimp only [pen]
      split_ifs with hc
      · have hdiv : (5 * 4 ^ k + r₁) / 5 = 4 ^ k := by omega
        rw [hdiv, Nat.log_pow (by norm_num : 1 < 4) k]
      · exact pow_le_one₀ (by norm_num) (by norm_num)
    have hpt₂ : ∀ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ (k + 1) ≤ pen (f₂ k) := fun k _ ↦ by
      change (1 / 2 : ℝ) ^ (k + 1) ≤ pen (5 * 4 ^ k + r₂)
      dsimp only [pen]
      split_ifs with hc
      · have hdiv : (5 * 4 ^ k + r₂) / 5 = 4 ^ k := by omega
        rw [hdiv, Nat.log_pow (by norm_num : 1 < 4) k]
      · exact pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hpt₁)
      (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hpt₂) (by positivity) (by positivity)
  have hexp_le : 2 * (∑ k ∈ Finset.Icc 1 K, (k + 1)) ≤ n / 2 := by
    have hsum_le : ∑ k ∈ Finset.Icc 1 K, (k + 1) ≤ K * (K + 1) := by
      calc ∑ k ∈ Finset.Icc 1 K, (k + 1)
          ≤ ∑ _k ∈ Finset.Icc 1 K, (K + 1) := Finset.sum_le_sum fun k hk ↦
            Nat.add_le_add_right (Finset.mem_Icc.mp hk).2 1
        _ = K * (K + 1) := by simp
    rcases eq_or_ne K 0 with hK0 | hKne
    · simp [hK0]
    · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hKne
      have hn5_ne : n / 5 ≠ 0 := fun h0 ↦ by simp [K, h0] at hKne
      have hpow_le : 4 ^ K ≤ n / 5 := Nat.pow_log_le_self 4 hn5_ne
      have hquad := four_mul_quad_le_five_mul_four_pow K hK1
      omega
  have hpen_pow : (1 / 2 : ℝ) ^ (n / 2) ≤ (∏ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, Nat.mul_comm _ 2]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le
  calc (2 : ℝ) ^ (n / 2)
      ≤ (2 : ℝ) ^ (n - n / 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n / 2) := by
        calc (2 : ℝ) ^ (n - n / 2)
            = (2 : ℝ) ^ (n - n / 2) * ((2 : ℝ) * (1 / 2 : ℝ)) ^ (n / 2) := by norm_num
          _ = (2 : ℝ) ^ (n - n / 2) * ((2 : ℝ) ^ (n / 2) * (1 / 2 : ℝ) ^ (n / 2)) := by
              rw [mul_pow]
          _ = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n / 2) := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.div_le_self n 2)]
    _ ≤ (2 : ℝ) ^ n * ∏ i ∈ Finset.range n, pen i :=
        mul_le_mul_of_nonneg_left (hpen_pow.trans hpen_ge_S) (by positivity)
    _ ≤ ‖weightProd w n‖ := hprod1

private lemma summable_inv_weightProd_blockPair {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {r₁ r₂ : ℕ} (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 5) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd (blockPairWeight 𝕜 r₁ r₂) n‖ ^ p.toReal) := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  let q : ℝ := ((2 : ℝ) ^ p.toReal)⁻¹
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hp)
  have hgeom : Summable (fun m : ℕ ↦ q ^ m) := summable_geometric_of_lt_one hq_nn hq_lt
  have hdiv2_sum : Summable (fun n : ℕ ↦ q ^ (n / 2)) := by
    refine summable_of_sum_range_le (fun _ ↦ pow_nonneg hq_nn _)
      (c := 2 * ∑' m : ℕ, q ^ m) fun N ↦ ?_
    let emb : ℕ ↪ ℕ × ℕ := ⟨fun n ↦ (n / 2, n % 2), fun a b hab ↦ by
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      dsimp at h1 h2; omega⟩
    have hsub : (Finset.range N).map emb ⊆ Finset.range N ×ˢ Finset.range 2 := fun x hx ↦ by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hx
      have hn_lt : n < N := Finset.mem_range.mp hn
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by change n / 2 < N; omega),
         Finset.mem_range.mpr (by change n % 2 < 2; omega)⟩
    calc ∑ n ∈ Finset.range N, q ^ (n / 2)
        = ∑ x ∈ (Finset.range N).map emb, q ^ x.1 :=
          (Finset.sum_map (Finset.range N) emb (fun x ↦ q ^ x.1)).symm
      _ ≤ ∑ x ∈ Finset.range N ×ˢ Finset.range 2, q ^ x.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hq_nn _
      _ = 2 * ∑ m ∈ Finset.range N, q ^ m := by
          rw [Finset.sum_product]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
          norm_num
      _ ≤ 2 * ∑' m : ℕ, q ^ m :=
          mul_le_mul_of_nonneg_left
            (hgeom.sum_le_tsum (Finset.range N) fun _ _ ↦ pow_nonneg hq_nn _) zero_le_two
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdiv2_sum
  have hlb := norm_weightProd_blockPair_ge (𝕜 := 𝕜) hr₁₂ hr₂ n
  have hpow_pos : 0 < ((2 : ℝ) ^ (n / 2)) ^ p.toReal := by positivity
  have hle : 1 / ‖weightProd (blockPairWeight 𝕜 r₁ r₂) n‖ ^ p.toReal ≤
      1 / ((2 : ℝ) ^ (n / 2)) ^ p.toReal :=
    one_div_le_one_div_of_le hpow_pos (Real.rpow_le_rpow (by positivity) hlb hp.le)
  refine hle.trans_eq ?_
  dsimp only [q]
  rw [← Real.rpow_natCast 2 (n / 2), ← Real.rpow_mul zero_le_two, mul_comm ((n / 2 : ℕ) : ℝ),
    Real.rpow_mul (by positivity), Real.rpow_natCast, one_div, inv_pow]

/-- Summability of $n \mapsto \|u_1 \cdots u_n\|^{-p}$ for `exampleNonU 𝕜` ($1 \le p < \infty$). -/
theorem summable_inv_weightProd_exampleNonU {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd (exampleNonU 𝕜) n‖ ^ p.toReal) :=
  summable_inv_weightProd_blockPair hp_top (by omega) (by omega)

/-- Summability of $n \mapsto \|v_1 \cdots v_n\|^{-p}$ for `exampleNonV 𝕜` ($1 \le p < \infty$). -/
theorem summable_inv_weightProd_exampleNonV {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd (exampleNonV 𝕜) n‖ ^ p.toReal) :=
  summable_inv_weightProd_blockPair hp_top (by omega) (by omega)

/-- Exact equality of prefix products at multiples of $5$:
$u_1 \cdots u_{5 m} = v_1 \cdots v_{5 m}$ for every $m \in \mathbb{N}$. -/
theorem weightProd_exampleNon_five_mul {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) :
    weightProd (exampleNonU 𝕜) (5 * m) = weightProd (exampleNonV 𝕜) (5 * m) := by
  induction m with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, weightProd_add _ (5 * q) 5, weightProd_add _ (5 * q) 5, ih]
    congr 1
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      exampleNonU_eq_blockPair, exampleNonV_eq_blockPair]
    rw [blockPairWeight_five_add (by omega), blockPairWeight_five_add (by omega),
      blockPairWeight_five_add (by omega), blockPairWeight_five_add (by omega),
      blockPairWeight_five_add (by omega), blockPairWeight_five_add (by omega),
      blockPairWeight_five_add (by omega), blockPairWeight_five_add (by omega),
      blockPairWeight_five_add (by omega), blockPairWeight_five_add (by omega)]
    by_cases hq : 1 ≤ Nat.log 4 q ∧ 4 ^ Nat.log 4 q = q
    · obtain ⟨h1, h2⟩ := hq
      simp only [h1, h2, true_and]; norm_num; ring
    · have hnot : ∀ P : Prop, ¬ (1 ≤ Nat.log 4 q ∧ 4 ^ Nat.log 4 q = q ∧ P) :=
        fun _ ⟨h1, h2, _⟩ ↦ hq ⟨h1, h2⟩
      simp only [hnot, ↓reduceIte]

/-- On $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$), `exampleNonU 𝕜` and `exampleNonV 𝕜`
share a non-zero periodic point of period $5$. -/
theorem exists_periodicPoint_five_exampleNon {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    ∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
      ((weightedShiftCLM (p := p) (exampleNonU 𝕜) (isWeightSeq_exampleNonU 𝕜)) ^ 5) x = x ∧
      ((weightedShiftCLM (p := p) (exampleNonV 𝕜) (isWeightSeq_exampleNonV 𝕜)) ^ 5) x = x :=
  exists_common_periodicPoint_same_period_of_weightProd_eq_const_mul hp_top
    (isWeightSeq_exampleNonU 𝕜) (isWeightSeq_exampleNonV 𝕜)
    (.inl (summable_inv_weightProd_exampleNonU hp_top))
    (by omega : 0 < 5) one_ne_zero
    fun m ↦ by simp [weightProd_exampleNon_five_mul]

/-- The weighted shifts associated with `exampleNonU 𝕜` and `exampleNonV 𝕜` on $\ell_p(\mathbb{N},
\mathbb{K})$ ($1 \le p < \infty$) are not orthogonal (`non`). -/
theorem not_areOrthogonalOps_exampleNon {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    ¬ AreOrthogonalOps
      (⇑(weightedShiftCLM (p := p) (exampleNonU 𝕜) (isWeightSeq_exampleNonU 𝕜)))
      (⇑(weightedShiftCLM (p := p) (exampleNonV 𝕜) (isWeightSeq_exampleNonV 𝕜))) := by
  obtain ⟨x, hx0, hpu, hpv⟩ := exists_periodicPoint_five_exampleNon (𝕜 := 𝕜) (p := p) hp_top
  exact not_areOrthogonalOps_clm_of_common_periodicPoint _ _
    ⟨x, hx0, ⟨5, by omega, hpu⟩, ⟨5, by omega, hpv⟩⟩

private lemma ratio_exampleNon_at_one {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) :
    weightProd (exampleNonU 𝕜) (5 * exampleNonR k + 1) /
        weightProd (exampleNonV 𝕜) (5 * exampleNonR k + 1) =
      (2 * (k : 𝕜))⁻¹ := by
  have hlog : Nat.log 4 (4 ^ k) = k := Nat.log_pow (by norm_num : 1 < 4) k
  have hv0 : exampleNonV 𝕜 (5 * exampleNonR k) = 2 := by
    rw [exampleNonV_eq_blockPair]
    simpa [exampleNonR_def, hlog, hk] using
      blockPairWeight_five_add (𝕜 := 𝕜) (r₁ := 1) (r₂ := 2) (q := 4 ^ k) (i := 0) (by omega)
  rw [weightProd_succ, weightProd_succ, weightProd_exampleNon_five_mul,
    (exampleNonU_at_special (𝕜 := 𝕜) hk).1, hv0]
  have hp_ne := (isWeightSeq_exampleNonV 𝕜).weightProd_ne_zero (5 * exampleNonR k)
  have hk_ne : (k : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hp_ne, hk_ne]

private lemma ratio_exampleNon_at_three {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) :
    weightProd (exampleNonU 𝕜) (5 * exampleNonR k + 3) /
        weightProd (exampleNonV 𝕜) (5 * exampleNonR k + 3) =
      2 * (k : 𝕜) := by
  have hlog : Nat.log 4 (4 ^ k) = k := Nat.log_pow (by norm_num : 1 < 4) k
  have hu1 : exampleNonU 𝕜 (5 * exampleNonR k + 1) = 2 := by
    rw [exampleNonU_eq_blockPair]
    simpa [exampleNonR_def, hlog, hk] using
      blockPairWeight_five_add (𝕜 := 𝕜) (r₁ := 0) (r₂ := 3) (q := 4 ^ k) (i := 1) (by omega)
  have hu2 : exampleNonU 𝕜 (5 * exampleNonR k + 2) = 2 := by
    rw [exampleNonU_eq_blockPair]
    simpa [exampleNonR_def, hlog, hk] using
      blockPairWeight_five_add (𝕜 := 𝕜) (r₁ := 0) (r₂ := 3) (q := 4 ^ k) (i := 2) (by omega)
  have hv0 : exampleNonV 𝕜 (5 * exampleNonR k) = 2 := by
    rw [exampleNonV_eq_blockPair]
    simpa [exampleNonR_def, hlog, hk] using
      blockPairWeight_five_add (𝕜 := 𝕜) (r₁ := 1) (r₂ := 2) (q := 4 ^ k) (i := 0) (by omega)
  rw [show 5 * exampleNonR k + 3 = (5 * exampleNonR k) + 3 by rfl,
    weightProd_add _ (5 * exampleNonR k) 3, weightProd_add _ (5 * exampleNonR k) 3,
    weightProd_exampleNon_five_mul]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.add_zero]
  rw [(exampleNonU_at_special (𝕜 := 𝕜) hk).1, hu1, hu2, hv0,
    (exampleNonV_at_special (𝕜 := 𝕜) hk).1, (exampleNonV_at_special (𝕜 := 𝕜) hk).2]
  have hp_ne := (isWeightSeq_exampleNonV 𝕜).weightProd_ne_zero (5 * exampleNonR k)
  have hk_ne : (k : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hp_ne, hk_ne]

/-- For `exampleNonU 𝕜` and `exampleNonV 𝕜`,
$\liminf_{n \to \infty} \|u_1 \cdots u_n / (v_1 \cdots v_n)\|_{\mathrm{e}} = 0$ (`non`). -/
theorem liminf_weightProd_div_exampleNon (𝕜 : Type*) [RCLike 𝕜] :
    Filter.liminf (fun n : ℕ ↦ ‖weightProd (exampleNonU 𝕜) n / weightProd (exampleNonV 𝕜) n‖ₑ)
      Filter.atTop = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_lt_liminf hlt (Filter.isBoundedUnder_of ⟨0, fun _ ↦ bot_le⟩))
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | hfin
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hfin, (ENNReal.ofReal_toReal hfin).le⟩
  let k : ℕ := max (N + 1) (⌈ε₀⁻¹⌉₊ + 1)
  have hk1 : 1 ≤ k := by omega
  let n : ℕ := 5 * exampleNonR k + 1
  have hn_ge : N ≤ n := by
    have hk_pow : k ≤ exampleNonR k := by
      rw [exampleNonR_def]
      exact k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by norm_num) k)
    omega
  have hval : ‖weightProd (exampleNonU 𝕜) n / weightProd (exampleNonV 𝕜) n‖ₑ < ε := by
    dsimp only [n]
    rw [ratio_exampleNon_at_one hk1, ← ofReal_norm, norm_inv, norm_mul, RCLike.norm_ofNat,
      RCLike.norm_natCast]
    have hlt_real : (2 * (k : ℝ))⁻¹ < ε₀ := by
      have hk_gt : ε₀⁻¹ < (k : ℝ) :=
        (Nat.le_ceil ε₀⁻¹).trans_lt (by exact_mod_cast (by omega : ⌈ε₀⁻¹⌉₊ < k))
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega : 0 < k)
      have h2k_gt : ε₀⁻¹ < 2 * (k : ℝ) := by linarith
      exact (inv_lt_comm₀ hε₀_pos (by positivity)).mp h2k_gt
    exact ((ENNReal.ofReal_lt_ofReal_iff hε₀_pos).mpr hlt_real).trans_le hε₀_le
  exact not_le_of_gt hval (hN n hn_ge).le

/-- For `exampleNonU 𝕜` and `exampleNonV 𝕜`,
$\limsup_{n \to \infty} \|u_1 \cdots u_n / (v_1 \cdots v_n)\|_{\mathrm{e}} = \infty$ (`non`). -/
theorem limsup_weightProd_div_exampleNon (𝕜 : Type*) [RCLike 𝕜] :
    Filter.limsup (fun n : ℕ ↦ ‖weightProd (exampleNonU 𝕜) n / weightProd (exampleNonV 𝕜) n‖ₑ)
      Filter.atTop = ∞ := by
  rw [← top_le_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  by_contra hgt
  push Not at hgt
  have hlt_c1 :
      Filter.limsup (fun n : ℕ ↦ ‖weightProd (exampleNonU 𝕜) n / weightProd (exampleNonV 𝕜) n‖ₑ)
        Filter.atTop < c + 1 :=
    hgt.trans_lt (ENNReal.lt_add_right hc.ne one_ne_zero)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt hlt_c1 (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩))
  let k : ℕ := max (N + 1) (⌈(c + 1).toReal⌉₊ + 1)
  have hk1 : 1 ≤ k := by omega
  let n : ℕ := 5 * exampleNonR k + 3
  have hn_ge : N ≤ n := by
    have hk_pow : k ≤ exampleNonR k := by
      rw [exampleNonR_def]
      exact k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by norm_num) k)
    omega
  have hc1_ne : c + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hc.ne, ENNReal.one_ne_top⟩
  have hval : c + 1 < ‖weightProd (exampleNonU 𝕜) n / weightProd (exampleNonV 𝕜) n‖ₑ := by
    dsimp only [n]
    rw [ratio_exampleNon_at_three hk1, ← ofReal_norm, norm_mul, RCLike.norm_ofNat,
      RCLike.norm_natCast, ← ENNReal.ofReal_toReal hc1_ne]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hk_gt : (c + 1).toReal < (k : ℝ) :=
      (Nat.le_ceil (c + 1).toReal).trans_lt (by exact_mod_cast (by omega : ⌈(c + 1).toReal⌉₊ < k))
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega : 0 < k)
    linarith
  exact not_le_of_gt hval (hN n hn_ge).le

/-- The weighted shifts associated with `exampleNonU 𝕜` and `exampleNonV 𝕜` on $\ell_p(\mathbb{N},
\mathbb{K})$ ($1 \le p$) are not similar (`non`). -/
theorem not_areSimilarCLM_exampleNon {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ¬ AreSimilarCLM
      (weightedShiftCLM (p := p) (exampleNonU 𝕜) (isWeightSeq_exampleNonU 𝕜))
      (weightedShiftCLM (p := p) (exampleNonV 𝕜) (isWeightSeq_exampleNonV 𝕜)) :=
  (not_areSimilarCLM_weightedShift_iff_enorm (isWeightSeq_exampleNonU 𝕜)
    (isWeightSeq_exampleNonV 𝕜)).mpr (.inl (liminf_weightProd_div_exampleNon 𝕜))

end ExampleNon

/-! ### 5. Similarity of Bounded-Below Shifts Sharing a Periodic Point -/

section BoundedBelowPeriodic

/-- If two weight sequences $\pmb u$ and $\pmb v$ are bounded away from zero and the associated
weighted shifts $B_{\pmb u}$ and $B_{\pmb v}$ on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p <
\infty$) share a non-zero periodic point, then $B_{\pmb u}$ and $B_{\pmb v}$ are similar. -/
theorem areSimilarCLM_of_bddBelow_of_common_periodicPoint {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hu_lb : ∃ c_u : ℝ, 0 < c_u ∧ ∀ n, c_u ≤ ‖u n‖)
    (hv_lb : ∃ c_v : ℝ, 0 < c_v ∧ ∀ n, c_v ≤ ‖v n‖)
    (hper : ∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
      (∃ d₁ ≥ 1, ((weightedShiftCLM (p := p) u hu) ^ d₁) x = x) ∧
      (∃ d₂ ≥ 1, ((weightedShiftCLM (p := p) v hv) ^ d₂) x = x)) :
    AreSimilarCLM (weightedShiftCLM (p := p) u hu) (weightedShiftCLM (p := p) v hv) := by
  by_contra hnsim
  exact not_areOrthogonalOps_clm_of_common_periodicPoint _ _ hper
    (areOrthogonalOps_of_bddBelow_of_not_areSimilarCLM hp_top hu hv hu_lb hv_lb hnsim)

end BoundedBelowPeriodic

end Papers.arxiv_2312_13920
