module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, "Feldman-Katok pseudo-orbits
   and topological pressure", arXiv:2305.04057, https://arxiv.org/abs/2305.04057. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ThermodynamicFormalism.MetricPressure
public import Mathlib.Analysis.Subadditive

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Shared Analytic and Combinatorial Infrastructure for `arxiv-2305.04057`

Shared sequence-metric estimates on $X^{\mathbb{N}}$, compact metric finite ball partitions,
elementary binomial coefficient entropy bounds, and submultiplicative exponential growth rate
identities used across Sections 2.2, 2.3, and 3 of Fangzhou Cai, *Feldman-Katok pseudo-orbits
and topological pressure* (`arXiv:2305.04057`).

## Main declarations

- `Papers.arxiv_2305_04057.seqMetric`: the weighted product metric
  $\tilde{d}(\mathbf{x}, \mathbf{y}) = \sum_{i=0}^{\infty} 2^{-i} d(x_i, y_i)$ on $X^{\mathbb{N}}$.
- `Papers.arxiv_2305_04057.dist_apply_le_two_pow_mul_seqMetric`,
  `Papers.arxiv_2305_04057.seqMetric_le_of_prefix_le`,
  `Papers.arxiv_2305_04057.seqMetric_iterate_shift_lt_of_prefix`: coordinate and shift-Bowen
  distance bounds for $\tilde{d}$.
- `Papers.arxiv_2305_04057.exists_finite_ball_partition`: finite open-ball partitions of compact
  metric spaces.
- `Papers.arxiv_2305_04057.choose_le_geom_pow`,
  `Papers.arxiv_2305_04057.tendsto_choose_entropy_bound`: elementary binomial growth bounds.
- `Papers.arxiv_2305_04057.expGrowthSup_ofReal_le_log_div_of_submultiplicative`: Fekete upper
  growth rate bound for positive submultiplicative sequences.

## Source correspondence

Supports Sections 2.2, 2.3, and 3 of `main.tex` (`arXiv:2305.04057`).
-/

public section

open ENNReal EReal ExpGrowth Filter Finset Function Set Topology
open scoped Topology NNReal

namespace Papers.arxiv_2305_04057

section SequenceMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Summability of `i ↦ dist (x i) (y i) / 2 ^ i` whenever `dist (x i) (y i)` is uniformly
bounded. -/
lemma summable_dist_div_two_pow_of_bdd {x y : ℕ → X} {D : ℝ}
    (hxy : ∀ i : ℕ, dist (x i) (y i) ≤ D) :
    Summable fun i : ℕ ↦ dist (x i) (y i) / (2 : ℝ) ^ i := by
  have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) := by positivity
  refine Summable.of_nonneg_of_le
    (fun i ↦ div_nonneg dist_nonneg (pow_nonneg (by positivity) i))
    (fun i ↦ ?_)
    ((summable_geometric_two).mul_left D)
  rw [div_eq_mul_inv, ← inv_pow, ← one_div]
  exact mul_le_mul_of_nonneg_right (hxy i) (pow_nonneg hnonneg i)

/-- Uniform pairwise distance bound on a compact pseudometric space. -/
lemma exists_dist_le_of_compactSpace [CompactSpace X] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : X, dist x y ≤ D := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact ⟨0, le_rfl, fun x ↦ False.elim (IsEmpty.false x)⟩
  · obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
    refine ⟨max D 0, le_max_right D 0, fun x y ↦ ?_⟩
    exact (hD (Set.mem_univ x) (Set.mem_univ y)).trans (le_max_left D 0)

/-- Summability of `i ↦ dist (x i) (y i) / 2 ^ i` on any compact pseudometric space. -/
lemma summable_dist_div_two_pow [CompactSpace X] (x y : ℕ → X) :
    Summable fun i : ℕ ↦ dist (x i) (y i) / (2 : ℝ) ^ i := by
  obtain ⟨D, _, hD⟩ := exists_dist_le_of_compactSpace (X := X)
  exact summable_dist_div_two_pow_of_bdd fun i ↦ hD (x i) (y i)

/-- The weighted product metric $\tilde{d}(\mathbf{x}, \mathbf{y}) =
\sum_{i=0}^{\infty} \frac{d(x_i, y_i)}{2^i}$ on $X^{\mathbb{N}}$. -/
noncomputable def seqMetric (x y : ℕ → X) : ℝ :=
  ∑' i : ℕ, dist (x i) (y i) / (2 : ℝ) ^ i

/-- Definitional unfolding of `seqMetric`. -/
lemma seqMetric_def (x y : ℕ → X) :
    seqMetric x y = ∑' i : ℕ, dist (x i) (y i) / (2 : ℝ) ^ i := by
  unfold seqMetric; rfl

/-- Nonnegativity of `seqMetric`. -/
lemma seqMetric_nonneg (x y : ℕ → X) : 0 ≤ seqMetric x y := by
  rw [seqMetric_def]
  exact tsum_nonneg fun i ↦ div_nonneg dist_nonneg (pow_nonneg (by positivity) i)

/-- Zero self-distance for `seqMetric`. -/
@[simp]
lemma seqMetric_self (x : ℕ → X) : seqMetric x x = 0 := by
  simp [seqMetric_def]

/-- Symmetry of `seqMetric`. -/
lemma seqMetric_comm (x y : ℕ → X) : seqMetric x y = seqMetric y x := by
  simp only [seqMetric_def, dist_comm]

/-- Triangle inequality for `seqMetric` on a compact pseudometric space. -/
lemma seqMetric_triangle [CompactSpace X] (x y z : ℕ → X) :
    seqMetric x z ≤ seqMetric x y + seqMetric y z := by
  rw [seqMetric_def, seqMetric_def, seqMetric_def,
    ← (summable_dist_div_two_pow x y).tsum_add (summable_dist_div_two_pow y z)]
  refine (summable_dist_div_two_pow x z).tsum_le_tsum (fun i ↦ ?_)
    ((summable_dist_div_two_pow x y).add (summable_dist_div_two_pow y z))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (pow_nonneg (by positivity) i)

/-- Individual coordinate distance bound from `seqMetric`. -/
lemma dist_apply_le_two_pow_mul_seqMetric [CompactSpace X] (x y : ℕ → X) (i : ℕ) :
    dist (x i) (y i) ≤ (2 : ℝ) ^ i * seqMetric x y := by
  have hterm : dist (x i) (y i) / (2 : ℝ) ^ i ≤ seqMetric x y := by
    rw [seqMetric_def]
    exact (summable_dist_div_two_pow x y).le_tsum i fun j _ ↦
      div_nonneg dist_nonneg (pow_nonneg (by positivity) j)
  rw [div_le_iff₀ (pow_pos (by positivity) i)] at hterm
  linarith

/-- Prefix-plus-tail upper bound on `seqMetric`: if the first `n` coordinates have distance at most
`δ` (`1 ≤ n`) and all coordinates have distance at most `D`, then
`seqMetric x y ≤ 2 * δ + D / 2 ^ (n - 1)`. -/
lemma seqMetric_le_of_prefix_le {x y : ℕ → X} {n : ℕ} (hn : 1 ≤ n) {δ D : ℝ}
    (hδ : 0 ≤ δ)
    (hpref : ∀ i < n, dist (x i) (y i) ≤ δ)
    (hbdd : ∀ i : ℕ, dist (x i) (y i) ≤ D) :
    seqMetric x y ≤ 2 * δ + D / (2 : ℝ) ^ (n - 1) := by
  have hsum := summable_dist_div_two_pow_of_bdd hbdd
  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) := by positivity
  rw [seqMetric_def, ← hsum.sum_add_tsum_nat_add n]
  refine add_le_add ?_ ?_
  · calc ∑ i ∈ Finset.range n, dist (x i) (y i) / (2 : ℝ) ^ i
        ≤ ∑ i ∈ Finset.range n, δ * (1 / 2 : ℝ) ^ i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [div_eq_mul_inv, ← inv_pow, ← one_div]
          exact mul_le_mul_of_nonneg_right (hpref i (Finset.mem_range.mp hi))
            (pow_nonneg hhalf i)
      _ = δ * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := by rw [← Finset.mul_sum]
      _ ≤ δ * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hδ
      _ = 2 * δ := by ring
  · have htail_sum : Summable fun k : ℕ ↦ (D / (2 : ℝ) ^ (n - 1)) * (1 / 2 : ℝ) ^ (k + 1) :=
      ((summable_geometric_two).comp_injective (add_left_injective 1)).mul_left _
    have htail_val :
        (∑' k : ℕ, (D / (2 : ℝ) ^ (n - 1)) * (1 / 2 : ℝ) ^ (k + 1)) =
          D / (2 : ℝ) ^ (n - 1) := by
      rw [tsum_mul_left]
      have hgeom : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
        have hpow : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) =
            fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := funext fun k ↦ pow_succ _ k
        rw [hpow, tsum_mul_right, tsum_geometric_two]
        norm_num
      rw [hgeom, mul_one]
    rw [← htail_val]
    refine (hsum.comp_injective (add_left_injective n)).tsum_le_tsum (fun k ↦ ?_) htail_sum
    have hexp : (2 : ℝ) ^ (k + n) = (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (k + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hexp, div_mul_eq_div_div, div_eq_mul_inv, ← inv_pow, ← one_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hbdd (k + n)) (pow_nonneg (by positivity) (n - 1)))
      (pow_nonneg hhalf (k + 1))

/-- Shift-Bowen distance bound for `Dynamics.oneSidedShift` under `seqMetric`: if `x` and `y` agree
within `ε / 4` on the first `m + n` coordinates (`1 ≤ n`) and `2 * D < ε * 2 ^ (n - 1)`, then
`seqMetric (oneSidedShift^[r] x) (oneSidedShift^[r] y) < ε` for every `r < m`. -/
lemma seqMetric_iterate_shift_lt_of_prefix {x y : ℕ → X} {m n : ℕ} (hn : 1 ≤ n)
    {ε D : ℝ} (hε : 0 < ε)
    (hpref : ∀ i < m + n, dist (x i) (y i) ≤ ε / 4)
    (hbdd : ∀ i : ℕ, dist (x i) (y i) ≤ D)
    (htail : 2 * D < ε * (2 : ℝ) ^ (n - 1)) :
    ∀ r < m, seqMetric ((Dynamics.oneSidedShift)^[r] x)
      ((Dynamics.oneSidedShift)^[r] y) < ε := by
  intro r hr
  have h1 : seqMetric ((Dynamics.oneSidedShift)^[r] x)
      ((Dynamics.oneSidedShift)^[r] y) ≤ 2 * (ε / 4) + D / (2 : ℝ) ^ (n - 1) := by
    refine seqMetric_le_of_prefix_le hn (by linarith) (fun i hi ↦ ?_) (fun i ↦ ?_)
    · rw [Dynamics.oneSidedShift_iterate_apply, Dynamics.oneSidedShift_iterate_apply]
      exact hpref (i + r) (by omega)
    · rw [Dynamics.oneSidedShift_iterate_apply, Dynamics.oneSidedShift_iterate_apply]
      exact hbdd (i + r)
  have h2 : D / (2 : ℝ) ^ (n - 1) < ε / 2 := by
    rw [div_lt_iff₀ (pow_pos (by positivity) (n - 1))]
    linarith
  linarith

end SequenceMetric

section CompactPartition

/-- Every nonempty compact pseudometric space admits a finite partition into `l ≥ 1` cells each
contained in an open ball of radius `r > 0` around a chosen representative. -/
lemma exists_finite_ball_partition {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [Nonempty X] {r : ℝ} (hr : 0 < r) :
    ∃ (l : ℕ) (_ : 0 < l) (cell : X → Fin l) (rep : Fin l → X),
      ∀ x : X, dist x (rep (cell x)) < r := by
  classical
  obtain ⟨t, hcov⟩ := CompactSpace.elim_nhds_subcover (fun x : X ↦ Metric.ball x r)
    (fun x ↦ Metric.ball_mem_nhds x hr)
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hx₀ : x₀ ∈ ⋃ c ∈ t, Metric.ball c r := hcov ▸ Set.mem_univ x₀
    rcases Set.mem_iUnion₂.mp hx₀ with ⟨c, hc, _⟩
    exact ⟨c, hc⟩
  let e : Fin t.card ≃ t := t.equivFin.symm
  let rep : Fin t.card → X := fun j ↦ (e j).1
  have hmem_ex : ∀ x : X, ∃ j : Fin t.card, dist x (rep j) < r := by
    intro x
    have hx : x ∈ ⋃ c ∈ t, Metric.ball c r := hcov ▸ Set.mem_univ x
    rcases Set.mem_iUnion₂.mp hx with ⟨c, hc, hball⟩
    refine ⟨e.symm ⟨c, hc⟩, ?_⟩
    simpa [rep, Metric.mem_ball] using hball
  refine ⟨t.card, Finset.card_pos.mpr ht_ne,
    fun x ↦ (hmem_ex x).choose, rep, fun x ↦ (hmem_ex x).choose_spec⟩

end CompactPartition

section CombinatoricsAndGrowth

/-- Elementary binomial coefficient upper bound: for `0 < c < 1` and `r ≤ c * N`,
`(Nat.choose N r : ℝ) ≤ ((1 + Real.sqrt c) / (Real.sqrt c) ^ c) ^ (N : ℝ)`. -/
lemma choose_le_geom_pow {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {N r : ℕ}
    (hr : (r : ℝ) ≤ c * (N : ℝ)) :
    (Nat.choose N r : ℝ) ≤ ((1 + Real.sqrt c) / (Real.sqrt c) ^ c) ^ (N : ℝ) := by
  let x : ℝ := Real.sqrt c
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hc0
  have hx_lt_one : x < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact hc1)
  have hbinom : (Nat.choose N r : ℝ) * x ^ (r : ℝ) ≤ (1 + x) ^ (N : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    have hsum : (Nat.choose N r : ℝ) * x ^ r ≤
        ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * x ^ k := by
      by_cases hrN : r ≤ N
      · exact Finset.single_le_sum (f := fun k ↦ (Nat.choose N k : ℝ) * x ^ k)
          (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx_pos.le k))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hrN))
      · rw [Nat.choose_eq_zero_of_lt (Nat.not_le.mp hrN)]
        simp only [Nat.cast_zero, zero_mul]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx_pos.le k)
    have hpow : (1 + x) ^ N = ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * x ^ k := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    linarith
  have hxr_ge : (x ^ c) ^ (N : ℝ) ≤ x ^ (r : ℝ) := by
    rw [← Real.rpow_mul hx_pos.le]
    exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx_lt_one.le hr
  have hxc_pos : 0 < (x ^ c) ^ (N : ℝ) := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx_pos c) _
  have h1 : (Nat.choose N r : ℝ) * (x ^ c) ^ (N : ℝ) ≤ (1 + x) ^ (N : ℝ) :=
    (mul_le_mul_of_nonneg_left hxr_ge (Nat.cast_nonneg _)).trans hbinom
  rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hx_pos.le c), le_div_iff₀ hxc_pos]
  exact h1

/-- Vanishing of the binomial entropy upper bound `(1 / N) log ((1 + √c)^N / (√c)^{cN})` as
`c → 0⁺`. -/
lemma tendsto_choose_entropy_bound :
    Tendsto (fun c : ℝ ↦ Real.log (1 + Real.sqrt c) - (c / 2) * Real.log c)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun c : ℝ ↦ Real.log (1 + Real.sqrt c)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun c : ℝ ↦ Real.log (1 + Real.sqrt c)) 0 :=
      (Real.continuousAt_log (by norm_num)).comp
        (continuous_const.add Real.continuous_sqrt).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun c : ℝ ↦ (c / 2) * Real.log c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul : Tendsto (fun c : ℝ ↦ c * Real.log c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    have heq : (fun c : ℝ ↦ (c / 2) * Real.log c) =
        fun c : ℝ ↦ (1 / 2 : ℝ) * (c * Real.log c) := funext fun c ↦ by ring
    rw [heq]
    simpa using hmul.const_mul (1 / 2 : ℝ)
  simpa using h1.sub h2

/-- Fekete upper growth bound: if `a : ℕ → ℝ` is positive and submultiplicative, then for every
`m ≥ 1`, `expGrowthSup (fun n ↦ ENNReal.ofReal (a n)) ≤ ((Real.log (a m) / m : ℝ) : EReal)`. -/
lemma expGrowthSup_ofReal_le_log_div_of_submultiplicative {a : ℕ → ℝ}
    (ha_pos : ∀ n : ℕ, 0 < a n) (ha_sub : Submultiplicative a) {m : ℕ} (hm : 1 ≤ m) :
    expGrowthSup (fun n : ℕ ↦ ENNReal.ofReal (a n)) ≤
      ((Real.log (a m) / (m : ℝ) : ℝ) : EReal) := by
  have hlim_tendsto := ha_sub.tendsto_lim fun n ↦ (ha_pos n).le
  have hlim_le : ha_sub.lim ≤ a m ^ (m : ℝ)⁻¹ :=
    ha_sub.lim_le_rpow (fun n ↦ (ha_pos n).le) (by omega)
  have hr_le : ha_sub.lim ≤ Real.exp (Real.log (a m) / (m : ℝ)) := by
    calc ha_sub.lim ≤ a m ^ (m : ℝ)⁻¹ := hlim_le
      _ = Real.exp (Real.log (a m) * (m : ℝ)⁻¹) := Real.rpow_def_of_pos (ha_pos m) _
      _ = Real.exp (Real.log (a m) / (m : ℝ)) := by rw [div_eq_mul_inv]
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hnot
  have hexp_gt : ha_sub.lim < Real.exp r :=
    hr_le.trans_lt (Real.exp_lt_exp.mpr (EReal.coe_lt_coe_iff.mp hr_gt))
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (a n) ≤ EReal.exp ((r : EReal) * (n : EReal)) := by
    refine ((hlim_tendsto.eventually (gt_mem_nhds hexp_gt)).and
      (eventually_gt_atTop 0)).mono fun n ⟨hn_lt, hn_pos⟩ ↦ ?_
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hreal : a n ≤ Real.exp (r * (n : ℝ)) := by
      calc a n = (a n ^ (n : ℝ)⁻¹) ^ (n : ℝ) := by
            rw [← Real.rpow_mul (ha_pos n).le, inv_mul_cancel₀ hn', Real.rpow_one]
        _ ≤ (Real.exp r) ^ (n : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg (ha_pos n).le _)
            hn_lt.le (Nat.cast_nonneg n)
        _ = Real.exp (r * (n : ℝ)) := by rw [← Real.exp_mul]
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
    exact ENNReal.ofReal_le_ofReal hreal
  exact not_le_of_gt hr_lt (Eventually.expGrowthSup_le hev)

end CombinatoricsAndGrowth

end Papers.arxiv_2305_04057
