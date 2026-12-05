module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Coloured and Dependent Planar Matchings of Random Bipartite Graphs",
arXiv:2301.04798 (v1), https://arxiv.org/abs/2301.04798. Original paper copyright (c) 2023
Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2301_04798.PlanarMatching

import PaperLib.Probability.Combinatorics.Birthday.Approx
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein

/-!
# Concentration and Mean Bounds for Maximum Rainbow Planar Matchings

Probabilistic analysis of the maximum rainbow planar matching size $R_n$ in a uniformly randomly
$r$-edge-colored complete bipartite graph $K_{n,n}$, corresponding to Section 2 of Ghurumuruhan
Ganesan, *Coloured and Dependent Planar Matchings of Random Bipartite Graphs*
(`arXiv:2301.04798v1`).

Each edge $f$ of $K_{n,n}$ (`completeBipartiteGraph (Fin n) (Fin n)`) receives an independent
uniform color $X_f \in \mathrm{Fin}\,r$. We establish:
- the product uniform edge-coloring measure `uniformEdgeColoringMeasure` and its
  identification with `uniformOn Set.univ`, singleton/event counting formulas, and
  uniformity of restriction to any injected subset of edges;
- exact descending-factorial and product formulas for the probability that a fixed planar matching
  is rainbow, sharp and $\sqrt{e}$-prefactor Gaussian-type exponential upper bounds, the union bound
  over size-$t$ planar matchings, and the binary-entropy bound $\binom{n}{t} \le e^{n H(t / n)}$;
- the unconditional $(1, 0)$-self-bounding Efron--Stein variance inequality
  $\mathrm{Var}(R_n) \le \mathbb{E} R_n \le 2 \mathbb{E} R_n$ for all $n, r \in \mathbb{N}$;
- existence and uniqueness on $(0, \infty)$ of the critical binary-entropy root
  `criticalRainbowAlpha` ($\alpha_0 \in (1/2, 1)$ solving $2 H(\alpha_0) =
  \alpha_0 / 2$), exponential concentration and linear expectation bounds for all $\alpha >
  \alpha_0$ and large $n$, convergence in probability $R_n / r \to 1$ in the sublinear regime
  $r = o(n)$, a concrete non-vacuity witness at $\alpha = 1$, and a small-$n$ counterexample showing
  necessity of the asymptotic threshold $n \ge N_0$.

## Main declarations

* `instMeasurableSpaceEdgeLabeling`,
  `instMeasurableSingletonClassEdgeLabeling`: product measurable-space instances.
* `uniformEdgeColoringMeasure`,
  `uniformEdgeColoringMeasure_eq_uniformOn_univ`,
  `isProbabilityMeasure_uniformEdgeColoringMeasure`,
  `uniformEdgeColoringMeasure_real_apply`,
  `map_restrict_uniformEdgeColoringMeasure`: uniform $r$-edge-coloring law.
* `rainbowPlanarMatchingRV`,
  `variance_rainbowPlanarMatchingRV_le_integral`,
  `variance_rainbowPlanarMatchingRV_le_two_mul_integral`: $R_n$ and its
  unconditional Efron--Stein / self-bounding variance bounds.
* `uniformEdgeColoringMeasure_real_isRainbowPlanarMatching`,
  `uniformEdgeColoringMeasure_real_isRainbowPlanarMatching_eq_prod`,
  `uniformEdgeColoringMeasure_real_isRainbowPlanarMatching_le_exp_choose`,
  `uniformEdgeColoringMeasure_real_isRainbowPlanarMatching_le_sqrt_exp`,
  `uniformEdgeColoringMeasure_real_gt_le_sum`,
  `nat_choose_le_exp_mul_binEntropy`,
  `uniformEdgeColoringMeasure_real_gt_one_sub_mul_le`: single-matching rainbow
  probabilities, union bounds, and binary-entropy upper-tail estimates.
* `uniformEdgeColoringMeasure_real_le_mul_le_two_pow`,
  `tendsto_rainbowPlanarMatchingRV_div_colors_in_prob`: vertical-edge lower-tail
  union bound and convergence in probability $R_n / r \to 1$ when $r = o(n)$.
* `criticalRainbowAlpha`, `criticalRainbowAlpha_mem_Ioo`,
  `two_mul_binEntropy_criticalRainbowAlpha`,
  `two_mul_binEntropy_eq_div_two_iff`,
  `rainbowPlanarMatchingRV_concentration_and_mean_bounds`,
  `exists_threshold_rainbowPlanarMatchingRV_concentration`,
  `exists_threshold_rainbowPlanarMatchingRV_concentration_exact`,
  `exists_threshold_rainbowPlanarMatchingRV_concentration_floor`,
  `exists_witness_rainbowPlanarMatchingRV_concentration_at_one`,
  `not_unconditional_all_n_rainbowPlanarMatchingRV_upper`: critical threshold
  $\alpha_0$, asymptotic concentration and expectation bounds, concrete $\alpha = 1$ witness, and
  $n = 1$ counterexample without an asymptotic threshold.

## Source correspondence

* `icrtam_234_fin.tex`, Section 2:
  - Edge-coloring model and $R_n$ (lines 171--178): `uniformEdgeColoringMeasure`,
    `rainbowPlanarMatchingRV`.
  - Theorem 2.1 (`\label{thm_two}`, `\eqref{dev_est_2}`, lines 179--184, 200):
    `variance_rainbowPlanarMatchingRV_le_two_mul_integral`,
    `criticalRainbowAlpha`,
    `rainbowPlanarMatchingRV_concentration_and_mean_bounds`,
    `exists_threshold_rainbowPlanarMatchingRV_concentration`,
    `exists_threshold_rainbowPlanarMatchingRV_concentration_exact`,
    `exists_threshold_rainbowPlanarMatchingRV_concentration_floor`.
  - Sublinear remark $r = o(n) \implies R_n / r \to 1$ in probability (line 185):
    `tendsto_rainbowPlanarMatchingRV_div_colors_in_prob`.
  - Single-matching rainbow probability and union bounds (`\eqref{fn_c}`, `\eqref{fnc_ax}`,
    lines 202--223): `uniformEdgeColoringMeasure_real_isRainbowPlanarMatching`,
    `uniformEdgeColoringMeasure_real_isRainbowPlanarMatching_eq_prod`,
    `uniformEdgeColoringMeasure_real_isRainbowPlanarMatching_le_sqrt_exp`,
    `uniformEdgeColoringMeasure_real_gt_le_sum`,
    `nat_choose_le_exp_mul_binEntropy`,
    `uniformEdgeColoringMeasure_real_gt_one_sub_mul_le`,
    `uniformEdgeColoringMeasure_real_le_mul_le_two_pow`.

## Formalization notes

* In `arXiv:2301.04798v1`, Theorem 2.1 (`\label{thm_two}`, lines 179--182) omits an explicit
  large-$n$ threshold $n \ge N_0$ in `\eqref{dev_est_2}` (unlike Theorem 3.1(a), which writes
  `for all n ≥ C_0`), whereas its proof (lines 200 and 216--223) absorbs polynomial factors into
  $e^{-\delta n}$ and deduces $\beta_1 r \le \mathbb{E} R_n \le \beta_2 r$ for large $n$. At
  $n = 1$, $r = 1$ ($\alpha = 1 > \alpha_0$), $R_1 = 1 = r$ deterministically, so no $\beta_2 < 1$
  and $\beta_3 > 0$ satisfy `\eqref{dev_est_2}`
  (`not_unconditional_all_n_rainbowPlanarMatchingRV_upper`). Including
  $\exists N_0, \forall n \ge N_0$ gives the sharp statement in
  `rainbowPlanarMatchingRV_concentration_and_mean_bounds`, while
  $\mathrm{Var}(R_n) \le 2 \mathbb{E} R_n$ holds unconditionally for all $n, r$.
-/

public section

namespace Papers.arxiv_2301_04798

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal Topology

/-- Product measurable-space structure on `G.EdgeLabeling K = (G.edgeSet → K)`. -/
scoped instance instMeasurableSpaceEdgeLabeling {V K : Type*} {G : SimpleGraph V}
    [MeasurableSpace K] : MeasurableSpace (G.EdgeLabeling K) :=
  inferInstanceAs (MeasurableSpace (G.edgeSet → K))

/-- On a countable vertex set, `G.EdgeLabeling K` inherits measurable singletons from `K`. -/
scoped instance instMeasurableSingletonClassEdgeLabeling {V K : Type*} [Countable V]
    {G : SimpleGraph V} [MeasurableSpace K] [MeasurableSingletonClass K] :
    MeasurableSingletonClass (G.EdgeLabeling K) :=
  inferInstanceAs (MeasurableSingletonClass (G.edgeSet → K))

/-! ### 1. Uniform Random Edge-Coloring Law and `rainbowPlanarMatchingRV` -/

section UniformEdgeColoring

/-- Product measure on `(completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)` under which
each edge of $K_{n,n}$ is independently assigned a uniform random color in `Fin r`. -/
noncomputable def uniformEdgeColoringMeasure (n r : ℕ) :
    Measure ((completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :=
  Measure.pi fun _ ↦ uniformOn (Set.univ : Set (Fin r))

theorem uniformEdgeColoringMeasure_def (n r : ℕ) :
    uniformEdgeColoringMeasure n r =
      Measure.pi fun _ : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet ↦
        uniformOn (Set.univ : Set (Fin r)) := by rfl

/-- The independent edge-coloring product measure coincides with `uniformOn Set.univ` on the space
of all edge labelings of `completeBipartiteGraph (Fin n) (Fin n)` with `Fin r` colors. -/
theorem uniformEdgeColoringMeasure_eq_uniformOn_univ (n r : ℕ) :
    uniformEdgeColoringMeasure n r =
      uniformOn
        (Set.univ : Set ((completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r))) := by
  change Measure.pi (fun _ : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet ↦
      uniformOn (Set.univ : Set (Fin r))) =
    uniformOn (Set.univ : Set ((completeBipartiteGraph (Fin n) (Fin n)).edgeSet → Fin r))
  have hpi : (Set.univ : Set ((completeBipartiteGraph (Fin n) (Fin n)).edgeSet → Fin r)) =
      Set.univ.pi fun _ ↦ (Set.univ : Set (Fin r)) := by ext c; simp
  rw [hpi, uniformOn_pi]

/-- When `1 ≤ r`, `uniformEdgeColoringMeasure n r` is a probability measure. -/
theorem isProbabilityMeasure_uniformEdgeColoringMeasure (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    IsProbabilityMeasure (uniformEdgeColoringMeasure n r) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [uniformEdgeColoringMeasure_eq_uniformOn_univ]
  infer_instance

/-- For all `n, r : ℕ`, `uniformEdgeColoringMeasure n r` is a finite measure. -/
instance instIsFiniteMeasureUniformEdgeColoringMeasure (n r : ℕ) :
    IsFiniteMeasure (uniformEdgeColoringMeasure n r) := by
  rw [uniformEdgeColoringMeasure_eq_uniformOn_univ]
  infer_instance

private theorem card_edgeLabeling_completeBipartite_fin (n r : ℕ) :
    Fintype.card ((completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) =
      r ^ (n * n) := by
  change Fintype.card ((completeBipartiteGraph (Fin n) (Fin n)).edgeSet → Fin r) = r ^ (n * n)
  rw [Fintype.card_fun, Fintype.card_fin, card_edgeSet_completeBipartiteGraph, Fintype.card_fin]

/-- Under `uniformEdgeColoringMeasure n r` (`1 ≤ r`), the edge colors `(c ↦ c e)` are mutually
independent across all edges `e` of `K_{n,n}`. -/
theorem iIndepFun_eval_uniformEdgeColoringMeasure (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    iIndepFun (fun (e : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet)
      (c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) ↦ c e)
      (uniformEdgeColoringMeasure n r) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  change iIndepFun (fun (e : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet)
      (c : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet → Fin r) ↦ c e)
    (Measure.pi fun _ ↦ uniformOn (Set.univ : Set (Fin r)))
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Under `uniformEdgeColoringMeasure n r` (`1 ≤ r`), each single-edge color `c ↦ c e` has marginal
distribution `uniformOn (Set.univ : Set (Fin r))`. -/
theorem map_eval_uniformEdgeColoringMeasure (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (e : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet) :
    (uniformEdgeColoringMeasure n r).map (fun c ↦ c e) = uniformOn (Set.univ : Set (Fin r)) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  change (Measure.pi fun _ : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet ↦
      uniformOn (Set.univ : Set (Fin r))).map (fun c ↦ c e) = uniformOn (Set.univ : Set (Fin r))
  exact (measurePreserving_eval
    (fun _ : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet ↦
      uniformOn (Set.univ : Set (Fin r))) e).map_eq

/-- Every individual coloring `c` has measure `(r : ℝ≥0∞)⁻¹ ^ (n * n)`. -/
theorem uniformEdgeColoringMeasure_singleton {n r : ℕ}
    (c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :
    uniformEdgeColoringMeasure n r {c} = ((r : ℝ≥0∞)⁻¹) ^ (n * n) := by
  rw [uniformEdgeColoringMeasure_eq_uniformOn_univ, uniformOn_univ, Measure.count_singleton,
    card_edgeLabeling_completeBipartite_fin, Nat.cast_pow, one_div, ENNReal.inv_pow]

/-- Real-valued singleton mass `1 / (r : ℝ) ^ (n * n)` under `uniformEdgeColoringMeasure n r`. -/
theorem uniformEdgeColoringMeasure_real_singleton {n r : ℕ}
    (c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :
    (uniformEdgeColoringMeasure n r).real {c} = 1 / (r : ℝ) ^ (n * n) := by
  rw [measureReal_def, uniformEdgeColoringMeasure_singleton c, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div, inv_pow]

/-- For `1 ≤ r` and any event `E`, `(uniformEdgeColoringMeasure n r).real E` equals the normalized
count `Nat.card {c // c ∈ E} / r ^ (n * n)` with strictly positive denominator `r ^ (n * n)`. -/
theorem uniformEdgeColoringMeasure_real_apply {n r : ℕ} (hr : 1 ≤ r)
    (E : Set ((completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r))) :
    (uniformEdgeColoringMeasure n r).real E =
      (Nat.card {c // c ∈ E} : ℝ) / (r : ℝ) ^ (n * n) := by
  have hpow_ne : ((r : ℝ) ^ (n * n)) ≠ 0 := (pow_pos (Nat.cast_pos.mpr hr) (n * n)).ne'
  rw [eq_div_iff hpow_ne, uniformEdgeColoringMeasure_eq_uniformOn_univ, measureReal_def,
    TauCeti.Probability.uniformOn_toReal, Set.univ_inter]
  have huniv : Nat.card {c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r) //
      c ∈ (Set.univ : Set _)} = r ^ (n * n) := by
    rw [Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_fintype_card,
      card_edgeLabeling_completeBipartite_fin]
  rw [huniv, Nat.cast_pow, div_mul_cancel₀ _ hpow_ne]

/-- Restricting a uniform random edge-coloring (`1 ≤ r`) along any injection
`emb : ι ↪ (completeBipartiteGraph (Fin n) (Fin n)).edgeSet` from a finite index type `ι` yields
`uniformOn Set.univ` on `ι → Fin r`. -/
theorem map_restrict_uniformEdgeColoringMeasure {ι : Type*} [Finite ι] {n r : ℕ}
    (hr : 1 ≤ r) (emb : ι ↪ (completeBipartiteGraph (Fin n) (Fin n)).edgeSet) :
    (uniformEdgeColoringMeasure n r).map (fun c (i : ι) ↦ c (emb i)) =
      uniformOn (Set.univ : Set (ι → Fin r)) := by
  classical
  cases nonempty_fintype ι
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let μ₀ : Measure (Fin r) := uniformOn (Set.univ : Set (Fin r))
  have hpi : uniformOn (Set.univ : Set (ι → Fin r)) = Measure.pi fun _ : ι ↦ μ₀ := by
    have hu : (Set.univ : Set (ι → Fin r)) = Set.univ.pi fun _ : ι ↦ (Set.univ : Set (Fin r)) := by
      ext f; simp
    rw [hu, uniformOn_pi]
  rw [hpi]
  change (Measure.pi fun _ : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet ↦ μ₀).map
      (fun c (i : ι) ↦ c (emb i)) = Measure.pi fun _ : ι ↦ μ₀
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.univ_pi ht)]
  let s : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet → Set (Fin r) :=
    fun e ↦ if h : ∃ i : ι, emb i = e then t h.choose else Set.univ
  have hpre : (fun (c : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet → Fin r) (i : ι) ↦
      c (emb i)) ⁻¹' Set.univ.pi t = Set.univ.pi s := by
    ext c
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun hc e ↦ ?_, fun hc i ↦ ?_⟩
    · dsimp only [s]
      split_ifs with h
      · simpa [h.choose_spec] using hc h.choose
      · exact Set.mem_univ _
    · have he := hc (emb i)
      have hex : ∃ j : ι, emb j = emb i := ⟨i, rfl⟩
      dsimp only [s] at he
      rwa [dite_eq_left hex, emb.injective hex.choose_spec] at he
  rw [hpre, Measure.pi_pi,
    ← Finset.prod_subset (s₁ := Finset.univ.map emb) (s₂ := Finset.univ) (Finset.subset_univ _)]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hex : ∃ j : ι, emb j = emb i := ⟨i, rfl⟩
    dsimp only [s]
    rw [dite_eq_left hex, emb.injective hex.choose_spec]
  · intro e _ he
    have hnot : ¬ ∃ i : ι, emb i = e := by simpa using he
    dsimp only [s]
    rw [dite_eq_right hnot, measure_univ]

/-- The random variable $R_n$ measuring the maximum size of a rainbow planar matching of
`completeBipartiteGraph (Fin n) (Fin n)` under an `r`-edge-coloring `c`. -/
noncomputable def rainbowPlanarMatchingRV (n r : ℕ)
    (c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) : ℝ :=
  (maxRainbowPlanarMatchingSize c : ℝ)

theorem rainbowPlanarMatchingRV_def (n r : ℕ) :
    rainbowPlanarMatchingRV n r = fun c ↦ (maxRainbowPlanarMatchingSize c : ℝ) := by rfl

@[simp, grind =]
theorem rainbowPlanarMatchingRV_apply (n r : ℕ)
    (c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :
    rainbowPlanarMatchingRV n r c = (maxRainbowPlanarMatchingSize c : ℝ) := by rfl

/-- `rainbowPlanarMatchingRV n r` is measurable. -/
@[fun_prop]
theorem measurable_rainbowPlanarMatchingRV (n r : ℕ) :
    Measurable (rainbowPlanarMatchingRV n r) :=
  measurable_of_finite _

/-- `rainbowPlanarMatchingRV n r` is nonnegative everywhere. -/
theorem rainbowPlanarMatchingRV_nonneg {n r : ℕ}
    (c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :
    0 ≤ rainbowPlanarMatchingRV n r c := by
  rw [rainbowPlanarMatchingRV_apply]
  exact Nat.cast_nonneg _

/-- `rainbowPlanarMatchingRV n r` never exceeds the number of vertices `n` in each part. -/
theorem rainbowPlanarMatchingRV_le_nat {n r : ℕ}
    (c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :
    rainbowPlanarMatchingRV n r c ≤ (n : ℝ) := by
  rw [rainbowPlanarMatchingRV_apply]
  exact_mod_cast (maxRainbowPlanarMatchingSize_le_card_left c).trans_eq (Fintype.card_fin n)

/-- `rainbowPlanarMatchingRV n r` never exceeds the number of available colors `r`. -/
theorem rainbowPlanarMatchingRV_le_colors {n r : ℕ}
    (c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :
    rainbowPlanarMatchingRV n r c ≤ (r : ℝ) := by
  rw [rainbowPlanarMatchingRV_apply]
  exact_mod_cast (maxRainbowPlanarMatchingSize_le_card_colors c).trans_eq (Fintype.card_fin r)

/-- `rainbowPlanarMatchingRV n r` belongs to $L^p$ for every `p : ℝ≥0∞`. -/
theorem memLp_rainbowPlanarMatchingRV (n r : ℕ) (p : ℝ≥0∞) :
    MemLp (rainbowPlanarMatchingRV n r) p (uniformEdgeColoringMeasure n r) :=
  MemLp.of_bound (measurable_rainbowPlanarMatchingRV n r).aestronglyMeasurable (n : ℝ)
    (ae_of_all _ fun c ↦ by
      rw [Real.norm_of_nonneg (rainbowPlanarMatchingRV_nonneg c)]
      exact rainbowPlanarMatchingRV_le_nat c)

/-- `rainbowPlanarMatchingRV n r` is integrable under `uniformEdgeColoringMeasure n r`. -/
theorem integrable_rainbowPlanarMatchingRV (n r : ℕ) :
    Integrable (rainbowPlanarMatchingRV n r) (uniformEdgeColoringMeasure n r) :=
  (memLp_rainbowPlanarMatchingRV n r 1).integrable le_rfl

end UniformEdgeColoring

/-! ### 2. Single-Matching Rainbow Probabilities, Union Bounds, and Binary Entropy Bounds -/

section SingleMatchingAndUnionBounds

/-- Exact probability that a planar bipartite matching `W` of $K_{n,n}$ is rainbow under
`uniformEdgeColoringMeasure n r` (`1 ≤ r`):
`(r.descFactorial (matchingSize W)) / r ^ (matchingSize W)`. -/
theorem uniformEdgeColoringMeasure_real_isRainbowPlanarMatching {n r : ℕ} (hr : 1 ≤ r)
    {W : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph} (hW : (IsPlanarBipartiteMatching W)) :
    (uniformEdgeColoringMeasure n r).real {c | (IsRainbowPlanarMatching W) c} =
      (r.descFactorial (matchingSize W) : ℝ) / (r : ℝ) ^ (matchingSize W) := by
  classical
  cases nonempty_fintype W.edgeSet
  let emb : W.edgeSet ↪ (completeBipartiteGraph (Fin n) (Fin n)).edgeSet :=
    ⟨fun e ↦ ⟨e.1, W.edgeSet_subset e.2⟩, fun e₁ e₂ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hcard : Fintype.card W.edgeSet = (matchingSize W) := by
    rw [matchingSize_def, Nat.card_eq_fintype_card]
  have hset : {c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r) |
      (IsRainbowPlanarMatching W) c} =
      (fun c (e : W.edgeSet) ↦ c (emb e)) ⁻¹' {f : W.edgeSet → Fin r | Function.Injective f} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, isRainbowPlanarMatching_iff]
    refine ⟨fun ⟨_, hinj⟩ e₁ e₂ heq ↦ Subtype.ext (Subtype.mk.inj (hinj e₁.2 e₂.2 heq)),
      fun hinj ↦ ⟨hW, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩⟩
    have h12 : (⟨e₁.1, he₁⟩ : W.edgeSet) = ⟨e₂.1, he₂⟩ := hinj heq
    exact Subtype.ext (Subtype.mk.inj h12)
  have henn : uniformEdgeColoringMeasure n r {c | (IsRainbowPlanarMatching W) c} =
      (r.descFactorial (matchingSize W) : ℝ≥0∞) / (r : ℝ≥0∞) ^ (matchingSize W) := by
    rw [hset, ← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      map_restrict_uniformEdgeColoringMeasure hr emb,
      TauCeti.Probability.uniformOn_injective_apply_eq, Fintype.card_fin, hcard]
  rw [measureReal_def, henn, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]

/-- Product form of the exact probability that a planar matching `W` of size `t = (matchingSize W)`
is rainbow (`1 ≤ r`): `∏ i ∈ Finset.range (matchingSize W), ((r - i) / r)`. -/
theorem uniformEdgeColoringMeasure_real_isRainbowPlanarMatching_eq_prod {n r : ℕ} (hr : 1 ≤ r)
    {W : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph} (hW : (IsPlanarBipartiteMatching W)) :
    (uniformEdgeColoringMeasure n r).real {c | (IsRainbowPlanarMatching W) c} =
      ∏ i ∈ Finset.range (matchingSize W), (((r : ℝ) - (i : ℝ)) / (r : ℝ)) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [uniformEdgeColoringMeasure_real_isRainbowPlanarMatching hr hW,
    PaperLib.ProbabilityTheory.descFactorial_div_pow_eq_prod_one_sub (matchingSize W) hr]
  exact Finset.prod_congr rfl fun i _ ↦ by field_simp [hr0]

/-- Sharp exponential upper bound without prefactor: for `1 ≤ r` and any planar matching `W`,
`P(W is rainbow) ≤ exp (-((matchingSize W) * ((matchingSize W) - 1)) / (2 * r))`. -/
theorem uniformEdgeColoringMeasure_real_isRainbowPlanarMatching_le_exp_choose {n r : ℕ}
    (hr : 1 ≤ r) {W : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph}
    (hW : (IsPlanarBipartiteMatching W)) :
    (uniformEdgeColoringMeasure n r).real {c | (IsRainbowPlanarMatching W) c} ≤
      Real.exp (-(((matchingSize W) : ℝ) * (((matchingSize W) : ℝ) - 1)) / (2 * (r : ℝ))) := by
  rw [uniformEdgeColoringMeasure_real_isRainbowPlanarMatching hr hW]
  exact PaperLib.ProbabilityTheory.descFactorial_div_pow_le_exp (matchingSize W) hr

private theorem exp_half_eq_sqrt_exp_one : Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by
  symm
  rw [Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _), sq, ← Real.exp_add]
  norm_num

/-- Exponential upper bound with $\sqrt{e}$ prefactor: for `1 ≤ r` and any planar matching `W`,
`P(W is rainbow) ≤ √(exp 1) * exp (-(matchingSize W) ^ 2 / (2 * r))`. -/
theorem uniformEdgeColoringMeasure_real_isRainbowPlanarMatching_le_sqrt_exp {n r : ℕ}
    (hr : 1 ≤ r) {W : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph}
    (hW : (IsPlanarBipartiteMatching W)) :
    (uniformEdgeColoringMeasure n r).real {c | (IsRainbowPlanarMatching W) c} ≤
      Real.sqrt (Real.exp 1) * Real.exp (-(((matchingSize W) : ℝ) ^ 2) / (2 * (r : ℝ))) := by
  by_cases htr : (matchingSize W) ≤ r
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have ht_div : ((matchingSize W) : ℝ) / (2 * (r : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show ((matchingSize W) : ℝ) ≤ r from Nat.cast_le.mpr htr]
    calc
      (uniformEdgeColoringMeasure n r).real {c | (IsRainbowPlanarMatching W) c}
        ≤ Real.exp (-(((matchingSize W) : ℝ) * (((matchingSize W) : ℝ) - 1)) / (2 * (r : ℝ))) :=
          uniformEdgeColoringMeasure_real_isRainbowPlanarMatching_le_exp_choose hr hW
      _ = Real.exp (((matchingSize W) : ℝ) / (2 * (r : ℝ))) *
            Real.exp (-(((matchingSize W) : ℝ) ^ 2) / (2 * (r : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (1 / 2 : ℝ) * Real.exp (-(((matchingSize W) : ℝ) ^ 2) / (2 * (r : ℝ))) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht_div) (Real.exp_nonneg _)
      _ = Real.sqrt (Real.exp 1) * Real.exp (-(((matchingSize W) : ℝ) ^ 2) / (2 * (r : ℝ))) := by
          rw [exp_half_eq_sqrt_exp_one]
  · rw [uniformEdgeColoringMeasure_real_isRainbowPlanarMatching hr hW,
      Nat.descFactorial_of_lt (Nat.lt_of_not_ge htr), Nat.cast_zero, zero_div]
    positivity

/-- Exact-size union bound: for `1 ≤ r` and any `t : ℕ`, the probability that $K_{n,n}$ contains a
rainbow planar matching of exact size `t` is at most
`√(exp 1) * (n.choose t) ^ 2 * exp (-t ^ 2 / (2 * r))`. -/
theorem uniformEdgeColoringMeasure_real_exists_rainbow_matchingSize_le {n r : ℕ} (hr : 1 ≤ r)
    (t : ℕ) :
    (uniformEdgeColoringMeasure n r).real
      {c | ∃ W : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph,
        (IsRainbowPlanarMatching W) c ∧ (matchingSize W) = t} ≤
      Real.sqrt (Real.exp 1) * ((n.choose t : ℝ) ^ 2) *
        Real.exp (-((t : ℝ) ^ 2) / (2 * (r : ℝ))) := by
  classical
  let M := {W : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph //
    (IsPlanarBipartiteMatching W) ∧ (matchingSize W) = t}
  cases nonempty_fintype M
  have hcard : Fintype.card M = (n.choose t) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, natCard_planarBipartiteMatching_fin_diag]
  let E_t : Set ((completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :=
    {c | ∃ W : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph,
      (IsRainbowPlanarMatching W) c ∧ (matchingSize W) = t}
  have heq : E_t = ⋃ w ∈ (Finset.univ : Finset M), {c | IsRainbowPlanarMatching w.1 c} := by
    ext c
    simp only [E_t, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨fun ⟨W, hWr, ht⟩ ↦ ⟨⟨W, hWr.isPlanarBipartiteMatching, ht⟩, hWr⟩,
      fun ⟨w, hWr⟩ ↦ ⟨w.1, hWr, w.2.2⟩⟩
  change (uniformEdgeColoringMeasure n r).real E_t ≤ _
  rw [heq]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ : M ↦ Real.sqrt (Real.exp 1) *
    Real.exp (-((t : ℝ) ^ 2) / (2 * (r : ℝ)))) fun w _ ↦ ?_).trans_eq ?_
  · simpa [w.2.2] using uniformEdgeColoringMeasure_real_isRainbowPlanarMatching_le_sqrt_exp hr w.2.1
  · rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow]; ring

/-- Upper-tail union bound over planar matching sizes `1 ≤ t ≤ min n r` exceeding a nonnegative
threshold `m`: `P(m < R_n)` is bounded by `√(exp 1)` times the sum of
`(n.choose t) ^ 2 * exp (-t ^ 2 / (2 * r))` over `(Icc 1 (min n r)).filter (m < ·)`. -/
theorem uniformEdgeColoringMeasure_real_gt_le_sum {n r : ℕ} (hr : 1 ≤ r) {m : ℝ} (hm : 0 ≤ m) :
    (uniformEdgeColoringMeasure n r).real {c | m < rainbowPlanarMatchingRV n r c} ≤
      Real.sqrt (Real.exp 1) *
        ∑ t ∈ (Finset.Icc 1 (min n r)).filter (fun t : ℕ ↦ m < (t : ℝ)),
          ((n.choose t : ℝ) ^ 2) * Real.exp (-((t : ℝ) ^ 2) / (2 * (r : ℝ))) := by
  classical
  let T : Finset ℕ := (Finset.Icc 1 (min n r)).filter (fun t : ℕ ↦ m < (t : ℝ))
  let F : ℕ → Set ((completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :=
    fun t ↦ {c | ∃ W : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph,
      (IsRainbowPlanarMatching W) c ∧ (matchingSize W) = t}
  have hsub : {c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r) |
      m < rainbowPlanarMatchingRV n r c} ⊆ ⋃ t ∈ T, F t := fun c hc ↦ by
    simp only [Set.mem_ofPred_eq, rainbowPlanarMatchingRV_apply] at hc
    set t := maxRainbowPlanarMatchingSize c
    have ht1 : 1 ≤ t := Nat.succ_le_of_lt (Nat.cast_pos.mp (hm.trans_lt hc))
    have htn : t ≤ n := (maxRainbowPlanarMatchingSize_le_card_left c).trans_eq (Fintype.card_fin n)
    have htr : t ≤ r :=
      (maxRainbowPlanarMatchingSize_le_card_colors c).trans_eq (Fintype.card_fin r)
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, le_min htn htr⟩, hc⟩)
      (exists_isRainbowPlanarMatching_matchingSize_eq c)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun t _ ↦
    uniformEdgeColoringMeasure_real_exists_rainbow_matchingSize_le hr t).trans_eq ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Non-asymptotic binary-entropy upper bound on binomial coefficients: for all `n, t : ℕ`,
`(n.choose t : ℝ) ≤ exp (n * Real.binEntropy (t / n))`. -/
theorem nat_choose_le_exp_mul_binEntropy (n t : ℕ) :
    (n.choose t : ℝ) ≤ Real.exp ((n : ℝ) * Real.binEntropy ((t : ℝ) / (n : ℝ))) := by
  by_cases htn : t ≤ n
  · rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
    · simp
    rcases eq_or_lt_of_le htn with rfl | ht_lt
    · have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
      simp [div_self ht_ne]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (ht_pos.trans ht_lt)
      set p : ℝ := (t : ℝ) / (n : ℝ)
      have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr ht_pos) hn_pos
      have hp1 : p < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr ht_lt)
      have hq0 : 0 < 1 - p := sub_pos.mpr hp1
      have hterm_le : p ^ t * (1 - p) ^ (n - t) * (n.choose t : ℝ) ≤ 1 := by
        calc
          p ^ t * (1 - p) ^ (n - t) * (n.choose t : ℝ)
            ≤ ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) :=
              Finset.single_le_sum (f := fun k : ℕ ↦ p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ))
                (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le htn))
          _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
          _ = 1 := by ring
      have hnp : (n : ℝ) * p = (t : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
      have hnq : (n : ℝ) * (1 - p) = ((n - t : ℕ) : ℝ) := by rw [Nat.cast_sub htn]; linarith
      have hexp_eq : Real.exp ((n : ℝ) * Real.binEntropy p) =
          (p⁻¹) ^ t * ((1 - p)⁻¹) ^ (n - t) := by
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
        have hlin : (n : ℝ) * (-p * Real.log p + -(1 - p) * Real.log (1 - p)) =
            (t : ℝ) * (-Real.log p) + ((n - t : ℕ) : ℝ) * (-Real.log (1 - p)) := by
          linear_combination -Real.log p * hnp - Real.log (1 - p) * hnq
        rw [hlin, Real.exp_add, ← Real.log_inv p, ← Real.log_inv (1 - p),
          Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_log (inv_pos.mpr hp0), Real.exp_log (inv_pos.mpr hq0)]
      rw [hexp_eq]
      have hmul := mul_le_mul_of_nonneg_left hterm_le
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr hp0.le) t)
          (pow_nonneg (inv_nonneg.mpr hq0.le) (n - t)))
      have hcancel : (p⁻¹) ^ t * ((1 - p)⁻¹) ^ (n - t) *
          (p ^ t * (1 - p) ^ (n - t) * (n.choose t : ℝ)) = (n.choose t : ℝ) := by
        rw [inv_pow, inv_pow]; field_simp [hp0.ne', hq0.ne']
      linarith
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge htn), Nat.cast_zero]
    exact (Real.exp_pos _).le

/-- Binary-entropy upper-tail bound: when `1 ≤ n`, `1 ≤ r`, `(r : ℝ) = α * n`, `ε ≤ 1`, and
`1 / 2 ≤ (1 - ε) * α`, `P((1 - ε) * r < R_n)` is bounded above by `√(exp 1)` times the sum over
`(1 - ε) * r < t ≤ min n r` of
`n ^ 2 * exp (2 * n * binEntropy ((1 - ε) * α)) * exp (-(1 - ε) ^ 2 * α * n / 2)`. -/
theorem uniformEdgeColoringMeasure_real_gt_one_sub_mul_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {α ε : ℝ} (hrα : (r : ℝ) = α * (n : ℝ)) (hε1 : ε ≤ 1)
    (hhalf : 1 / 2 ≤ (1 - ε) * α) :
    (uniformEdgeColoringMeasure n r).real
      {c | (1 - ε) * (r : ℝ) < rainbowPlanarMatchingRV n r c} ≤
      Real.sqrt (Real.exp 1) *
        ∑ _ ∈ (Finset.Icc 1 (min n r)).filter (fun t : ℕ ↦ (1 - ε) * (r : ℝ) < (t : ℝ)),
          (n : ℝ) ^ 2 * Real.exp (2 * (n : ℝ) * Real.binEntropy ((1 - ε) * α)) *
            Real.exp (-(1 - ε) ^ 2 * α * (n : ℝ) / 2) := by
  have hm : 0 ≤ (1 - ε) * (r : ℝ) := mul_nonneg (sub_nonneg.mpr hε1) (Nat.cast_nonneg r)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  refine (uniformEdgeColoringMeasure_real_gt_le_sum hr hm).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_) (Real.sqrt_nonneg _)
  rw [Finset.mem_filter, Finset.mem_Icc] at ht
  have htn_le1 : (t : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr (Nat.cast_le.mpr (ht.1.2.trans (min_le_left n r)))
  have htn_gt : (1 - ε) * α < (t : ℝ) / (n : ℝ) := by
    rw [lt_div_iff₀ hn_pos, mul_assoc, ← hrα]; exact ht.2
  have hent : Real.binEntropy ((t : ℝ) / (n : ℝ)) ≤ Real.binEntropy ((1 - ε) * α) :=
    (Real.binEntropy_strictAntiOn
      (by simp only [Set.mem_Icc]; exact ⟨by linarith, (htn_gt.trans_le htn_le1).le⟩)
      (by simp only [Set.mem_Icc]; exact ⟨by linarith, htn_le1⟩) htn_gt).le
  have hchoose_sq : ((n.choose t : ℝ) ^ 2) ≤
      (n : ℝ) ^ 2 * Real.exp (2 * (n : ℝ) * Real.binEntropy ((1 - ε) * α)) := by
    calc
      ((n.choose t : ℝ) ^ 2)
        ≤ (Real.exp ((n : ℝ) * Real.binEntropy ((t : ℝ) / (n : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (nat_choose_le_exp_mul_binEntropy n t) 2
      _ = Real.exp (2 * (n : ℝ) * Real.binEntropy ((t : ℝ) / (n : ℝ))) := by
          rw [sq, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (2 * (n : ℝ) * Real.binEntropy ((1 - ε) * α)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hent (by positivity))
      _ ≤ (n : ℝ) ^ 2 * Real.exp (2 * (n : ℝ) * Real.binEntropy ((1 - ε) * α)) :=
          le_mul_of_one_le_left (Real.exp_nonneg _) (by nlinarith)
  have hexp_tail : Real.exp (-((t : ℝ) ^ 2) / (2 * (r : ℝ))) ≤
      Real.exp (-(1 - ε) ^ 2 * α * (n : ℝ) / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : ((1 - ε) * (r : ℝ)) ^ 2 / (2 * (r : ℝ)) ≤ (t : ℝ) ^ 2 / (2 * (r : ℝ)) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hm ht.2.le 2) (by positivity)
    have hsimp : ((1 - ε) * (r : ℝ)) ^ 2 / (2 * (r : ℝ)) = (1 - ε) ^ 2 * α * (n : ℝ) / 2 := by
      calc
        ((1 - ε) * (r : ℝ)) ^ 2 / (2 * (r : ℝ)) = (1 - ε) ^ 2 * (r : ℝ) / 2 := by
          field_simp [hr_pos.ne']
        _ = (1 - ε) ^ 2 * α * (n : ℝ) / 2 := by rw [hrα]; ring
    have hl : -((t : ℝ) ^ 2) / (2 * (r : ℝ)) = -((t : ℝ) ^ 2 / (2 * (r : ℝ))) := neg_div _ _
    have hr' : -(1 - ε) ^ 2 * α * (n : ℝ) / 2 = -((1 - ε) ^ 2 * α * (n : ℝ) / 2) := by ring
    linarith
  exact mul_le_mul hchoose_sq hexp_tail (Real.exp_nonneg _) (by positivity)

end SingleMatchingAndUnionBounds

/-! ### 3. Unconditional Self-Bounding Variance Inequality (`Var(R_n) ≤ E[R_n] ≤ 2 E[R_n]`) -/

section VarianceBound

private lemma integrable_of_finite_bdd {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → ℝ} {B : ℝ} (h0 : ∀ x, 0 ≤ g x) (hB : ∀ x, g x ≤ B) : Integrable g μ :=
  Integrable.of_bound (measurable_of_finite g).aestronglyMeasurable B
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (h0 x)]; exact hB x)

/-- Unconditional `(1, 0)`-self-bounding Efron--Stein variance inequality: for all `n, r : ℕ`,
`Var(R_n) ≤ E[R_n]` under `uniformEdgeColoringMeasure n r`. -/
theorem variance_rainbowPlanarMatchingRV_le_integral (n r : ℕ) :
    variance (rainbowPlanarMatchingRV n r) (uniformEdgeColoringMeasure n r) ≤
      ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hfn : rainbowPlanarMatchingRV 0 0 = 0 := funext fun c ↦
        le_antisymm (by simpa using rainbowPlanarMatchingRV_le_nat c)
          (rainbowPlanarMatchingRV_nonneg c)
      rw [hfn]
      simp [variance_zero]
    · have hisEmpty : IsEmpty ((completeBipartiteGraph (Fin n) (Fin n)).edgeSet → Fin 0) := by
        have : Nonempty (completeBipartiteGraph (Fin n) (Fin n)).edgeSet :=
          ⟨⟨s(Sum.inl ⟨0, hn⟩, Sum.inr ⟨0, hn⟩), Or.inl ⟨rfl, rfl⟩⟩⟩
        infer_instance
      have hmeas0 : uniformEdgeColoringMeasure n 0 = 0 := by
        rw [uniformEdgeColoringMeasure_eq_uniformOn_univ]
        have hempty : (Set.univ :
            Set ((completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin 0))) = ∅ :=
          Set.univ_eq_empty_iff.mpr hisEmpty
        simp [hempty]
      simp [hmeas0]
  · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    let μ₀ : Measure (Fin r) := uniformOn (Set.univ : Set (Fin r))
    let μ : Measure ((completeBipartiteGraph (Fin n) (Fin n)).edgeSet → Fin r) :=
      Measure.pi fun _ ↦ μ₀
    let cOf : ((completeBipartiteGraph (Fin n) (Fin n)).edgeSet → Fin r) →
        (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r) := id
    let f : ((completeBipartiteGraph (Fin n) (Fin n)).edgeSet → Fin r) → ℝ :=
      fun x ↦ (maxRainbowPlanarMatchingSize (cOf x) : ℝ)
    have hef := TauCeti.Probability.efronStein
      (fun _ : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet ↦ μ₀)
      (measurable_of_finite f) (memLp_rainbowPlanarMatchingRV n r 2)
    let hdrop : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet →
        ((completeBipartiteGraph (Fin n) (Fin n)).edgeSet → Fin r) → ℝ :=
      fun e x ↦ f x - (maxRainbowPlanarMatchingSizeWithout e (cOf x) : ℝ)
    have hdrop_nn : ∀ e x, 0 ≤ hdrop e x := fun e x ↦
      sub_nonneg.mpr (Nat.cast_le.mpr (maxRainbowPlanarMatchingSizeWithout_le e (cOf x)))
    have hdrop_le1 : ∀ e x, hdrop e x ≤ 1 := fun e x ↦ by
      dsimp only [hdrop, f]
      exact sub_le_iff_le_add'.mpr
        (by exact_mod_cast maxRainbowPlanarMatchingSize_le_without_add_one e (cOf x))
    have hdrop_int : ∀ e, Integrable (hdrop e) μ :=
      fun e ↦ integrable_of_finite_bdd (B := 1) (hdrop_nn e) (hdrop_le1 e)
    have hcoord : ∀ (e : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet)
        (x : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet → Fin r),
        evariance (fun y ↦ f (Function.update x e y)) μ₀ ≤
          ENNReal.ofReal (∫ y, hdrop e (Function.update x e y) ∂μ₀) := by
      intro e x
      let Y : Fin r → ℝ := fun y ↦ f (Function.update x e y)
      let c₀ : ℝ := (maxRainbowPlanarMatchingSizeWithout e (cOf x) : ℝ)
      let Z : Fin r → ℝ := fun y ↦ Y y - c₀
      have hY_L2 : MemLp Y 2 μ₀ := MemLp.of_bound (measurable_of_finite Y).aestronglyMeasurable
        (n : ℝ) (ae_of_all _ fun y ↦ by
          let cy := cOf (Function.update x e y)
          change ‖(maxRainbowPlanarMatchingSize cy : ℝ)‖ ≤ (n : ℝ)
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (maxRainbowPlanarMatchingSize_le_card_left cy).trans_eq
            (Fintype.card_fin n))
      have hZ_eq : ∀ y, Z y = hdrop e (Function.update x e y) := fun y ↦ by
        dsimp only [Z, Y, c₀, hdrop]
        have hupd : maxRainbowPlanarMatchingSizeWithout e (cOf (Function.update x e y)) =
            maxRainbowPlanarMatchingSizeWithout e (cOf x) :=
          maxRainbowPlanarMatchingSizeWithout_update e (cOf x) y
        rw [hupd]
      have hZ_nn : ∀ y, 0 ≤ Z y := fun y ↦ (hZ_eq y).symm ▸ hdrop_nn e _
      have hZ_le1 : ∀ y, Z y ≤ 1 := fun y ↦ (hZ_eq y).symm ▸ hdrop_le1 e _
      have hZ_sq : ∀ y, (Z y) ^ 2 ≤ Z y := fun y ↦ by nlinarith [hZ_nn y, hZ_le1 y]
      have hvar_le : variance Y μ₀ ≤ ∫ y, hdrop e (Function.update x e y) ∂μ₀ := by
        calc
          variance Y μ₀ = variance Z μ₀ :=
            (variance_sub_const hY_L2.aestronglyMeasurable c₀).symm
          _ ≤ ∫ y, (Z y) ^ 2 ∂μ₀ :=
            variance_le_expectation_sq (measurable_of_finite Z).aestronglyMeasurable
          _ ≤ ∫ y, Z y ∂μ₀ :=
            integral_mono (integrable_of_finite_bdd (B := 1) (fun _ ↦ sq_nonneg _)
              (fun y ↦ (hZ_sq y).trans (hZ_le1 y)))
              (integrable_of_finite_bdd (B := 1) hZ_nn hZ_le1) hZ_sq
          _ = ∫ y, hdrop e (Function.update x e y) ∂μ₀ :=
            integral_congr_ae (ae_of_all _ hZ_eq)
      rw [← ofReal_variance hY_L2]
      exact ENNReal.ofReal_le_ofReal hvar_le
    have hsum_le : ∑ e : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet,
        ∫⁻ x, evariance (fun y ↦ f (Function.update x e y)) μ₀ ∂μ ≤
        ENNReal.ofReal (∫ x, f x ∂μ) := by
      calc
        ∑ e, ∫⁻ x, evariance (fun y ↦ f (Function.update x e y)) μ₀ ∂μ
          ≤ ∑ e, ∫⁻ x, ENNReal.ofReal (∫ y, hdrop e (Function.update x e y) ∂μ₀) ∂μ :=
            Finset.sum_le_sum fun e _ ↦ lintegral_mono (hcoord e)
        _ = ∑ e, ENNReal.ofReal (∫ x, (∫ y, hdrop e (Function.update x e y) ∂μ₀) ∂μ) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            symm
            exact ofReal_integral_eq_lintegral_ofReal
              (integrable_of_finite_bdd (B := 1)
                (fun _ ↦ integral_nonneg fun _ ↦ hdrop_nn e _) fun x ↦ by
                  calc
                    ∫ y, hdrop e (Function.update x e y) ∂μ₀ ≤ ∫ _y : Fin r, (1 : ℝ) ∂μ₀ :=
                      integral_mono (integrable_of_finite_bdd (B := 1)
                        (fun _ ↦ hdrop_nn e _) (fun _ ↦ hdrop_le1 e _))
                        (integrable_const 1) fun _ ↦ hdrop_le1 e _
                    _ = 1 := by simp)
              (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ hdrop_nn e _)
        _ = ∑ e, ENNReal.ofReal (∫ x, hdrop e x ∂μ) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [TauCeti.integral_integral_update_pi (fun _ ↦ μ₀) e (hdrop_int e)]
        _ = ENNReal.ofReal (∫ x, (∑ e, hdrop e x) ∂μ) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ integral_nonneg (hdrop_nn e),
              ← integral_finsetSum Finset.univ fun e _ ↦ hdrop_int e]
        _ ≤ ENNReal.ofReal (∫ x, f x ∂μ) :=
            ENNReal.ofReal_le_ofReal (integral_mono
              (integrable_finsetSum Finset.univ fun e _ ↦ hdrop_int e)
              (integrable_of_finite_bdd (B := (n : ℝ)) (fun _ ↦ Nat.cast_nonneg _) fun x ↦ by
                dsimp only [f]
                exact_mod_cast (maxRainbowPlanarMatchingSize_le_card_left (cOf x)).trans_eq
                  (Fintype.card_fin n))
              fun x ↦ sum_sub_maxRainbowPlanarMatchingSizeWithout_le (cOf x))
    calc
      variance (rainbowPlanarMatchingRV n r) (uniformEdgeColoringMeasure n r)
        = (evariance f μ).toReal := rfl
      _ ≤ (ENNReal.ofReal (∫ x, f x ∂μ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hef.trans hsum_le)
      _ = ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) :=
          ENNReal.toReal_ofReal (integral_nonneg rainbowPlanarMatchingRV_nonneg)

/-- Unconditional variance inequality `Var(R_n) ≤ 2 * E[R_n]` for all `n, r : ℕ`. -/
theorem variance_rainbowPlanarMatchingRV_le_two_mul_integral (n r : ℕ) :
    variance (rainbowPlanarMatchingRV n r) (uniformEdgeColoringMeasure n r) ≤
      2 * ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) := by
  have hle := variance_rainbowPlanarMatchingRV_le_integral n r
  have hnn : 0 ≤ ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) :=
    integral_nonneg rainbowPlanarMatchingRV_nonneg
  linarith

end VarianceBound

/-! ### 4. Vertical-Edge Lower Tail and Sublinear Convergence in Probability (`r = o(n)`) -/

section LowerTailAndSublinear

private def diagEdgeEmb (n : ℕ) :
    Fin n ↪ (completeBipartiteGraph (Fin n) (Fin n)).edgeSet :=
  ⟨fun i ↦ ⟨s(Sum.inl i, Sum.inr i), Or.inl ⟨rfl, rfl⟩⟩, fun i₁ i₂ h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h1
    · exact nomatch h1⟩

private theorem uniformEdgeColoringMeasure_real_diag_mem_finset {n r : ℕ} (hr : 1 ≤ r)
    (S : Finset (Fin r)) :
    (uniformEdgeColoringMeasure n r).real {c | ∀ i : Fin n, c (diagEdgeEmb n i) ∈ S} =
      ((S.card : ℝ) / (r : ℝ)) ^ n := by
  classical
  have hset : {c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r) |
      ∀ i : Fin n, c (diagEdgeEmb n i) ∈ S} =
      (fun c (i : Fin n) ↦ c (diagEdgeEmb n i)) ⁻¹'
        (Set.univ.pi fun _ : Fin n ↦ (S : Set (Fin r))) := by ext c; simp
  have henn : uniformEdgeColoringMeasure n r {c | ∀ i : Fin n, c (diagEdgeEmb n i) ∈ S} =
      ((S.card : ℝ≥0∞) / (r : ℝ≥0∞)) ^ n := by
    rw [hset, ← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      map_restrict_uniformEdgeColoringMeasure hr (diagEdgeEmb n)]
    have hu : (Set.univ : Set (Fin n → Fin r)) =
        Set.univ.pi fun _ : Fin n ↦ (Set.univ : Set (Fin r)) := by ext f; simp
    rw [hu, uniformOn_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ,
      Fintype.card_fin]
  rw [measureReal_def, henn, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- Exact subset-counting vertical-edge lower-tail bound: for `1 ≤ n`, `1 ≤ r`, and `s ≤ r`,
`P(maxRainbowPlanarMatchingSize c ≤ s) ≤ (r.choose s) * (s / r) ^ n`. -/
theorem uniformEdgeColoringMeasure_real_maxRainbow_le_nat {n r s : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hs : s ≤ r) :
    (uniformEdgeColoringMeasure n r).real {c | maxRainbowPlanarMatchingSize c ≤ s} ≤
      (r.choose s : ℝ) * ((s : ℝ) / (r : ℝ)) ^ n := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | -
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hempty : {c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r) |
        maxRainbowPlanarMatchingSize c ≤ 0} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact one_le_maxRainbowPlanarMatchingSize c
    rw [hempty, measureReal_empty, Nat.cast_zero, zero_div, zero_pow (by omega), mul_zero]
  · have hsub : {c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r) |
        maxRainbowPlanarMatchingSize c ≤ s} ⊆
        ⋃ S ∈ (Finset.univ : Finset (Fin r)).powersetCard s,
          {c | ∀ i : Fin n, c (diagEdgeEmb n i) ∈ S} := by
      intro c hc
      simp only [Set.mem_ofPred_eq] at hc
      let C : Finset (Fin r) := Finset.univ.image (fun i : Fin n ↦ c (diagEdgeEmb n i))
      have hC_card : C.card ≤ s := (card_image_diag_le_maxRainbowPlanarMatchingSize c).trans hc
      have hcompl_card : s - C.card ≤ ((Finset.univ : Finset (Fin r)) \ C).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hcompl_card
      have hdisj : Disjoint C D :=
        Finset.disjoint_left.mpr fun x hxC hxD ↦ (Finset.mem_sdiff.mp (hD_sub hxD)).2 hxC
      have hCD_mem : C ∪ D ∈ (Finset.univ : Finset (Fin r)).powersetCard s := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hD_card]; omega⟩
      exact Set.mem_biUnion hCD_mem fun i ↦
        Finset.mem_union_left D (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    have hsum : ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard s,
        (uniformEdgeColoringMeasure n r).real {c | ∀ i : Fin n, c (diagEdgeEmb n i) ∈ S} =
        (r.choose s : ℝ) * ((s : ℝ) / (r : ℝ)) ^ n := by
      rw [Finset.sum_congr rfl fun S hS ↦ by
        rw [uniformEdgeColoringMeasure_real_diag_mem_finset hr S,
          (Finset.mem_powersetCard.mp hS).2],
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    exact hsum.le

/-- Non-asymptotic vertical-edge lower-tail bound: for all `1 ≤ n`, `1 ≤ r`, and `0 ≤ ε ≤ 1`,
`P(R_n ≤ ε * r) ≤ 2 ^ r * ε ^ n`. -/
theorem uniformEdgeColoringMeasure_real_le_mul_le_two_pow {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (uniformEdgeColoringMeasure n r).real {c | rainbowPlanarMatchingRV n r c ≤ ε * (r : ℝ)} ≤
      (2 : ℝ) ^ r * ε ^ n := by
  let s : ℕ := ⌊ε * (r : ℝ)⌋₊
  have hs_le_r : s ≤ r := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg r) hε1)
  have hs_div : (s : ℝ) / (r : ℝ) ≤ ε :=
    (div_le_iff₀ (Nat.cast_pos.mpr hr)).mpr (Nat.floor_le (mul_nonneg hε0 (Nat.cast_nonneg r)))
  have hchoose : (r.choose s : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.choose_le_two_pow r s
  exact (measureReal_mono (fun _ hc ↦ Nat.le_floor hc) (measure_ne_top _ _)).trans
    ((uniformEdgeColoringMeasure_real_maxRainbow_le_nat hn hr hs_le_r).trans
      (mul_le_mul hchoose (pow_le_pow_left₀ (by positivity) hs_div n) (by positivity)
        (by positivity)))

/-- Sublinear regime $r = o(n)$: if `1 ≤ r n` eventually and `(r n : ℝ) / n → 0` as `n → ∞`, then
`R_n / r n → 1` in probability, i.e., for every `ε > 0`,
`P(|R_n / r n - 1| ≥ ε) → 0` as `n → ∞`. -/
theorem tendsto_rainbowPlanarMatchingRV_div_colors_in_prob {r : ℕ → ℕ}
    (hr_pos : ∀ᶠ n in atTop, 1 ≤ r n)
    (hr_sub : Tendsto (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (uniformEdgeColoringMeasure n (r n)).real
      {c | |(rainbowPlanarMatchingRV n (r n) c) / (r n : ℝ) - 1| ≥ ε}) atTop (nhds 0) := by
  set ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  set θ : ℝ := 1 - ε'
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith
  set q : ℝ := (1 + θ) / 2
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hcont : Continuous (fun x : ℝ ↦ (2 : ℝ) ^ x * θ) := by fun_prop
  have hlim_base : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((r n : ℝ) / (n : ℝ)) * θ) atTop (nhds θ) := by
    simpa [Function.comp_def] using (hcont.tendsto 0).comp hr_sub
  have hev_base : ∀ᶠ n in atTop, (2 : ℝ) ^ ((r n : ℝ) / (n : ℝ)) * θ ≤ q :=
    hlim_base.eventually (ge_mem_nhds (by dsimp only [q]; linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, hr_pos, hev_base] with n hn hrn hbase
  have hrn_pos : (0 : ℝ) < r n := Nat.cast_pos.mpr hrn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : {c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin (r n)) |
      |(rainbowPlanarMatchingRV n (r n) c) / (r n : ℝ) - 1| ≥ ε} ⊆
      {c | rainbowPlanarMatchingRV n (r n) c ≤ θ * (r n : ℝ)} := by
    intro c hc
    simp only [Set.mem_ofPred_eq, ge_iff_le] at hc ⊢
    have hdiv_le1 : rainbowPlanarMatchingRV n (r n) c / (r n : ℝ) ≤ 1 :=
      (div_le_one hrn_pos).mpr (rainbowPlanarMatchingRV_le_colors c)
    have habs : |(rainbowPlanarMatchingRV n (r n) c) / (r n : ℝ) - 1| =
        1 - rainbowPlanarMatchingRV n (r n) c / (r n : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hdiv_le1)]; ring
    have hε'_le : ε' ≤ 1 - rainbowPlanarMatchingRV n (r n) c / (r n : ℝ) :=
      (min_le_left ε (1 / 2)).trans (habs ▸ hc)
    exact (div_le_iff₀ hrn_pos).mp (by dsimp only [θ]; linarith)
  have hpow_eq : (2 : ℝ) ^ (r n) * θ ^ n = ((2 : ℝ) ^ ((r n : ℝ) / (n : ℝ)) * θ) ^ n := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((r n : ℝ) / (n : ℝ))) n,
      ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hn_pos.ne', Real.rpow_natCast]
  calc
    (uniformEdgeColoringMeasure n (r n)).real
        {c | |(rainbowPlanarMatchingRV n (r n) c) / (r n : ℝ) - 1| ≥ ε}
      ≤ (uniformEdgeColoringMeasure n (r n)).real
          {c | rainbowPlanarMatchingRV n (r n) c ≤ θ * (r n : ℝ)} :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (2 : ℝ) ^ (r n) * θ ^ n :=
        uniformEdgeColoringMeasure_real_le_mul_le_two_pow hn hrn hθ0 hθ1.le
    _ = ((2 : ℝ) ^ ((r n : ℝ) / (n : ℝ)) * θ) ^ n := hpow_eq
    _ ≤ q ^ n := pow_le_pow_left₀ (by positivity) hbase n

end LowerTailAndSublinear

/-! ### 5. Critical Entropy Threshold, Asymptotic Concentration, and Sharpness -/

section CriticalThresholdAndMainTheorem

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_left h1 (mul_pos (by norm_num : (0 : ℝ) < 2) hexp_pos).le
    field_simp [hexp_pos.ne'] at this
    linarith
  exact (Real.log_exp (1 / 2 : ℝ)).symm.trans_le (Real.log_le_log (Real.exp_pos _) h2)

private lemma strictAntiOn_two_mul_binEntropy_sub_div_two :
    StrictAntiOn (fun x : ℝ ↦ 2 * Real.binEntropy x - x / 2) (Set.Icc (1 / 2 : ℝ) 1) := by
  intro x hx y hy hxy
  have hent : Real.binEntropy y < Real.binEntropy x :=
    Real.binEntropy_strictAntiOn
      (by simp only [Set.mem_Icc] at hx ⊢; exact ⟨by linarith [hx.1], hx.2⟩)
      (by simp only [Set.mem_Icc] at hy ⊢; exact ⟨by linarith [hy.1], hy.2⟩) hxy
  linarith

private lemma two_mul_binEntropy_sub_div_two_pos_of_le_half {x : ℝ} (hx0 : 0 < x)
    (hx_half : x ≤ 1 / 2) : 0 < 2 * Real.binEntropy x - x / 2 := by
  have hcomb : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (2⁻¹ : ℝ) = x := by
    simp only [smul_eq_mul]; ring
  have hge := Real.strictConcave_binEntropy.concaveOn.2
    (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (2⁻¹ : ℝ) ∈ Set.Icc 0 1)
    (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring)
  rw [hcomb, Real.binEntropy_zero, Real.binEntropy_two_inv] at hge
  simp only [smul_eq_mul, mul_zero, zero_add] at hge
  have hx_le : x ≤ Real.binEntropy x := by nlinarith [half_le_log_two]
  linarith

private theorem existsUnique_criticalRainbowAlpha :
    ∃! x : ℝ, 0 < x ∧ 2 * Real.binEntropy x = x / 2 := by
  let φ : ℝ → ℝ := fun x ↦ 2 * Real.binEntropy x - x / 2
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ_half : 0 < φ (1 / 2) :=
    two_mul_binEntropy_sub_div_two_pos_of_le_half (by norm_num) le_rfl
  have hφ_one : φ 1 < 0 := by simp [φ]
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hφ_cont.continuousOn ⟨hφ_one.le, hφ_half.le⟩
  have hx₀_gt_half : 1 / 2 < x₀ := lt_of_le_of_ne hx₀_mem.1 fun h ↦ by
    rw [← h] at hx₀_eq; linarith
  refine ⟨x₀, ⟨by linarith, by dsimp only [φ] at hx₀_eq; linarith⟩, fun y ⟨hy0, hy_eq⟩ ↦ ?_⟩
  have hφy : φ y = 0 := by dsimp only [φ]; linarith
  rcases le_or_gt y (1 / 2) with hy_half | hy_half
  · exfalso; linarith [two_mul_binEntropy_sub_div_two_pos_of_le_half hy0 hy_half]
  rcases le_or_gt y 1 with hy1 | hy1
  · exact strictAntiOn_two_mul_binEntropy_sub_div_two.injOn ⟨hy_half.le, hy1⟩ hx₀_mem
      (hφy.trans hx₀_eq.symm)
  · exfalso; linarith [Real.binEntropy_neg_of_one_lt hy1]

/-- The unique positive root $\alpha_0 \in (1 / 2, 1)$ of the critical binary-entropy balance
equation $2 H(\alpha_0) = \alpha_0 / 2$. -/
noncomputable def criticalRainbowAlpha : ℝ :=
  Exists.choose existsUnique_criticalRainbowAlpha

/-- `criticalRainbowAlpha` satisfies the defining balance equation
`2 * Real.binEntropy criticalRainbowAlpha = criticalRainbowAlpha / 2`. -/
theorem two_mul_binEntropy_criticalRainbowAlpha :
    2 * Real.binEntropy criticalRainbowAlpha = criticalRainbowAlpha / 2 :=
  (Exists.choose_spec existsUnique_criticalRainbowAlpha).1.2

/-- `criticalRainbowAlpha` is strictly positive. -/
theorem criticalRainbowAlpha_pos : 0 < criticalRainbowAlpha :=
  (Exists.choose_spec existsUnique_criticalRainbowAlpha).1.1

/-- Uniqueness characterization of `criticalRainbowAlpha` among all positive reals. -/
theorem two_mul_binEntropy_eq_div_two_iff {x : ℝ} (hx : 0 < x) :
    2 * Real.binEntropy x = x / 2 ↔ x = criticalRainbowAlpha :=
  ⟨fun h ↦ (Exists.choose_spec existsUnique_criticalRainbowAlpha).2 x ⟨hx, h⟩,
   fun h ↦ h ▸ two_mul_binEntropy_criticalRainbowAlpha⟩

/-- `criticalRainbowAlpha` lies strictly inside `(1 / 2, 1)`. -/
theorem criticalRainbowAlpha_mem_Ioo_half_one :
    criticalRainbowAlpha ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  have hpos := criticalRainbowAlpha_pos
  have heq := two_mul_binEntropy_criticalRainbowAlpha
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    linarith [two_mul_binEntropy_sub_div_two_pos_of_le_half hpos hle]
  · by_contra hge; push Not at hge
    linarith [Real.binEntropy_nonpos_of_one_le hge]

/-- `criticalRainbowAlpha` lies strictly inside `(0, 1)`. -/
theorem criticalRainbowAlpha_mem_Ioo : criticalRainbowAlpha ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨criticalRainbowAlpha_pos, criticalRainbowAlpha_mem_Ioo_half_one.2⟩

/-- For every `x > criticalRainbowAlpha`, `2 * Real.binEntropy x < x / 2`. -/
theorem two_mul_binEntropy_lt_div_two_of_gt {x : ℝ} (hx : criticalRainbowAlpha < x) :
    2 * Real.binEntropy x < x / 2 := by
  have hmem := criticalRainbowAlpha_mem_Ioo_half_one
  rcases le_or_gt x 1 with hx1 | hx1
  · have hlt := strictAntiOn_two_mul_binEntropy_sub_div_two ⟨hmem.1.le, hmem.2.le⟩
      ⟨(hmem.1.trans hx).le, hx1⟩ hx
    linarith [two_mul_binEntropy_criticalRainbowAlpha]
  · linarith [Real.binEntropy_neg_of_one_lt hx1, criticalRainbowAlpha_pos]

/-- For every `0 < x < criticalRainbowAlpha`, `x / 2 < 2 * Real.binEntropy x`. -/
theorem div_two_lt_two_mul_binEntropy_of_lt {x : ℝ} (hx0 : 0 < x)
    (hx : x < criticalRainbowAlpha) : x / 2 < 2 * Real.binEntropy x := by
  have hmem := criticalRainbowAlpha_mem_Ioo_half_one
  rcases le_or_gt x (1 / 2) with hxh | hxh
  · linarith [two_mul_binEntropy_sub_div_two_pos_of_le_half hx0 hxh]
  · have hlt := strictAntiOn_two_mul_binEntropy_sub_div_two ⟨hxh.le, (hx.trans hmem.2).le⟩
      ⟨hmem.1.le, hmem.2.le⟩ hx
    linarith [two_mul_binEntropy_criticalRainbowAlpha]

private theorem exists_upper_deviation_rainbowPlanarMatchingRV {α : ℝ}
    (hα : criticalRainbowAlpha < α) :
    ∃ (β₂' δ : ℝ) (N₁ : ℕ), 0 < β₂' ∧ β₂' < 1 ∧ 0 < δ ∧ 1 ≤ N₁ ∧
      ∀ n ≥ N₁, ∀ r : ℕ, |(r : ℝ) - α * (n : ℝ)| ≤ 1 →
        1 ≤ r ∧ (uniformEdgeColoringMeasure n r).real
          {c | β₂' * (r : ℝ) < rainbowPlanarMatchingRV n r c} ≤ Real.exp (-δ * (n : ℝ)) := by
  have hα_half : 1 / 2 < α := criticalRainbowAlpha_mem_Ioo_half_one.1.trans hα
  set q : ℝ := α / 2 - 2 * Real.binEntropy α
  have hq : 0 < q := sub_pos.mpr (two_mul_binEntropy_lt_div_two_of_gt hα)
  let g : ℝ → ℝ := fun ε ↦ 2 * Real.binEntropy ((1 - ε) ^ 2 * α) - (1 - ε) ^ 3 * α / 2
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg0 : g 0 = -q := by dsimp only [g, q]; norm_num
  have hev1 : ∀ᶠ ε : ℝ in nhds 0, g ε < -(q / 2) :=
    (hg_cont.tendsto 0).eventually (gt_mem_nhds (by rw [hg0]; linarith))
  have hsq_cont : Continuous (fun ε : ℝ ↦ (1 - ε) ^ 2 * α) := by fun_prop
  have hev2 : ∀ᶠ ε : ℝ in nhds 0, 1 / 2 < (1 - ε) ^ 2 * α :=
    (hsq_cont.tendsto 0).eventually (lt_mem_nhds (by simpa using hα_half))
  obtain ⟨r_ball, hr_ball, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  set ε : ℝ := min (r_ball / 2) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_lt_half : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨hgε, hsq_half⟩ := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact (min_le_left _ _).trans_lt (by linarith))
  set δ : ℝ := q / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hlim_poly : Tendsto (fun n : ℕ ↦
      Real.sqrt (Real.exp 1) * (n : ℝ) * Real.exp (-δ * (n : ℝ))) atTop (nhds 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ (δ * (n : ℝ)) ^ 1 * Real.exp (-(δ * (n : ℝ))))
        atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop' hδ)
    have h3 := h2.const_mul (Real.sqrt (Real.exp 1) / δ)
    rw [mul_zero] at h3
    exact h3.congr fun n ↦ by simp only [pow_one]; field_simp [hδ.ne']
  obtain ⟨N_poly, hN_poly⟩ :=
    (hlim_poly.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  obtain ⟨N_rat, hN_rat⟩ := exists_nat_gt (max 2 (1 / (ε * α)))
  set N₁ : ℕ := max N_poly N_rat
  have hN₁_ge2 : 2 ≤ N₁ := by
    have : (2 : ℝ) < N_rat := (le_max_left _ _).trans_lt hN_rat
    have h2 : 2 ≤ N_rat := by exact_mod_cast this.le
    exact h2.trans (le_max_right _ _)
  refine ⟨1 - ε, δ, N₁, by linarith, by linarith, hδ, by omega, fun n hn r hr_close ↦ ?_⟩
  have hn_ge2 : 2 ≤ n := hN₁_ge2.trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_rat : 1 / (ε * α) < (n : ℝ) :=
    (le_max_right _ _).trans_lt (hN_rat.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have hεα_pos : 0 < ε * α := mul_pos hε_pos (by linarith)
  have h1_le_εαn : 1 ≤ ε * α * (n : ℝ) := by linarith [(div_lt_iff₀ hεα_pos).mp hn_rat]
  have hr_lo : (1 - ε) * α * (n : ℝ) ≤ (r : ℝ) := by
    have hlo : α * (n : ℝ) - 1 ≤ (r : ℝ) := by linarith [(abs_le.mp hr_close).1]
    linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hr1 : 1 ≤ r := by
    have h1mεα : 1 / 2 < (1 - ε) * α := by nlinarith
    have hn2_real : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn_ge2
    have hr_ge1 : (1 : ℝ) ≤ r := by nlinarith
    exact_mod_cast hr_ge1
  refine ⟨hr1, ?_⟩
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  let T : Finset ℕ :=
    (Finset.Icc 1 (min n r)).filter (fun t : ℕ ↦ (1 - ε) * (r : ℝ) < (t : ℝ))
  have hcard_T : (T.card : ℝ) ≤ (n : ℝ) := by
    have hsub_T : T ⊆ Finset.Icc 1 n := fun t ht ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at ht
      exact Finset.mem_Icc.mpr ⟨ht.1.1, ht.1.2.trans (min_le_left n r)⟩
    have hc : T.card ≤ n := (Finset.card_le_card hsub_T).trans (by simp)
    exact_mod_cast hc
  have hterm : ∀ t ∈ T,
      ((n.choose t : ℝ) ^ 2) * Real.exp (-((t : ℝ) ^ 2) / (2 * (r : ℝ))) ≤
        Real.exp (-2 * δ * (n : ℝ)) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    have htn_le1 : (t : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr (ht.1.2.trans (min_le_left n r)))
    have htn_gt : (1 - ε) ^ 2 * α < (t : ℝ) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]
      have h1 : (1 - ε) ^ 2 * α * (n : ℝ) ≤ (1 - ε) * (r : ℝ) := by
        have := mul_le_mul_of_nonneg_left hr_lo h1mε_pos.le
        linarith [show (1 - ε) * ((1 - ε) * α * (n : ℝ)) = (1 - ε) ^ 2 * α * (n : ℝ) by ring]
      exact h1.trans_lt ht.2
    have hent : Real.binEntropy ((t : ℝ) / (n : ℝ)) ≤ Real.binEntropy ((1 - ε) ^ 2 * α) :=
      (Real.binEntropy_strictAntiOn
        (by simp only [Set.mem_Icc]; exact ⟨by linarith, (htn_gt.trans_le htn_le1).le⟩)
        (by simp only [Set.mem_Icc]; exact ⟨by linarith, htn_le1⟩) htn_gt).le
    have hchoose2 : ((n.choose t : ℝ) ^ 2) ≤
        Real.exp (2 * (n : ℝ) * Real.binEntropy ((1 - ε) ^ 2 * α)) := by
      calc
        ((n.choose t : ℝ) ^ 2)
          ≤ (Real.exp ((n : ℝ) * Real.binEntropy ((t : ℝ) / (n : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (nat_choose_le_exp_mul_binEntropy n t) 2
        _ = Real.exp (2 * (n : ℝ) * Real.binEntropy ((t : ℝ) / (n : ℝ))) := by
            rw [sq, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (2 * (n : ℝ) * Real.binEntropy ((1 - ε) ^ 2 * α)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hent (by positivity))
    have hexp_tail : Real.exp (-((t : ℝ) ^ 2) / (2 * (r : ℝ))) ≤
        Real.exp (-(1 - ε) ^ 3 * α * (n : ℝ) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : ((1 - ε) * (r : ℝ)) ^ 2 / (2 * (r : ℝ)) ≤ (t : ℝ) ^ 2 / (2 * (r : ℝ)) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht.2.le 2) (by positivity)
      have hsimp : ((1 - ε) * (r : ℝ)) ^ 2 / (2 * (r : ℝ)) = (1 - ε) ^ 2 * (r : ℝ) / 2 := by
        field_simp [hr_pos.ne']
      have hcube : (1 - ε) ^ 3 * α * (n : ℝ) / 2 ≤ (1 - ε) ^ 2 * (r : ℝ) / 2 := by
        have := mul_le_mul_of_nonneg_left hr_lo (sq_nonneg (1 - ε))
        linarith [show (1 - ε) ^ 2 * ((1 - ε) * α * (n : ℝ)) =
          (1 - ε) ^ 3 * α * (n : ℝ) by ring]
      have hl : -((t : ℝ) ^ 2) / (2 * (r : ℝ)) = -((t : ℝ) ^ 2 / (2 * (r : ℝ))) := neg_div _ _
      have hr' : -(1 - ε) ^ 3 * α * (n : ℝ) / 2 = -((1 - ε) ^ 3 * α * (n : ℝ) / 2) := by ring
      linarith
    calc
      ((n.choose t : ℝ) ^ 2) * Real.exp (-((t : ℝ) ^ 2) / (2 * (r : ℝ)))
        ≤ Real.exp (2 * (n : ℝ) * Real.binEntropy ((1 - ε) ^ 2 * α)) *
            Real.exp (-(1 - ε) ^ 3 * α * (n : ℝ) / 2) :=
          mul_le_mul hchoose2 hexp_tail (Real.exp_nonneg _) (by positivity)
      _ = Real.exp (g ε * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; dsimp only [g]; ring
      _ ≤ Real.exp (-2 * δ * (n : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp only [δ]; linarith) hn_pos.le)
  have hpoly_le1 : Real.sqrt (Real.exp 1) * (n : ℝ) * Real.exp (-δ * (n : ℝ)) ≤ 1 :=
    (hN_poly n ((le_max_left _ _).trans hn)).le
  calc
    (uniformEdgeColoringMeasure n r).real
        {c | (1 - ε) * (r : ℝ) < rainbowPlanarMatchingRV n r c}
      ≤ Real.sqrt (Real.exp 1) * ∑ t ∈ T,
          ((n.choose t : ℝ) ^ 2) * Real.exp (-((t : ℝ) ^ 2) / (2 * (r : ℝ))) :=
        uniformEdgeColoringMeasure_real_gt_le_sum hr1 (by positivity)
    _ ≤ Real.sqrt (Real.exp 1) * ∑ _t ∈ T, Real.exp (-2 * δ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.exp 1) * (T.card : ℝ) * Real.exp (-2 * δ * (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ Real.sqrt (Real.exp 1) * (n : ℝ) * Real.exp (-2 * δ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard_T (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
    _ = (Real.sqrt (Real.exp 1) * (n : ℝ) * Real.exp (-δ * (n : ℝ))) *
          Real.exp (-δ * (n : ℝ)) := by
        rw [mul_assoc _ _ (Real.exp (-δ * (n : ℝ))), ← Real.exp_add]; congr 2; ring
    _ ≤ 1 * Real.exp (-δ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hpoly_le1 (Real.exp_nonneg _)
    _ = Real.exp (-δ * (n : ℝ)) := one_mul _

private theorem lower_deviation_exp_log_four {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {α β₁' : ℝ} (hβ₁'0 : 0 ≤ β₁') (hβ₁'1 : β₁' ≤ 1)
    (hβ₁'_prod : (2 : ℝ) ^ (α + 1) * β₁' ≤ 1 / 4)
    (hr_close : |(r : ℝ) - α * (n : ℝ)| ≤ 1) :
    (uniformEdgeColoringMeasure n r).real
      {c | rainbowPlanarMatchingRV n r c ≤ β₁' * (r : ℝ)} ≤
      Real.exp (-Real.log 4 * (n : ℝ)) := by
  have hr_ub : (r : ℝ) ≤ (α + 1) * (n : ℝ) := by
    have hhi : (r : ℝ) ≤ α * (n : ℝ) + 1 := by linarith [(abs_le.mp hr_close).2]
    have hn1_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have h2r : (2 : ℝ) ^ r ≤ ((2 : ℝ) ^ (α + 1)) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_natCast ((2 : ℝ) ^ (α + 1)) n,
      ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_ub
  calc
    (uniformEdgeColoringMeasure n r).real
        {c | rainbowPlanarMatchingRV n r c ≤ β₁' * (r : ℝ)}
      ≤ (2 : ℝ) ^ r * β₁' ^ n :=
        uniformEdgeColoringMeasure_real_le_mul_le_two_pow hn hr hβ₁'0 hβ₁'1
    _ ≤ ((2 : ℝ) ^ (α + 1)) ^ n * β₁' ^ n := mul_le_mul_of_nonneg_right h2r (by positivity)
    _ = ((2 : ℝ) ^ (α + 1) * β₁') ^ n := (mul_pow _ _ _).symm
    _ ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hβ₁'_prod n
    _ = Real.exp (-Real.log 4 * (n : ℝ)) := by
        have h4 : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
        rw [h4, ← Real.exp_nat_mul]; ring_nf

/-- **Asymptotic concentration, expectation, and variance bounds for $R_n$**: for every
`α > criticalRainbowAlpha`, there exist constants `0 < β₁ ≤ β₂ < 1`, `0 < β₃`, and `N₀ ≥ 1` such
that for all `n ≥ N₀` and `|(r : ℝ) - α * n| ≤ 1`, `1 ≤ r`,
`P(β₁ * r ≤ R_n ≤ β₂ * r) ≥ 1 - exp (-β₃ * n)`, `β₁ * r ≤ E[R_n] ≤ β₂ * r`, and
`Var(R_n) ≤ 2 * E[R_n]`. -/
theorem rainbowPlanarMatchingRV_concentration_and_mean_bounds {α : ℝ}
    (hα : criticalRainbowAlpha < α) :
    ∃ (β₁ β₂ β₃ : ℝ) (N₀ : ℕ), 0 < β₁ ∧ β₁ ≤ β₂ ∧ β₂ < 1 ∧ 0 < β₃ ∧ 1 ≤ N₀ ∧
      ∀ n ≥ N₀, ∀ r : ℕ, |(r : ℝ) - α * (n : ℝ)| ≤ 1 →
        1 ≤ r ∧ 1 - Real.exp (-β₃ * (n : ℝ)) ≤ (uniformEdgeColoringMeasure n r).real
          {c | β₁ * (r : ℝ) ≤ rainbowPlanarMatchingRV n r c ∧
            rainbowPlanarMatchingRV n r c ≤ β₂ * (r : ℝ)} ∧
        β₁ * (r : ℝ) ≤ ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) ∧
        ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) ≤ β₂ * (r : ℝ) ∧
        variance (rainbowPlanarMatchingRV n r) (uniformEdgeColoringMeasure n r) ≤
          2 * ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) := by
  obtain ⟨β₂', δ, N₁, hβ₂'0, hβ₂'1, hδ, hN₁, hup⟩ :=
    exists_upper_deviation_rainbowPlanarMatchingRV hα
  set β₁' : ℝ := min (β₂' / 2) (1 / (4 * (2 : ℝ) ^ (α + 1)))
  have hβ₁'0 : 0 < β₁' := lt_min (by positivity) (by positivity)
  have hβ₁'_lt_β₂' : β₁' < β₂' := (min_le_left _ _).trans_lt (by linarith)
  set γ₀ : ℝ := min δ (Real.log 4)
  have hγ₀ : 0 < γ₀ := lt_min hδ (Real.log_pos (by norm_num))
  set β₃ : ℝ := γ₀ / 2
  have hβ₃ : 0 < β₃ := by dsimp only [β₃]; positivity
  set β₁ : ℝ := β₁' / 2; set β₂ : ℝ := (β₂' + 1) / 2
  set η_tail : ℝ := min (1 / 2) ((1 - β₂') / 2)
  have hη_tail : 0 < η_tail := lt_min (by norm_num) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (Real.log 2 / β₃) (Real.log (1 / η_tail) / β₃))
  refine ⟨β₁, β₂, β₃, max N₁ N₂, by dsimp only [β₁]; positivity, by dsimp only [β₁, β₂]; linarith,
    by dsimp only [β₂]; linarith, hβ₃, hN₁.trans (le_max_left _ _), fun n hn r hr_close ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
  have hn_ge1 : 1 ≤ n := hN₁.trans hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_ge1
  obtain ⟨hr1, hup_n⟩ := hup n hn1 r hr_close
  let _ : IsProbabilityMeasure (uniformEdgeColoringMeasure n r) :=
    isProbabilityMeasure_uniformEdgeColoringMeasure n hr1
  have hprod_le : (2 : ℝ) ^ (α + 1) * β₁' ≤ 1 / 4 := by
    have hle : β₁' ≤ 1 / (4 * (2 : ℝ) ^ (α + 1)) := min_le_right _ _
    have hp : 0 < (2 : ℝ) ^ (α + 1) := by positivity
    have := mul_le_mul_of_nonneg_left hle hp.le; field_simp [hp.ne'] at this ⊢; linarith
  have hlo_n := lower_deviation_exp_log_four hn_ge1 hr1 hβ₁'0.le
    (hβ₁'_lt_β₂'.trans hβ₂'1).le hprod_le hr_close
  have hlog2_le : Real.log 2 ≤ β₃ * (n : ℝ) := by
    have hlt := (le_max_left _ _).trans_lt (hN₂.trans_le (Nat.cast_le.mpr hn2))
    linarith [(div_lt_iff₀ hβ₃).mp hlt]
  have hexp_tail_le_η : Real.exp (-β₃ * (n : ℝ)) ≤ η_tail := by
    have hlt := (le_max_right _ _).trans_lt (hN₂.trans_le (Nat.cast_le.mpr hn2))
    have hmul : Real.log (1 / η_tail) ≤ β₃ * (n : ℝ) := by linarith [(div_lt_iff₀ hβ₃).mp hlt]
    exact (Real.exp_le_exp.mpr (by linarith : -β₃ * (n : ℝ) ≤ -Real.log (1 / η_tail))).trans_eq
      (by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hη_tail])
  let A' : Set ((completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :=
    {c | β₁' * (r : ℝ) ≤ rainbowPlanarMatchingRV n r c ∧
      rainbowPlanarMatchingRV n r c ≤ β₂' * (r : ℝ)}
  have hA'_meas : MeasurableSet A' := (Set.toFinite _).measurableSet
  have hbad_le : (uniformEdgeColoringMeasure n r).real A'ᶜ ≤ Real.exp (-β₃ * (n : ℝ)) := by
    have hcompl_sub : A'ᶜ ⊆ {c | rainbowPlanarMatchingRV n r c ≤ β₁' * (r : ℝ)} ∪
        {c | β₂' * (r : ℝ) < rainbowPlanarMatchingRV n r c} := fun c hc ↦ by
      simp only [A', Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hc
      exact hc.elim (fun h ↦ Or.inl h.le) Or.inr
    have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right δ (Real.log 4))) hn_pos.le)
    have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left δ (Real.log 4))) hn_pos.le)
    have h2_le_exp : (2 : ℝ) ≤ Real.exp (β₃ * (n : ℝ)) :=
      (Real.exp_log (by norm_num)).symm.trans_le (Real.exp_le_exp.mpr hlog2_le)
    calc
      (uniformEdgeColoringMeasure n r).real A'ᶜ
        ≤ (uniformEdgeColoringMeasure n r).real
            ({c | rainbowPlanarMatchingRV n r c ≤ β₁' * (r : ℝ)} ∪
              {c | β₂' * (r : ℝ) < rainbowPlanarMatchingRV n r c}) :=
          measureReal_mono hcompl_sub (measure_ne_top _ _)
      _ ≤ (uniformEdgeColoringMeasure n r).real
            {c | rainbowPlanarMatchingRV n r c ≤ β₁' * (r : ℝ)} +
          (uniformEdgeColoringMeasure n r).real
            {c | β₂' * (r : ℝ) < rainbowPlanarMatchingRV n r c} := measureReal_union_le _ _
      _ ≤ Real.exp (-γ₀ * (n : ℝ)) + Real.exp (-γ₀ * (n : ℝ)) :=
          add_le_add (hlo_n.trans h1) (hup_n.trans h2)
      _ = 2 * (Real.exp (-β₃ * (n : ℝ)) * Real.exp (-β₃ * (n : ℝ))) := by
          rw [← two_mul, ← Real.exp_add]; congr 2; dsimp only [β₃]; ring
      _ ≤ Real.exp (β₃ * (n : ℝ)) * (Real.exp (-β₃ * (n : ℝ)) * Real.exp (-β₃ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right h2_le_exp (by positivity)
      _ = Real.exp (-β₃ * (n : ℝ)) := by
          rw [← mul_assoc, ← Real.exp_add, show β₃ * (n : ℝ) + -β₃ * (n : ℝ) = 0 by ring,
            Real.exp_zero, one_mul]
  have hprob_A' : 1 - Real.exp (-β₃ * (n : ℝ)) ≤ (uniformEdgeColoringMeasure n r).real A' := by
    linarith [probReal_compl_eq_one_sub (μ := uniformEdgeColoringMeasure n r) hA'_meas]
  have hprob_main : 1 - Real.exp (-β₃ * (n : ℝ)) ≤ (uniformEdgeColoringMeasure n r).real
      {c | β₁ * (r : ℝ) ≤ rainbowPlanarMatchingRV n r c ∧
        rainbowPlanarMatchingRV n r c ≤ β₂ * (r : ℝ)} :=
    hprob_A'.trans (measureReal_mono (fun _ hc ↦
      ⟨(mul_le_mul_of_nonneg_right (by dsimp only [β₁]; linarith) (Nat.cast_nonneg r)).trans hc.1,
       hc.2.trans (mul_le_mul_of_nonneg_right (by dsimp only [β₂]; linarith) (Nat.cast_nonneg r))⟩)
      (measure_ne_top _ _))
  have hmean_lo :
      β₁ * (r : ℝ) ≤ ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) := by
    have hint_lo : (uniformEdgeColoringMeasure n r).real A' * (β₁' * (r : ℝ)) ≤
        ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) := by
      rw [← smul_eq_mul, ← integral_indicator_const _ hA'_meas]
      exact integral_mono ((integrable_const _).indicator hA'_meas)
        (integrable_rainbowPlanarMatchingRV n r) fun c ↦ by
          by_cases hc : c ∈ A' <;> [rw [Set.indicator_of_mem hc]; rw [Set.indicator_of_notMem hc]]
          · exact hc.1
          · exact rainbowPlanarMatchingRV_nonneg c
    have hprob_half : 1 / 2 ≤ (uniformEdgeColoringMeasure n r).real A' := by
      linarith [hexp_tail_le_η.trans (min_le_left (1 / 2) ((1 - β₂') / 2))]
    have hmul := mul_le_mul_of_nonneg_right hprob_half (mul_nonneg hβ₁'0.le (Nat.cast_nonneg r))
    linarith [show (1 / 2 : ℝ) * (β₁' * (r : ℝ)) = β₁ * (r : ℝ) by dsimp only [β₁]; ring]
  have hmean_hi :
      ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) ≤ β₂ * (r : ℝ) := by
    let B : Set ((completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :=
      {c | β₂' * (r : ℝ) < rainbowPlanarMatchingRV n r c}
    have hB_meas : MeasurableSet B := (Set.toFinite _).measurableSet
    have hint_hi : ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) ≤
        β₂' * (r : ℝ) + (uniformEdgeColoringMeasure n r).real B * (r : ℝ) := by
      calc
        ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r)
          ≤ ∫ c, (β₂' * (r : ℝ) + B.indicator (fun _ ↦ (r : ℝ)) c)
              ∂(uniformEdgeColoringMeasure n r) :=
            integral_mono (integrable_rainbowPlanarMatchingRV n r)
              ((integrable_const _).add ((integrable_const _).indicator hB_meas)) fun c ↦ by
                by_cases hc : c ∈ B
                · rw [Set.indicator_of_mem hc]
                  linarith [rainbowPlanarMatchingRV_le_colors c,
                    show 0 ≤ β₂' * (r : ℝ) by positivity]
                · rw [Set.indicator_of_notMem hc, add_zero]; exact le_of_not_gt hc
        _ = (∫ _c, β₂' * (r : ℝ) ∂(uniformEdgeColoringMeasure n r)) +
              ∫ c, B.indicator (fun _ ↦ (r : ℝ)) c ∂(uniformEdgeColoringMeasure n r) :=
            integral_add (integrable_const _) ((integrable_const _).indicator hB_meas)
        _ = β₂' * (r : ℝ) + (uniformEdgeColoringMeasure n r).real B * (r : ℝ) := by
            rw [integral_const, probReal_univ, one_smul, integral_indicator_const _ hB_meas,
              smul_eq_mul]
    have hB_sub : B ⊆ A'ᶜ := fun _ hc hA ↦ not_lt_of_ge hA.2 hc
    have hB_gap : (uniformEdgeColoringMeasure n r).real B ≤ (1 - β₂') / 2 :=
      ((measureReal_mono hB_sub (measure_ne_top _ _)).trans
        hbad_le).trans (hexp_tail_le_η.trans (min_le_right _ _))
    have hmul := mul_le_mul_of_nonneg_right hB_gap (Nat.cast_nonneg r)
    linarith [show β₂' * (r : ℝ) + ((1 - β₂') / 2) * (r : ℝ) = β₂ * (r : ℝ) by
      dsimp only [β₂]; ring]
  exact ⟨hr1, hprob_main, hmean_lo, hmean_hi,
    variance_rainbowPlanarMatchingRV_le_two_mul_integral n r⟩

/-- Existential threshold form: there exists `α₀ ∈ (0, 1)` such that for every `α > α₀`, there are
constants `0 < β₁ ≤ β₂ < 1`, `0 < β₃`, and `N₀ ≥ 1` for which concentration, linear expectation
bounds, and `Var(R_n) ≤ 2 E[R_n]` hold for all `n ≥ N₀` and `|(r : ℝ) - α * n| ≤ 1`. -/
theorem exists_threshold_rainbowPlanarMatchingRV_concentration :
    ∃ α₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ α > α₀, ∃ (β₁ β₂ β₃ : ℝ) (N₀ : ℕ),
      0 < β₁ ∧ β₁ ≤ β₂ ∧ β₂ < 1 ∧ 0 < β₃ ∧ 1 ≤ N₀ ∧
      ∀ n ≥ N₀, ∀ r : ℕ, |(r : ℝ) - α * (n : ℝ)| ≤ 1 →
        1 ≤ r ∧ 1 - Real.exp (-β₃ * (n : ℝ)) ≤ (uniformEdgeColoringMeasure n r).real
          {c | β₁ * (r : ℝ) ≤ rainbowPlanarMatchingRV n r c ∧
            rainbowPlanarMatchingRV n r c ≤ β₂ * (r : ℝ)} ∧
        β₁ * (r : ℝ) ≤ ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) ∧
        ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) ≤ β₂ * (r : ℝ) ∧
        variance (rainbowPlanarMatchingRV n r) (uniformEdgeColoringMeasure n r) ≤
          2 * ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) :=
  ⟨criticalRainbowAlpha, criticalRainbowAlpha_mem_Ioo,
   fun _ hα ↦ rainbowPlanarMatchingRV_concentration_and_mean_bounds hα⟩

/-- Exact `r = α * n` specialization of `exists_threshold_rainbowPlanarMatchingRV_concentration`. -/
theorem exists_threshold_rainbowPlanarMatchingRV_concentration_exact :
    ∃ α₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ α > α₀, ∃ (β₁ β₂ β₃ : ℝ) (N₀ : ℕ),
      0 < β₁ ∧ β₁ ≤ β₂ ∧ β₂ < 1 ∧ 0 < β₃ ∧ 1 ≤ N₀ ∧
      ∀ n ≥ N₀, ∀ r : ℕ, (r : ℝ) = α * (n : ℝ) →
        1 ≤ r ∧ 1 - Real.exp (-β₃ * (n : ℝ)) ≤ (uniformEdgeColoringMeasure n r).real
          {c | β₁ * (r : ℝ) ≤ rainbowPlanarMatchingRV n r c ∧
            rainbowPlanarMatchingRV n r c ≤ β₂ * (r : ℝ)} ∧
        β₁ * (r : ℝ) ≤ ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) ∧
        ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) ≤ β₂ * (r : ℝ) ∧
        variance (rainbowPlanarMatchingRV n r) (uniformEdgeColoringMeasure n r) ≤
          2 * ∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) := by
  obtain ⟨α₀, hα₀, hmain⟩ := exists_threshold_rainbowPlanarMatchingRV_concentration
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  obtain ⟨β₁, β₂, β₃, N₀, h1, h2, h3, h4, h5, hbound⟩ := hmain α hα
  exact ⟨β₁, β₂, β₃, N₀, h1, h2, h3, h4, h5, fun n hn r hrα ↦ hbound n hn r (by simp [hrα])⟩

/-- Floor-schedule specialization `r = ⌊α * n⌋₊` valid unconditionally for every real `α > α₀` and
every `n ≥ N₀`. -/
theorem exists_threshold_rainbowPlanarMatchingRV_concentration_floor :
    ∃ α₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ α > α₀, ∃ (β₁ β₂ β₃ : ℝ) (N₀ : ℕ),
      0 < β₁ ∧ β₁ ≤ β₂ ∧ β₂ < 1 ∧ 0 < β₃ ∧ 1 ≤ N₀ ∧ ∀ n ≥ N₀,
        1 ≤ ⌊α * (n : ℝ)⌋₊ ∧
        1 - Real.exp (-β₃ * (n : ℝ)) ≤ (uniformEdgeColoringMeasure n ⌊α * (n : ℝ)⌋₊).real
          {c | β₁ * (⌊α * (n : ℝ)⌋₊ : ℝ) ≤ rainbowPlanarMatchingRV n ⌊α * (n : ℝ)⌋₊ c ∧
            rainbowPlanarMatchingRV n ⌊α * (n : ℝ)⌋₊ c ≤ β₂ * (⌊α * (n : ℝ)⌋₊ : ℝ)} ∧
        β₁ * (⌊α * (n : ℝ)⌋₊ : ℝ) ≤ ∫ c, rainbowPlanarMatchingRV n ⌊α * (n : ℝ)⌋₊ c
          ∂(uniformEdgeColoringMeasure n ⌊α * (n : ℝ)⌋₊) ∧
        ∫ c, rainbowPlanarMatchingRV n ⌊α * (n : ℝ)⌋₊ c
          ∂(uniformEdgeColoringMeasure n ⌊α * (n : ℝ)⌋₊) ≤ β₂ * (⌊α * (n : ℝ)⌋₊ : ℝ) ∧
        variance (rainbowPlanarMatchingRV n ⌊α * (n : ℝ)⌋₊)
            (uniformEdgeColoringMeasure n ⌊α * (n : ℝ)⌋₊) ≤
          2 * ∫ c, rainbowPlanarMatchingRV n ⌊α * (n : ℝ)⌋₊ c
            ∂(uniformEdgeColoringMeasure n ⌊α * (n : ℝ)⌋₊) := by
  obtain ⟨α₀, hα₀, hmain⟩ := exists_threshold_rainbowPlanarMatchingRV_concentration
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  obtain ⟨β₁, β₂, β₃, N₀, h1, h2, h3, h4, h5, hbound⟩ := hmain α hα
  refine ⟨β₁, β₂, β₃, N₀, h1, h2, h3, h4, h5, fun n hn ↦ hbound n hn ⌊α * (n : ℝ)⌋₊ ?_⟩
  have hnn : 0 ≤ α * (n : ℝ) := mul_nonneg (hα₀.1.trans hα).le (Nat.cast_nonneg n)
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (α * (n : ℝ))],
    by linarith [Nat.floor_le hnn]⟩

/-- Intended-domain non-vacuity witness at `α = 1` (`r = n`): `criticalRainbowAlpha < 1` and there
exist constants `0 < β₁ ≤ β₂ < 1`, `0 < β₃`, and `N₀ ≥ 1` such that for all `n ≥ N₀`,
`rainbowPlanarMatchingRV n n` satisfies exponential concentration, two-sided linear expectation
bounds, and `Var(R_n) ≤ 2 E[R_n]`. -/
theorem exists_witness_rainbowPlanarMatchingRV_concentration_at_one :
    criticalRainbowAlpha < 1 ∧ ∃ (β₁ β₂ β₃ : ℝ) (N₀ : ℕ),
      0 < β₁ ∧ β₁ ≤ β₂ ∧ β₂ < 1 ∧ 0 < β₃ ∧ 1 ≤ N₀ ∧ ∀ n ≥ N₀,
        1 - Real.exp (-β₃ * (n : ℝ)) ≤ (uniformEdgeColoringMeasure n n).real
          {c | β₁ * (n : ℝ) ≤ rainbowPlanarMatchingRV n n c ∧
            rainbowPlanarMatchingRV n n c ≤ β₂ * (n : ℝ)} ∧
        β₁ * (n : ℝ) ≤ ∫ c, rainbowPlanarMatchingRV n n c ∂(uniformEdgeColoringMeasure n n) ∧
        ∫ c, rainbowPlanarMatchingRV n n c ∂(uniformEdgeColoringMeasure n n) ≤ β₂ * (n : ℝ) ∧
        variance (rainbowPlanarMatchingRV n n) (uniformEdgeColoringMeasure n n) ≤
          2 * ∫ c, rainbowPlanarMatchingRV n n c ∂(uniformEdgeColoringMeasure n n) := by
  have hlt1 : criticalRainbowAlpha < 1 := criticalRainbowAlpha_mem_Ioo.2
  obtain ⟨β₁, β₂, β₃, N₀, h1, h2, h3, h4, h5, hbound⟩ :=
    rainbowPlanarMatchingRV_concentration_and_mean_bounds hlt1
  refine ⟨hlt1, β₁, β₂, β₃, N₀, h1, h2, h3, h4, h5, fun n hn ↦ ?_⟩
  have h := hbound n hn n (by simp)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- On $K_{1,1}$ with `1` color, every edge-labeling has maximum rainbow planar matching size
`1`. -/
theorem rainbowPlanarMatchingRV_one_one
    (c : (completeBipartiteGraph (Fin 1) (Fin 1)).EdgeLabeling (Fin 1)) :
    rainbowPlanarMatchingRV 1 1 c = 1 := by
  refine le_antisymm (by simpa using rainbowPlanarMatchingRV_le_nat c) ?_
  rw [rainbowPlanarMatchingRV_apply]
  exact_mod_cast one_le_maxRainbowPlanarMatchingSize c

/-- Small-$n$ counterexample showing necessity of an asymptotic threshold `n ≥ N₀`: for every
`α₀ ∈ (0, 1)`, taking `α = 1 > α₀`, `n = 1`, `r = 1` satisfies `1 ≤ n`, `1 ≤ r`, and
`(r : ℝ) = α * n` exactly, yet for any `β₁ : ℝ`, `β₂ < 1`, and `0 < β₃`, both
`P(β₁ r ≤ R_1 ≤ β₂ r) ≥ 1 - exp (-β₃ * 1)` and `E[R_1] ≤ β₂ r` fail. -/
theorem not_unconditional_all_n_rainbowPlanarMatchingRV_upper :
    ∀ α₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ α > α₀, ∃ n r : ℕ, 1 ≤ n ∧ 1 ≤ r ∧ (r : ℝ) = α * (n : ℝ) ∧
      ∀ (β₁ β₂ β₃ : ℝ), β₂ < 1 → 0 < β₃ →
        (uniformEdgeColoringMeasure n r).real
          {c | β₁ * (r : ℝ) ≤ rainbowPlanarMatchingRV n r c ∧
            rainbowPlanarMatchingRV n r c ≤ β₂ * (r : ℝ)} < 1 - Real.exp (-β₃ * (n : ℝ)) ∧
        ¬ (∫ c, rainbowPlanarMatchingRV n r c ∂(uniformEdgeColoringMeasure n r) ≤
          β₂ * (r : ℝ)) := by
  intro α₀ hα₀
  refine ⟨1, hα₀.2, 1, 1, le_rfl, le_rfl, by norm_num, fun β₁ β₂ β₃ hβ₂ hβ₃ ↦ ?_⟩
  let _ : IsProbabilityMeasure (uniformEdgeColoringMeasure 1 1) :=
    isProbabilityMeasure_uniformEdgeColoringMeasure 1 le_rfl
  have hempty : {c : (completeBipartiteGraph (Fin 1) (Fin 1)).EdgeLabeling (Fin 1) |
      β₁ * ((1 : ℕ) : ℝ) ≤ rainbowPlanarMatchingRV 1 1 c ∧
        rainbowPlanarMatchingRV 1 1 c ≤ β₂ * ((1 : ℕ) : ℝ)} = ∅ := by
    ext c
    rw [Set.mem_ofPred_eq, rainbowPlanarMatchingRV_one_one c, Nat.cast_one, mul_one, mul_one]
    simp only [Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ ↦ by linarith
  have hexp_lt1 : Real.exp (-β₃ * ((1 : ℕ) : ℝ)) < 1 := by
    rw [Nat.cast_one, mul_one, Real.exp_lt_one_iff]; linarith
  have hint_eq1 : ∫ c, rainbowPlanarMatchingRV 1 1 c ∂(uniformEdgeColoringMeasure 1 1) = 1 := by
    rw [funext rainbowPlanarMatchingRV_one_one]; simp
  refine ⟨?_, ?_⟩
  · rw [hempty, measureReal_empty]; linarith
  · rw [hint_eq1, Nat.cast_one, mul_one]; linarith

end CriticalThresholdAndMainTheorem

end Papers.arxiv_2301_04798
