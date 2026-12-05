module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyi Chen, Shitong Wu, Wenhao Ye, Huihui
   Wu, Wenyi Zhang, Hao Wu, Bo Bai, "A Constrained BA Algorithm for Rate-Distortion and
   Distortion-Rate Functions", arXiv:2305.02650 (v1), https://arxiv.org/abs/2305.02650. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02650.ConvergenceRD

/-!
# Uniform Multiplier Bounds and Unconditional Theorem 3 Complexity for Rate-Distortion

This module completes the finite-alphabet Rate-Distortion (RD) complexity analysis of Theorem 3
(`\\label{thm: 3}`, lines 757–766 & 1012–1129 of `csiam_main.tex`, `arXiv:2305.02650v1`) along
both exact and $\delta$-inexact Constrained Blahut-Arimoto (CBA) trajectories:

1. **Subset distortion thresholds and uniform multiplier upper bounds**:
   - `Papers.arxiv_2305_02650.subsetMinDistortion`: minimal expected distortion achievable on a
     nonempty reproduction subset $S \subseteq Y$, generalizing `minDistortion` ($S = Y$).
   - `Papers.arxiv_2305_02650.theorem3_rd_multiplier_upper_bound_of_marginal_pos`: closed-form
     logarithmic upper bound on $\lambda^{(k)}$ whenever the output marginals stay bounded away
     from zero ($\forall k, y,\; \eta \le r^{(k)}_y$ with $\eta > 0$).
   - `Papers.arxiv_2305_02650.rdObjective_add_mul_expectedDistortion_eq_rdLagrangian` and
     `Papers.arxiv_2305_02650.toDiscreteChannel_gibbsChannel`: canonical bridges to
     `InformationTheory.rdLagrangian` and `InformationTheory.baChannelStep`.
   - `Papers.arxiv_2305_02650.theorem3_rd_multiplier_upper_bound_uniform` and
     `Papers.arxiv_2305_02650.theorem3_rd_multiplier_upper_bound`: sequential-compactness proof
     that $\sup_{k \ge 0} \lambda^{(k)} \le C < \infty$ uniformly along $\delta$-inexact CBA RD
     trajectories whenever $\delta < D - D_{\min}$ and $\delta < |D - D_S|$ for every nonempty
     $S \subseteq Y$.
   - `Papers.arxiv_2305_02650.theorem3_rd_exact_multiplier_upper_bound`: unconditional multiplier
     upper bound $\sup_{n \ge 0} \lambda^{(n)} \le C < \infty$ along the exact CBA RD trajectory
     `cbaRDMultiplier` for every $D \in (D_{\min}, D_{\max})$ with zero subset-threshold
     restriction.
2. **Unconditional Theorem 3 $\varepsilon$-approximation and end-to-end arithmetic complexity**:
   - `Papers.arxiv_2305_02650.theorem3_rd_inexact_best_rateDistortionFn`: best-iterate error
     bound directly relative to $R(D)$ without an explicit optimizer argument.
   - `Papers.arxiv_2305_02650.theorem3_rd_eps_approx_best` and
     `Papers.arxiv_2305_02650.theorem3_rd_eps_approx_infoTheory`: unconditional best-iterate
     $\varepsilon$-approximation to $R(D)$ and `InformationTheory.rateDistortion` under tolerance
     $\delta \le \varepsilon / (2C)$ for every $D \in (D_{\min}, D_{\max})$ avoiding the finite set
     of subset distortion thresholds $\{D_S \mid \emptyset \ne S \subseteq Y\}$.
   - `Papers.arxiv_2305_02650.theorem3_rd_eps_approx_final`: unconditional final-iterate
     $\varepsilon$-approximation under the tighter tolerance
     $\delta \le \varepsilon / (2(2n + 1)C)$, removing the monotonicity assumption of
     `theorem3_rd_eps_approx`.
   - `Papers.arxiv_2305_02650.theorem3_rd_end_to_end`: end-to-end $\varepsilon$-approximation
     and $O\bigl(\frac{|X||Y|\log |Y|}{\varepsilon}(1 + \log|\log \varepsilon|)\bigr)$ arithmetic
     operation bound directly on an RD instance $(p, d, D)$.
   - `Papers.arxiv_2305_02650.theorem3_rd_exact_eps_approx` and
     `Papers.arxiv_2305_02650.theorem3_rd_exact_end_to_end`: exact-trajectory
     $\varepsilon$-approximation and arithmetic complexity for every $D \in (D_{\min}, D_{\max})$
     without subset-threshold restrictions.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology
open ProbabilityTheory InformationTheory Set Finset Filter

namespace Papers.arxiv_2305_02650

section SubsetMinDistortion

variable {X Y : Type*}

/-- Minimal expected distortion $\sum_{x \in X} p(x) \min_{y \in S} d(x, y)$ achievable by
channels supported on a nonempty reproduction subset `S : Finset Y`. -/
def subsetMinDistortion [Fintype X] (p : X → ℝ) (d : X → Y → ℝ)
    (S : Finset Y) (hS : S.Nonempty) : ℝ :=
  ∑ x : X, p x * S.inf' hS (d x)

/-- Definitional unfolding of `subsetMinDistortion`. -/
lemma subsetMinDistortion_def [Fintype X] (p : X → ℝ) (d : X → Y → ℝ)
    (S : Finset Y) (hS : S.Nonempty) :
    subsetMinDistortion p d S hS = ∑ x : X, p x * S.inf' hS (d x) :=
  rfl

/-- `subsetMinDistortion` on `Finset.univ` coincides with `minDistortion`. -/
lemma subsetMinDistortion_univ [Fintype X] [Fintype Y] [Nonempty Y]
    (p : X → ℝ) (d : X → Y → ℝ) :
    subsetMinDistortion p d Finset.univ Finset.univ_nonempty = minDistortion p d :=
  rfl

end SubsetMinDistortion

section MultiplierBounds

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

private lemma tendsto_finset_sum' {ι α : Type*} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (l : Filter α)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [Nonempty Y] in
private lemma expectedDistortion_sub_subsetMinDistortion {p : X → ℝ} {w : X → Y → ℝ}
    (hw : IsCondChannel w) (d : X → Y → ℝ) (S : Finset Y) (hS : S.Nonempty) :
    expectedDistortion p w d - subsetMinDistortion p d S hS =
      ∑ x : X, p x * ∑ y : Y, w x y * (d x y - S.inf' hS (d x)) := by
  rw [expectedDistortion_def, subsetMinDistortion_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  set mx := S.inf' hS (d x)
  have h1 : (∑ y : Y, p x * w x y * d x y) = p x * ∑ y : Y, w x y * d x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have h2 : p x * mx = p x * ∑ y : Y, w x y * mx := by
    rw [← Finset.sum_mul, (hw x).sum_eq_one, one_mul]
  rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ by ring

private lemma expectedDistortion_sub_minDistortion {p : X → ℝ} {w : X → Y → ℝ}
    (hw : IsCondChannel w) (d : X → Y → ℝ) :
    expectedDistortion p w d - minDistortion p d =
      ∑ x : X, p x * ∑ y : Y,
        w x y * (d x y - Finset.univ.inf' Finset.univ_nonempty (d x)) :=
  expectedDistortion_sub_subsetMinDistortion hw d Finset.univ Finset.univ_nonempty

omit [Fintype X] [Nonempty Y] in
private lemma gibbsChannel_shift_const (r : Y → ℝ) (d : X → Y → ℝ) (lam : ℝ)
    (c : X → ℝ) (x : X) (y : Y) :
    gibbsChannel r d lam x y =
      Real.exp (-lam * (d x y - c x)) * r y /
        ∑ k : Y, Real.exp (-lam * (d x k - c x)) * r k := by
  rw [gibbsChannel_apply]
  have hexp_num : Real.exp (-lam * d x y) * r y =
      Real.exp (-lam * c x) * (Real.exp (-lam * (d x y - c x)) * r y) := by
    have h : -lam * d x y = -lam * c x + -lam * (d x y - c x) := by ring
    rw [h, Real.exp_add]; ring
  have hexp_den : (∑ k : Y, Real.exp (-lam * d x k) * r k) =
      Real.exp (-lam * c x) * ∑ k : Y, Real.exp (-lam * (d x k - c x)) * r k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h : -lam * d x k = -lam * c x + -lam * (d x k - c x) := by ring
    rw [h, Real.exp_add]; ring
  rw [hexp_num, hexp_den, mul_div_mul_left _ _ (Real.exp_pos _).ne']

omit [Fintype X] in
private lemma gibbsChannel_shift_row (r : Y → ℝ) (d : X → Y → ℝ) (lam : ℝ) (x : X) (y : Y) :
    gibbsChannel r d lam x y =
      Real.exp (-lam * (d x y - Finset.univ.inf' Finset.univ_nonempty (d x))) * r y /
        ∑ k : Y, Real.exp (-lam * (d x k - Finset.univ.inf' Finset.univ_nonempty (d x))) * r k :=
  gibbsChannel_shift_const r d lam (fun z ↦ Finset.univ.inf' Finset.univ_nonempty (d z)) x y

private lemma exists_pos_row_gap_of_minDistortion_lt_maxDistortion {p : X → ℝ}
    (hp : IsProbDist p) {d : X → Y → ℝ} (hdist : minDistortion p d < maxDistortion p d) :
    ∃ (x : X) (y : Y), 0 < p x ∧ Finset.univ.inf' Finset.univ_nonempty (d x) < d x y := by
  by_contra hno
  push Not at hno
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hle : maxDistortion p d ≤ minDistortion p d := by
    calc maxDistortion p d
        ≤ ∑ x : X, p x * d x y₀ := Finset.inf'_le _ (Finset.mem_univ y₀)
      _ = ∑ x : X, p x * Finset.univ.inf' Finset.univ_nonempty (d x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rcases (hp.nonneg x).eq_or_lt with hp0 | hpx
          · simp [← hp0]
          · have hle' := hno x y₀ hpx
            have hge' := Finset.inf'_le (d x) (Finset.mem_univ y₀)
            rw [le_antisymm hle' hge']
      _ = minDistortion p d := rfl
  linarith

omit [Nonempty Y] in
private lemma le_subsetMinDistortion_of_gibbs_tendsto {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {r_seq : ℕ → Y → ℝ} (hr_prob : ∀ m, IsProbDist (r_seq m))
    {lam_seq : ℕ → ℝ} (hlam : Tendsto lam_seq atTop atTop)
    {rLim : Y → ℝ} (_hrLim_prob : IsProbDist rLim)
    (hr_tendsto : ∀ y, Tendsto (fun m ↦ r_seq m y) atTop (𝓝 (rLim y)))
    {S : Finset Y} (hS : S.Nonempty) (hS_eq : ∀ y, y ∈ S ↔ 0 < rLim y) {c : ℝ}
    (hc : ∀ m, c ≤ expectedDistortion p (gibbsChannel (r_seq m) d (lam_seq m)) d) :
    c ≤ subsetMinDistortion p d S hS := by
  classical
  have hrow_ub_tendsto : ∀ x : X,
      Tendsto
        (fun m ↦ p x * ∑ y ∈ Finset.univ.filter (fun y : Y ↦ S.inf' hS (d x) < d x y),
          gibbsChannel (r_seq m) d (lam_seq m) x y * (d x y - S.inf' hS (d x)))
        atTop (𝓝 0) := by
    intro x
    set mS := S.inf' hS (d x)
    obtain ⟨yx, hyx_mem, hyx_eq⟩ := Finset.exists_mem_eq_inf' hS (d x)
    have hyx_pos : 0 < rLim yx := (hS_eq yx).mp hyx_mem
    have hterm_tendsto : ∀ y ∈ Finset.univ.filter (fun y : Y ↦ mS < d x y),
        Tendsto
          (fun m ↦ gibbsChannel (r_seq m) d (lam_seq m) x y * (d x y - mS))
          atTop (𝓝 0) := by
      intro y hy
      have hdiff_pos : 0 < d x y - mS := sub_pos.mpr (Finset.mem_filter.mp hy).2
      have hexp_tendsto :
          Tendsto (fun m ↦ Real.exp (-lam_seq m * (d x y - mS))) atTop (𝓝 0) := by
        have hneg : Tendsto (fun m ↦ -lam_seq m * (d x y - mS)) atTop atBot :=
          (Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hdiff_pos) hlam).congr
            fun m ↦ by ring
        exact Real.tendsto_exp_atBot.comp hneg
      have hnum_tendsto :
          Tendsto
            (fun m ↦ Real.exp (-lam_seq m * (d x y - mS)) * r_seq m y * (d x y - mS))
            atTop (𝓝 0) := by
        simpa using (hexp_tendsto.mul (hr_tendsto y)).mul_const (d x y - mS)
      have hden_ev : ∀ᶠ m in atTop,
          rLim yx / 2 ≤
            ∑ k : Y, Real.exp (-lam_seq m * (d x k - mS)) * r_seq m k := by
        have hev1 : ∀ᶠ m in atTop, rLim yx / 2 < r_seq m yx :=
          (hr_tendsto yx).eventually (lt_mem_nhds (by linarith))
        filter_upwards [hev1] with m hm
        have hterm_yx :
            Real.exp (-lam_seq m * (d x yx - mS)) * r_seq m yx = r_seq m yx := by
          have hd_yx : d x yx - mS = 0 := sub_eq_zero.mpr hyx_eq.symm
          rw [hd_yx, mul_zero, Real.exp_zero, one_mul]
        calc rLim yx / 2 ≤ r_seq m yx := hm.le
          _ = Real.exp (-lam_seq m * (d x yx - mS)) * r_seq m yx := hterm_yx.symm
          _ ≤ ∑ k : Y, Real.exp (-lam_seq m * (d x k - mS)) * r_seq m k :=
              Finset.single_le_sum
                (f := fun k : Y ↦ Real.exp (-lam_seq m * (d x k - mS)) * r_seq m k)
                (fun k _ ↦ mul_nonneg (Real.exp_pos _).le ((hr_prob m).nonneg k))
                (Finset.mem_univ yx)
      have hnn_ev : ∀ᶠ m in atTop,
          0 ≤ gibbsChannel (r_seq m) d (lam_seq m) x y * (d x y - mS) :=
        Filter.Eventually.of_forall fun m ↦
          mul_nonneg ((isCondChannel_gibbsChannel (hr_prob m) d (lam_seq m) x).nonneg y)
            hdiff_pos.le
      have hub_ev : ∀ᶠ m in atTop,
          gibbsChannel (r_seq m) d (lam_seq m) x y * (d x y - mS) ≤
            (Real.exp (-lam_seq m * (d x y - mS)) * r_seq m y * (d x y - mS)) / (rLim yx / 2) := by
        filter_upwards [hden_ev] with m hden
        rw [gibbsChannel_shift_const (r_seq m) d (lam_seq m) (fun z ↦ S.inf' hS (d z)) x y]
        have hnum_nn : 0 ≤ Real.exp (-lam_seq m * (d x y - mS)) * r_seq m y :=
          mul_nonneg (Real.exp_pos _).le ((hr_prob m).nonneg y)
        have hdiv := div_le_div_of_nonneg_left hnum_nn (by linarith) hden
        calc (Real.exp (-lam_seq m * (d x y - mS)) * r_seq m y /
                ∑ k : Y, Real.exp (-lam_seq m * (d x k - mS)) * r_seq m k) * (d x y - mS)
            ≤ (Real.exp (-lam_seq m * (d x y - mS)) * r_seq m y / (rLim yx / 2)) *
                (d x y - mS) :=
              mul_le_mul_of_nonneg_right hdiv hdiff_pos.le
          _ = (Real.exp (-lam_seq m * (d x y - mS)) * r_seq m y * (d x y - mS)) /
                (rLim yx / 2) := by ring
      have hupper := hnum_tendsto.div_const (rLim yx / 2)
      rw [zero_div] at hupper
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hnn_ev hub_ev
    have hsum_row :
        Tendsto
          (fun m ↦ ∑ y ∈ Finset.univ.filter (fun y : Y ↦ mS < d x y),
            gibbsChannel (r_seq m) d (lam_seq m) x y * (d x y - mS))
          atTop (𝓝 0) := by
      simpa using tendsto_finset_sum' _ _ _ atTop fun y hy ↦ hterm_tendsto y hy
    simpa using hsum_row.const_mul (p x)
  have hsum_ub_tendsto :
      Tendsto
        (fun m ↦ ∑ x : X, p x * ∑ y ∈ Finset.univ.filter (fun y : Y ↦ S.inf' hS (d x) < d x y),
          gibbsChannel (r_seq m) d (lam_seq m) x y * (d x y - S.inf' hS (d x)))
        atTop (𝓝 0) := by
    simpa using tendsto_finset_sum' Finset.univ _ _ atTop fun x _ ↦ hrow_ub_tendsto x
  have hle_ev : ∀ᶠ m in atTop,
      c - subsetMinDistortion p d S hS ≤
        ∑ x : X, p x * ∑ y ∈ Finset.univ.filter (fun y : Y ↦ S.inf' hS (d x) < d x y),
          gibbsChannel (r_seq m) d (lam_seq m) x y * (d x y - S.inf' hS (d x)) := by
    refine Filter.Eventually.of_forall fun m ↦ ?_
    have hwm := isCondChannel_gibbsChannel (hr_prob m) d (lam_seq m)
    have h1 : c - subsetMinDistortion p d S hS ≤
        expectedDistortion p (gibbsChannel (r_seq m) d (lam_seq m)) d -
          subsetMinDistortion p d S hS := by linarith [hc m]
    rw [expectedDistortion_sub_subsetMinDistortion hwm d S hS] at h1
    refine h1.trans (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hp.nonneg x))
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Y ↦ S.inf' hS (d x) < d x y)]
    have hnonpos :
        (∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ S.inf' hS (d x) < d x y),
          gibbsChannel (r_seq m) d (lam_seq m) x y * (d x y - S.inf' hS (d x))) ≤ 0 := by
      refine Finset.sum_nonpos fun y hy ↦ ?_
      have hle' : d x y ≤ S.inf' hS (d x) := not_lt.mp (Finset.mem_filter.mp hy).2
      exact mul_nonpos_of_nonneg_of_nonpos ((hwm x).nonneg y) (sub_nonpos.mpr hle')
    linarith
  have hlim_le := ge_of_tendsto hsum_ub_tendsto hle_ev
  linarith

/-- Explicit closed-form multiplier upper bound along a $\delta$-inexact CBA RD trajectory
whenever all output marginals stay bounded below by $\eta > 0$:
$$\lambda^{(k)} \le \frac{\log \max\bigl(2,\; M_{\mathrm{gap}} /
(\eta (D - \delta - D_{\min}))\bigr)}{\Delta_{\min}}.$$ -/
theorem theorem3_rd_multiplier_upper_bound_of_marginal_pos {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D δ η : ℝ}
    (hδ_nonneg : 0 ≤ δ) (hD_min : δ < D - minDistortion p d) (hD_max : D < maxDistortion p d)
    (hη_pos : 0 < η)
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hr_lb : ∀ k y, η ≤ r k y)
    (hlam_nonneg : ∀ k, 0 ≤ lam k)
    (hroot : ∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, lam k ≤ C := by
  classical
  have hmin_lt_max : minDistortion p d < maxDistortion p d := by linarith
  let S : Finset (X × Y) := Finset.univ.filter fun xy : X × Y ↦
    0 < p xy.1 ∧ Finset.univ.inf' Finset.univ_nonempty (d xy.1) < d xy.1 xy.2
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, y₀, hpx₀, hd₀⟩ :=
      exists_pos_row_gap_of_minDistortion_lt_maxDistortion hp hmin_lt_max
    exact ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpx₀, hd₀⟩⟩
  let Δmin : ℝ := S.inf' hS_ne fun xy ↦
    d xy.1 xy.2 - Finset.univ.inf' Finset.univ_nonempty (d xy.1)
  have hΔ_pos : 0 < Δmin := by
    rw [Finset.lt_inf'_iff]
    intro xy hxy
    have hmem := (Finset.mem_filter.mp hxy).2
    linarith [hmem.2]
  let Mgap : ℝ := ∑ x : X, p x *
    (Finset.univ.sup' Finset.univ_nonempty (d x) - Finset.univ.inf' Finset.univ_nonempty (d x))
  let B : ℝ := max 2 (Mgap / (η * (D - δ - minDistortion p d)))
  have hB_ge_two : 2 ≤ B := le_max_left 2 _
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  refine ⟨Real.log B / Δmin, div_pos hlogB_pos hΔ_pos, fun k ↦ ?_⟩
  have hrk := isProbDist_and_pos_inexactRDMarginal hp hr0 hw_eq hr_succ k
  have hwk : IsCondChannel (w k) := hw_eq k ▸ isCondChannel_gibbsChannel hrk.1 d (lam k)
  have hdist_lb : D - δ - minDistortion p d ≤
      expectedDistortion p (w k) d - minDistortion p d := by
    have h := (abs_le.mp (hroot k)).1
    rw [rdRootFn_def, ← hw_eq k] at h
    linarith
  have hrow_ub : ∀ x : X, 0 < p x →
      (∑ y : Y, w k x y * (d x y - Finset.univ.inf' Finset.univ_nonempty (d x))) ≤
        (Real.exp (-lam k * Δmin) / η) *
          (Finset.univ.sup' Finset.univ_nonempty (d x) -
            Finset.univ.inf' Finset.univ_nonempty (d x)) := by
    intro x hpx
    set mx := Finset.univ.inf' Finset.univ_nonempty (d x)
    set sx := Finset.univ.sup' Finset.univ_nonempty (d x)
    obtain ⟨yx, _, hyx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (d x)
    have hyx_eq : d x yx = mx := hyx.symm
    have hden_ge : η ≤ ∑ z : Y, Real.exp (-lam k * (d x z - mx)) * r k z := by
      have hterm : Real.exp (-lam k * (d x yx - mx)) * r k yx = r k yx := by
        simp [hyx_eq]
      calc η ≤ r k yx := hr_lb k yx
        _ = Real.exp (-lam k * (d x yx - mx)) * r k yx := hterm.symm
        _ ≤ ∑ z : Y, Real.exp (-lam k * (d x z - mx)) * r k z :=
            Finset.single_le_sum (f := fun z : Y ↦ Real.exp (-lam k * (d x z - mx)) * r k z)
              (fun z _ ↦ mul_nonneg (Real.exp_pos _).le (hrk.1.nonneg z))
              (Finset.mem_univ yx)
    have hterm_le : ∀ y : Y,
        w k x y * (d x y - mx) ≤ (Real.exp (-lam k * Δmin) / η) * r k y * (sx - mx) := by
      intro y
      rw [hw_eq k, gibbsChannel_shift_row]
      rcases (Finset.inf'_le (d x) (Finset.mem_univ y)).eq_or_lt with heq | hlt
      · have h0 : d x y - mx = 0 := sub_eq_zero.mpr heq.symm
        rw [h0, mul_zero]
        have hsx_ge : 0 ≤ sx - mx := by
          have := Finset.le_sup' (d x) (Finset.mem_univ y)
          linarith
        exact mul_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le hη_pos.le) (hrk.1.nonneg y))
          hsx_ge
      · have hxy_mem : (x, y) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpx, hlt⟩
        have hΔ_le : Δmin ≤ d x y - mx :=
          Finset.inf'_le (fun xy : X × Y ↦ d xy.1 xy.2 -
            Finset.univ.inf' Finset.univ_nonempty (d xy.1))
            hxy_mem
        have hexp_le : Real.exp (-lam k * (d x y - mx)) ≤ Real.exp (-lam k * Δmin) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [hlam_nonneg k]
        have hnum_le : Real.exp (-lam k * (d x y - mx)) * r k y ≤
            Real.exp (-lam k * Δmin) * r k y :=
          mul_le_mul_of_nonneg_right hexp_le (hrk.1.nonneg y)
        have hfrac_le :
            Real.exp (-lam k * (d x y - mx)) * r k y /
              (∑ z : Y, Real.exp (-lam k * (d x z - mx)) * r k z) ≤
              Real.exp (-lam k * Δmin) * r k y / η :=
          div_le_div₀ (mul_nonneg (Real.exp_pos _).le (hrk.1.nonneg y)) hnum_le hη_pos hden_ge
        have hd_le : d x y - mx ≤ sx - mx :=
          sub_le_sub_right (Finset.le_sup' (d x) (Finset.mem_univ y)) mx
        calc (Real.exp (-lam k * (d x y - mx)) * r k y /
                ∑ z : Y, Real.exp (-lam k * (d x z - mx)) * r k z) * (d x y - mx)
            ≤ (Real.exp (-lam k * Δmin) * r k y / η) * (sx - mx) :=
              mul_le_mul hfrac_le hd_le (sub_nonneg.mpr hlt.le)
                (div_nonneg (mul_nonneg (Real.exp_pos _).le (hrk.1.nonneg y)) hη_pos.le)
          _ = (Real.exp (-lam k * Δmin) / η) * r k y * (sx - mx) := by ring
    calc ∑ y : Y, w k x y * (d x y - mx)
        ≤ ∑ y : Y, (Real.exp (-lam k * Δmin) / η) * r k y * (sx - mx) :=
          Finset.sum_le_sum fun y _ ↦ hterm_le y
      _ = (Real.exp (-lam k * Δmin) / η) * (sx - mx) * ∑ y : Y, r k y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = (Real.exp (-lam k * Δmin) / η) * (sx - mx) := by rw [hrk.1.sum_eq_one, mul_one]
  have hsum_ub : expectedDistortion p (w k) d - minDistortion p d ≤
      (Real.exp (-lam k * Δmin) / η) * Mgap := by
    rw [expectedDistortion_sub_minDistortion hwk d]
    calc ∑ x : X, p x * ∑ y : Y, w k x y * (d x y - Finset.univ.inf' Finset.univ_nonempty (d x))
        ≤ ∑ x : X, p x * ((Real.exp (-lam k * Δmin) / η) *
            (Finset.univ.sup' Finset.univ_nonempty (d x) -
              Finset.univ.inf' Finset.univ_nonempty (d x))) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rcases (hp.nonneg x).eq_or_lt with hp0 | hpx
          · simp [← hp0]
          · exact mul_le_mul_of_nonneg_left (hrow_ub x hpx) (hp.nonneg x)
      _ = (Real.exp (-lam k * Δmin) / η) * Mgap := by
          dsimp only [Mgap]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hexp_prod : Real.exp (lam k * Δmin) * (D - δ - minDistortion p d) ≤ Mgap / η := by
    have h1 : D - δ - minDistortion p d ≤ (Real.exp (-lam k * Δmin) / η) * Mgap :=
      hdist_lb.trans hsum_ub
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (lam k * Δmin)).le
    have hcancel : Real.exp (lam k * Δmin) * ((Real.exp (-lam k * Δmin) / η) * Mgap) =
        Mgap / η := by
      have hexp1 : Real.exp (lam k * Δmin) * Real.exp (-lam k * Δmin) = 1 := by
        rw [← Real.exp_add]
        have : lam k * Δmin + -lam k * Δmin = 0 := by ring
        rw [this, Real.exp_zero]
      calc Real.exp (lam k * Δmin) * ((Real.exp (-lam k * Δmin) / η) * Mgap)
          = (Real.exp (lam k * Δmin) * Real.exp (-lam k * Δmin)) * (Mgap / η) := by ring
        _ = Mgap / η := by rw [hexp1, one_mul]
    linarith
  have hexp_le_B : Real.exp (lam k * Δmin) ≤ B := by
    have hden_pos : 0 < η * (D - δ - minDistortion p d) := mul_pos hη_pos (by linarith)
    have h1 : Real.exp (lam k * Δmin) ≤ Mgap / (η * (D - δ - minDistortion p d)) := by
      rw [le_div_iff₀ hden_pos]
      have h2 := (le_div_iff₀ hη_pos).mp hexp_prod
      linarith [show Real.exp (lam k * Δmin) * (η * (D - δ - minDistortion p d)) =
        Real.exp (lam k * Δmin) * (D - δ - minDistortion p d) * η by ring]
    exact h1.trans (le_max_right 2 _)
  have hlog_le : lam k * Δmin ≤ Real.log B := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le_B
    rwa [Real.log_exp] at h
  exact (le_div_iff₀ hΔ_pos).mpr hlog_le

end MultiplierBounds

section CanonicalBridges

variable {X Y : Type*}

/-- Canonical bridge identifying `rdObjective p w (marginalOutput p w) + lam * expectedDistortion`
with `InformationTheory.rdLagrangian`. -/
theorem rdObjective_add_mul_expectedDistortion_eq_rdLagrangian [Fintype X] [Fintype Y]
    {p : X → ℝ} {w : X → Y → ℝ} (hp : IsProbDist p) (hw : IsCondChannel w)
    (d : X → Y → ℝ) (lam : ℝ) :
    rdObjective p w (marginalOutput p w) + lam * expectedDistortion p w d =
      InformationTheory.rdLagrangian hp.toPMF d lam (toDiscreteChannel hw) := by
  rw [InformationTheory.rdLagrangian_def, rdObjective_eq_channelMutualInfoNat hp hw,
    expectedDistortion_eq_infoTheory hp hw d]

/-- Canonical bridge identifying `toDiscreteChannel (isCondChannel_gibbsChannel hr d lam)` with
`InformationTheory.baChannelStep d lam hr.toPMF`. -/
theorem toDiscreteChannel_gibbsChannel [Fintype Y] {r : Y → ℝ} (hr : IsProbDist r)
    (d : X → Y → ℝ) (lam : ℝ) :
    toDiscreteChannel (isCondChannel_gibbsChannel hr d lam) =
      InformationTheory.baChannelStep d lam hr.toPMF := by
  ext x y
  rw [← ENNReal.toReal_eq_toReal_iff'
    ((toDiscreteChannel (isCondChannel_gibbsChannel hr d lam) x).apply_ne_top y)
    ((InformationTheory.baChannelStep d lam hr.toPMF x).apply_ne_top y)]
  rw [toDiscreteChannel_apply, (isCondChannel_gibbsChannel hr d lam x).toReal_toPMF_apply,
    gibbsChannel_apply, InformationTheory.toReal_baChannelStep_apply,
    InformationTheory.baPartitionFn_def]
  simp_rw [hr.toReal_toPMF_apply, mul_comm (r _) (Real.exp _)]

end CanonicalBridges

section UniformAndExactMultiplierBounds

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

/-- Uniform multiplier upper bound via sequential compactness of the probability simplex:
whenever `δ₀ < D - minDistortion p d` and `δ₀ < |D - subsetMinDistortion p d S hS|` for every
nonempty reproduction subset `S : Finset Y`, there exists a single constant `C > 0` (depending only
on `(p, d, D, δ₀)`) bounding `lam k ≤ C` for all `k` along EVERY `δ`-inexact CBA RD trajectory
with `0 ≤ δ ≤ δ₀`. -/
theorem theorem3_rd_multiplier_upper_bound_uniform {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D δ₀ : ℝ}
    (hD_min : δ₀ < D - minDistortion p d)
    (hD_sub : ∀ (S : Finset Y) (hS : S.Nonempty), δ₀ < |D - subsetMinDistortion p d S hS|) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (δ : ℝ) (r : ℕ → Y → ℝ) (w : ℕ → X → Y → ℝ) (lam : ℕ → ℝ),
        0 ≤ δ → δ ≤ δ₀ →
        (∀ y, r 0 y = (1 : ℝ) / Fintype.card Y) →
        (∀ k, 0 ≤ lam k) →
        (∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ) →
        (∀ k, w k = gibbsChannel (r k) d (lam k)) →
        (∀ k, r (k + 1) = marginalOutput p (w k)) →
        ∀ k : ℕ, lam k ≤ C := by
  classical
  by_contra hno
  push Not at hno
  -- Step 1: Uniform bound at `k = 0` from `tendsto_rdRootFn_atTop` on the uniform distribution `u`.
  let u : Y → ℝ := fun _ ↦ (1 : ℝ) / Fintype.card Y
  have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hu_pos : ∀ y : Y, 0 < u y := fun _ ↦ div_pos zero_lt_one hcard_pos
  have hlim_u := tendsto_rdRootFn_atTop hu_pos p d D
  have hev_u : ∀ᶠ t in atTop, rdRootFn p d D u t < -δ₀ :=
    hlim_u.eventually (gt_mem_nhds (by linarith))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev_u
  have hk0_bound : ∀ (δ : ℝ) (r : ℕ → Y → ℝ) (lam : ℕ → ℝ),
      δ ≤ δ₀ → (∀ y, r 0 y = (1 : ℝ) / Fintype.card Y) →
      (∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ) → lam 0 ≤ max 1 L₀ := by
    intro δ r lam hδ_le hr0 hroot
    by_contra hgt
    push Not at hgt
    have hlt1 : rdRootFn p d D u (lam 0) < -δ₀ := hL₀ (lam 0) ((le_max_right 1 L₀).trans hgt.le)
    have hr0_eq : r 0 = u := funext hr0
    have hge1 : -δ₀ ≤ rdRootFn p d D u (lam 0) := by
      have h1 := (abs_le.mp (hroot 0)).1
      rw [hr0_eq] at h1
      linarith
    linarith
  -- Step 2: For each `m : ℕ`, extract a trajectory with `lam_m (j_m + 1) ≥ m + 1`.
  have hex_seq : ∀ m : ℕ, ∃ (δ : ℝ) (r : ℕ → Y → ℝ) (w : ℕ → X → Y → ℝ) (lam : ℕ → ℝ) (j : ℕ),
      0 ≤ δ ∧ δ ≤ δ₀ ∧
      (∀ y, r 0 y = (1 : ℝ) / Fintype.card Y) ∧
      (∀ k, 0 ≤ lam k) ∧
      (∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ) ∧
      (∀ k, w k = gibbsChannel (r k) d (lam k)) ∧
      (∀ k, r (k + 1) = marginalOutput p (w k)) ∧
      ((m + 1 : ℝ) ≤ lam (j + 1)) := by
    intro m
    let C_m : ℝ := max (max 1 L₀) (m + 1)
    have hCm_pos : 0 < C_m := lt_of_lt_of_le zero_lt_one
      ((le_max_left 1 L₀).trans (le_max_left _ _))
    obtain ⟨δ, r, w, lam, hδ0, hδ1, hr0, hlam0, hroot, hw_eq, hr_succ, k, hk⟩ := hno C_m hCm_pos
    have hk_ne_zero : k ≠ 0 := by
      intro hk0
      subst hk0
      have hb := hk0_bound δ r lam hδ1 hr0 hroot
      have hle : max 1 L₀ ≤ C_m := le_max_left _ _
      linarith
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne_zero
    exact ⟨δ, r, w, lam, j, hδ0, hδ1, hr0, hlam0, hroot, hw_eq, hr_succ,
      (le_max_right _ _).trans hk.le⟩
  choose δ_s r_s w_s lam_s j_s _hδ0_s hδ1_s hr0_s _hlam0_s hroot_s hw_s hr_succ_s hlam_gt_s
    using hex_seq
  -- Step 3: Compactness of `[0, 1]^Y` extracts a convergent subsequence of `r_s m (j_s m + 1)`.
  let K : Set (Y → ℝ) := Set.pi Set.univ fun _ : Y ↦ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem_K : ∀ m : ℕ, r_s m (j_s m + 1) ∈ K := by
    intro m y _
    have hr := (isProbDist_and_pos_inexactRDMarginal hp (hr0_s m) (hw_s m) (hr_succ_s m)
      (j_s m + 1)).1
    exact ⟨hr.nonneg y, hr.le_one y⟩
  obtain ⟨rLim, _, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.tendsto_subseq hmem_K
  have hrLim_prob : IsProbDist rLim := by
    rw [isProbDist_iff]
    refine ⟨fun y ↦ ?_, ?_⟩
    · have hpt : Tendsto (fun m ↦ r_s (φ m) (j_s (φ m) + 1) y) atTop (𝓝 (rLim y)) :=
        (tendsto_pi_nhds.mp hφ_tendsto) y
      exact ge_of_tendsto' hpt fun m ↦
        (isProbDist_and_pos_inexactRDMarginal hp (hr0_s (φ m)) (hw_s (φ m)) (hr_succ_s (φ m))
          (j_s (φ m) + 1)).1.nonneg y
    · have hsum_tendsto :
          Tendsto (fun m ↦ ∑ y : Y, r_s (φ m) (j_s (φ m) + 1) y) atTop (𝓝 (∑ y : Y, rLim y)) :=
        tendsto_finset_sum' Finset.univ _ _ atTop fun y _ ↦ (tendsto_pi_nhds.mp hφ_tendsto) y
      have hconst : (fun m ↦ ∑ y : Y, r_s (φ m) (j_s (φ m) + 1) y) = fun _ ↦ (1 : ℝ) := by
        ext m
        exact (isProbDist_and_pos_inexactRDMarginal hp (hr0_s (φ m)) (hw_s (φ m)) (hr_succ_s (φ m))
          (j_s (φ m) + 1)).1.sum_eq_one
      rw [hconst] at hsum_tendsto
      exact tendsto_nhds_unique hsum_tendsto tendsto_const_nhds
  have hlam_atTop : Tendsto (fun m ↦ lam_s (φ m) (j_s (φ m) + 1)) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ ↦ ((φ m : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono (fun m ↦ hlam_gt_s (φ m)) h1
  -- Step 4: Bound `subsetMinDistortion p d S hS` from below (step `j + 1`) and above (step `j`).
  let S : Finset Y := Finset.univ.filter fun y : Y ↦ 0 < rLim y
  have hS : S.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hrLim_prob.exists_pos
    exact ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩⟩
  have hS_eq : ∀ y : Y, y ∈ S ↔ 0 < rLim y := fun y ↦ by simp [S]
  have hD_sub_lb : D - δ₀ ≤ subsetMinDistortion p d S hS := by
    refine le_subsetMinDistortion_of_gibbs_tendsto hp
      (fun m ↦ (isProbDist_and_pos_inexactRDMarginal hp (hr0_s (φ m)) (hw_s (φ m))
        (hr_succ_s (φ m)) (j_s (φ m) + 1)).1)
      hlam_atTop hrLim_prob (fun y ↦ (tendsto_pi_nhds.mp hφ_tendsto) y) hS hS_eq fun m ↦ ?_
    have h1 := (abs_le.mp (hroot_s (φ m) (j_s (φ m) + 1))).1
    rw [rdRootFn_def] at h1
    linarith [hδ1_s (φ m)]
  have hrLim_zero_of_notMem : ∀ y : Y, y ∉ S → rLim y = 0 := by
    intro y hy
    have hle : ¬ 0 < rLim y := fun hpos ↦ hy ((hS_eq y).mpr hpos)
    exact le_antisymm (not_lt.mp hle) (hrLim_prob.nonneg y)
  have hpx_w_tendsto : ∀ (x : X) (y : Y), y ∉ S →
      Tendsto (fun m ↦ p x * w_s (φ m) (j_s (φ m)) x y) atTop (𝓝 0) := by
    intro x y hy
    have hr_zero : Tendsto (fun m ↦ r_s (φ m) (j_s (φ m) + 1) y) atTop (𝓝 0) := by
      simpa [hrLim_zero_of_notMem y hy] using (tendsto_pi_nhds.mp hφ_tendsto) y
    have hnn : ∀ᶠ m in atTop, 0 ≤ p x * w_s (φ m) (j_s (φ m)) x y := by
      refine Filter.Eventually.of_forall fun m ↦ ?_
      have hrj := isProbDist_and_pos_inexactRDMarginal hp (hr0_s (φ m)) (hw_s (φ m))
        (hr_succ_s (φ m)) (j_s (φ m))
      have hwj := hw_s (φ m) (j_s (φ m)) ▸
        isCondChannel_gibbsChannel hrj.1 d (lam_s (φ m) (j_s (φ m)))
      exact mul_nonneg (hp.nonneg x) ((hwj x).nonneg y)
    have hub : ∀ᶠ m in atTop,
        p x * w_s (φ m) (j_s (φ m)) x y ≤ r_s (φ m) (j_s (φ m) + 1) y := by
      refine Filter.Eventually.of_forall fun m ↦ ?_
      have hrj := isProbDist_and_pos_inexactRDMarginal hp (hr0_s (φ m)) (hw_s (φ m))
        (hr_succ_s (φ m)) (j_s (φ m))
      have hwj := hw_s (φ m) (j_s (φ m)) ▸
        isCondChannel_gibbsChannel hrj.1 d (lam_s (φ m) (j_s (φ m)))
      rw [hr_succ_s (φ m) (j_s (φ m)), marginalOutput_apply]
      calc p x * w_s (φ m) (j_s (φ m)) x y
          = w_s (φ m) (j_s (φ m)) x y * p x := mul_comm _ _
        _ ≤ ∑ x' : X, w_s (φ m) (j_s (φ m)) x' y * p x' :=
            Finset.single_le_sum (fun x' _ ↦ mul_nonneg ((hwj x').nonneg y) (hp.nonneg x'))
              (Finset.mem_univ x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr_zero hnn hub
  let tail : ℕ → ℝ := fun m ↦
    ∑ x : X, p x * ∑ y ∈ Finset.univ.filter (fun y : Y ↦ y ∉ S),
      w_s (φ m) (j_s (φ m)) x y * (d x y - S.inf' hS (d x))
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ ∑ x : X, ∑ y ∈ Finset.univ.filter (fun y : Y ↦ y ∉ S),
        (p x * w_s (φ m) (j_s (φ m)) x y) * (d x y - S.inf' hS (d x))) atTop (𝓝 0) := by
      have hsum := tendsto_finset_sum' Finset.univ
        (fun x m ↦ ∑ y ∈ Finset.univ.filter (fun y : Y ↦ y ∉ S),
          (p x * w_s (φ m) (j_s (φ m)) x y) * (d x y - S.inf' hS (d x)))
        (fun _ ↦ (0 : ℝ)) atTop fun x _ ↦ by
          simpa using tendsto_finset_sum' (Finset.univ.filter (fun y : Y ↦ y ∉ S))
            (fun y m ↦ (p x * w_s (φ m) (j_s (φ m)) x y) * (d x y - S.inf' hS (d x)))
            (fun _ ↦ (0 : ℝ)) atTop fun y hy ↦ by
              simpa using (hpx_w_tendsto x y (Finset.mem_filter.mp hy).2).mul_const
                (d x y - S.inf' hS (d x))
      simpa using hsum
    refine h1.congr fun m ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have htail_le : ∀ᶠ m in atTop,
      tail m ≤ (D + δ₀) - subsetMinDistortion p d S hS := by
    refine Filter.Eventually.of_forall fun m ↦ ?_
    have hrj := isProbDist_and_pos_inexactRDMarginal hp (hr0_s (φ m)) (hw_s (φ m))
      (hr_succ_s (φ m)) (j_s (φ m))
    have hwj := hw_s (φ m) (j_s (φ m)) ▸
      isCondChannel_gibbsChannel hrj.1 d (lam_s (φ m) (j_s (φ m)))
    have hub : expectedDistortion p (w_s (φ m) (j_s (φ m))) d ≤ D + δ₀ := by
      have h1 := (abs_le.mp (hroot_s (φ m) (j_s (φ m)))).2
      rw [rdRootFn_def, ← hw_s (φ m) (j_s (φ m))] at h1
      linarith [hδ1_s (φ m)]
    have hhead_nn :
        0 ≤ ∑ x : X, p x * ∑ y ∈ Finset.univ.filter (fun y : Y ↦ y ∈ S),
          w_s (φ m) (j_s (φ m)) x y * (d x y - S.inf' hS (d x)) := by
      refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) ?_
      refine Finset.sum_nonneg fun y hy ↦ mul_nonneg ((hwj x).nonneg y) ?_
      exact sub_nonneg.mpr (Finset.inf'_le (d x) (Finset.mem_filter.mp hy).2)
    have hsplit :
        expectedDistortion p (w_s (φ m) (j_s (φ m))) d - subsetMinDistortion p d S hS =
          (∑ x : X, p x * ∑ y ∈ Finset.univ.filter (fun y : Y ↦ y ∈ S),
            w_s (φ m) (j_s (φ m)) x y * (d x y - S.inf' hS (d x))) + tail m := by
      rw [expectedDistortion_sub_subsetMinDistortion hwj d S hS]
      dsimp only [tail]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_add, Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Y ↦ y ∈ S)]
    linarith
  have hD_sub_ub : subsetMinDistortion p d S hS ≤ D + δ₀ := by
    have hlim := le_of_tendsto htail_tendsto htail_le
    linarith
  have habs_le : |D - subsetMinDistortion p d S hS| ≤ δ₀ := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [hD_sub S hS]

/-- Uniform multiplier upper bound along a single $\delta$-inexact CBA RD trajectory whenever
`0 ≤ δ`, `δ < D - minDistortion p d`, and `δ < |D - subsetMinDistortion p d S hS|` for every
nonempty reproduction subset `S : Finset Y`. -/
theorem theorem3_rd_multiplier_upper_bound {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D δ : ℝ}
    (hδ_nonneg : 0 ≤ δ)
    (hD_min : δ < D - minDistortion p d)
    (hD_sub : ∀ (S : Finset Y) (hS : S.Nonempty), δ < |D - subsetMinDistortion p d S hS|)
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_nonneg : ∀ k, 0 ≤ lam k)
    (hroot : ∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, lam k ≤ C := by
  obtain ⟨C, hC_pos, hC_bound⟩ :=
    theorem3_rd_multiplier_upper_bound_uniform hp hD_min hD_sub
  exact ⟨C, hC_pos, hC_bound δ r w lam hδ_nonneg le_rfl hr0 hlam_nonneg hroot hw_eq hr_succ⟩

omit [Fintype X] [Fintype Y] [Nonempty Y] in
private lemma mul_log_div_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp; linarith
  · have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have h2 : Real.log (a / b) = -Real.log (b / a) := by rw [← Real.log_inv, inv_div]
    have h3 : 1 - b / a ≤ Real.log (a / b) := by linarith
    have h4 : a * (1 - b / a) ≤ a * Real.log (a / b) := mul_le_mul_of_nonneg_left h3 ha_pos.le
    have hid : a * (1 - b / a) = a - b := by field_simp [ha_pos.ne']
    linarith

omit [Fintype X] [Nonempty Y] in
private lemma marginal_pos_lower_bound_of_discreteKLDiv_le {r q : Y → ℝ}
    (hr : IsProbDist r) (hq : IsProbDist q) (hq_pos : ∀ y, 0 < q y)
    {B : ℝ} (hkl : discreteKLDiv r q ≤ B) {y : Y} (hy : 0 < r y) :
    r y * Real.exp (-(B + 1) / r y) ≤ q y := by
  let term : Y → ℝ := fun z ↦ r z * Real.log (r z / q z) - (r z - q z)
  have hterm_nn : ∀ z : Y, 0 ≤ term z := fun z ↦
    sub_nonneg.mpr (mul_log_div_ge_sub (hr.nonneg z) (hq_pos z))
  have hsum_term : ∑ z : Y, term z = discreteKLDiv r q := by
    simp only [term, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum, hr.sum_eq_one,
      hq.sum_eq_one]
    ring
  have hterm_y : term y ≤ B :=
    (Finset.single_le_sum (fun z _ ↦ hterm_nn z) (Finset.mem_univ y)).trans
      (hsum_term.le.trans hkl)
  have hmul_le : r y * Real.log (r y / q y) ≤ B + 1 := by
    have hr_le : r y ≤ 1 := hr.le_one y
    have hq_y : 0 < q y := hq_pos y
    dsimp only [term] at hterm_y
    linarith
  have hlog_le : Real.log (r y / q y) ≤ (B + 1) / r y := by
    rw [le_div_iff₀ hy]
    linarith
  have hlog_q : Real.log (r y) + -(B + 1) / r y ≤ Real.log (q y) := by
    rw [Real.log_div hy.ne' (hq_pos y).ne'] at hlog_le
    rw [neg_div]
    linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_q
  rwa [Real.exp_add, Real.exp_log hy, Real.exp_log (hq_pos y)] at hexp_le

private lemma subsetMinDistortion_lt_D_of_optimal_kkt {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D : ℝ} (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d)
    {wStar : X → Y → ℝ} (hwStar : IsCondChannel wStar)
    (hdistStar : expectedDistortion p wStar d ≤ D)
    (hrd_eq : rdObjective p wStar (marginalOutput p wStar) = rateDistortionFn p d D) :
    let rStar := marginalOutput p wStar
    let S₀ : Finset Y := Finset.univ.filter fun y : Y ↦ 0 < rStar y
    ∃ hS₀ : S₀.Nonempty, subsetMinDistortion p d S₀ hS₀ < D := by
  classical
  dsimp only
  set rStar : Y → ℝ := marginalOutput p wStar
  set S₀ : Finset Y := Finset.univ.filter fun y : Y ↦ 0 < rStar y
  have hrStar_prob : IsProbDist rStar := isProbDist_marginalOutput hp hwStar
  have hS₀ : S₀.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hrStar_prob.exists_pos
    exact ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩⟩
  refine ⟨hS₀, ?_⟩
  have hD_it : InformationTheory.minExpectedDistortion hp.toPMF d < D := by
    rw [← minDistortion_eq_minExpectedDistortion hp d]
    exact hD_min
  have hrd_pos : 0 < rateDistortionFn p d D :=
    rateDistortionFn_pos_of_lt_maxDistortion hp hD_min.le hD_max
  have hR_it : 0 < InformationTheory.rateDistortion hp.toPMF d D := by
    rw [← rateDistortionFn_eq_rateDistortion hp d D]
    exact hrd_pos
  have hW_mem : toDiscreteChannel hwStar ∈ InformationTheory.rdFeasibleChannels hp.toPMF d D := by
    rw [InformationTheory.mem_rdFeasibleChannels_iff,
      ← expectedDistortion_eq_infoTheory hp hwStar d]
    exact hdistStar
  have hW_opt :
      InformationTheory.channelMutualInfoNat hp.toPMF (toDiscreteChannel hwStar) =
        InformationTheory.rateDistortion hp.toPMF d D := by
    rw [← rdObjective_eq_channelMutualInfoNat hp hwStar,
      ← rateDistortionFn_eq_rateDistortion hp d D]
    exact hrd_eq
  obtain ⟨s, _, hkkt, _⟩ :=
    InformationTheory.blahutArimoto_kkt_of_optimal hp.toPMF d hD_it hR_it hW_mem hW_opt
  have hwStar_kkt : ∀ x : X, 0 < p x → ∀ y : Y,
      wStar x y = rStar y * Real.exp (s * d x y) /
        ∑ y' : Y, rStar y' * Real.exp (s * d x y') := by
    intro x hpx y
    have hpmf_ne : hp.toPMF x ≠ 0 := by
      intro h0
      have htr : (hp.toPMF x).toReal = 0 := by simp [h0]
      rw [hp.toReal_toPMF_apply] at htr
      linarith
    have hk := hkkt x hpmf_ne y
    rw [toDiscreteChannel_apply, (hwStar x).toReal_toPMF_apply] at hk
    simp_rw [toReal_channelOutputPMF_eq_marginalOutput hp hwStar] at hk
    exact hk
  have hZ_pos : ∀ x : X, 0 < ∑ y' : Y, rStar y' * Real.exp (s * d x y') := by
    intro x
    obtain ⟨y₀, hy₀⟩ := hrStar_prob.exists_pos
    exact lt_of_lt_of_le (mul_pos hy₀ (Real.exp_pos _))
      (Finset.single_le_sum
        (fun y' _ ↦ mul_nonneg (hrStar_prob.nonneg y') (Real.exp_pos _).le)
        (Finset.mem_univ y₀))
  have hrStar_zero_of_notMem : ∀ y : Y, y ∉ S₀ → rStar y = 0 := by
    intro y hy
    have hle : ¬ 0 < rStar y := fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
    exact le_antisymm (not_lt.mp hle) (hrStar_prob.nonneg y)
  have hwStar_zero_of_notMem : ∀ x : X, 0 < p x → ∀ y : Y, y ∉ S₀ → wStar x y = 0 := by
    intro x hpx y hy
    rw [hwStar_kkt x hpx y, hrStar_zero_of_notMem y hy, zero_mul, zero_div]
  have hwStar_pos_of_mem : ∀ x : X, 0 < p x → ∀ y ∈ S₀, 0 < wStar x y := by
    intro x hpx y hy
    rw [hwStar_kkt x hpx y]
    exact div_pos (mul_pos (Finset.mem_filter.mp hy).2 (Real.exp_pos _)) (hZ_pos x)
  have hdist_eq_D : expectedDistortion p wStar d = D :=
    expectedDistortion_eq_of_isMin_rateDistortionFn hp hD_min.le hD_max.le
      hwStar hdistStar hrd_eq
  have hterm_nn : ∀ (x : X) (y : Y),
      0 ≤ p x * (wStar x y * (d x y - S₀.inf' hS₀ (d x))) := by
    intro x y
    rcases (hp.nonneg x).eq_or_lt with hp0 | hpx
    · simp [← hp0]
    · refine mul_nonneg hpx.le ?_
      by_cases hy : y ∈ S₀
      · exact mul_nonneg ((hwStar x).nonneg y) (sub_nonneg.mpr (Finset.inf'_le (d x) hy))
      · rw [hwStar_zero_of_notMem x hpx y hy, zero_mul]
  have hdiff_nn : 0 ≤ expectedDistortion p wStar d - subsetMinDistortion p d S₀ hS₀ := by
    rw [expectedDistortion_sub_subsetMinDistortion hwStar d S₀ hS₀]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun y _ ↦ hterm_nn x y
  rw [← hdist_eq_D]
  refine lt_of_le_of_ne (sub_nonneg.mp hdiff_nn) fun heq ↦ ?_
  have hsum_zero :
      (∑ x : X, ∑ y : Y, p x * (wStar x y * (d x y - S₀.inf' hS₀ (d x)))) = 0 := by
    have hsub0 : expectedDistortion p wStar d - subsetMinDistortion p d S₀ hS₀ = 0 :=
      sub_eq_zero.mpr heq.symm
    rw [expectedDistortion_sub_subsetMinDistortion hwStar d S₀ hS₀] at hsub0
    simpa [Finset.mul_sum] using hsub0
  have hd_const : ∀ x : X, 0 < p x → ∀ y ∈ S₀, d x y = S₀.inf' hS₀ (d x) := by
    intro x hpx y hy
    have hrow0 : (∑ y' : Y, p x * (wStar x y' * (d x y' - S₀.inf' hS₀ (d x)))) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
        Finset.sum_nonneg fun y' _ ↦ hterm_nn x' y').mp hsum_zero x (Finset.mem_univ x)
    have hxy0 : p x * (wStar x y * (d x y - S₀.inf' hS₀ (d x))) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ hterm_nn x y').mp hrow0 y (Finset.mem_univ y)
    have hprod_pos : 0 < p x * wStar x y := mul_pos hpx (hwStar_pos_of_mem x hpx y hy)
    have hdiff0 : d x y - S₀.inf' hS₀ (d x) = 0 := by
      have h1 : (p x * wStar x y) * (d x y - S₀.inf' hS₀ (d x)) = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left hprod_pos.ne'
    exact sub_eq_zero.mp hdiff0
  have hwStar_eq_rStar : ∀ x : X, 0 < p x → ∀ y : Y, wStar x y = rStar y := by
    intro x hpx y
    have hZ_eq : (∑ y' : Y, rStar y' * Real.exp (s * d x y')) =
        Real.exp (s * S₀.inf' hS₀ (d x)) := by
      calc (∑ y' : Y, rStar y' * Real.exp (s * d x y'))
          = ∑ y' : Y, rStar y' * Real.exp (s * S₀.inf' hS₀ (d x)) := by
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            by_cases hy' : y' ∈ S₀
            · rw [hd_const x hpx y' hy']
            · simp [hrStar_zero_of_notMem y' hy']
        _ = (∑ y' : Y, rStar y') * Real.exp (s * S₀.inf' hS₀ (d x)) := (Finset.sum_mul ..).symm
        _ = Real.exp (s * S₀.inf' hS₀ (d x)) := by rw [hrStar_prob.sum_eq_one, one_mul]
    by_cases hy : y ∈ S₀
    · rw [hwStar_kkt x hpx y, hZ_eq, hd_const x hpx y hy,
        mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    · rw [hwStar_zero_of_notMem x hpx y hy, hrStar_zero_of_notMem y hy]
  have hrd_zero : rdObjective p wStar rStar = 0 := by
    rw [rdObjective_def]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    rcases (hp.nonneg x).eq_or_lt with hp0 | hpx
    · simp [← hp0]
    · simp [hwStar_eq_rStar x hpx y]
  linarith

/-- **Unconditional exact CBA RD multiplier bound**: for every `D` with
`minDistortion p d < D` and `D < maxDistortion p d` (with NO subset-threshold restriction),
the exact CBA RD multipliers `cbaRDMultiplier hp hD_min hD_max n` are uniformly bounded above. -/
theorem theorem3_rd_exact_multiplier_upper_bound {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D)
    (hD_max : D < maxDistortion p d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, cbaRDMultiplier hp hD_min hD_max n ≤ C := by
  classical
  obtain ⟨wStar, hwStar, hdistStar, hrd_eq, hminStar⟩ :=
    rateDistortionFn_attained hp d hD_min.le
  set rStar : Y → ℝ := marginalOutput p wStar
  have hrStar_prob : IsProbDist rStar := isProbDist_marginalOutput hp hwStar
  have hkl_antitone : ∀ k : ℕ,
      discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max (k + 1)) ≤
        discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max k) := by
    intro k
    have hstep := theorem1_rd_one_step hp hD_min hD_max hwStar hdistStar rfl k
    have hmarg := lemma2_rd_r_step_isMin hp (isCondChannel_cbaRDChannel hp hD_min hD_max k)
      (isProbDist_cbaRDMarginal hp hD_min hD_max k) (cbaRDMarginal_pos hp hD_min hD_max k)
    have hopt := hminStar (cbaRDChannel hp hD_min hD_max k)
      (isCondChannel_cbaRDChannel hp hD_min hD_max k)
      (expectedDistortion_cbaRDChannel hp hD_min hD_max k).le
    change rdObjective p wStar rStar ≤ rdObjective p (cbaRDChannel hp hD_min hD_max k)
        (marginalOutput p (cbaRDChannel hp hD_min hD_max k)) at hopt
    linarith
  have hkl_le_log : ∀ k : ℕ,
      discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max k) ≤ Real.log (Fintype.card Y) := by
    intro k
    have hle0 : discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max k) ≤
        discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max 0) := by
      induction k with
      | zero => exact le_rfl
      | succ m ih => exact (hkl_antitone m).trans ih
    have hr0_eq : cbaRDMarginal hp hD_min hD_max 0 = fun _ : Y ↦ (1 : ℝ) / Fintype.card Y :=
      funext (cbaRDMarginal_zero hp hD_min hD_max)
    have hinit := discreteKLDiv_uniform_le_log_card hrStar_prob
    rw [← hr0_eq] at hinit
    exact hle0.trans hinit
  by_contra hno
  push Not at hno
  have hex_seq : ∀ m : ℕ, ∃ n : ℕ, (m + 1 : ℝ) ≤ cbaRDMultiplier hp hD_min hD_max n := by
    intro m
    obtain ⟨n, hn⟩ := hno (m + 1) (by positivity)
    exact ⟨n, hn.le⟩
  choose n_s hn_s using hex_seq
  let K : Set (Y → ℝ) := Set.pi Set.univ fun _ : Y ↦ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem_K : ∀ m : ℕ, cbaRDMarginal hp hD_min hD_max (n_s m) ∈ K := by
    intro m y _
    have hr := isProbDist_cbaRDMarginal hp hD_min hD_max (n_s m)
    exact ⟨hr.nonneg y, hr.le_one y⟩
  obtain ⟨rLim, _, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.tendsto_subseq hmem_K
  have hrLim_prob : IsProbDist rLim := by
    rw [isProbDist_iff]
    refine ⟨fun y ↦ ?_, ?_⟩
    · have hpt : Tendsto (fun m ↦ cbaRDMarginal hp hD_min hD_max (n_s (φ m)) y)
          atTop (𝓝 (rLim y)) :=
        (tendsto_pi_nhds.mp hφ_tendsto) y
      exact ge_of_tendsto' hpt fun m ↦
        (isProbDist_cbaRDMarginal hp hD_min hD_max (n_s (φ m))).nonneg y
    · have hsum_tendsto :
          Tendsto (fun m ↦ ∑ y : Y, cbaRDMarginal hp hD_min hD_max (n_s (φ m)) y)
            atTop (𝓝 (∑ y : Y, rLim y)) :=
        tendsto_finset_sum' Finset.univ _ _ atTop fun y _ ↦ (tendsto_pi_nhds.mp hφ_tendsto) y
      have hconst : (fun m ↦ ∑ y : Y, cbaRDMarginal hp hD_min hD_max (n_s (φ m)) y) =
          fun _ ↦ (1 : ℝ) := by
        ext m
        exact (isProbDist_cbaRDMarginal hp hD_min hD_max (n_s (φ m))).sum_eq_one
      rw [hconst] at hsum_tendsto
      exact tendsto_nhds_unique hsum_tendsto tendsto_const_nhds
  have hlam_atTop :
      Tendsto (fun m ↦ cbaRDMultiplier hp hD_min hD_max (n_s (φ m))) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ ↦ ((φ m : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono (fun m ↦ hn_s (φ m)) h1
  let S : Finset Y := Finset.univ.filter fun y : Y ↦ 0 < rLim y
  have hS : S.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hrLim_prob.exists_pos
    exact ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩⟩
  have hS_eq : ∀ y : Y, y ∈ S ↔ 0 < rLim y := fun y ↦ by simp [S]
  have hD_le_S : D ≤ subsetMinDistortion p d S hS := by
    refine le_subsetMinDistortion_of_gibbs_tendsto hp
      (fun m ↦ isProbDist_cbaRDMarginal hp hD_min hD_max (n_s (φ m)))
      hlam_atTop hrLim_prob (fun y ↦ (tendsto_pi_nhds.mp hφ_tendsto) y) hS hS_eq fun m ↦ ?_
    exact (expectedDistortion_cbaRDChannel hp hD_min hD_max (n_s (φ m))).ge
  let S₀ : Finset Y := Finset.univ.filter fun y : Y ↦ 0 < rStar y
  have hS₀_sub_S : ∀ y ∈ S₀, y ∈ S := by
    intro y hy
    have hy_pos : 0 < rStar y := (Finset.mem_filter.mp hy).2
    let ηy : ℝ := rStar y * Real.exp (-(Real.log (Fintype.card Y) + 1) / rStar y)
    have hηy_pos : 0 < ηy := mul_pos hy_pos (Real.exp_pos _)
    have hlb : ∀ m : ℕ, ηy ≤ cbaRDMarginal hp hD_min hD_max (n_s (φ m)) y := fun m ↦
      marginal_pos_lower_bound_of_discreteKLDiv_le hrStar_prob
        (isProbDist_cbaRDMarginal hp hD_min hD_max (n_s (φ m)))
        (cbaRDMarginal_pos hp hD_min hD_max (n_s (φ m)))
        (hkl_le_log (n_s (φ m))) hy_pos
    have hlim_lb : ηy ≤ rLim y :=
      ge_of_tendsto' ((tendsto_pi_nhds.mp hφ_tendsto) y) hlb
    exact (hS_eq y).mpr (lt_of_lt_of_le hηy_pos hlim_lb)
  obtain ⟨hS₀, hS₀_lt_D⟩ :=
    subsetMinDistortion_lt_D_of_optimal_kkt hp hD_min hD_max hwStar hdistStar hrd_eq
  have hS_le_S₀ : subsetMinDistortion p d S hS ≤ subsetMinDistortion p d S₀ hS₀ := by
    rw [subsetMinDistortion_def, subsetMinDistortion_def]
    refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hp.nonneg x)
    exact Finset.le_inf' hS₀ _ fun y hy ↦ Finset.inf'_le (d x) (hS₀_sub_S y hy)
  linarith

end UniformAndExactMultiplierBounds

section UnconditionalTheorem3

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

private lemma exists_uniform_rd_multiplier_bound {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D)
    (_hD_max : D < maxDistortion p d)
    (hD_sub : ∀ (S : Finset Y) (hS : S.Nonempty), subsetMinDistortion p d S hS ≠ D) :
    ∃ (C δ₀ : ℝ), 0 < C ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (r : ℕ → Y → ℝ) (w : ℕ → X → Y → ℝ) (lam : ℕ → ℝ),
        0 ≤ δ → δ ≤ δ₀ →
        (∀ y, r 0 y = (1 : ℝ) / Fintype.card Y) →
        (∀ k, 0 ≤ lam k) →
        (∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ) →
        (∀ k, w k = gibbsChannel (r k) d (lam k)) →
        (∀ k, r (k + 1) = marginalOutput p (w k)) →
        ∀ k : ℕ, lam k ≤ C := by
  classical
  let subsets : Finset (Finset Y) := Finset.univ.powerset.filter Finset.Nonempty
  have hsub_ne : subsets.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), Finset.univ_nonempty⟩⟩
  let δ_sub : ℝ := subsets.inf' hsub_ne fun S : Finset Y ↦
    if hS : S.Nonempty then |D - subsetMinDistortion p d S hS| else 1
  have hδ_sub_pos : 0 < δ_sub := by
    rw [Finset.lt_inf'_iff]
    intro S hmem
    have hS : S.Nonempty := (Finset.mem_filter.mp hmem).2
    rw [dite_eq_left hS]
    exact abs_pos.mpr (sub_ne_zero.mpr (hD_sub S hS).symm)
  let δ₀ : ℝ := (1 / 2) * min (D - minDistortion p d) δ_sub
  have hδ₀_pos : 0 < δ₀ := mul_pos (by norm_num) (lt_min (sub_pos.mpr hD_min) hδ_sub_pos)
  have hδ₀_min : δ₀ < D - minDistortion p d := by
    dsimp only [δ₀]
    linarith [min_le_left (D - minDistortion p d) δ_sub]
  have hδ₀_sub : ∀ (S : Finset Y) (hS : S.Nonempty),
      δ₀ < |D - subsetMinDistortion p d S hS| := by
    intro S hS
    have hmem : S ∈ subsets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩
    have hle1 : δ₀ ≤ (1 / 2) * δ_sub :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have hle2 : δ_sub ≤ |D - subsetMinDistortion p d S hS| := by
      have h1 := Finset.inf'_le (fun Z : Finset Y ↦
        if hZ : Z.Nonempty then |D - subsetMinDistortion p d Z hZ| else 1) hmem
      rwa [dite_eq_left hS] at h1
    linarith
  obtain ⟨C, hC_pos, hC_bound⟩ :=
    theorem3_rd_multiplier_upper_bound_uniform hp hδ₀_min hδ₀_sub
  exact ⟨C, δ₀, hC_pos, hδ₀_pos, hC_bound⟩

/-- Unconditional best-iterate bound directly against $R(D) = \mathrm{rateDistortionFn}\ p\ d\ D$
for any $\delta$-inexact CBA RD trajectory with $D \ge D_{\min}$: among the first $n \ge 1$
iterates, there exists $k < n$ achieving
$$f_R(\mathbf{w}^{(k)}, \mathbf{r}^{(k)}) - R(D) \le
\frac{\log |Y| + \delta \sum_{j=0}^{n-1} \lambda^{(j)}}{n}.$$ -/
theorem theorem3_rd_inexact_best_rateDistortionFn {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D δ : ℝ} (hD_min : minDistortion p d ≤ D)
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_nonneg : ∀ k, 0 ≤ lam k)
    (hroot : ∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {n : ℕ} (hn : 0 < n) :
    ∃ k < n,
      rdObjective p (w k) (r k) - rateDistortionFn p d D ≤
        (Real.log (Fintype.card Y) + δ * ∑ k ∈ Finset.range n, lam k) / n := by
  obtain ⟨wStar, hwStar, hdistStar, hrd_eq, _⟩ := rateDistortionFn_attained hp d hD_min
  rw [← hrd_eq]
  exact theorem3_rd_inexact_best_bound hp hr0 hlam_nonneg hroot hw_eq hr_succ
    hwStar hdistStar rfl hn

private lemma inexact_rd_iter_diff_le {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D δ C : ℝ}
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_nonneg : ∀ k, 0 ≤ lam k)
    (hlam_le : ∀ k, lam k ≤ C)
    (hroot : ∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {k m : ℕ} (hkm : k ≤ m) :
    rdObjective p (w m) (r m) - rdObjective p (w k) (r k) ≤
      2 * ((m - k : ℕ) : ℝ) * C * δ := by
  have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans (hroot 0)
  induction hkm with
  | refl => simp
  | @step m hkm ih =>
    have hstep := inexact_rd_step_diff_le hp hr0 hlam_nonneg hroot hw_eq hr_succ m
    have hstep_C : rdObjective p (w (m + 1)) (r (m + 1)) - rdObjective p (w m) (r m) ≤
        2 * C * δ :=
      hstep.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hlam_le (m + 1)) (by norm_num)) hδ_nn)
    have hcast : ((m + 1 - k : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) + 1 := by
      rw [Nat.sub_add_comm hkm, Nat.cast_add, Nat.cast_one]
    calc rdObjective p (w (m + 1)) (r (m + 1)) - rdObjective p (w k) (r k)
        = (rdObjective p (w (m + 1)) (r (m + 1)) - rdObjective p (w m) (r m)) +
            (rdObjective p (w m) (r m) - rdObjective p (w k) (r k)) := by ring
      _ ≤ 2 * C * δ + 2 * ((m - k : ℕ) : ℝ) * C * δ := add_le_add hstep_C ih
      _ = 2 * ((m + 1 - k : ℕ) : ℝ) * C * δ := by rw [hcast]; ring

/-- **Theorem 3 (`\label{thm: 3}`, unconditional best-iterate $\varepsilon$-approximation)**:
for any distortion target $D \in (D_{\min}, D_{\max})$ avoiding the finite set of subset-minimum
thresholds $\{D_S \mid \emptyset \ne S \subseteq Y\}$, there exist an explicit multiplier bound
$C > 0$ and tolerance threshold $\delta_0 > 0$ such that for any accuracy $\varepsilon > 0$,
tolerance $0 \le \delta \le \min(\delta_0, \varepsilon / (2C))$, and iteration budget
$n \ge (2 \log |Y|) / \varepsilon$ ($n \ge 1$), some iterate $k < n$ satisfies
$f_R(\mathbf{w}^{(k)}, \mathbf{r}^{(k)}) - R(D) \le \varepsilon$. -/
theorem theorem3_rd_eps_approx_best {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D)
    (hD_max : D < maxDistortion p d)
    (hD_sub : ∀ (S : Finset Y) (hS : S.Nonempty), subsetMinDistortion p d S hS ≠ D) :
    ∃ (C δ₀ : ℝ), 0 < C ∧ 0 < δ₀ ∧
      ∀ (n : ℕ) (ε δ : ℝ)
        (r : ℕ → Y → ℝ) (w : ℕ → X → Y → ℝ) (lam : ℕ → ℝ),
        0 < ε → 0 ≤ δ → δ ≤ δ₀ →
        δ ≤ ε / (2 * C) →
        0 < n → (2 * Real.log (Fintype.card Y)) / ε ≤ n →
        (∀ y, r 0 y = (1 : ℝ) / Fintype.card Y) →
        (∀ k, 0 ≤ lam k) →
        (∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ) →
        (∀ k, w k = gibbsChannel (r k) d (lam k)) →
        (∀ k, r (k + 1) = marginalOutput p (w k)) →
        ∃ k < n, rdObjective p (w k) (r k) - rateDistortionFn p d D ≤ ε := by
  obtain ⟨C, δ₀, hC_pos, hδ₀_pos, hC_bound⟩ :=
    exists_uniform_rd_multiplier_bound hp hD_min hD_max hD_sub
  refine ⟨C, δ₀, hC_pos, hδ₀_pos, ?_⟩
  intro n ε δ r w lam hε hδ_nn hδ_le0 hδ_le hn hn_ge hr0 hlam_nn hroot hw_eq hr_succ
  have hlam_le : ∀ k, lam k ≤ C := hC_bound δ r w lam hδ_nn hδ_le0 hr0 hlam_nn hroot hw_eq hr_succ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨k, hk_lt, hk_le⟩ := theorem3_rd_inexact_best_rateDistortionFn hp hD_min.le
    hr0 hlam_nn hroot hw_eq hr_succ hn
  have hsum_lam : (∑ j ∈ Finset.range n, lam j) ≤ (n : ℝ) * C :=
    (Finset.sum_le_sum fun j _ ↦ hlam_le j).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hterm1 : Real.log (Fintype.card Y) / n ≤ ε / 2 := by
    rw [div_le_iff₀ hn_pos]
    have h1 : 2 * Real.log (Fintype.card Y) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn_ge
    linarith [show ε / 2 * (n : ℝ) = ((n : ℝ) * ε) / 2 by ring]
  have hterm2 : (δ * ∑ j ∈ Finset.range n, lam j) / n ≤ ε / 2 := by
    have hmul : δ * (∑ j ∈ Finset.range n, lam j) ≤ (ε / (2 * C)) * ((n : ℝ) * C) :=
      mul_le_mul hδ_le hsum_lam
        (Finset.sum_nonneg fun j _ ↦ hlam_nn j) (div_nonneg hε.le (by linarith))
    have hcancel : (ε / (2 * C)) * ((n : ℝ) * C) = (ε / 2) * n := by field_simp [hC_pos.ne']
    rw [div_le_iff₀ hn_pos]; linarith
  refine ⟨k, hk_lt, ?_⟩
  calc rdObjective p (w k) (r k) - rateDistortionFn p d D
      ≤ (Real.log (Fintype.card Y) + δ * ∑ j ∈ Finset.range n, lam j) / n := hk_le
    _ = Real.log (Fintype.card Y) / n + (δ * ∑ j ∈ Finset.range n, lam j) / n := add_div _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
    _ = ε := add_halves ε

/-- Canonical `InformationTheory.rateDistortion` corollary of `theorem3_rd_eps_approx_best`. -/
theorem theorem3_rd_eps_approx_infoTheory {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D)
    (hD_max : D < maxDistortion p d)
    (hD_sub : ∀ (S : Finset Y) (hS : S.Nonempty), subsetMinDistortion p d S hS ≠ D) :
    ∃ (C δ₀ : ℝ), 0 < C ∧ 0 < δ₀ ∧
      ∀ (n : ℕ) (ε δ : ℝ)
        (r : ℕ → Y → ℝ) (w : ℕ → X → Y → ℝ) (lam : ℕ → ℝ),
        0 < ε → 0 ≤ δ → δ ≤ δ₀ →
        δ ≤ ε / (2 * C) →
        0 < n → (2 * Real.log (Fintype.card Y)) / ε ≤ n →
        (∀ y, r 0 y = (1 : ℝ) / Fintype.card Y) →
        (∀ k, 0 ≤ lam k) →
        (∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ) →
        (∀ k, w k = gibbsChannel (r k) d (lam k)) →
        (∀ k, r (k + 1) = marginalOutput p (w k)) →
        ∃ k < n, rdObjective p (w k) (r k) - InformationTheory.rateDistortion hp.toPMF d D ≤ ε := by
  obtain ⟨C, δ₀, hC_pos, hδ₀_pos, happrox⟩ :=
    theorem3_rd_eps_approx_best hp hD_min hD_max hD_sub
  refine ⟨C, δ₀, hC_pos, hδ₀_pos, fun n ε δ r w lam hε hδ_nn hδ_le0 hδ_le hn hn_ge hr0 hlam_nn
    hroot hw_eq hr_succ ↦ ?_⟩
  rw [← rateDistortionFn_eq_rateDistortion hp d D]
  exact happrox n ε δ r w lam hε hδ_nn hδ_le0 hδ_le hn hn_ge hr0 hlam_nn hroot
    hw_eq hr_succ

/-- **Theorem 3 (`\label{thm: 3}`, unconditional final-iterate $\varepsilon$-approximation)**:
under the tighter root-finding tolerance $\delta \le \min(\delta_0, \varepsilon / (2 (2n + 1) C))$
and iteration budget $n \ge (2 \log |Y|) / \varepsilon$ ($n \ge 1$), the final iterate
unconditionally satisfies $f_R(\mathbf{w}^{(n-1)}, \mathbf{r}^{(n-1)}) - R(D) \le \varepsilon$
without requiring objective monotonicity along the inexact trajectory. -/
theorem theorem3_rd_eps_approx_final {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D)
    (hD_max : D < maxDistortion p d)
    (hD_sub : ∀ (S : Finset Y) (hS : S.Nonempty), subsetMinDistortion p d S hS ≠ D) :
    ∃ (C δ₀ : ℝ), 0 < C ∧ 0 < δ₀ ∧
      ∀ (n : ℕ) (ε δ : ℝ)
        (r : ℕ → Y → ℝ) (w : ℕ → X → Y → ℝ) (lam : ℕ → ℝ),
        0 < ε → 0 ≤ δ → δ ≤ δ₀ →
        δ ≤ ε / (2 * (2 * (n : ℝ) + 1) * C) →
        0 < n → (2 * Real.log (Fintype.card Y)) / ε ≤ n →
        (∀ y, r 0 y = (1 : ℝ) / Fintype.card Y) →
        (∀ k, 0 ≤ lam k) →
        (∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ) →
        (∀ k, w k = gibbsChannel (r k) d (lam k)) →
        (∀ k, r (k + 1) = marginalOutput p (w k)) →
        rdObjective p (w (n - 1)) (r (n - 1)) - rateDistortionFn p d D ≤ ε := by
  obtain ⟨C, δ₀, hC_pos, hδ₀_pos, hC_bound⟩ :=
    exists_uniform_rd_multiplier_bound hp hD_min hD_max hD_sub
  refine ⟨C, δ₀, hC_pos, hδ₀_pos, ?_⟩
  intro n ε δ r w lam hε hδ_nn hδ_le0 hδ_le hn hn_ge hr0 hlam_nn hroot hw_eq hr_succ
  have hlam_le : ∀ k, lam k ≤ C := hC_bound δ r w lam hδ_nn hδ_le0 hr0 hlam_nn hroot hw_eq hr_succ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨k, hk_lt, hk_le⟩ := theorem3_rd_inexact_best_rateDistortionFn hp hD_min.le
    hr0 hlam_nn hroot hw_eq hr_succ hn
  have hkm : k ≤ n - 1 := Nat.le_sub_one_of_lt hk_lt
  have hdiff := inexact_rd_iter_diff_le hp hr0 hlam_nn hlam_le hroot hw_eq hr_succ hkm
  have hsub_le : ((n - 1 - k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  have hdiff_le :
      rdObjective p (w (n - 1)) (r (n - 1)) - rdObjective p (w k) (r k) ≤
        2 * (n : ℝ) * C * δ := by
    calc rdObjective p (w (n - 1)) (r (n - 1)) - rdObjective p (w k) (r k)
        ≤ 2 * ((n - 1 - k : ℕ) : ℝ) * C * δ := hdiff
      _ ≤ 2 * (n : ℝ) * C * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ_nn
          refine mul_le_mul_of_nonneg_right ?_ hC_pos.le
          exact mul_le_mul_of_nonneg_left hsub_le (by norm_num)
  have hsum_lam : (∑ j ∈ Finset.range n, lam j) ≤ (n : ℝ) * C :=
    (Finset.sum_le_sum fun j _ ↦ hlam_le j).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hbest_le :
      rdObjective p (w k) (r k) - rateDistortionFn p d D ≤
        Real.log (Fintype.card Y) / n + C * δ := by
    have hmul : δ * (∑ j ∈ Finset.range n, lam j) ≤ δ * ((n : ℝ) * C) :=
      mul_le_mul_of_nonneg_left hsum_lam hδ_nn
    have hdiv : (δ * ∑ j ∈ Finset.range n, lam j) / n ≤ C * δ := by
      rw [div_le_iff₀ hn_pos]
      linarith [show C * δ * (n : ℝ) = δ * ((n : ℝ) * C) by ring]
    calc rdObjective p (w k) (r k) - rateDistortionFn p d D
        ≤ (Real.log (Fintype.card Y) + δ * ∑ j ∈ Finset.range n, lam j) / n := hk_le
      _ = Real.log (Fintype.card Y) / n + (δ * ∑ j ∈ Finset.range n, lam j) / n := add_div _ _ _
      _ ≤ Real.log (Fintype.card Y) / n + C * δ := by linarith
  have hterm1 : Real.log (Fintype.card Y) / n ≤ ε / 2 := by
    rw [div_le_iff₀ hn_pos]
    have h1 : 2 * Real.log (Fintype.card Y) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn_ge
    linarith [show ε / 2 * (n : ℝ) = ((n : ℝ) * ε) / 2 by ring]
  have hterm2 : (2 * (n : ℝ) + 1) * C * δ ≤ ε / 2 := by
    have hden_pos : 0 < 2 * (2 * (n : ℝ) + 1) * C := by positivity
    calc (2 * (n : ℝ) + 1) * C * δ
        ≤ (2 * (n : ℝ) + 1) * C * (ε / (2 * (2 * (n : ℝ) + 1) * C)) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = ε / 2 := by field_simp [hden_pos.ne']
  calc rdObjective p (w (n - 1)) (r (n - 1)) - rateDistortionFn p d D
      = (rdObjective p (w (n - 1)) (r (n - 1)) - rdObjective p (w k) (r k)) +
          (rdObjective p (w k) (r k) - rateDistortionFn p d D) := by ring
    _ ≤ 2 * (n : ℝ) * C * δ + (Real.log (Fintype.card Y) / n + C * δ) :=
        add_le_add hdiff_le hbest_le
    _ = Real.log (Fintype.card Y) / n + (2 * (n : ℝ) + 1) * C * δ := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
    _ = ε := add_halves ε

/-- **Theorem 3 (`\label{thm: 3}`, end-to-end $\varepsilon$-approximation and arithmetic
complexity)**: directly on a finite-alphabet RD instance `(p, d, D)` with
`minDistortion p d < D`, `D < maxDistortion p d`, `subsetMinDistortion p d S hS ≠ D` for every
nonempty subset `S : Finset Y`, and `2 ≤ Fintype.card Y`, there exist explicit constants `C > 0`,
`δ₀ > 0`, and `K > 0` such that for any accuracy
`ε ∈ (0, min (1 / 4) (min (C / 2) (2 * C * δ₀))]`, outer iteration budget
`n ∈ [(2 * Real.log (Fintype.card Y)) / ε, (2 * Real.log (Fintype.card Y)) / ε + 1]`,
root-finding tolerance `0 ≤ δ ≤ ε / (2 * C)`, and
$O(1 + |\log |\log(\varepsilon / (2C))||)$ inner Newton steps per outer iteration, some iterate
$k < n$ achieves $f_R(\mathbf{w}^{(k)}, \mathbf{r}^{(k)}) - R(D) \le \varepsilon$ with total
arithmetic operation count at most
$K \frac{|X| |Y| \log |Y|}{\varepsilon} (1 + \log |\log \varepsilon|)$. -/
theorem theorem3_rd_end_to_end {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D)
    (hD_max : D < maxDistortion p d)
    (hD_sub : ∀ (S : Finset Y) (hS : S.Nonempty), subsetMinDistortion p d S hS ≠ D)
    (hcardY : 2 ≤ Fintype.card Y) {cNewton : ℝ} (hcNewton : 0 < cNewton) :
    ∃ (C δ₀ K : ℝ), 0 < C ∧ 0 < δ₀ ∧ 0 < K ∧
      ∀ (n : ℕ) (ε δ newtonSteps : ℝ)
        (r : ℕ → Y → ℝ) (w : ℕ → X → Y → ℝ) (lam : ℕ → ℝ),
        0 < ε → ε ≤ min (1 / 4) (min (C / 2) (2 * C * δ₀)) →
        (2 * Real.log (Fintype.card Y)) / ε ≤ n →
        (n : ℝ) ≤ (2 * Real.log (Fintype.card Y)) / ε + 1 →
        0 ≤ δ →
        δ ≤ ε / (2 * C) →
        (∀ y, r 0 y = (1 : ℝ) / Fintype.card Y) →
        (∀ k, 0 ≤ lam k) →
        (∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ) →
        (∀ k, w k = gibbsChannel (r k) d (lam k)) →
        (∀ k, r (k + 1) = marginalOutput p (w k)) →
        0 ≤ newtonSteps →
        newtonSteps ≤ cNewton * (1 + abs (Real.log |Real.log (ε / (2 * C))|)) →
        (∃ k < n, rdObjective p (w k) (r k) - rateDistortionFn p d D ≤ ε) ∧
        rdCBAOperationCount (Fintype.card X) (Fintype.card Y) n newtonSteps ≤
          K * (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) *
            Real.log (Fintype.card Y) / ε) * (1 + Real.log |Real.log ε|)) := by
  obtain ⟨C, δ₀, hC_pos, hδ₀_pos, happrox⟩ :=
    theorem3_rd_eps_approx_best hp hD_min hD_max hD_sub
  obtain ⟨K, hK_pos, hcomp⟩ := theorem3_rd_arithmetic_complexity hC_pos hcNewton
  refine ⟨C, δ₀, K, hC_pos, hδ₀_pos, hK_pos, ?_⟩
  intro n ε δ newtonSteps r w lam hε_pos hε_le hn_lb hn_ub hδ_nn hδ_le
    hr0 hlam_nn hroot hw_eq hr_succ hnewt_nn hnewton
  have hε_comp : ε ≤ min (1 / 4) (C / 2) :=
    le_min (le_trans hε_le (min_le_left _ _))
      (le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_δ₀ : ε ≤ 2 * C * δ₀ :=
    le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ_le0 : δ ≤ δ₀ := by
    have h1 : ε / (2 * C) ≤ δ₀ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact hδ_le.trans h1
  have hlogN_pos : 0 < Real.log (Fintype.card Y) := by
    have hN_ge : (2 : ℝ) ≤ Fintype.card Y := Nat.ofNat_le_cast.mpr hcardY
    exact Real.log_pos (by linarith)
  have hn_pos : 0 < n := by
    have hpos_real : (0 : ℝ) < n :=
      lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hlogN_pos) hε_pos) hn_lb
    exact Nat.cast_pos.mp hpos_real
  refine ⟨?_, ?_⟩
  · exact happrox n ε δ r w lam hε_pos hδ_nn hδ_le0 hδ_le hn_pos hn_lb
      hr0 hlam_nn hroot hw_eq hr_succ
  · exact hcomp (Fintype.card X) (Fintype.card Y) n ε newtonSteps
      hcardY hε_pos hε_comp hn_ub hnewt_nn hnewton

/-- **Theorem 3 (`\label{thm: 3}`, exact-trajectory $\varepsilon$-approximation with no
subset-threshold restriction)**: for every $D \in (D_{\min}, D_{\max})$, there exists `C > 0`
bounding all exact CBA RD multipliers `cbaRDMultiplier hp hD_min hD_max k ≤ C`, and every outer
iteration budget $n \ge (2 \log |Y|) / \varepsilon$ ($n \ge 1$) satisfies
$0 \le f_R(\mathbf{w}^{(n-1)}, \mathbf{r}^{(n-1)}) - R(D) \le \varepsilon$. -/
theorem theorem3_rd_exact_eps_approx {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D)
    (hD_max : D < maxDistortion p d) :
    ∃ C : ℝ, 0 < C ∧
      (∀ k : ℕ, cbaRDMultiplier hp hD_min hD_max k ≤ C) ∧
      ∀ (n : ℕ) (ε : ℝ),
        0 < ε → 0 < n → (2 * Real.log (Fintype.card Y)) / ε ≤ n →
        0 ≤ rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
              (cbaRDMarginal hp hD_min hD_max (n - 1)) - rateDistortionFn p d D ∧
        rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
              (cbaRDMarginal hp hD_min hD_max (n - 1)) - rateDistortionFn p d D ≤ ε := by
  obtain ⟨C, hC_pos, hC_le⟩ := theorem3_rd_exact_multiplier_upper_bound hp hD_min hD_max
  refine ⟨C, hC_pos, hC_le, fun n ε hε hn hn_ge ↦ ?_⟩
  refine ⟨(theorem1_rd_convergence_rateDistortionFn hp hD_min hD_max hn).1, ?_⟩
  obtain ⟨wStar, hwStar, hdistStar, hrd_eq, _⟩ := rateDistortionFn_attained hp d hD_min.le
  rw [← hrd_eq]
  have hroot : ∀ k : ℕ, |rdRootFn p d D (cbaRDMarginal hp hD_min hD_max k)
      (cbaRDMultiplier hp hD_min hD_max k)| ≤ 0 := fun k ↦ by
    have h0 : rdRootFn p d D (cbaRDMarginal hp hD_min hD_max k)
        (cbaRDMultiplier hp hD_min hD_max k) = 0 :=
      rdRootFn_rdExactMultiplier_eq_zero hp (isProbDist_cbaRDMarginal hp hD_min hD_max k)
        (cbaRDMarginal_pos hp hD_min hD_max k) hD_min hD_max
    rw [h0, abs_zero]
  exact theorem3_rd_eps_approx hp (cbaRDMarginal_zero hp hD_min hD_max)
    (fun k ↦ (cbaRDMultiplier_pos hp hD_min hD_max k).le) hC_le hC_pos hroot
    (fun _ ↦ rfl) (fun _ ↦ rfl) hwStar hdistStar rfl hn hε hn_ge (by positivity)
    fun k hk ↦ lemma3_rd_antitone hp hD_min hD_max (by omega)

/-- Exact-trajectory end-to-end $\varepsilon$-approximation and arithmetic complexity for
Theorem 3 without any subset-threshold restriction. -/
theorem theorem3_rd_exact_end_to_end {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D)
    (hD_max : D < maxDistortion p d)
    (hcardY : 2 ≤ Fintype.card Y) {cNewton : ℝ} (hcNewton : 0 < cNewton) :
    ∃ (C K : ℝ), 0 < C ∧ 0 < K ∧
      (∀ k : ℕ, cbaRDMultiplier hp hD_min hD_max k ≤ C) ∧
      ∀ (n : ℕ) (ε newtonSteps : ℝ),
        0 < ε → ε ≤ min (1 / 4) (C / 2) →
        (2 * Real.log (Fintype.card Y)) / ε ≤ n →
        (n : ℝ) ≤ (2 * Real.log (Fintype.card Y)) / ε + 1 →
        0 ≤ newtonSteps →
        newtonSteps ≤ cNewton * (1 + abs (Real.log |Real.log (ε / (2 * C))|)) →
        (0 ≤ rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
                (cbaRDMarginal hp hD_min hD_max (n - 1)) - rateDistortionFn p d D ∧
         rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
                (cbaRDMarginal hp hD_min hD_max (n - 1)) - rateDistortionFn p d D ≤ ε) ∧
        rdCBAOperationCount (Fintype.card X) (Fintype.card Y) n newtonSteps ≤
          K * (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) *
            Real.log (Fintype.card Y) / ε) * (1 + Real.log |Real.log ε|)) := by
  obtain ⟨C, hC_pos, hC_le, hexact⟩ := theorem3_rd_exact_eps_approx hp hD_min hD_max
  obtain ⟨K, hK_pos, hcomp⟩ := theorem3_rd_arithmetic_complexity hC_pos hcNewton
  refine ⟨C, K, hC_pos, hK_pos, hC_le, ?_⟩
  intro n ε newtonSteps hε_pos hε_le hn_lb hn_ub hnewt_nn hnewton
  have hlogN_pos : 0 < Real.log (Fintype.card Y) := by
    have hN_ge : (2 : ℝ) ≤ Fintype.card Y := Nat.ofNat_le_cast.mpr hcardY
    exact Real.log_pos (by linarith)
  have hn_pos : 0 < n := by
    have hpos_real : (0 : ℝ) < n :=
      lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hlogN_pos) hε_pos) hn_lb
    exact Nat.cast_pos.mp hpos_real
  exact ⟨hexact n ε hε_pos hn_pos hn_lb,
    hcomp (Fintype.card X) (Fintype.card Y) n ε newtonSteps
      hcardY hε_pos hε_le hn_ub hnewt_nn hnewton⟩

end UnconditionalTheorem3

end Papers.arxiv_2305_02650

end
