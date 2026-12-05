module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Yang, Ercai Chen, Xiaoyao Zhou,
   "Non-dense orbit sets carry full metric mean dimension", arXiv:2306.05005 (v2),
   https://arxiv.org/abs/2306.05005v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05005/README.md.
-/

public import Papers.arxiv_2306_05005.Defs

/-!
# Non-Dense Orbit Sets and Strict Metric Mean Dimension Preliminaries

This module establishes topological openness of Bowen balls and separation bounds for
non-transitive points, proves that non-dense orbit sets `nonDenseOrbitSet f z₀` are nonempty under
specification, proves equivalence between the strict `(n, ε)`-separated metric mean dimensions
(`strictUpperMetricMeanDim`, `strictLowerMetricMeanDim` from `Papers.arxiv_2306_05005.Defs`)
and the canonical metric mean dimensions, recalls subset monotonicity of Bowen metric mean
dimension, proves coincidence on compact forward-invariant subsets, and provides unified scale
extraction lemmas.

## Main declarations

- `Papers.arxiv_2306_05005.not_isTransitivePoint_iff_forwardOrbitClosure_ne_univ`: orbit-closure
  characterization of non-transitive points.
- `Papers.arxiv_2306_05005.isOpen_bowenBall_of_continuous`,
  `Papers.arxiv_2306_05005.exists_dist_ge_of_not_isTransitivePoint`,
  `Papers.arxiv_2306_05005.nonempty_nonDenseOrbitSet_of_hasSpecification`: openness of Bowen
  balls, metric separation of non-transitive points, and nonemptiness of `E(z₀)` under
  specification.
- `Papers.arxiv_2306_05005.strictUpperMetricMeanDim_eq_upperMetricMeanDim`,
  `Papers.arxiv_2306_05005.strictLowerMetricMeanDim_eq_lowerMetricMeanDim`,
  `Papers.arxiv_2306_05005.bowenUpperMetricMeanDim_mono`,
  `Papers.arxiv_2306_05005.bowenLowerMetricMeanDim_mono`,
  `Papers.arxiv_2306_05005.bowenUpperMetricMeanDim_eq_strictUpperMetricMeanDim`,
  `Papers.arxiv_2306_05005.bowenLowerMetricMeanDim_eq_strictLowerMetricMeanDim`,
  `Papers.arxiv_2306_05005.bowenUpperMetricMeanDim_nonDenseOrbitSet_le`,
  `Papers.arxiv_2306_05005.bowenLowerMetricMeanDim_nonDenseOrbitSet_le`: strict/non-strict
  equivalences, monotonicity, coincidence on compact invariant subsets, and upper bounds for
  non-dense orbit sets.
- `Papers.arxiv_2306_05005.exists_scale_params_of_lt_upperMetricMeanDim`,
  `Papers.arxiv_2306_05005.exists_scale_params_of_lt_lowerMetricMeanDim`: unified scale and
  separated-set extraction lemmas for lower-bound constructions.

## Source correspondence

Corresponds to Sections 1–2 of `arXiv:2306.05005`:

- Definition of `E(z₀)` (`Section 1`): `Papers.arxiv_2306_05005.nonDenseOrbitSet` (in
  `Defs.lean`).
- Strict `(n, ε)`-separated metric mean dimension (`Section 2`):
  `Papers.arxiv_2306_05005.strictScaleEntropySep`,
  `Papers.arxiv_2306_05005.strictUpperMetricMeanDim`,
  `Papers.arxiv_2306_05005.strictLowerMetricMeanDim` (in `Defs.lean`), and
  `Papers.arxiv_2306_05005.strictUpperMetricMeanDim_eq_upperMetricMeanDim`,
  `Papers.arxiv_2306_05005.strictLowerMetricMeanDim_eq_lowerMetricMeanDim`.
- Monotonicity (`Remark`, `main.tex:190-197`):
  `Papers.arxiv_2306_05005.bowenUpperMetricMeanDim_mono`,
  `Papers.arxiv_2306_05005.bowenLowerMetricMeanDim_mono`.
- Coincidence (`Proposition 2.1`):
  `Papers.arxiv_2306_05005.bowenUpperMetricMeanDim_eq_strictUpperMetricMeanDim`,
  `Papers.arxiv_2306_05005.bowenLowerMetricMeanDim_eq_strictLowerMetricMeanDim` (which generalize
  the compact nonempty statement by omitting the nonemptiness requirement).
-/

public section

namespace Papers.arxiv_2306_05005

open Dynamics Set Filter Topology Bornology ExpGrowth ENNReal
open scoped NNReal ENNReal

section NonDenseOrbitSet

/-- Equivalence between `¬ IsTransitivePoint f z₀` and `forwardOrbitClosure f z₀ ≠ Set.univ`. -/
theorem not_isTransitivePoint_iff_forwardOrbitClosure_ne_univ {X : Type*} [TopologicalSpace X]
    {f : X → X} {z₀ : X} :
    ¬ IsTransitivePoint f z₀ ↔ forwardOrbitClosure f z₀ ≠ Set.univ := by
  rw [isTransitivePoint_iff, dense_iff_closure_eq, forwardOrbitClosure_def, forwardOrbit_def]

/-- Every open Bowen ball `bowenBall f n x ε` is open under a continuous map `f`. -/
theorem isOpen_bowenBall_of_continuous {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hf : Continuous f) (n : ℕ) (x : X) (ε : ℝ) : IsOpen (bowenBall f n x ε) := by
  have heq : bowenBall f n x ε =
      ⋂ k ∈ Finset.range n, (fun y ↦ f^[k] y) ⁻¹' Metric.ball (f^[k] x) ε := by
    ext y
    simp only [mem_bowenBall_iff, mem_iInter, Finset.mem_range, mem_preimage, Metric.mem_ball]
  rw [heq]
  exact isOpen_biInter_finset fun k _ ↦ Metric.isOpen_ball.preimage (hf.iterate k)

/-- A center point lies in its own Bowen ball of positive radius `0 < ε`. -/
lemma mem_bowenBall_self {X : Type*} [PseudoMetricSpace X] (f : X → X) (n : ℕ) (x : X)
    {ε : ℝ} (hε : 0 < ε) : x ∈ bowenBall f n x ε := by
  intro k _; simpa only [dist_self] using hε

/-- A non-transitive point `z₀` leaves its forward orbit closure outside some open ball around
some point `y : X`, yielding `y` and `ε₀ > 0` with `2 * ε₀ ≤ dist y (f^[n] z₀)` for all `n`. -/
theorem exists_dist_ge_of_not_isTransitivePoint {X : Type*} [PseudoMetricSpace X] {f : X → X}
    {z₀ : X} (hz₀ : ¬ IsTransitivePoint f z₀) :
    ∃ y : X, ∃ ε₀ > 0, ∀ n : ℕ, 2 * ε₀ ≤ dist y (f^[n] z₀) := by
  have hne : forwardOrbitClosure f z₀ ≠ Set.univ :=
    not_isTransitivePoint_iff_forwardOrbitClosure_ne_univ.mp hz₀
  obtain ⟨y, hy⟩ : ∃ y : X, y ∈ (forwardOrbitClosure f z₀)ᶜ := by
    by_contra! hall
    exact hne (Set.eq_univ_iff_forall.mpr fun x ↦ by simpa using hall x)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isClosed_forwardOrbitClosure f z₀).isOpen_compl y hy
  refine ⟨y, r / 2, half_pos hr, fun n ↦ ?_⟩
  have hn_mem : f^[n] z₀ ∈ forwardOrbitClosure f z₀ := iterate_mem_forwardOrbitClosure f z₀ n
  have hnot : f^[n] z₀ ∉ Metric.ball y r := fun hmem ↦ (hball hmem) hn_mem
  rw [Metric.mem_ball, not_lt, dist_comm] at hnot
  linarith

/-- If every forward iterate `f^[j] x` stays outside the open Bowen ball `bowenBall f K z₀ ε`
for a positive radius `0 < ε` and continuous `f`, then `x ∈ nonDenseOrbitSet f z₀`. -/
theorem mem_nonDenseOrbitSet_of_disjoint_bowenBall {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hf : Continuous f) {z₀ x : X} (K : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hdisj : ∀ j : ℕ, f^[j] x ∉ bowenBall f K z₀ ε) : x ∈ nonDenseOrbitSet f z₀ := by
  rw [mem_nonDenseOrbitSet_iff, forwardOrbitClosure_def, Metric.mem_closure_iff]
  intro hmem
  have hopen := isOpen_bowenBall_of_continuous hf K z₀ ε
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen z₀ (mem_bowenBall_self f K z₀ hε)
  obtain ⟨u, ⟨j, rfl⟩, hzu⟩ := hmem r hr
  exact hdisj j (hsub (by rwa [Metric.mem_ball, dist_comm]))

/-- Under `HasSpecification f` and continuity on a compact pseudometric space `X`, the non-dense
orbit set `nonDenseOrbitSet f z₀` of any non-transitive point `z₀` is nonempty. -/
theorem nonempty_nonDenseOrbitSet_of_hasSpecification {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {f : X → X} (hf : Continuous f) (hspec : HasSpecification f) {z₀ : X}
    (hz₀ : ¬ IsTransitivePoint f z₀) : (nonDenseOrbitSet f z₀).Nonempty := by
  obtain ⟨y, ε₀, hε₀, hy⟩ := exists_dist_ge_of_not_isTransitivePoint hz₀
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  obtain ⟨M, hM⟩ := hasSpecification_iff_exists_gap.mp hspec ε hε
  let B : ℕ → Set X := fun K ↦
    ⋂ k ∈ Finset.range (K + 1), {x : X | dist (f^[k * (M + 1)] x) y ≤ ε}
  have hB_closed : ∀ K : ℕ, IsClosed (B K) := fun K ↦
    isClosed_biInter fun k _ ↦
      (isClosed_le ((hf.iterate (k * (M + 1))).dist continuous_const) continuous_const)
  have hB_anti : ∀ K : ℕ, B (K + 1) ⊆ B K := fun K x hx ↦ by
    simp only [B, mem_iInter, Finset.mem_range, mem_ofPred_eq] at hx ⊢
    exact fun k hk ↦ hx k (Nat.lt_succ_of_lt hk)
  have hB_ne : ∀ K : ℕ, (B K).Nonempty := fun K ↦ by
    let a : Fin (K + 1) → ℕ := fun k ↦ k.1 * (M + 1)
    obtain ⟨x, hx⟩ := hM (K + 1) (Nat.succ_pos K) (fun _ ↦ y) a a (fun _ ↦ le_rfl)
      fun j hj ↦ by dsimp only [a]; nlinarith
    refine ⟨x, ?_⟩
    simp only [B, mem_iInter, Finset.mem_range, mem_ofPred_eq]
    intro k hk
    have hlt := hx ⟨k, hk⟩ (k * (M + 1)) le_rfl le_rfl
    have hsub : k * (M + 1) - a ⟨k, hk⟩ = 0 := by simp [a]
    rw [hsub, Function.iterate_zero_apply] at hlt
    exact hlt.le
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    B hB_anti hB_ne (hB_closed 0).isCompact hB_closed
  refine ⟨x, mem_nonDenseOrbitSet_of_disjoint_bowenBall hf (M + 1) hε fun j hj ↦ ?_⟩
  let q : ℕ := (j + M) / (M + 1)
  have hmod : j + M = q * (M + 1) + (j + M) % (M + 1) := by
    simpa [q, mul_comm] using (Nat.div_add_mod (j + M) (M + 1)).symm
  have hrem : (j + M) % (M + 1) < M + 1 := Nat.mod_lt _ (Nat.succ_pos M)
  let u : ℕ := q * (M + 1) - j
  have hu_lt : u < M + 1 := by omega
  have hu_add : u + j = q * (M + 1) := by omega
  have hxy : dist (f^[q * (M + 1)] x) y ≤ ε := by
    have hmem := mem_iInter.mp hx q
    simp only [B, mem_iInter, Finset.mem_range, mem_ofPred_eq] at hmem
    exact hmem q (Nat.lt_succ_self q)
  have hxz : dist (f^[u] (f^[j] x)) (f^[u] z₀) < ε := hj u hu_lt
  rw [← Function.iterate_add_apply, hu_add] at hxz
  have htri : dist y (f^[u] z₀) < 2 * ε := by
    linarith [dist_triangle_left y (f^[u] z₀) (f^[q * (M + 1)] x)]
  linarith [hy u, show 2 * ε = ε₀ by dsimp [ε]; ring]

end NonDenseOrbitSet

section StrictMetricMeanDimension

variable {X : Type*} [PseudoMetricSpace X]

private noncomputable def negLog (ε : ℝ) : ℝ≥0∞ := ENNReal.ofReal (-Real.log ε)

private lemma negLog_ne_zero {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : negLog ε ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (neg_pos.mpr (Real.log_neg h0 h1))).ne'

private lemma tendsto_mul_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [mul_zero] using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun _ hε ↦ mul_pos hc hε⟩

private lemma tendsto_negLog_div_negLog_mul_real {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ (-Real.log (c * ε)) / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun ε : ℝ ↦ (-Real.log c) / (-Real.log ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have h1 : Tendsto (fun ε : ℝ ↦ (1 : ℝ) + (-Real.log c) / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds (x := (1 : ℝ)).add h0
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hnlog : -Real.log ε ≠ 0 := neg_ne_zero.mpr (Real.log_neg hε.1 hε.2).ne
  rw [Real.log_mul hc.ne' hε.1.ne', neg_add, add_div, div_self hnlog, add_comm]

private lemma tendsto_negLog_div_negLog_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ negLog (c * ε) / negLog ε) (𝓝[>] 0) (𝓝 1) := by
  have henn :
      Tendsto (ENNReal.ofReal ∘ fun ε : ℝ ↦ (-Real.log (c * ε)) / (-Real.log ε))
        (𝓝[>] 0) (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp (tendsto_negLog_div_negLog_mul_real hc)
  refine henn.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact ENNReal.ofReal_div_of_pos (neg_pos.mpr (Real.log_neg hε.1 hε.2))

private lemma tendsto_negLog_div_negLog_mul_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ negLog ε / negLog (c * ε)) (𝓝[>] 0) (𝓝 1) := by
  have hreal : Tendsto (fun ε : ℝ ↦ (-Real.log ε) / (-Real.log (c * ε))) (𝓝[>] 0) (𝓝 1) := by
    have hinv := (tendsto_negLog_div_negLog_mul_real hc).inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun ε ↦ by rw [inv_div]
  have henn :
      Tendsto (ENNReal.ofReal ∘ fun ε : ℝ ↦ (-Real.log ε) / (-Real.log (c * ε)))
        (𝓝[>] 0) (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  refine henn.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (tendsto_mul_nhdsGT hc).eventually (Ioo_mem_nhdsGT zero_lt_one)] with ε _ hcε
  exact ENNReal.ofReal_div_of_pos (neg_pos.mpr (Real.log_neg hcε.1 hcε.2))

private lemma div_negLog_comp_mul_eventuallyEq (H : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    (fun ε : ℝ ↦ H (c * ε) / negLog ε) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ H (c * ε) / negLog (c * ε)) * (fun ε : ℝ ↦ negLog (c * ε) / negLog ε) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (tendsto_mul_nhdsGT hc).eventually (Ioo_mem_nhdsGT zero_lt_one)] with ε _ hcε
  dsimp only [Pi.mul_apply]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    ← mul_assoc (negLog (c * ε))⁻¹,
    ENNReal.inv_mul_cancel (negLog_ne_zero hcε.1 hcε.2) ENNReal.ofReal_ne_top, one_mul]

private lemma div_negLog_mul_comp_eventuallyEq (H : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    (fun ε : ℝ ↦ H (c * ε) / negLog (c * ε)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ H (c * ε) / negLog ε) * (fun ε : ℝ ↦ negLog ε / negLog (c * ε)) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (tendsto_mul_nhdsGT hc).eventually (Ioo_mem_nhdsGT zero_lt_one)] with ε hε _
  dsimp only [Pi.mul_apply]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    ← mul_assoc (negLog ε)⁻¹,
    ENNReal.inv_mul_cancel (negLog_ne_zero hε.1 hε.2) ENNReal.ofReal_ne_top, one_mul]

private lemma limsup_comp_mul_nhdsGT {α : Type*} [CompleteLattice α] (g : ℝ → α) {c : ℝ}
    (hc : 0 < c) :
    limsup (fun ε : ℝ ↦ g (c * ε)) (𝓝[>] 0) = limsup g (𝓝[>] 0) := by
  refine le_antisymm ((tendsto_mul_nhdsGT hc).limsup_comp_le_limsup (u := g)) ?_
  have hinv : g =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ g (c * (c⁻¹ * ε)) :=
    Eventually.mono self_mem_nhdsWithin fun _ _ ↦ by dsimp only; rw [mul_inv_cancel_left₀ hc.ne']
  exact (limsup_congr hinv).trans_le
    ((tendsto_mul_nhdsGT (inv_pos.mpr hc)).limsup_comp_le_limsup (u := fun ε : ℝ ↦ g (c * ε)))

private lemma liminf_comp_mul_nhdsGT {α : Type*} [CompleteLattice α] (g : ℝ → α) {c : ℝ}
    (hc : 0 < c) :
    liminf (fun ε : ℝ ↦ g (c * ε)) (𝓝[>] 0) = liminf g (𝓝[>] 0) := by
  refine le_antisymm ?_ ((tendsto_mul_nhdsGT hc).liminf_le_liminf_comp (u := g))
  have hinv : g =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ g (c * (c⁻¹ * ε)) :=
    Eventually.mono self_mem_nhdsWithin fun _ _ ↦ by dsimp only; rw [mul_inv_cancel_left₀ hc.ne']
  exact ((tendsto_mul_nhdsGT (inv_pos.mpr hc)).liminf_le_liminf_comp
    (u := fun ε : ℝ ↦ g (c * ε))).trans_eq (liminf_congr hinv).symm

private lemma limsup_div_negLog_comp_mul_eq (H : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    limsup (fun ε : ℝ ↦ H (c * ε) / negLog ε) (𝓝[>] 0) =
      limsup (fun ε : ℝ ↦ H ε / negLog ε) (𝓝[>] 0) := by
  have hv_sup : limsup (fun ε : ℝ ↦ negLog (c * ε) / negLog ε) (𝓝[>] 0) = 1 :=
    (tendsto_negLog_div_negLog_mul hc).limsup_eq
  have hw_sup : limsup (fun ε : ℝ ↦ negLog ε / negLog (c * ε)) (𝓝[>] 0) = 1 :=
    (tendsto_negLog_div_negLog_mul_inv hc).limsup_eq
  refine le_antisymm ?_ ?_
  · calc limsup (fun ε : ℝ ↦ H (c * ε) / negLog ε) (𝓝[>] 0)
        = limsup ((fun ε : ℝ ↦ H (c * ε) / negLog (c * ε)) *
            (fun ε : ℝ ↦ negLog (c * ε) / negLog ε)) (𝓝[>] 0) :=
          limsup_congr (div_negLog_comp_mul_eventuallyEq H hc)
      _ ≤ limsup (fun ε : ℝ ↦ H (c * ε) / negLog (c * ε)) (𝓝[>] 0) *
            limsup (fun ε : ℝ ↦ negLog (c * ε) / negLog ε) (𝓝[>] 0) :=
          ENNReal.limsup_mul_le'
            (Or.inr (by rw [hv_sup]; exact ENNReal.one_ne_top))
            (Or.inr (by rw [hv_sup]; exact one_ne_zero))
      _ = limsup (fun ε : ℝ ↦ H ε / negLog ε) (𝓝[>] 0) := by
          rw [hv_sup, mul_one, limsup_comp_mul_nhdsGT (fun ε ↦ H ε / negLog ε) hc]
  · calc limsup (fun ε : ℝ ↦ H ε / negLog ε) (𝓝[>] 0)
        = limsup (fun ε : ℝ ↦ H (c * ε) / negLog (c * ε)) (𝓝[>] 0) :=
          (limsup_comp_mul_nhdsGT (fun ε ↦ H ε / negLog ε) hc).symm
      _ = limsup ((fun ε : ℝ ↦ H (c * ε) / negLog ε) *
            (fun ε : ℝ ↦ negLog ε / negLog (c * ε))) (𝓝[>] 0) :=
          limsup_congr (div_negLog_mul_comp_eventuallyEq H hc)
      _ ≤ limsup (fun ε : ℝ ↦ H (c * ε) / negLog ε) (𝓝[>] 0) *
            limsup (fun ε : ℝ ↦ negLog ε / negLog (c * ε)) (𝓝[>] 0) :=
          ENNReal.limsup_mul_le'
            (Or.inr (by rw [hw_sup]; exact ENNReal.one_ne_top))
            (Or.inr (by rw [hw_sup]; exact one_ne_zero))
      _ = limsup (fun ε : ℝ ↦ H (c * ε) / negLog ε) (𝓝[>] 0) := by rw [hw_sup, mul_one]

private lemma liminf_div_negLog_comp_mul_eq (H : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    liminf (fun ε : ℝ ↦ H (c * ε) / negLog ε) (𝓝[>] 0) =
      liminf (fun ε : ℝ ↦ H ε / negLog ε) (𝓝[>] 0) := by
  have hv_inf : liminf (fun ε : ℝ ↦ negLog (c * ε) / negLog ε) (𝓝[>] 0) = 1 :=
    (tendsto_negLog_div_negLog_mul hc).liminf_eq
  have hw_inf : liminf (fun ε : ℝ ↦ negLog ε / negLog (c * ε)) (𝓝[>] 0) = 1 :=
    (tendsto_negLog_div_negLog_mul_inv hc).liminf_eq
  refine le_antisymm ?_ ?_
  · calc liminf (fun ε : ℝ ↦ H (c * ε) / negLog ε) (𝓝[>] 0)
        = liminf (fun ε : ℝ ↦ H (c * ε) / negLog ε) (𝓝[>] 0) *
            liminf (fun ε : ℝ ↦ negLog ε / negLog (c * ε)) (𝓝[>] 0) := by rw [hw_inf, mul_one]
      _ ≤ liminf ((fun ε : ℝ ↦ H (c * ε) / negLog ε) *
            (fun ε : ℝ ↦ negLog ε / negLog (c * ε))) (𝓝[>] 0) := ENNReal.le_liminf_mul
      _ = liminf (fun ε : ℝ ↦ H (c * ε) / negLog (c * ε)) (𝓝[>] 0) :=
          (liminf_congr (div_negLog_mul_comp_eventuallyEq H hc)).symm
      _ = liminf (fun ε : ℝ ↦ H ε / negLog ε) (𝓝[>] 0) :=
          liminf_comp_mul_nhdsGT (fun ε ↦ H ε / negLog ε) hc
  · calc liminf (fun ε : ℝ ↦ H ε / negLog ε) (𝓝[>] 0)
        = liminf (fun ε : ℝ ↦ H (c * ε) / negLog (c * ε)) (𝓝[>] 0) :=
          (liminf_comp_mul_nhdsGT (fun ε ↦ H ε / negLog ε) hc).symm
      _ = liminf (fun ε : ℝ ↦ H (c * ε) / negLog (c * ε)) (𝓝[>] 0) *
            liminf (fun ε : ℝ ↦ negLog (c * ε) / negLog ε) (𝓝[>] 0) := by rw [hv_inf, mul_one]
      _ ≤ liminf ((fun ε : ℝ ↦ H (c * ε) / negLog (c * ε)) *
            (fun ε : ℝ ↦ negLog (c * ε) / negLog ε)) (𝓝[>] 0) := ENNReal.le_liminf_mul
      _ = liminf (fun ε : ℝ ↦ H (c * ε) / negLog ε) (𝓝[>] 0) :=
          (liminf_congr (div_negLog_comp_mul_eventuallyEq H hc)).symm

private lemma strictBowenSepMaxcard_le_metricSepMaxcard (f : X → X) (Z : Set X) (n : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    strictBowenSepMaxcard f Z n ε ≤ metricSepMaxcard f Z n ε := by
  rw [strictBowenSepMaxcard_def, metricSepMaxcard_def]
  refine iSup₂_le fun s hs ↦ le_iSup₂_of_le s ?_ le_rfl
  refine ⟨hs.1, fun x hx y hy hne ↦ ?_⟩
  have hlt : ε < bowenDist f n x y := hs.2 hx hy hne
  cases n with
  | zero =>
    rw [bowenDist_zero] at hlt
    exact absurd hlt (not_lt_of_ge hε)
  | succ m =>
    have hsep := (isMetricSeparated_iff_bowenDist (T := f) (F := Z) (n := m + 1)
      (Nat.succ_pos m) (ε := ε) (s := (s : Set X))).mpr ⟨hs.1, fun a ha b hb hab ↦
        (hs.2 ha hb hab).le⟩
    exact hsep.2 hx hy hne

private lemma metricSepMaxcard_le_strictBowenSepMaxcard (f : X → X) (Z : Set X) (n : ℕ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ < ε₂) :
    metricSepMaxcard f Z n ε₂ ≤ strictBowenSepMaxcard f Z n ε₁ := by
  rw [metricSepMaxcard_def, strictBowenSepMaxcard_def]
  refine iSup₂_le fun s hs ↦ le_iSup₂_of_le s ?_ le_rfl
  refine ⟨hs.1, fun x hx y hy hne ↦ ?_⟩
  obtain ⟨k, hk, hle⟩ := hs.2 hx hy hne
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le k |>.trans_lt hk)
  have hbow : ε₂ ≤ bowenDist f n x y :=
    ((isMetricSeparated_iff_bowenDist (T := f) (F := Z) hn).mp hs).2 hx hy hne
  exact hε.trans_le hbow

/-- Equivalence of `strictUpperMetricMeanDim` with `upperMetricMeanDim`. -/
theorem strictUpperMetricMeanDim_eq_upperMetricMeanDim (f : X → X) (Z : Set X) :
    strictUpperMetricMeanDim f Z = upperMetricMeanDim f Z := by
  rw [upperMetricMeanDim_eq_limsup_sep, strictUpperMetricMeanDim_def]
  refine le_antisymm ?_ ?_
  · refine limsup_le_limsup ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ENNReal.div_le_div_right ?_ _
    rw [strictScaleEntropySep_def]
    exact EReal.toENNReal_le_toENNReal (expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (strictBowenSepMaxcard_le_metricSepMaxcard f Z n hε.le))
  · change _ ≤ limsup (fun ε : ℝ ↦ strictScaleEntropySep f Z ε / negLog ε) (𝓝[>] 0)
    rw [← limsup_div_negLog_comp_mul_eq (strictScaleEntropySep f Z) (by norm_num : (0 : ℝ) < 1 / 2)]
    refine limsup_le_limsup ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hle : scaleEntropySep f Z ε ≤ strictScaleEntropySep f Z ((1 / 2 : ℝ) * ε) := by
      rw [strictScaleEntropySep_def]
      exact EReal.toENNReal_le_toENNReal (expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono
        (metricSepMaxcard_le_strictBowenSepMaxcard f Z n (by linarith)))
    exact ENNReal.div_le_div_right hle _

/-- Equivalence of `strictLowerMetricMeanDim` with `lowerMetricMeanDim`. -/
theorem strictLowerMetricMeanDim_eq_lowerMetricMeanDim (f : X → X) (Z : Set X) :
    strictLowerMetricMeanDim f Z = lowerMetricMeanDim f Z := by
  rw [lowerMetricMeanDim_eq_liminf_sep, strictLowerMetricMeanDim_def]
  refine le_antisymm ?_ ?_
  · refine liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ENNReal.div_le_div_right ?_ _
    rw [strictScaleEntropySep_def]
    exact EReal.toENNReal_le_toENNReal (expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (strictBowenSepMaxcard_le_metricSepMaxcard f Z n hε.le))
  · change _ ≤ liminf (fun ε : ℝ ↦ strictScaleEntropySep f Z ε / negLog ε) (𝓝[>] 0)
    rw [← liminf_div_negLog_comp_mul_eq (strictScaleEntropySep f Z) (by norm_num : (0 : ℝ) < 1 / 2)]
    refine liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hle : scaleEntropySep f Z ε ≤ strictScaleEntropySep f Z ((1 / 2 : ℝ) * ε) := by
      rw [strictScaleEntropySep_def]
      exact EReal.toENNReal_le_toENNReal (expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono
        (metricSepMaxcard_le_strictBowenSepMaxcard f Z n (by linarith)))
    exact ENNReal.div_le_div_right hle _

/-- Subset monotonicity of Bowen upper metric mean dimension: if `Z₁ ⊆ Z₂`, then
`bowenUpperMetricMeanDim f Z₁ ≤ bowenUpperMetricMeanDim f Z₂`. -/
theorem bowenUpperMetricMeanDim_mono {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) :
    bowenUpperMetricMeanDim f Z₁ ≤ bowenUpperMetricMeanDim f Z₂ :=
  Dynamics.bowenUpperMetricMeanDim_mono_subset hZ

/-- Subset monotonicity of Bowen lower metric mean dimension: if `Z₁ ⊆ Z₂`, then
`bowenLowerMetricMeanDim f Z₁ ≤ bowenLowerMetricMeanDim f Z₂`. -/
theorem bowenLowerMetricMeanDim_mono {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) :
    bowenLowerMetricMeanDim f Z₁ ≤ bowenLowerMetricMeanDim f Z₂ :=
  Dynamics.bowenLowerMetricMeanDim_mono_subset hZ

/-- **Coincidence of Bowen and strict classical upper metric mean dimensions**: on any compact
forward-invariant subset `Z` under continuous `f`,
`bowenUpperMetricMeanDim f Z = strictUpperMetricMeanDim f Z`. -/
theorem bowenUpperMetricMeanDim_eq_strictUpperMetricMeanDim {f : X → X} (hf : Continuous f)
    {Z : Set X} (hZ_comp : IsCompact Z) (hf_inv : MapsTo f Z Z) :
    bowenUpperMetricMeanDim f Z = strictUpperMetricMeanDim f Z :=
  (bowenUpperMetricMeanDim_eq_upperMetricMeanDim hf hZ_comp hf_inv).trans
    (strictUpperMetricMeanDim_eq_upperMetricMeanDim f Z).symm

/-- **Coincidence of Bowen and strict classical lower metric mean dimensions**: on any compact
forward-invariant subset `Z` under continuous `f`,
`bowenLowerMetricMeanDim f Z = strictLowerMetricMeanDim f Z`. -/
theorem bowenLowerMetricMeanDim_eq_strictLowerMetricMeanDim {f : X → X} (hf : Continuous f)
    {Z : Set X} (hZ_comp : IsCompact Z) (hf_inv : MapsTo f Z Z) :
    bowenLowerMetricMeanDim f Z = strictLowerMetricMeanDim f Z :=
  (bowenLowerMetricMeanDim_eq_lowerMetricMeanDim hf hZ_comp hf_inv).trans
    (strictLowerMetricMeanDim_eq_lowerMetricMeanDim f Z).symm

/-- **Coincidence of Bowen and strict classical upper metric mean dimensions** (`Proposition
2.1`): variant assuming `f '' Z = Z`. -/
theorem bowenUpperMetricMeanDim_eq_strictUpperMetricMeanDim_of_image_eq {f : X → X}
    (hf : Continuous f) {Z : Set X} (hZ_comp : IsCompact Z) (hf_inv : f '' Z = Z) :
    bowenUpperMetricMeanDim f Z = strictUpperMetricMeanDim f Z :=
  bowenUpperMetricMeanDim_eq_strictUpperMetricMeanDim hf hZ_comp
    (fun _ hx ↦ hf_inv ▸ Set.mem_image_of_mem f hx)

/-- **Coincidence of Bowen and strict classical lower metric mean dimensions** (`Proposition
2.1`): variant assuming `f '' Z = Z`. -/
theorem bowenLowerMetricMeanDim_eq_strictLowerMetricMeanDim_of_image_eq {f : X → X}
    (hf : Continuous f) {Z : Set X} (hZ_comp : IsCompact Z) (hf_inv : f '' Z = Z) :
    bowenLowerMetricMeanDim f Z = strictLowerMetricMeanDim f Z :=
  bowenLowerMetricMeanDim_eq_strictLowerMetricMeanDim hf hZ_comp
    (fun _ hx ↦ hf_inv ▸ Set.mem_image_of_mem f hx)

/-- Upper bound `bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) ≤ upperMetricMeanDim f Set.univ`
for continuous `f` on compact spaces. -/
theorem bowenUpperMetricMeanDim_nonDenseOrbitSet_le [CompactSpace X] {f : X → X}
    (hf : Continuous f) (z₀ : X) :
    bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) ≤ upperMetricMeanDim f Set.univ :=
  (bowenUpperMetricMeanDim_mono_subset (subset_univ _)).trans_eq
    (bowenUpperMetricMeanDim_univ_eq_upperMetricMeanDim hf)

/-- Upper bound `bowenLowerMetricMeanDim f (nonDenseOrbitSet f z₀) ≤ lowerMetricMeanDim f Set.univ`
for continuous `f` on compact spaces. -/
theorem bowenLowerMetricMeanDim_nonDenseOrbitSet_le [CompactSpace X] {f : X → X}
    (hf : Continuous f) (z₀ : X) :
    bowenLowerMetricMeanDim f (nonDenseOrbitSet f z₀) ≤ lowerMetricMeanDim f Set.univ :=
  (bowenLowerMetricMeanDim_mono_subset (subset_univ _)).trans_eq
    (bowenLowerMetricMeanDim_univ_eq_lowerMetricMeanDim hf)

private lemma real_coe_lt_of_ofReal_lt_toENNReal {a : ℝ} {x : EReal}
    (h : ENNReal.ofReal a < x.toENNReal) : (a : EReal) < x := by
  by_cases hx : x ≤ 0
  · rw [EReal.toENNReal_of_nonpos hx] at h
    exact absurd h (not_lt_of_ge zero_le)
  · push Not at hx
    by_cases ha : a < 0
    · exact (EReal.coe_lt_coe_iff.mpr ha).trans hx
    · push Not at ha
      rw [← EReal.coe_toENNReal hx.le, ← EReal.coe_toENNReal (EReal.coe_nonneg.mpr ha),
        EReal.real_coe_toENNReal]
      exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr h

private lemma exists_metricSeparated_of_lt_scaleEntropySep {f : X → X} {ε C γ : ℝ}
    (h0 : 0 < 7 * ε) (h1 : 7 * ε < 1) (hγ : 0 < γ)
    (hlt : ENNReal.ofReal (C - γ) <
      scaleEntropySep f Set.univ (7 * ε) / ENNReal.ofReal (-Real.log (7 * ε))) :
    ∀ N_min : ℕ, ∃ n₀ ≥ N_min, ∃ S : Finset X,
      IsMetricSeparated f Set.univ n₀ (7 * ε) S ∧
      Real.exp ((n₀ : ℝ) * ((C - 3 * γ / 2) * (-Real.log (7 * ε)))) ≤ (S.card : ℝ) := by
  intro N_min
  let d : ℝ := -Real.log (7 * ε)
  have hd_pos : 0 < d := neg_pos.mpr (Real.log_neg h0 h1)
  have hden_pos : 0 < ENNReal.ofReal d := ENNReal.ofReal_pos.mpr hd_pos
  have hmul_lt :
      ENNReal.ofReal (C - γ) * ENNReal.ofReal d < scaleEntropySep f Set.univ (7 * ε) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hden_pos.ne') (Or.inl ENNReal.ofReal_ne_top)).mp hlt
  let s : ℝ := (C - 3 * γ / 2) * d
  let t : ℝ := (C - 5 * γ / 4) * d
  have hst : s < t := mul_lt_mul_of_pos_right (by linarith) hd_pos
  have ht_lt_sup :
      (t : EReal) < expGrowthSup fun n ↦ (metricSepMaxcard f Set.univ n (7 * ε) : ℝ≥0∞) := by
    by_cases hcy : 0 < C - γ
    · have hof_lt : ENNReal.ofReal ((C - γ) * d) <
          (expGrowthSup fun n ↦ (metricSepMaxcard f Set.univ n (7 * ε) : ℝ≥0∞)).toENNReal := by
        simpa [ENNReal.ofReal_mul hcy.le, scaleEntropySep_def] using hmul_lt
      have ht_lt_cy : t < (C - γ) * d := mul_lt_mul_of_pos_right (by linarith) hd_pos
      exact (EReal.coe_lt_coe_iff.mpr ht_lt_cy).trans
        (real_coe_lt_of_ofReal_lt_toENNReal hof_lt)
    · push Not at hcy
      have hsc_pos : (0 : ℝ≥0∞) <
          (expGrowthSup fun n ↦ (metricSepMaxcard f Set.univ n (7 * ε) : ℝ≥0∞)).toENNReal :=
        lt_of_le_of_lt zero_le (by simpa [scaleEntropySep_def] using hmul_lt)
      have hsup_pos : (0 : EReal) <
          expGrowthSup fun n ↦ (metricSepMaxcard f Set.univ n (7 * ε) : ℝ≥0∞) := by
        by_contra! hle
        rw [EReal.toENNReal_of_nonpos hle] at hsc_pos
        exact lt_irrefl _ hsc_pos
      have ht_neg : t < 0 := mul_neg_of_neg_of_pos (by linarith) hd_pos
      exact (EReal.coe_lt_coe_iff.mpr ht_neg).trans hsup_pos
  have hfreq := (frequently_exp_le ht_lt_sup).and_eventually (eventually_ge_atTop (max N_min 1))
  obtain ⟨n₀, hexp, hn₀⟩ := hfreq.exists
  have hn_min : N_min ≤ n₀ := le_trans (le_max_left _ _) hn₀
  have hn_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_right _ _) hn₀))
  refine ⟨n₀, hn_min, ?_⟩
  by_contra! hnone
  have hcard_le : metricSepMaxcard f Set.univ n₀ (7 * ε) ≤
      (Nat.floor (Real.exp ((n₀ : ℝ) * s)) : ℕ∞) := by
    rw [metricSepMaxcard_def]
    exact iSup₂_le fun S hS ↦ Nat.cast_le.mpr (Nat.le_floor (hnone S hS).le)
  have henn_le : (metricSepMaxcard f Set.univ n₀ (7 * ε) : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp ((n₀ : ℝ) * s)) := by
    calc (metricSepMaxcard f Set.univ n₀ (7 * ε) : ℝ≥0∞)
        ≤ ((Nat.floor (Real.exp ((n₀ : ℝ) * s)) : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hcard_le
      _ = ENNReal.ofReal ((Nat.floor (Real.exp ((n₀ : ℝ) * s)) : ℕ) : ℝ) := by simp
      _ ≤ ENNReal.ofReal (Real.exp ((n₀ : ℝ) * s)) :=
          ENNReal.ofReal_le_ofReal (Nat.floor_le (Real.exp_pos _).le)
  have hreal_lt : Real.exp ((n₀ : ℝ) * s) < Real.exp ((n₀ : ℝ) * t) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hst hn_pos)
  have henn_lt : ENNReal.ofReal (Real.exp ((n₀ : ℝ) * s)) <
      ENNReal.ofReal (Real.exp ((n₀ : ℝ) * t)) :=
    (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hreal_lt
  have hexp_eq : ENNReal.ofReal (Real.exp ((n₀ : ℝ) * t)) =
      EReal.exp ((t : EReal) * (n₀ : EReal)) := by
    rw [mul_comm (n₀ : ℝ) t, ← EReal.exp_coe, EReal.coe_mul, EReal.coe_natCast]
  exact not_lt_of_ge (hexp.trans henn_le) (hexp_eq ▸ henn_lt)

private lemma eventually_scale_good {ε₀ b γ : ℝ} (hε₀ : 0 < ε₀) (hγ : 0 < γ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < ε₀ ∧ 7 * ε < 1 ∧
      (b + γ) * ((-Real.log ε) / (-Real.log (7 * ε))) ≤ b + 2 * γ := by
  have hlim_inv : Tendsto (fun ε : ℝ ↦ ((-Real.log (7 * ε)) / (-Real.log ε))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (1⁻¹ : ℝ)) :=
    (tendsto_negLog_div_negLog_mul_real (by norm_num : (0 : ℝ) < 7)).inv₀ one_ne_zero
  have hlim_ratio : Tendsto (fun ε : ℝ ↦ (b + γ) * ((-Real.log ε) / (-Real.log (7 * ε))))
      (𝓝[>] (0 : ℝ)) (𝓝 (b + γ)) := by
    have hmul : Tendsto (fun ε : ℝ ↦ (b + γ) * ((-Real.log (7 * ε)) / (-Real.log ε))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 ((b + γ) * 1⁻¹)) := hlim_inv.const_mul (b + γ)
    rw [inv_one, mul_one] at hmul
    exact hmul.congr fun ε ↦ by rw [inv_div]
  have hev_ratio : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (b + γ) * ((-Real.log ε) / (-Real.log (7 * ε))) < b + 2 * γ :=
    hlim_ratio.eventually (gt_mem_nhds (by linarith))
  have hev_mul : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 7 * ε ∈ Set.Ioo (0 : ℝ) 1 :=
    (tendsto_mul_nhdsGT (by norm_num : (0 : ℝ) < 7)).eventually (Ioo_mem_nhdsGT zero_lt_one)
  filter_upwards [Ioo_mem_nhdsGT hε₀, hev_mul, hev_ratio] with ε hε h7ε hrat
  exact ⟨hε.1, hε.2, h7ε.2, hrat.le⟩

private lemma scale_params_of_bounds {f : X → X} {Z : Set X} {ε ε₀ b C γ : ℝ}
    (hb : 0 ≤ b) (hγ : 0 < γ)
    (h0 : 0 < ε) (hε₀ : ε < ε₀) (h1 : 7 * ε < 1)
    (hrat : (b + γ) * ((-Real.log ε) / (-Real.log (7 * ε))) ≤ b + 2 * γ)
    (hZ : bowenCarathScaleEntropy f Z ε / ENNReal.ofReal (-Real.log ε) < ENNReal.ofReal (b + γ))
    (hsep : ENNReal.ofReal (C - γ) <
      scaleEntropySep f Set.univ (7 * ε) / ENNReal.ofReal (-Real.log (7 * ε))) :
    0 < ε ∧ ε < ε₀ ∧ 7 * ε < 1 ∧
      bowenCarathScaleEntropy f Z ε <
        ENNReal.ofReal ((b + 2 * γ) * (-Real.log (7 * ε))) ∧
      ∀ N_min : ℕ, ∃ n₀ ≥ N_min, ∃ S : Finset X,
        IsMetricSeparated f Set.univ n₀ (7 * ε) S ∧
        Real.exp ((n₀ : ℝ) * ((C - 3 * γ / 2) * (-Real.log (7 * ε)))) ≤ (S.card : ℝ) := by
  have h70 : 0 < 7 * ε := by positivity
  have hε_lt_1 : ε < 1 := by linarith
  have hnlog_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg h0 hε_lt_1)
  have hnlog7_pos : 0 < -Real.log (7 * ε) := neg_pos.mpr (Real.log_neg h70 h1)
  have hden_pos : 0 < ENNReal.ofReal (-Real.log ε) := ENNReal.ofReal_pos.mpr hnlog_pos
  have hZ_mul : bowenCarathScaleEntropy f Z ε <
      ENNReal.ofReal (b + γ) * ENNReal.ofReal (-Real.log ε) :=
    (ENNReal.div_lt_iff (Or.inl hden_pos.ne') (Or.inl ENNReal.ofReal_ne_top)).mp hZ
  have hZ_real : (b + γ) * (-Real.log ε) ≤ (b + 2 * γ) * (-Real.log (7 * ε)) := by
    have hmul := mul_le_mul_of_nonneg_right hrat hnlog7_pos.le
    rwa [mul_assoc, div_mul_cancel₀ _ hnlog7_pos.ne'] at hmul
  have hZ_bound :
      bowenCarathScaleEntropy f Z ε < ENNReal.ofReal ((b + 2 * γ) * (-Real.log (7 * ε))) := by
    rw [← ENNReal.ofReal_mul (by linarith)] at hZ_mul
    exact lt_of_lt_of_le hZ_mul (ENNReal.ofReal_le_ofReal hZ_real)
  exact ⟨h0, hε₀, h1, hZ_bound, exists_metricSeparated_of_lt_scaleEntropySep h70 h1 hγ hsep⟩

/-- Simultaneous extraction of a small scale `ε < ε₀` (`7 * ε < 1`), an upper bound on
`bowenCarathScaleEntropy f Z ε`, and arbitrarily large `(n₀, 7 * ε)`-separated sets of exponential
size when `ENNReal.ofReal C < upperMetricMeanDim f Set.univ` and
`bowenUpperMetricMeanDim f Z = ENNReal.ofReal b`. -/
theorem exists_scale_params_of_lt_upperMetricMeanDim {f : X → X} {Z : Set X}
    {ε₀ b C γ : ℝ} (hε₀ : 0 < ε₀) (hb : 0 ≤ b) (hγ : 0 < γ)
    (hC : ENNReal.ofReal C < upperMetricMeanDim f Set.univ)
    (hB : bowenUpperMetricMeanDim f Z = ENNReal.ofReal b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ 7 * ε < 1 ∧
      bowenCarathScaleEntropy f Z ε <
        ENNReal.ofReal ((b + 2 * γ) * (-Real.log (7 * ε))) ∧
      ∀ N_min : ℕ, ∃ n₀ ≥ N_min, ∃ S : Finset X,
        IsMetricSeparated f Set.univ n₀ (7 * ε) S ∧
        Real.exp ((n₀ : ℝ) * ((C - 3 * γ / 2) * (-Real.log (7 * ε)))) ≤ (S.card : ℝ) := by
  have hC_lt : ENNReal.ofReal (C - γ) <
      limsup (fun δ : ℝ ↦ scaleEntropySep f Set.univ δ / ENNReal.ofReal (-Real.log δ))
        (𝓝[>] 0) := by
    rw [← upperMetricMeanDim_eq_limsup_sep]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hC
  have hB_lt :
      limsup (fun ε : ℝ ↦ bowenCarathScaleEntropy f Z ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) < ENNReal.ofReal (b + γ) := by
    rw [← bowenUpperMetricMeanDim_def, hB, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  have hfreq_C := frequently_lt_of_lt_limsup (h := hC_lt)
  have hev_B := eventually_lt_of_limsup_lt hB_lt
  have hpull_good := (tendsto_mul_nhdsGT (by norm_num : (0 : ℝ) < 1 / 7)).eventually
    (eventually_scale_good (b := b) hε₀ hγ)
  have hpull_B := (tendsto_mul_nhdsGT (by norm_num : (0 : ℝ) < 1 / 7)).eventually hev_B
  obtain ⟨δ, hδ_sep, ⟨h0, hε₀', h1, hrat⟩, hZ⟩ :=
    (hfreq_C.and_eventually (hpull_good.and hpull_B)).exists
  have hmul7 : 7 * ((1 / 7 : ℝ) * δ) = δ := by ring
  rw [← hmul7] at hδ_sep
  exact ⟨(1 / 7 : ℝ) * δ,
    scale_params_of_bounds hb hγ h0 hε₀' h1 hrat hZ hδ_sep⟩

/-- Simultaneous extraction of a small scale `ε < ε₀` (`7 * ε < 1`), an upper bound on
`bowenCarathScaleEntropy f Z ε`, and arbitrarily large `(n₀, 7 * ε)`-separated sets of exponential
size when `ENNReal.ofReal C < lowerMetricMeanDim f Set.univ` and
`bowenLowerMetricMeanDim f Z = ENNReal.ofReal b`. -/
theorem exists_scale_params_of_lt_lowerMetricMeanDim {f : X → X} {Z : Set X}
    {ε₀ b C γ : ℝ} (hε₀ : 0 < ε₀) (hb : 0 ≤ b) (hγ : 0 < γ)
    (hC : ENNReal.ofReal C < lowerMetricMeanDim f Set.univ)
    (hB : bowenLowerMetricMeanDim f Z = ENNReal.ofReal b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ 7 * ε < 1 ∧
      bowenCarathScaleEntropy f Z ε <
        ENNReal.ofReal ((b + 2 * γ) * (-Real.log (7 * ε))) ∧
      ∀ N_min : ℕ, ∃ n₀ ≥ N_min, ∃ S : Finset X,
        IsMetricSeparated f Set.univ n₀ (7 * ε) S ∧
        Real.exp ((n₀ : ℝ) * ((C - 3 * γ / 2) * (-Real.log (7 * ε)))) ≤ (S.card : ℝ) := by
  have hC_lt : ENNReal.ofReal (C - γ) <
      liminf (fun δ : ℝ ↦ scaleEntropySep f Set.univ δ / ENNReal.ofReal (-Real.log δ))
        (𝓝[>] 0) := by
    rw [← lowerMetricMeanDim_eq_liminf_sep]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hC
  have hB_lt :
      liminf (fun ε : ℝ ↦ bowenCarathScaleEntropy f Z ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) < ENNReal.ofReal (b + γ) := by
    rw [← bowenLowerMetricMeanDim_def, hB, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  have hev_C : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (C - γ) <
        scaleEntropySep f Set.univ (7 * ε) / ENNReal.ofReal (-Real.log (7 * ε)) :=
    (tendsto_mul_nhdsGT (by norm_num : (0 : ℝ) < 7)).eventually
      (eventually_lt_of_lt_liminf hC_lt)
  have hfreq_B := frequently_lt_of_liminf_lt (h := hB_lt)
  obtain ⟨ε, hZ, ⟨h0, hε₀', h1, hrat⟩, hsep⟩ :=
    (hfreq_B.and_eventually ((eventually_scale_good (b := b) hε₀ hγ).and hev_C)).exists
  exact ⟨ε, scale_params_of_bounds hb hγ h0 hε₀' h1 hrat hZ hsep⟩

end StrictMetricMeanDimension

end Papers.arxiv_2306_05005
