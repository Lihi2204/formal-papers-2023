module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena E. Berdysheva, Nira Dyn, Elza Farkhi,
   Alona Mokhov, "The pointwise limit of metric integral operators approximating set-valued
   functions", arXiv:2304.12375, https://arxiv.org/abs/2304.12375. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12375.MetricSelections

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.Closeds

/-!
# One-Sided Limits and One-Sided Continuous Metric Selections

This module establishes the one-sided limit and one-sided continuity results from Section 3 of
Berdysheva, Dyn, Farkhi, and Mokhov:

- Inclusion of the one-sided Hausdorff limits $F(x-)$ and $F(x+)$ in $F(x)$ for $F \in
  \mathcal{F}[a, b]$ (`result_right_left_limits_in_F`).
- Representation of the one-sided limits $F(x-)$ and $F(x+)$ as one-sided limits of metric
  selections (`propos_rightContSelections_left`, `propos_rightContSelections_right`).
- Existence of continuous or one-sided continuous metric selections through points in
  $F(x^*-) \cup F(x^*+)$ (`corol_contin`).

## Main declarations

- `Papers.«arxiv-2304.12375».result_right_left_limits_in_F`
- `Papers.«arxiv-2304.12375».propos_rightContSelections_left`,
  `Papers.«arxiv-2304.12375».propos_rightContSelections_right`,
  `Papers.«arxiv-2304.12375».corol_contin`

## Source correspondence

- `main.tex` (`arXiv:2304.12375`):
  - Result (`\label{Result_Right-Left_Limits_in_F}`): `result_right_left_limits_in_F`
  - Proposition (`\label{Propos_RightContSelections}`): `propos_rightContSelections_left`,
    `propos_rightContSelections_right`
  - Corollary (`\label{corol_contin}`): `corol_contin`

## Implementation notes

In the proof of Proposition 3.2 (`propos_rightContSelections_left` and
`propos_rightContSelections_right`), the modified multifunction $\widetilde{F}^-$ obtained by
redefining $F(x^*)$ to $F(x^*-)$ need not have a closed (or compact) graph when
$F(x^*+) \not\subseteq F(x^*-)$. Here we prove $\widetilde{F}^- \in \mathrm{BV}[a, b]$ directly
and obtain the same variation estimates without requiring $\mathrm{Graph}(\widetilde{F}^-)$ to be
compact.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_12375

section OneSidedSelections

variable {E : Type*} [NormedAddCommGroup E]

/-- Inclusion of one-sided limits of $F \in \mathcal{F}[a, b]$ in $F(x)$
(`Result_Right-Left_Limits_in_F`): $F(x-) \subseteq F(x)$ for $x \in (a, b]$ and
$F(x+) \subseteq F(x)$ for $x \in [a, b)$. -/
theorem result_right_left_limits_in_F [CompleteSpace E]
    {F : ℝ → NonemptyCompacts E} {a b : ℝ}
    (hF : IsInClassF F a b) :
    (∀ x ∈ Ioc a b, ((leftLimOn F x : NonemptyCompacts E) : Set E) ⊆ (F x : Set E)) ∧
    (∀ x ∈ Ico a b, ((rightLimOn F x : NonemptyCompacts E) : Set E) ⊆ (F x : Set E)) := by
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · let t : ℕ → ℝ := fun n ↦ max a (x - (x - a) / ((n : ℝ) + 2))
    have ht_lt : ∀ n, t n < x := fun n ↦
      max_lt hx.1 (sub_lt_self x (div_pos (sub_pos.mpr hx.1) (by positivity)))
    have ht_ge : ∀ n, a ≤ t n := fun _ ↦ le_max_left _ _
    have ht_lim : Tendsto t atTop (𝓝 x) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (x - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have hsub : Tendsto (fun n : ℕ ↦ x - (x - a) / ((n : ℝ) + 2)) atTop (𝓝 x) := by
        simpa [sub_zero] using (tendsto_const_nhds (x := x)).sub hdiv
      have hmax := (tendsto_const_nhds (x := a)).max hsub
      rwa [max_eq_right hx.1.le] at hmax
    have ht_nhds : Tendsto t atTop (𝓝[<] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_lt⟩
    have hF_lim : Tendsto (fun n ↦ F (t n)) atTop (𝓝 (leftLimOn F x)) :=
      (tendsto_leftLimOn hF.2.1 hx).comp ht_nhds
    have hy_liminf : y ∈ seqSetLiminf (fun n ↦ (F (t n) : Set E)) := by
      rwa [seqSetLiminf_eq_of_tendsto_hausdorffDist hF_lim]
    obtain ⟨z, hz_lim, hz_ev⟩ := mem_seqSetLiminf_iff_exists_tendsto.mp hy_liminf
    obtain ⟨N, hN⟩ := eventually_atTop.mp hz_ev
    have hgraph_mem : ∀ k, (t (k + N), z (k + N)) ∈ svfGraph F a b := fun k ↦
      mem_svfGraph_iff.mpr ⟨⟨ht_ge _, (ht_lt _).le.trans hx.2⟩, hN _ (Nat.le_add_left N k)⟩
    have hpair_lim : Tendsto (fun k ↦ (t (k + N), z (k + N))) atTop (𝓝 (x, y)) :=
      (ht_lim.comp (tendsto_add_atTop_nat N)).prodMk_nhds
        (hz_lim.comp (tendsto_add_atTop_nat N))
    exact (mem_svfGraph_iff.mp
      (hF.2.2.isClosed.mem_of_tendsto hpair_lim (Eventually.of_forall hgraph_mem))).2
  · let t : ℕ → ℝ := fun n ↦ min b (x + (b - x) / ((n : ℝ) + 2))
    have ht_gt : ∀ n, x < t n := fun n ↦
      lt_min hx.2 (lt_add_of_pos_right x (div_pos (sub_pos.mpr hx.2) (by positivity)))
    have ht_le : ∀ n, t n ≤ b := fun _ ↦ min_le_left _ _
    have ht_lim : Tendsto t atTop (𝓝 x) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (b - x) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have hadd : Tendsto (fun n : ℕ ↦ x + (b - x) / ((n : ℝ) + 2)) atTop (𝓝 x) := by
        simpa [add_zero] using (tendsto_const_nhds (x := x)).add hdiv
      have hmin := (tendsto_const_nhds (x := b)).min hadd
      rwa [min_eq_right hx.2.le] at hmin
    have ht_nhds : Tendsto t atTop (𝓝[>] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_gt⟩
    have hF_lim : Tendsto (fun n ↦ F (t n)) atTop (𝓝 (rightLimOn F x)) :=
      (tendsto_rightLimOn hF.2.1 hx).comp ht_nhds
    have hy_liminf : y ∈ seqSetLiminf (fun n ↦ (F (t n) : Set E)) := by
      rwa [seqSetLiminf_eq_of_tendsto_hausdorffDist hF_lim]
    obtain ⟨z, hz_lim, hz_ev⟩ := mem_seqSetLiminf_iff_exists_tendsto.mp hy_liminf
    obtain ⟨N, hN⟩ := eventually_atTop.mp hz_ev
    have hgraph_mem : ∀ k, (t (k + N), z (k + N)) ∈ svfGraph F a b := fun k ↦
      mem_svfGraph_iff.mpr ⟨⟨hx.1.trans (ht_gt _).le, ht_le _⟩, hN _ (Nat.le_add_left N k)⟩
    have hpair_lim : Tendsto (fun k ↦ (t (k + N), z (k + N))) atTop (𝓝 (x, y)) :=
      (ht_lim.comp (tendsto_add_atTop_nat N)).prodMk_nhds
        (hz_lim.comp (tendsto_add_atTop_nat N))
    exact (mem_svfGraph_iff.mp
      (hF.2.2.isClosed.mem_of_tendsto hpair_lim (Eventually.of_forall hgraph_mem))).2

/-- Updating a bounded-variation map at a single point preserves `BoundedVariationOn`. -/
private lemma boundedVariationOn_update_single {X : Type*} [PseudoMetricSpace X]
    {f : ℝ → X} {a b xstar : ℝ} (hf : BoundedVariationOn f (Icc a b))
    (hx : xstar ∈ Icc a b) (y0 : X) :
    BoundedVariationOn (Function.update f xstar y0) (Icc a b) := by
  let g := Function.update f xstar y0
  have hleft : eVariationOn g (Icc a xstar) ≤
      eVariationOn f (Icc a xstar) + edist y0 (f xstar) := by
    apply iSup_le
    rintro ⟨k, u, hu_mono, hu_mem⟩
    have hstep : ∀ i ∈ Finset.range k,
        edist (g (u (i + 1))) (g (u i)) ≤
          edist (f (u (i + 1))) (f (u i)) +
            (if u i < xstar ∧ u (i + 1) = xstar then edist y0 (f xstar) else 0) := by
      intro i _
      by_cases h1 : u (i + 1) = xstar
      · by_cases h0 : u i = xstar
        · simp [g, h0, h1]
        · have hlt : u i < xstar := lt_of_le_of_ne (h1 ▸ hu_mono (Nat.le_succ i)) h0
          rw [ite_eq_left ⟨hlt, h1⟩]
          have hg1 : g (u (i + 1)) = y0 := by simp [g, h1]
          have hg0 : g (u i) = f (u i) := Function.update_of_ne h0 _ _
          rw [hg1, hg0, h1]
          exact (edist_triangle y0 (f xstar) (f (u i))).trans (by rw [add_comm])
      · have h0 : u i ≠ xstar := fun heq ↦
          h1 (le_antisymm (hu_mem (i + 1)).2 (heq ▸ hu_mono (Nat.le_succ i)))
        have hg1 : g (u (i + 1)) = f (u (i + 1)) := Function.update_of_ne h1 _ _
        have hg0 : g (u i) = f (u i) := Function.update_of_ne h0 _ _
        rw [hg1, hg0, ite_eq_right (fun h ↦ h1 h.2)]
        exact le_add_of_nonneg_right zero_le
    have hsum_ind :
        (∑ i ∈ Finset.range k,
          (if u i < xstar ∧ u (i + 1) = xstar then edist y0 (f xstar) else (0 : ℝ≥0∞))) ≤
        edist y0 (f xstar) := by
      by_cases hex : ∃ i ∈ Finset.range k, u i < xstar ∧ u (i + 1) = xstar
      · obtain ⟨i0, hi0_mem, hi0_lt, hi0_eq⟩ := hex
        rw [Finset.sum_eq_single i0]
        · rw [ite_eq_left ⟨hi0_lt, hi0_eq⟩]
        · intro j hj hne
          refine ite_eq_right fun ⟨hj_lt, hj_eq⟩ ↦ ?_
          rcases lt_or_gt_of_ne hne with hji | hij
          · have : u (j + 1) ≤ u i0 := hu_mono (Nat.succ_le_of_lt hji)
            linarith [hj_eq, hi0_lt]
          · have : u (i0 + 1) ≤ u j := hu_mono (Nat.succ_le_of_lt hij)
            linarith [hi0_eq, hj_lt]
        · intro hnot; exact absurd hi0_mem hnot
      · push Not at hex
        have hzero : ∀ i ∈ Finset.range k,
            (if u i < xstar ∧ u (i + 1) = xstar then edist y0 (f xstar) else (0 : ℝ≥0∞)) = 0 :=
          fun i hi ↦ ite_eq_right (fun h ↦ hex i hi h.1 h.2)
        rw [Finset.sum_eq_zero hzero]
        exact zero_le
    calc
      (∑ i ∈ Finset.range k, edist (g (u (i + 1))) (g (u i))) ≤
          ∑ i ∈ Finset.range k, (edist (f (u (i + 1))) (f (u i)) +
            (if u i < xstar ∧ u (i + 1) = xstar then edist y0 (f xstar) else 0)) :=
        Finset.sum_le_sum hstep
      _ = (∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i))) +
          (∑ i ∈ Finset.range k,
            (if u i < xstar ∧ u (i + 1) = xstar then edist y0 (f xstar) else 0)) :=
        Finset.sum_add_distrib
      _ ≤ eVariationOn f (Icc a xstar) + edist y0 (f xstar) :=
        add_le_add (le_iSup_of_le ⟨k, u, hu_mono, hu_mem⟩ le_rfl) hsum_ind
  have hright : eVariationOn g (Icc xstar b) ≤
      eVariationOn f (Icc xstar b) + edist y0 (f xstar) := by
    apply iSup_le
    rintro ⟨k, u, hu_mono, hu_mem⟩
    have hstep : ∀ i ∈ Finset.range k,
        edist (g (u (i + 1))) (g (u i)) ≤
          edist (f (u (i + 1))) (f (u i)) +
            (if u i = xstar ∧ xstar < u (i + 1) then edist y0 (f xstar) else 0) := by
      intro i _
      by_cases h0 : u i = xstar
      · by_cases h1 : u (i + 1) = xstar
        · simp [g, h0, h1]
        · have hgt : xstar < u (i + 1) := lt_of_le_of_ne (h0 ▸ hu_mono (Nat.le_succ i)) (Ne.symm h1)
          rw [ite_eq_left ⟨h0, hgt⟩]
          have hg0 : g (u i) = y0 := by simp [g, h0]
          have hg1 : g (u (i + 1)) = f (u (i + 1)) := Function.update_of_ne h1 _ _
          rw [hg1, hg0, h0]
          exact (edist_triangle (f (u (i + 1))) (f xstar) y0).trans
            (by rw [edist_comm (f xstar) y0])
      · have h1 : u (i + 1) ≠ xstar := fun heq ↦
          h0 (le_antisymm (heq ▸ hu_mono (Nat.le_succ i)) (hu_mem i).1)
        have hg1 : g (u (i + 1)) = f (u (i + 1)) := Function.update_of_ne h1 _ _
        have hg0 : g (u i) = f (u i) := Function.update_of_ne h0 _ _
        rw [hg1, hg0, ite_eq_right (fun h ↦ h0 h.1)]
        exact le_add_of_nonneg_right zero_le
    have hsum_ind :
        (∑ i ∈ Finset.range k,
          (if u i = xstar ∧ xstar < u (i + 1) then edist y0 (f xstar) else (0 : ℝ≥0∞))) ≤
        edist y0 (f xstar) := by
      by_cases hex : ∃ i ∈ Finset.range k, u i = xstar ∧ xstar < u (i + 1)
      · obtain ⟨i0, hi0_mem, hi0_eq, hi0_gt⟩ := hex
        rw [Finset.sum_eq_single i0]
        · rw [ite_eq_left ⟨hi0_eq, hi0_gt⟩]
        · intro j hj hne
          refine ite_eq_right fun ⟨hj_eq, hj_gt⟩ ↦ ?_
          rcases lt_or_gt_of_ne hne with hji | hij
          · have : u (j + 1) ≤ u i0 := hu_mono (Nat.succ_le_of_lt hji)
            linarith [hj_gt, hi0_eq]
          · have : u (i0 + 1) ≤ u j := hu_mono (Nat.succ_le_of_lt hij)
            linarith [hi0_gt, hj_eq]
        · intro hnot; exact absurd hi0_mem hnot
      · push Not at hex
        have hzero : ∀ i ∈ Finset.range k,
            (if u i = xstar ∧ xstar < u (i + 1) then edist y0 (f xstar) else (0 : ℝ≥0∞)) = 0 :=
          fun i hi ↦ ite_eq_right (fun h ↦ not_le_of_gt h.2 (hex i hi h.1))
        rw [Finset.sum_eq_zero hzero]
        exact zero_le
    calc
      (∑ i ∈ Finset.range k, edist (g (u (i + 1))) (g (u i))) ≤
          ∑ i ∈ Finset.range k, (edist (f (u (i + 1))) (f (u i)) +
            (if u i = xstar ∧ xstar < u (i + 1) then edist y0 (f xstar) else 0)) :=
        Finset.sum_le_sum hstep
      _ = (∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i))) +
          (∑ i ∈ Finset.range k,
            (if u i = xstar ∧ xstar < u (i + 1) then edist y0 (f xstar) else 0)) :=
        Finset.sum_add_distrib
      _ ≤ eVariationOn f (Icc xstar b) + edist y0 (f xstar) :=
        add_le_add (le_iSup_of_le ⟨k, u, hu_mono, hu_mem⟩ le_rfl) hsum_ind
  have hsplit_g : eVariationOn g (Icc a b) =
      eVariationOn g (Icc a xstar) + eVariationOn g (Icc xstar b) := by
    simpa using (eVariationOn.Icc_add_Icc (s := univ) g hx.1 hx.2 trivial).symm
  have hsplit_f : eVariationOn f (Icc a b) =
      eVariationOn f (Icc a xstar) + eVariationOn f (Icc xstar b) := by
    simpa using (eVariationOn.Icc_add_Icc (s := univ) f hx.1 hx.2 trivial).symm
  have htot_lt : eVariationOn g (Icc a b) < ⊤ := by
    rw [hsplit_g]
    calc
      eVariationOn g (Icc a xstar) + eVariationOn g (Icc xstar b) ≤
          (eVariationOn f (Icc a xstar) + edist y0 (f xstar)) +
            (eVariationOn f (Icc xstar b) + edist y0 (f xstar)) := add_le_add hleft hright
      _ = eVariationOn f (Icc a b) + (edist y0 (f xstar) + edist y0 (f xstar)) := by
          rw [hsplit_f]; ac_rfl
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf,
          ENNReal.add_lt_top.mpr ⟨edist_lt_top _ _, edist_lt_top _ _⟩⟩
  exact htot_lt.ne

/-- Constructive existence of a left-continuous metric selection at $x^* \in (a, b]$ realizing a
given value $y^*_- \in F(x^*-)$, together with witnessing partitions containing $x^*$. -/
private lemma exists_leftCont_metricSelection_with_partitions
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ → NonemptyCompacts E} {a b xstar : ℝ} (hF : IsInClassF F a b)
    (hx : xstar ∈ Ioc a b) {ystar : E}
    (hy : ystar ∈ ((leftLimOn F xstar : NonemptyCompacts E) : Set E)) :
    ∃ (s : ℝ → E) (chi : ℕ → Partition a b) (phi : ∀ k, Fin ((chi k).n + 1) → E)
      (j : ∀ k, Fin ((chi k).n + 1)),
      IsMetricSelection F a b s ∧ s xstar = ystar ∧ leftLimOn s xstar = ystar ∧
      ContinuousWithinAt s (Iic xstar) xstar ∧
      (∀ k, (chi k).pts (j k) = xstar) ∧ (∀ k, phi k (j k) = ystar) ∧
      (∀ k, isMetricChain (fun i ↦ F ((chi k).pts i)) (phi k)) ∧
      Tendsto (fun k ↦ mesh (chi k)) atTop (𝓝 0) ∧
      (∀ x ∈ Icc a b, Tendsto (fun k ↦ chainFunc (chi k) (phi k) x) atTop (𝓝 (s x))) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hy_in_Fx : ystar ∈ (F xstar : Set E) := (result_right_left_limits_in_F hF).1 xstar hx hy
  have hxab : xstar ∈ Icc a b := ⟨hx.1.le, hx.2⟩
  let P := fun k ↦ partitionWithPoint a b xstar hF.1 hxab k
  let chi0 : ℕ → Partition a b := fun k ↦ (P k).1
  let j0 : ∀ k, Fin ((chi0 k).n + 1) := fun k ↦ (P k).2.1
  have hj0_eq : ∀ k, (chi0 k).pts (j0 k) = xstar := fun k ↦ (P k).2.2
  have hchain0_ex : ∀ k, ∃ phi : Fin ((chi0 k).n + 1) → E,
      isMetricChain (fun i ↦ F ((chi0 k).pts i)) phi ∧ phi (j0 k) = ystar := fun k ↦
    exists_metricChain_through (fun i ↦ F ((chi0 k).pts i)) (j0 k) (hj0_eq k ▸ hy_in_Fx)
  choose phi0 hchain0 hphi0_j using hchain0_ex
  let c0 : ℕ → ℝ → E := fun k ↦ chainFunc (chi0 k) (phi0 k)
  have hbound_a : ∀ k, ‖c0 k a‖ ≤ setNorm (F a) := by
    intro k
    have h0 := (chi0 k).left_eq
    have ha_eq : c0 k a = phi0 k 0 := by
      calc
        c0 k a = chainFunc (chi0 k) (phi0 k) ((chi0 k).pts 0) := by rw [h0]
        _ = phi0 k 0 := chainFunc_pts (chi0 k) (phi0 k) 0
    rw [ha_eq, setNorm_def]
    have hmem_a : phi0 k 0 ∈ (F a : Set E) := by
      have hm := (isMetricChain_iff.mp (hchain0 k)).1 0
      rwa [h0] at hm
    have hfin : Metric.hausdorffEDist (F a : Set E) {0} ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (F a).nonempty (singleton_nonempty 0) (F a).isCompact.isBounded
        isCompact_singleton.isBounded
    calc
      ‖phi0 k 0‖ = dist (phi0 k 0) 0 := (dist_zero_right _).symm
      _ = Metric.infDist (phi0 k 0) {0} := Metric.infDist_singleton.symm
      _ ≤ Metric.hausdorffDist (F a : Set E) {0} :=
        Metric.infDist_le_hausdorffDist_of_mem hmem_a hfin
  obtain ⟨V, hV⟩ := WithTop.ne_top_iff_exists.mp hF.2.1
  have hevar_le : ∀ k, eVariationOn (c0 k) (Icc a b) ≤ V := by
    intro k
    have h0 := (chi0 k).left_eq
    have hn := (chi0 k).right_eq
    have hstep := eVariationOn_chainFunc_Icc_le (chi0 k) (hchain0 k) (Nat.zero_le (chi0 k).n) le_rfl
    change eVariationOn (c0 k) (Icc ((chi0 k).pts 0) ((chi0 k).pts (Fin.last (chi0 k).n))) ≤
      eVariationOn F (Icc ((chi0 k).pts 0) ((chi0 k).pts (Fin.last (chi0 k).n))) at hstep
    rw [h0, hn, ← hV] at hstep
    exact hstep
  obtain ⟨ψ, s, hψ_mono, -, hconv, -, -⟩ :=
    BoundedVariationOn.exists_subseq_tendsto_Icc hbound_a hevar_le
  let chi : ℕ → Partition a b := fun m ↦ chi0 (ψ m)
  let phi : ∀ m, Fin ((chi m).n + 1) → E := fun m ↦ phi0 (ψ m)
  let j : ∀ m, Fin ((chi m).n + 1) := fun m ↦ j0 (ψ m)
  have hmesh_sub : Tendsto (fun m ↦ mesh (chi m)) atTop (𝓝 0) :=
    (tendsto_mesh_partitionWithPoint a b xstar hF.1 hxab).comp hψ_mono.tendsto_atTop
  have hs_met : IsMetricSelection F a b s :=
    tendsto_chainFunc_isMetricSelection hF (fun m ↦ hchain0 (ψ m)) hmesh_sub hconv
  have hs_val : s xstar = ystar := by
    have hconst : (fun m ↦ c0 (ψ m) xstar) = fun _ ↦ ystar := by
      ext m
      dsimp [c0]
      rw [← hj0_eq (ψ m), chainFunc_pts, hphi0_j (ψ m)]
    have hlim := hconv xstar hxab
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  let Ftilde : ℝ → NonemptyCompacts E := Function.update F xstar (leftLimOn F xstar)
  have hFt_bv : BoundedVariationOn Ftilde (Icc a b) :=
    boundedVariationOn_update_single hF.2.1 hxab (leftLimOn F xstar)
  have hFt_left : ContinuousWithinAt Ftilde (Iic xstar) xstar := by
    rw [Metric.continuousWithinAt_iff]
    intro eps heps
    have hlim_io : Tendsto F (𝓝[<] xstar) (𝓝 (leftLimOn F xstar)) := tendsto_leftLimOn hF.2.1 hx
    obtain ⟨delta, hdelta_pos, hdelta⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hlim_io eps heps
    refine ⟨delta, hdelta_pos, fun t ht htdist ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_Iic.mp ht) with rfl | hlt
    · simpa using heps
    · have hft_t : Ftilde t = F t := Function.update_of_ne (ne_of_lt hlt) _ F
      have hft_x : Ftilde xstar = leftLimOn F xstar := Function.update_self xstar _ F
      rw [hft_t, hft_x]
      exact hdelta hlt htdist
  have hvFt_left : ContinuousWithinAt (varFunc Ftilde a b) (Iic xstar) xstar :=
    (result_oneSidedCont_iff_varFunc_left hFt_bv hx).mp hFt_left
  have hchain_Ft : ∀ m, isMetricChain (fun i ↦ Ftilde ((chi m).pts i)) (phi m) := by
    intro m
    obtain ⟨hmem, hpair⟩ := isMetricChain_iff.mp (hchain0 (ψ m))
    have hpt_eq : ∀ q : Fin ((chi m).n + 1),
        (Ftilde ((chi m).pts q) : Set E) =
          if q = j m then ((leftLimOn F xstar : NonemptyCompacts E) : Set E)
          else (F ((chi m).pts q) : Set E) := by
      intro q
      by_cases hq : q = j m
      · subst hq
        have hpt : (chi m).pts (j m) = xstar := hj0_eq (ψ m)
        rw [hpt, ite_eq_left rfl]
        dsimp [Ftilde]
        rw [Function.update_self]
      · have hne : (chi m).pts q ≠ xstar := fun heq ↦
          hq ((chi m).strictMono.injective (heq.trans (hj0_eq (ψ m)).symm))
        rw [ite_eq_right hq]
        dsimp [Ftilde]
        rw [Function.update_of_ne hne]
    have hsub_all : ∀ q : Fin ((chi m).n + 1),
        (Ftilde ((chi m).pts q) : Set E) ⊆ (F ((chi m).pts q) : Set E) := by
      intro q
      rw [hpt_eq q]
      split_ifs with hq
      · subst hq
        rw [hj0_eq (ψ m)]
        exact (result_right_left_limits_in_F hF).1 xstar hx
      · exact subset_rfl
    have hmem_Ft : ∀ q : Fin ((chi m).n + 1),
        phi m q ∈ (Ftilde ((chi m).pts q) : Set E) := by
      intro q
      by_cases hq : q = j m
      · subst hq
        have hval_j : phi m (j m) = ystar := hphi0_j (ψ m)
        rw [hpt_eq _, ite_eq_left rfl, hval_j]
        exact hy
      · rw [hpt_eq _, ite_eq_right hq]
        exact hmem q
    refine isMetricChain_iff.mpr ⟨hmem_Ft, fun i ↦ ?_⟩
    have hp1 := lemma_help (hsub_all i.castSucc) (hpair i) (hmem_Ft i.castSucc)
    have hp1_swap : (phi m i.succ, phi m i.castSucc) ∈
        metricPairs (F ((chi m).pts i.succ) : Set E)
          (Ftilde ((chi m).pts i.castSucc) : Set E) := by
      obtain ⟨ha, hb, hor⟩ := mem_metricPairs_iff.mp hp1
      exact mem_metricPairs_iff.mpr ⟨hb, ha, hor.symm⟩
    have hp2 := lemma_help (hsub_all i.succ) hp1_swap (hmem_Ft i.succ)
    obtain ⟨ha, hb, hor⟩ := mem_metricPairs_iff.mp hp2
    exact mem_metricPairs_iff.mpr ⟨hb, ha, hor.symm⟩
  have hs_left_cont : ContinuousWithinAt s (Iic xstar) xstar := by
    rw [Metric.continuousWithinAt_iff]
    intro eps heps
    obtain ⟨delta0, hdelta0_pos, hdelta0⟩ :=
      Metric.continuousWithinAt_iff.mp hvFt_left (eps / 2) (by positivity)
    refine ⟨min (delta0 / 2) (xstar - a),
      lt_min (by positivity) (sub_pos.mpr hx.1), fun t ht htdist ↦ ?_⟩
    have ht_le : t ≤ xstar := mem_Iic.mp ht
    rcases eq_or_lt_of_le ht_le with rfl | hlt
    · simpa using heps
    · have hta : a < t := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub] at htdist
        linarith [lt_of_lt_of_le htdist (min_le_right _ _)]
      have htdist0 : dist t xstar < delta0 / 2 := lt_of_lt_of_le htdist (min_le_left _ _)
      have hdist_le_half : dist (s t) (s xstar) ≤ eps / 2 := by
        refine le_of_tendsto ((hconv t ⟨hta.le, hlt.le.trans hx.2⟩).dist
          (hconv xstar hxab)) ?_
        have hev_mesh : ∀ᶠ m in atTop, mesh (chi m) < delta0 / 2 := by
          filter_upwards [eventually_atTop.mpr
            (Metric.tendsto_atTop.mp hmesh_sub (delta0 / 2) (by positivity))] with m hm
          have hmesh_nonneg : 0 ≤ mesh (chi m) :=
            le_trans (sub_nonneg.mpr ((chi m).strictMono.monotone (Fin.castSucc_le_succ _)))
              (Finset.le_sup'
                (fun i : Fin (chi m).n ↦ (chi m).pts i.succ - (chi m).pts i.castSucc)
                (Finset.mem_univ ⟨0, (chi m).n_pos⟩))
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg hmesh_nonneg] at hm
        filter_upwards [hev_mesh] with m hm
        have hlt_j : t < (chi m).pts (j m) := by
          rw [hj0_eq (ψ m)]; exact hlt
        obtain ⟨r, hr_ge_a, hr_le, hr_gt, hvar_c_le⟩ :=
          exists_grid_left_bound hFt_bv (chi m) (hchain_Ft m) hta.le hlt_j
        have hck_bv : BoundedVariationOn (chainFunc (chi m) (phi m)) (Icc a b) := by
          have h0 := (chi m).left_eq
          have hn := (chi m).right_eq
          have hstep :=
            eVariationOn_chainFunc_Icc_le (chi m) (hchain0 (ψ m)) (Nat.zero_le (chi m).n) le_rfl
          change eVariationOn (chainFunc (chi m) (phi m))
              (Icc ((chi m).pts 0) ((chi m).pts (Fin.last (chi m).n))) ≤
            eVariationOn F (Icc ((chi m).pts 0) ((chi m).pts (Fin.last (chi m).n))) at hstep
          rw [h0, hn] at hstep
          exact ne_top_of_le_ne_top hF.2.1 hstep
        have hdist_c : dist (chainFunc (chi m) (phi m) t) (chainFunc (chi m) (phi m) xstar) ≤
            totalVar (chainFunc (chi m) (phi m)) t ((chi m).pts (j m)) := by
          rw [← hj0_eq (ψ m), totalVar_def, dist_edist]
          exact ENNReal.toReal_mono
            (hck_bv.mono (Icc_subset_Icc hta.le ((hj0_eq (ψ m)).symm ▸ hx.2)))
            (eVariationOn.edist_le _ ⟨le_rfl, hlt_j.le⟩ ⟨hlt_j.le, le_rfl⟩)
        have hr_le_xstar : (chi m).pts r ≤ xstar := hr_le.trans hlt.le
        have hr_dist : dist ((chi m).pts r) xstar < delta0 := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hr_le.trans_lt hlt)), neg_sub]
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub] at htdist0
          linarith
        have hv_diff := hdelta0 hr_le_xstar hr_dist
        have hv_mono : varFunc Ftilde a b ((chi m).pts r) ≤ varFunc Ftilde a b xstar :=
          varFunc_monotoneOn hFt_bv hF.1.le ⟨hr_ge_a, hr_le_xstar.trans hx.2⟩ hxab hr_le_xstar
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv_mono), neg_sub] at hv_diff
        have hxj_eq : varFunc Ftilde a b ((chi m).pts (j m)) = varFunc Ftilde a b xstar := by
          rw [hj0_eq (ψ m)]
        linarith
      linarith
  have hs_leftLim : leftLimOn s xstar = ystar := by
    have hlim_within : Tendsto s (𝓝[<] xstar) (𝓝 (s xstar)) :=
      hs_left_cont.tendsto.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
    rw [leftLimOn_def, ← hs_val]
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨s xstar, hlim_within⟩) hlim_within
  exact ⟨s, chi, phi, j, hs_met, hs_val, hs_leftLim, hs_left_cont,
    fun m ↦ hj0_eq (ψ m), fun m ↦ hphi0_j (ψ m), fun m ↦ hchain0 (ψ m), hmesh_sub, hconv⟩

/-- Constructive existence of a right-continuous metric selection at $x^* \in [a, b)$ realizing a
given value $y^*_+ \in F(x^*+)$, together with witnessing partitions containing $x^*$. -/
private lemma exists_rightCont_metricSelection_with_partitions
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ → NonemptyCompacts E} {a b xstar : ℝ} (hF : IsInClassF F a b)
    (hx : xstar ∈ Ico a b) {ystar : E}
    (hy : ystar ∈ ((rightLimOn F xstar : NonemptyCompacts E) : Set E)) :
    ∃ (s : ℝ → E) (chi : ℕ → Partition a b) (phi : ∀ k, Fin ((chi k).n + 1) → E)
      (j : ∀ k, Fin ((chi k).n + 1)),
      IsMetricSelection F a b s ∧ s xstar = ystar ∧ rightLimOn s xstar = ystar ∧
      ContinuousWithinAt s (Ici xstar) xstar ∧
      (∀ k, (chi k).pts (j k) = xstar) ∧ (∀ k, phi k (j k) = ystar) ∧
      (∀ k, isMetricChain (fun i ↦ F ((chi k).pts i)) (phi k)) ∧
      Tendsto (fun k ↦ mesh (chi k)) atTop (𝓝 0) ∧
      (∀ x ∈ Icc a b, Tendsto (fun k ↦ chainFunc (chi k) (phi k) x) atTop (𝓝 (s x))) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hy_in_Fx : ystar ∈ (F xstar : Set E) := (result_right_left_limits_in_F hF).2 xstar hx hy
  have hxab : xstar ∈ Icc a b := ⟨hx.1, hx.2.le⟩
  let P := fun k ↦ partitionWithPoint a b xstar hF.1 hxab k
  let chi0 : ℕ → Partition a b := fun k ↦ (P k).1
  let j0 : ∀ k, Fin ((chi0 k).n + 1) := fun k ↦ (P k).2.1
  have hj0_eq : ∀ k, (chi0 k).pts (j0 k) = xstar := fun k ↦ (P k).2.2
  have hchain0_ex : ∀ k, ∃ phi : Fin ((chi0 k).n + 1) → E,
      isMetricChain (fun i ↦ F ((chi0 k).pts i)) phi ∧ phi (j0 k) = ystar := fun k ↦
    exists_metricChain_through (fun i ↦ F ((chi0 k).pts i)) (j0 k) (hj0_eq k ▸ hy_in_Fx)
  choose phi0 hchain0 hphi0_j using hchain0_ex
  let c0 : ℕ → ℝ → E := fun k ↦ chainFunc (chi0 k) (phi0 k)
  have hbound_a : ∀ k, ‖c0 k a‖ ≤ setNorm (F a) := by
    intro k
    have h0 := (chi0 k).left_eq
    have ha_eq : c0 k a = phi0 k 0 := by
      calc
        c0 k a = chainFunc (chi0 k) (phi0 k) ((chi0 k).pts 0) := by rw [h0]
        _ = phi0 k 0 := chainFunc_pts (chi0 k) (phi0 k) 0
    rw [ha_eq, setNorm_def]
    have hmem_a : phi0 k 0 ∈ (F a : Set E) := by
      have hm := (isMetricChain_iff.mp (hchain0 k)).1 0
      rwa [h0] at hm
    have hfin : Metric.hausdorffEDist (F a : Set E) {0} ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (F a).nonempty (singleton_nonempty 0) (F a).isCompact.isBounded
        isCompact_singleton.isBounded
    calc
      ‖phi0 k 0‖ = dist (phi0 k 0) 0 := (dist_zero_right _).symm
      _ = Metric.infDist (phi0 k 0) {0} := Metric.infDist_singleton.symm
      _ ≤ Metric.hausdorffDist (F a : Set E) {0} :=
        Metric.infDist_le_hausdorffDist_of_mem hmem_a hfin
  obtain ⟨V, hV⟩ := WithTop.ne_top_iff_exists.mp hF.2.1
  have hevar_le : ∀ k, eVariationOn (c0 k) (Icc a b) ≤ V := by
    intro k
    have h0 := (chi0 k).left_eq
    have hn := (chi0 k).right_eq
    have hstep := eVariationOn_chainFunc_Icc_le (chi0 k) (hchain0 k) (Nat.zero_le (chi0 k).n) le_rfl
    change eVariationOn (c0 k) (Icc ((chi0 k).pts 0) ((chi0 k).pts (Fin.last (chi0 k).n))) ≤
      eVariationOn F (Icc ((chi0 k).pts 0) ((chi0 k).pts (Fin.last (chi0 k).n))) at hstep
    rw [h0, hn, ← hV] at hstep
    exact hstep
  obtain ⟨ψ, s, hψ_mono, -, hconv, -, -⟩ :=
    BoundedVariationOn.exists_subseq_tendsto_Icc hbound_a hevar_le
  let chi : ℕ → Partition a b := fun m ↦ chi0 (ψ m)
  let phi : ∀ m, Fin ((chi m).n + 1) → E := fun m ↦ phi0 (ψ m)
  let j : ∀ m, Fin ((chi m).n + 1) := fun m ↦ j0 (ψ m)
  have hmesh_sub : Tendsto (fun m ↦ mesh (chi m)) atTop (𝓝 0) :=
    (tendsto_mesh_partitionWithPoint a b xstar hF.1 hxab).comp hψ_mono.tendsto_atTop
  have hs_met : IsMetricSelection F a b s :=
    tendsto_chainFunc_isMetricSelection hF (fun m ↦ hchain0 (ψ m)) hmesh_sub hconv
  have hs_val : s xstar = ystar := by
    have hconst : (fun m ↦ c0 (ψ m) xstar) = fun _ ↦ ystar := by
      ext m
      dsimp [c0]
      rw [← hj0_eq (ψ m), chainFunc_pts, hphi0_j (ψ m)]
    have hlim := hconv xstar hxab
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  let Ftilde : ℝ → NonemptyCompacts E := Function.update F xstar (rightLimOn F xstar)
  have hFt_bv : BoundedVariationOn Ftilde (Icc a b) :=
    boundedVariationOn_update_single hF.2.1 hxab (rightLimOn F xstar)
  have hFt_right : ContinuousWithinAt Ftilde (Ici xstar) xstar := by
    rw [Metric.continuousWithinAt_iff]
    intro eps heps
    have hlim_io : Tendsto F (𝓝[>] xstar) (𝓝 (rightLimOn F xstar)) := tendsto_rightLimOn hF.2.1 hx
    obtain ⟨delta, hdelta_pos, hdelta⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hlim_io eps heps
    refine ⟨delta, hdelta_pos, fun t ht htdist ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
    · simpa using heps
    · have hft_t : Ftilde t = F t := Function.update_of_ne (ne_of_gt hgt) _ F
      have hft_x : Ftilde xstar = rightLimOn F xstar := Function.update_self xstar _ F
      rw [hft_t, hft_x]
      exact hdelta hgt htdist
  have hvFt_right : ContinuousWithinAt (varFunc Ftilde a b) (Ici xstar) xstar :=
    (result_oneSidedCont_iff_varFunc_right hFt_bv hx).mp hFt_right
  have hchain_Ft : ∀ m, isMetricChain (fun i ↦ Ftilde ((chi m).pts i)) (phi m) := by
    intro m
    obtain ⟨hmem, hpair⟩ := isMetricChain_iff.mp (hchain0 (ψ m))
    have hpt_eq : ∀ q : Fin ((chi m).n + 1),
        (Ftilde ((chi m).pts q) : Set E) =
          if q = j m then ((rightLimOn F xstar : NonemptyCompacts E) : Set E)
          else (F ((chi m).pts q) : Set E) := by
      intro q
      by_cases hq : q = j m
      · subst hq
        have hpt : (chi m).pts (j m) = xstar := hj0_eq (ψ m)
        rw [hpt, ite_eq_left rfl]
        dsimp [Ftilde]
        rw [Function.update_self]
      · have hne : (chi m).pts q ≠ xstar := fun heq ↦
          hq ((chi m).strictMono.injective (heq.trans (hj0_eq (ψ m)).symm))
        rw [ite_eq_right hq]
        dsimp [Ftilde]
        rw [Function.update_of_ne hne]
    have hsub_all : ∀ q : Fin ((chi m).n + 1),
        (Ftilde ((chi m).pts q) : Set E) ⊆ (F ((chi m).pts q) : Set E) := by
      intro q
      rw [hpt_eq q]
      split_ifs with hq
      · subst hq
        rw [hj0_eq (ψ m)]
        exact (result_right_left_limits_in_F hF).2 xstar hx
      · exact subset_rfl
    have hmem_Ft : ∀ q : Fin ((chi m).n + 1),
        phi m q ∈ (Ftilde ((chi m).pts q) : Set E) := by
      intro q
      by_cases hq : q = j m
      · subst hq
        have hval_j : phi m (j m) = ystar := hphi0_j (ψ m)
        rw [hpt_eq _, ite_eq_left rfl, hval_j]
        exact hy
      · rw [hpt_eq _, ite_eq_right hq]
        exact hmem q
    refine isMetricChain_iff.mpr ⟨hmem_Ft, fun i ↦ ?_⟩
    have hp1 := lemma_help (hsub_all i.castSucc) (hpair i) (hmem_Ft i.castSucc)
    have hp1_swap : (phi m i.succ, phi m i.castSucc) ∈
        metricPairs (F ((chi m).pts i.succ) : Set E)
          (Ftilde ((chi m).pts i.castSucc) : Set E) := by
      obtain ⟨ha, hb, hor⟩ := mem_metricPairs_iff.mp hp1
      exact mem_metricPairs_iff.mpr ⟨hb, ha, hor.symm⟩
    have hp2 := lemma_help (hsub_all i.succ) hp1_swap (hmem_Ft i.succ)
    obtain ⟨ha, hb, hor⟩ := mem_metricPairs_iff.mp hp2
    exact mem_metricPairs_iff.mpr ⟨hb, ha, hor.symm⟩
  have hs_right_cont : ContinuousWithinAt s (Ici xstar) xstar := by
    rw [Metric.continuousWithinAt_iff]
    intro eps heps
    obtain ⟨delta0, hdelta0_pos, hdelta0⟩ :=
      Metric.continuousWithinAt_iff.mp hvFt_right eps heps
    refine ⟨min delta0 (b - xstar), lt_min hdelta0_pos (sub_pos.mpr hx.2), fun t ht htdist ↦ ?_⟩
    have ht_ge : xstar ≤ t := mem_Ici.mp ht
    rcases eq_or_lt_of_le ht_ge with rfl | hgt
    · simpa using heps
    · have htb : t < b := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at htdist
        linarith [lt_of_lt_of_le htdist (min_le_right _ _)]
      have htdist0 : dist t xstar < delta0 := lt_of_lt_of_le htdist (min_le_left _ _)
      have hv_diff : dist (varFunc Ftilde a b t) (varFunc Ftilde a b xstar) < eps :=
        hdelta0 ht htdist0
      have hv_mono : varFunc Ftilde a b xstar ≤ varFunc Ftilde a b t :=
        varFunc_monotoneOn hFt_bv hF.1.le hxab ⟨hx.1.trans hgt.le, htb.le⟩ hgt.le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv_mono)] at hv_diff
      have hdist_le : dist (s t) (s xstar) ≤ varFunc Ftilde a b t - varFunc Ftilde a b xstar := by
        refine le_of_tendsto ((hconv t ⟨hx.1.trans hgt.le, htb.le⟩).dist
          (hconv xstar hxab)) (Eventually.of_forall fun m ↦ ?_)
        have hgt_j : (chi m).pts (j m) ≤ t := by
          rw [hj0_eq (ψ m)]; exact hgt.le
        have hck_bv : BoundedVariationOn (chainFunc (chi m) (phi m)) (Icc a b) := by
          have h0 := (chi m).left_eq
          have hn := (chi m).right_eq
          have hstep :=
            eVariationOn_chainFunc_Icc_le (chi m) (hchain0 (ψ m)) (Nat.zero_le (chi m).n) le_rfl
          change eVariationOn (chainFunc (chi m) (phi m))
              (Icc ((chi m).pts 0) ((chi m).pts (Fin.last (chi m).n))) ≤
            eVariationOn F (Icc ((chi m).pts 0) ((chi m).pts (Fin.last (chi m).n))) at hstep
          rw [h0, hn] at hstep
          exact ne_top_of_le_ne_top hF.2.1 hstep
        have hdist_c : dist (chainFunc (chi m) (phi m) t) (chainFunc (chi m) (phi m) xstar) ≤
            totalVar (chainFunc (chi m) (phi m)) ((chi m).pts (j m)) t := by
          rw [dist_comm, ← hj0_eq (ψ m), totalVar_def, dist_edist]
          exact ENNReal.toReal_mono
            (hck_bv.mono (Icc_subset_Icc ((hj0_eq (ψ m)).symm ▸ hx.1) htb.le))
            (eVariationOn.edist_le _ ⟨le_rfl, hgt_j⟩ ⟨hgt_j, le_rfl⟩)
        have hvar_r := totalVar_chainFunc_right_le hFt_bv (chi m) (hchain_Ft m) hgt_j htb.le
        rw (occs := [2]) [hj0_eq (ψ m)] at hvar_r
        exact hdist_c.trans hvar_r
      linarith
  have hs_rightLim : rightLimOn s xstar = ystar := by
    have hlim_within : Tendsto s (𝓝[>] xstar) (𝓝 (s xstar)) :=
      hs_right_cont.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    rw [rightLimOn_def, ← hs_val]
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨s xstar, hlim_within⟩) hlim_within
  exact ⟨s, chi, phi, j, hs_met, hs_val, hs_rightLim, hs_right_cont,
    fun m ↦ hj0_eq (ψ m), fun m ↦ hphi0_j (ψ m), fun m ↦ hchain0 (ψ m), hmesh_sub, hconv⟩

/-- Representation of the left limit $F(x-)$ via one-sided limits of metric selections
(`Propos_RightContSelections` (i)): $F(x-) = \{s(x-) : s \in \mathcal{S}(F)\}$ for $x \in (a, b]$.
-/
theorem propos_rightContSelections_left [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ → NonemptyCompacts E} {a b x : ℝ}
    (hF : IsInClassF F a b) (hx : x ∈ Ioc a b) :
    ((leftLimOn F x : NonemptyCompacts E) : Set E) =
      {y | ∃ s : ℝ → E, IsMetricSelection F a b s ∧ leftLimOn s x = y} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  ext y
  simp only [mem_ofPred_eq]
  constructor
  · intro hy
    obtain ⟨s, _, _, _, hs_met, _, hs_leftLim, -, -, -, -, -, -⟩ :=
      exists_leftCont_metricSelection_with_partitions hF hx hy
    exact ⟨s, hs_met, hs_leftLim⟩
  · rintro ⟨s, hs_met, rfl⟩
    have hs_bv : BoundedVariationOn s (Icc a b) :=
      (result_metrSel_inheritVariation hF hs_met).1
    let t : ℕ → ℝ := fun n ↦ max a (x - (x - a) / ((n : ℝ) + 2))
    have ht_lt : ∀ n, t n < x := fun n ↦
      max_lt hx.1 (sub_lt_self x (div_pos (sub_pos.mpr hx.1) (by positivity)))
    have ht_ge : ∀ n, a ≤ t n := fun _ ↦ le_max_left _ _
    have ht_lim : Tendsto t atTop (𝓝 x) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (x - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have hsub : Tendsto (fun n : ℕ ↦ x - (x - a) / ((n : ℝ) + 2)) atTop (𝓝 x) := by
        simpa [sub_zero] using (tendsto_const_nhds (x := x)).sub hdiv
      have hmax := (tendsto_const_nhds (x := a)).max hsub
      rwa [max_eq_right hx.1.le] at hmax
    have ht_nhds : Tendsto t atTop (𝓝[<] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_lt⟩
    have hF_lim : Tendsto (fun n ↦ F (t n)) atTop (𝓝 (leftLimOn F x)) :=
      (tendsto_leftLimOn hF.2.1 hx).comp ht_nhds
    have hs_lim : Tendsto (fun n ↦ s (t n)) atTop (𝓝 (leftLimOn s x)) :=
      (tendsto_leftLimOn hs_bv hx).comp ht_nhds
    rw [← seqSetLimsup_eq_of_tendsto_hausdorffDist hF_lim]
    exact mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨id, fun n ↦ s (t n), strictMono_id, hs_lim,
        fun n ↦ (isSelection_iff.mp hs_met.1) (t n) ⟨ht_ge n, (ht_lt n).le.trans hx.2⟩⟩

/-- Representation of the right limit $F(x+)$ via one-sided limits of metric selections
(`Propos_RightContSelections` (ii)): $F(x+) = \{s(x+) : s \in \mathcal{S}(F)\}$ for
$x \in [a, b)$. -/
theorem propos_rightContSelections_right [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ → NonemptyCompacts E} {a b x : ℝ}
    (hF : IsInClassF F a b) (hx : x ∈ Ico a b) :
    ((rightLimOn F x : NonemptyCompacts E) : Set E) =
      {y | ∃ s : ℝ → E, IsMetricSelection F a b s ∧ rightLimOn s x = y} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  ext y
  simp only [mem_ofPred_eq]
  constructor
  · intro hy
    obtain ⟨s, _, _, _, hs_met, _, hs_rightLim, -, -, -, -, -, -⟩ :=
      exists_rightCont_metricSelection_with_partitions hF hx hy
    exact ⟨s, hs_met, hs_rightLim⟩
  · rintro ⟨s, hs_met, rfl⟩
    have hs_bv : BoundedVariationOn s (Icc a b) :=
      (result_metrSel_inheritVariation hF hs_met).1
    let t : ℕ → ℝ := fun n ↦ min b (x + (b - x) / ((n : ℝ) + 2))
    have ht_gt : ∀ n, x < t n := fun n ↦
      lt_min hx.2 (lt_add_of_pos_right x (div_pos (sub_pos.mpr hx.2) (by positivity)))
    have ht_le : ∀ n, t n ≤ b := fun _ ↦ min_le_left _ _
    have ht_lim : Tendsto t atTop (𝓝 x) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (b - x) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have hadd : Tendsto (fun n : ℕ ↦ x + (b - x) / ((n : ℝ) + 2)) atTop (𝓝 x) := by
        simpa [add_zero] using (tendsto_const_nhds (x := x)).add hdiv
      have hmin := (tendsto_const_nhds (x := b)).min hadd
      rwa [min_eq_right hx.2.le] at hmin
    have ht_nhds : Tendsto t atTop (𝓝[>] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_gt⟩
    have hF_lim : Tendsto (fun n ↦ F (t n)) atTop (𝓝 (rightLimOn F x)) :=
      (tendsto_rightLimOn hF.2.1 hx).comp ht_nhds
    have hs_lim : Tendsto (fun n ↦ s (t n)) atTop (𝓝 (rightLimOn s x)) :=
      (tendsto_rightLimOn hs_bv hx).comp ht_nhds
    rw [← seqSetLimsup_eq_of_tendsto_hausdorffDist hF_lim]
    exact mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨id, fun n ↦ s (t n), strictMono_id, hs_lim,
        fun n ↦ (isSelection_iff.mp hs_met.1) (t n) ⟨hx.1.trans (ht_gt n).le, ht_le n⟩⟩

/-- Existence of continuous or one-sided continuous metric selections through points of
$F(x^*-)$ and $F(x^*+)$ (`corol_contin`). -/
theorem corol_contin [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ → NonemptyCompacts E} {a b xstar : ℝ}
    (hF : IsInClassF F a b) (hx : xstar ∈ Ioo a b) {ystar : E} :
    (ystar ∈ ((leftLimOn F xstar : NonemptyCompacts E) : Set E) ∩
        ((rightLimOn F xstar : NonemptyCompacts E) : Set E) →
      ∃ s : ℝ → E, IsMetricSelection F a b s ∧ s xstar = ystar ∧ ContinuousAt s xstar) ∧
    (ystar ∈ ((leftLimOn F xstar : NonemptyCompacts E) : Set E) \
        ((rightLimOn F xstar : NonemptyCompacts E) : Set E) →
      ∃ s : ℝ → E, IsMetricSelection F a b s ∧ s xstar = ystar ∧
        ContinuousWithinAt s (Iic xstar) xstar) ∧
    (ystar ∈ ((rightLimOn F xstar : NonemptyCompacts E) : Set E) \
        ((leftLimOn F xstar : NonemptyCompacts E) : Set E) →
      ∃ s : ℝ → E, IsMetricSelection F a b s ∧ s xstar = ystar ∧
        ContinuousWithinAt s (Ici xstar) xstar) := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨sL, chiL, phiL, jL, hsL_met, hsL_val, -, hsL_left,
        hjL_eq, hphiL_j, hchainL, hmeshL, hconvL⟩ :=
      exists_leftCont_metricSelection_with_partitions hF ⟨hx.1, hx.2.le⟩ hy.1
    obtain ⟨sR, chiR, phiR, jR, hsR_met, hsR_val, -, hsR_right,
        hjR_eq, hphiR_j, hchainR, hmeshR, hconvR⟩ :=
      exists_rightCont_metricSelection_with_partitions hF ⟨hx.1.le, hx.2⟩ hy.2
    have hjL_pos : ∀ k, 0 < (jL k).1 := by
      intro k
      by_contra h0
      have hjeq : jL k = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
      have hpt := hjL_eq k
      rw [hjeq, (chiL k).left_eq] at hpt
      linarith [hx.1]
    have hjR_lt : ∀ k, (jR k).1 < (chiR k).n := by
      intro k
      by_contra hge
      have hjeq : jR k = Fin.last (chiR k).n := by
        ext
        simp only [Fin.val_last]
        have := (jR k).isLt
        omega
      have hpt := hjR_eq k
      rw [hjeq, (chiR k).right_eq] at hpt
      linarith [hx.2]
    let chiS : ℕ → Partition a b := fun k ↦
      splicePartition (chiL k) (chiR k) (jL k) (hjL_pos k) (hjL_eq k) (jR k) (hjR_lt k) (hjR_eq k)
    let phiS : ∀ k, Fin ((chiS k).n + 1) → E := fun k ↦
      spliceChain (jL := jL k) (jR := jR k) (phiL k) (phiR k)
    let s : ℝ → E := fun t ↦ if t < xstar then sL t else if t = xstar then ystar else sR t
    have hmeshS : Tendsto (fun k ↦ mesh (chiS k)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) (by simpa using hmeshL.add hmeshR)
      · exact le_trans (sub_nonneg.mpr ((chiS k).strictMono.monotone (Fin.castSucc_le_succ _)))
          (Finset.le_sup'
            (fun i : Fin (chiS k).n ↦ (chiS k).pts i.succ - (chiS k).pts i.castSucc)
            (Finset.mem_univ ⟨0, (chiS k).n_pos⟩))
      · have hmL_nonneg : 0 ≤ mesh (chiL k) :=
          le_trans (sub_nonneg.mpr ((chiL k).strictMono.monotone (Fin.castSucc_le_succ _)))
            (Finset.le_sup'
              (fun i : Fin (chiL k).n ↦ (chiL k).pts i.succ - (chiL k).pts i.castSucc)
              (Finset.mem_univ ⟨0, (chiL k).n_pos⟩))
        have hmR_nonneg : 0 ≤ mesh (chiR k) :=
          le_trans (sub_nonneg.mpr ((chiR k).strictMono.monotone (Fin.castSucc_le_succ _)))
            (Finset.le_sup'
              (fun i : Fin (chiR k).n ↦ (chiR k).pts i.succ - (chiR k).pts i.castSucc)
              (Finset.mem_univ ⟨0, (chiR k).n_pos⟩))
        exact (mesh_splicePartition_le (chiL k) (chiR k) (jL k) (hjL_pos k) (hjL_eq k)
          (jR k) (hjR_lt k) (hjR_eq k)).trans (max_le_add_of_nonneg hmL_nonneg hmR_nonneg)
    have hconvS : ∀ t ∈ Icc a b,
        Tendsto (fun k ↦ chainFunc (chiS k) (phiS k) t) atTop (𝓝 (s t)) := by
      intro t ht
      rcases lt_trichotomy t xstar with hlt | rfl | hgt
      · have hs_eq : s t = sL t := ite_eq_left hlt
        rw [hs_eq]
        have hc_eq : (fun k ↦ chainFunc (chiS k) (phiS k) t) =
            (fun k ↦ chainFunc (chiL k) (phiL k) t) := by
          ext k
          exact chainFunc_splice_lt (hjL_pos k) (hjL_eq k) (hjR_lt k) (hjR_eq k)
            (phiL k) (phiR k) ⟨ht.1, hlt⟩
        rw [hc_eq]
        exact hconvL t ht
      · have hs_eq : s t = ystar := by simp [s]
        rw [hs_eq]
        have hc_eq : (fun k ↦ chainFunc (chiS k) (phiS k) t) = fun _ ↦ ystar := by
          ext k
          have hnS : (chiS k).n = (jL k).1 + ((chiR k).n - (jR k).1) :=
            splicePartition_n _ _ _ _ _ _ _ _
          let jS : Fin ((chiS k).n + 1) := ⟨(jL k).1, by omega⟩
          have hjS_pt : (chiS k).pts jS = t :=
            (splicePartition_pts_le _ _ _ _ _ _ _ _ jS le_rfl).trans (hjL_eq k)
          have hjS_val : phiS k jS = ystar :=
            (spliceChain_le _ _ jS le_rfl).trans (hphiL_j k)
          rw [← hjS_pt, chainFunc_pts, hjS_val]
        rw [hc_eq]
        exact tendsto_const_nhds
      · have hs_eq : s t = sR t := by
          simp [s, not_lt.mpr hgt.le, ne_of_gt hgt]
        rw [hs_eq]
        have hc_eq : (fun k ↦ chainFunc (chiS k) (phiS k) t) =
            (fun k ↦ chainFunc (chiR k) (phiR k) t) := by
          ext k
          exact chainFunc_splice_gt (hjL_pos k) (hjL_eq k) (hjR_lt k) (hjR_eq k)
            (phiL k) (phiR k) ((hphiL_j k).trans (hphiR_j k).symm) ⟨hgt, ht.2⟩
        rw [hc_eq]
        exact hconvR t ht
    have hs_met : IsMetricSelection F a b s :=
      tendsto_chainFunc_isMetricSelection hF
        (fun k ↦ isMetricChain_splice (hjL_pos k) (hjL_eq k) (hjR_lt k) (hjR_eq k)
          (hchainL k) (hchainR k) ((hphiL_j k).trans (hphiR_j k).symm))
        hmeshS hconvS
    have hs_val : s xstar = ystar := by simp [s]
    have hs_left : ContinuousWithinAt s (Iic xstar) xstar := by
      have heq : s =ᶠ[𝓝[Iic xstar] xstar] sL := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rcases eq_or_lt_of_le (mem_Iic.mp ht) with rfl | hlt
        · rw [hs_val, hsL_val]
        · exact ite_eq_left hlt
      exact (hsL_left.congr_of_eventuallyEq heq (hs_val.trans hsL_val.symm))
    have hs_right : ContinuousWithinAt s (Ici xstar) xstar := by
      have heq : s =ᶠ[𝓝[Ici xstar] xstar] sR := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
        · rw [hs_val, hsR_val]
        · simp [s, not_lt.mpr hgt.le, ne_of_gt hgt]
      exact (hsR_right.congr_of_eventuallyEq heq (hs_val.trans hsR_val.symm))
    have hs_cont : ContinuousAt s xstar := by
      rw [← continuousWithinAt_univ, ← Iic_union_Ici]
      exact hs_left.union hs_right
    exact ⟨s, hs_met, hs_val, hs_cont⟩
  · obtain ⟨s, _, _, _, hs_met, hs_val, -, hs_left, -, -, -, -, -⟩ :=
      exists_leftCont_metricSelection_with_partitions hF ⟨hx.1, hx.2.le⟩ hy.1
    exact ⟨s, hs_met, hs_val, hs_left⟩
  · obtain ⟨s, _, _, _, hs_met, hs_val, -, hs_right, -, -, -, -, -⟩ :=
      exists_rightCont_metricSelection_with_partitions hF ⟨hx.1.le, hx.2⟩ hy.1
    exact ⟨s, hs_met, hs_val, hs_right⟩

end OneSidedSelections

end Papers.arxiv_2304_12375
