module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Jacob, "Only long edges can erase
   the subcritical annulus-crossing phase of weight-dependent random connection models",
   arXiv:2311.04023, https://arxiv.org/abs/2311.04023. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04023.Thinning

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Long-Edge Scale Invariance and Classical Thinning Intensity Invariance

Formalizes Lemma 1 (independence of property $H(\lambda, c)$ from the scale parameter $c > 0$),
the independent vertex $p$-thinning coupling for classical WDRCMs yielding
$(\lambda / \lambda')^2 \, \mathbb{P}_{\lambda'}(L(r, c)) \le \mathbb{P}_\lambda(L(r, c))$ for
$0 < \lambda \le \lambda'$, and Lemma 2 (independence of $H(\lambda)$ from $\lambda > 0$ for
classical WDRCMs) from Section 3 of Emmanuel Jacob, *Only long edges can erase the subcritical
annulus-crossing phase of weight-dependent random connection models* (`arXiv:2311.04023`).

## Main declarations

- `Papers.arxiv_2311_04023.longEdgeEvent_anti_right`: monotonicity of $L(r, c)$ in $c$.
- `Papers.arxiv_2311_04023.hasLongEdgesAt_congr`: Lemma 1 ($H(\lambda, c) \leftrightarrow
  H(\lambda, c')$ for all $c, c' > 0$).
- `Papers.arxiv_2311_04023.hasLongEdgesAt_iff_hasLongEdges`: equivalence
  $H(\lambda, c) \leftrightarrow H(\lambda)$ for all $c > 0$.
- `Papers.arxiv_2311_04023.longEdgeProbReal_classical_thinning_le`: $p$-thinning inequality
  $(\lambda / \lambda')^2 \, \mathbb{P}_{\lambda'}(L(r, c)) \le \mathbb{P}_\lambda(L(r, c))$ for
  classical WDRCMs and $0 < \lambda \le \lambda'$.
- `Papers.arxiv_2311_04023.hasLongEdges_classical_congr`,
  `Papers.arxiv_2311_04023.ClassicalWDRCM.hasLongEdges_iff`: Lemma 2 (for classical WDRCMs,
  $H(\lambda) \leftrightarrow H(\lambda')$ for all $\lambda, \lambda' > 0$).

## Source correspondence

- `Existence_of_subcritical_phase_dichotomy_arxiv_V2.tex`
  (Section 3, `arXiv:2311.04023v2`):
  - Lemma 1 ($H(\lambda, c)$ does not depend on $c > 0$): `hasLongEdgesAt_congr`,
    `hasLongEdgesAt_iff_hasLongEdges`.
  - Thinning inequality $(\lambda / \lambda')^2 \, \mathbb{P}_{\lambda'}(L(r, 1)) \le
    \mathbb{P}_\lambda(L(r, 1))$: `longEdgeProbReal_classical_thinning_le`.
  - Lemma 2 (`lem:H_does_not_depend_on_lambda`): `hasLongEdges_classical_congr`,
    `ClassicalWDRCM.hasLongEdges_iff`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_04023

/-! ### 1. Lemma 1: Scale invariance of `HasLongEdgesAt` in `c > 0` -/

/-- Monotonicity of $L(r, c)$ in $c$: if $c' \le c$ and $0 \le r$, then
$L(r, c) \subseteq L(r, c')$. -/
theorem longEdgeEvent_anti_right {d : ℕ} (M : GeneralizedWDRCM d) {r : ℝ} (hr : 0 ≤ r)
    {c c' : ℝ} (hc : c' ≤ c) :
    longEdgeEvent M r c ⊆ longEdgeEvent M r c' := by
  intro ω hω
  rw [longEdgeEvent_def] at hω ⊢
  rcases hω with ⟨x, y, hadj, hxB, hdist⟩
  exact ⟨x, y, hadj, hxB, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc hr) hdist⟩

/-- Covering of scaled open balls by a fixed finite number of unit-scaled translates in
$\mathbb{R}^d$. -/
private lemma exists_finset_cover_scaled_ball (d : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)),
      ∀ r : ℝ, 0 < r →
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (α * r) ⊆ ⋃ u ∈ s, Metric.ball (r • u) r := by
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) α) :=
    isCompact_closedBall 0 α
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun u : EuclideanSpace ℝ (Fin d) ↦ Metric.ball u 1)
    (fun _ ↦ Metric.isOpen_ball)
    fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self zero_lt_one⟩
  refine ⟨s, fun r hr x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  let x₀ : EuclideanSpace ℝ (Fin d) := r⁻¹ • x
  have hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) α := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact le_of_lt <| by
      calc r⁻¹ * ‖x‖ < r⁻¹ * (α * r) := mul_lt_mul_of_pos_left hx (inv_pos.mpr hr)
        _ = α := by field_simp [hr.ne']
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hs hx₀)
  refine mem_iUnion₂.mpr ⟨u, hu, ?_⟩
  rw [Metric.mem_ball] at hxu ⊢
  rw [dist_eq_norm] at hxu ⊢
  have hdiff : x - r • u = r • (x₀ - u) := by
    simp only [x₀, smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg hr.le]
  calc r * ‖x₀ - u‖ < r * 1 := mul_lt_mul_of_pos_left hxu hr
    _ = r := mul_one r

/-- Covering upper bound for Lemma 1: for $0 < c, c'$, there exists a constant $N \in \mathbb{N}$
independent of $r > 0$ such that for all $r > 0$,
$\mathbb{P}_\lambda(L((c'/c) r, c)) \le N \, \mathbb{P}_\lambda(L(r, c'))$. -/
private lemma exists_nat_mul_longEdgeProbReal_ge {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    ∃ N : ℕ, ∀ r : ℝ, 0 < r →
      longEdgeProbReal M lam ((c' / c) * r) c ≤ (N : ℝ) * longEdgeProbReal M lam r c' := by
  obtain ⟨s, hcov⟩ := exists_finset_cover_scaled_ball d (div_pos hc' hc)
  refine ⟨s.card, fun r hr ↦ ?_⟩
  have hsub : longEdgeEvent M ((c' / c) * r) c ⊆
      ⋃ u ∈ s, shiftedLongEdgeEvent M (r • u) r c' := by
    intro ω hω
    rw [longEdgeEvent_def] at hω
    rcases hω with ⟨x, y, hadj, hxB, hdist⟩
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hcov r hr hxB)
    refine mem_iUnion₂.mpr ⟨u, hu, ?_⟩
    rw [shiftedLongEdgeEvent_def]
    refine ⟨x, y, hadj, hxu, ?_⟩
    rwa [show c' * r = c * ((c' / c) * r) by field_simp [hc.ne']]
  have hmeas_enn : wdrcmMeasure d lam (longEdgeEvent M ((c' / c) * r) c) ≤
      ∑ u ∈ s, wdrcmMeasure d lam (shiftedLongEdgeEvent M (r • u) r c') :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have hmeas_union : (wdrcmMeasure d lam).real (longEdgeEvent M ((c' / c) * r) c) ≤
      ∑ u ∈ s, (wdrcmMeasure d lam).real (shiftedLongEdgeEvent M (r • u) r c') := by
    have htr := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hmeas_enn
    rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at htr
  rw [longEdgeProbReal_def]
  calc (wdrcmMeasure d lam).real (longEdgeEvent M ((c' / c) * r) c)
      ≤ ∑ u ∈ s, (wdrcmMeasure d lam).real (shiftedLongEdgeEvent M (r • u) r c') := hmeas_union
    _ = ∑ _ ∈ s, longEdgeProbReal M lam r c' := Finset.sum_congr rfl fun u _ ↦ by
          rw [← shiftedLongEdgeProbReal_def, shiftedLongEdgeProbReal_eq]
    _ = (s.card : ℝ) * longEdgeProbReal M lam r c' := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-- **Lemma 1** (`arXiv:2311.04023v2`, Section 3): for every generalized WDRCM `M` and every
intensity $\lambda \ge 0$, the property $H(\lambda, c)$ does not depend on $c > 0$. -/
theorem hasLongEdgesAt_congr {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    HasLongEdgesAt M lam c ↔ HasLongEdgesAt M lam c' := by
  have hdir : ∀ {a b : ℝ}, 0 < a → 0 < b → HasLongEdgesAt M lam a → HasLongEdgesAt M lam b := by
    intro a b ha hb hHa
    rw [hasLongEdgesAt_iff] at hHa ⊢
    rcases le_or_gt b a with hba | hab
    · have hbu : atTop.IsBoundedUnder (· ≤ ·) (fun r : ℝ ↦ longEdgeProbReal M lam r b) :=
        Filter.isBoundedUnder_of ⟨1, fun r ↦ longEdgeProbReal_le_one M lam r b⟩
      have hbl : atTop.IsBoundedUnder (· ≥ ·) (fun r : ℝ ↦ longEdgeProbReal M lam r a) :=
        Filter.isBoundedUnder_of ⟨0, fun r ↦ longEdgeProbReal_nonneg M lam r a⟩
      have hev : ∀ᶠ r : ℝ in atTop,
          longEdgeProbReal M lam r a ≤ longEdgeProbReal M lam r b :=
        (eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦ by
          rw [longEdgeProbReal_def, longEdgeProbReal_def]
          exact measureReal_mono (longEdgeEvent_anti_right M hr hba)
      exact lt_of_lt_of_le hHa (limsup_le_limsup hev hbl.isCobounded_le hbu)
    · obtain ⟨N, hN⟩ := exists_nat_mul_longEdgeProbReal_ge M lam ha hb
      by_contra hHb
      have ht_b : Tendsto (fun r : ℝ ↦ longEdgeProbReal M lam r b) atTop (nhds 0) :=
        (tendsto_zero_iff_not_pos_limsup_unit
          (fun r ↦ longEdgeProbReal_nonneg M lam r b)
          (fun r ↦ longEdgeProbReal_le_one M lam r b)).mpr hHb
      have ht_arg : Tendsto (fun R : ℝ ↦ (a / b) * R) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (div_pos ha hb) tendsto_id
      have ht_rhs : Tendsto (fun R : ℝ ↦ (N : ℝ) * longEdgeProbReal M lam ((a / b) * R) b)
          atTop (nhds 0) := by
        simpa only [Function.comp_apply, mul_zero] using tendsto_const_nhds.mul (ht_b.comp ht_arg)
      have ht_a : Tendsto (fun R : ℝ ↦ longEdgeProbReal M lam R a) atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_rhs
          (Eventually.of_forall fun R ↦ longEdgeProbReal_nonneg M lam R a) ?_
        refine (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_
        have hstep := hN ((a / b) * R) (mul_pos (div_pos ha hb) hR)
        rwa [show (b / a) * ((a / b) * R) = R by field_simp [ha.ne', hb.ne']] at hstep
      exact (tendsto_zero_iff_not_pos_limsup_unit
        (fun r ↦ longEdgeProbReal_nonneg M lam r a)
        (fun r ↦ longEdgeProbReal_le_one M lam r a)).mp ht_a hHa
  exact ⟨hdir hc hc', hdir hc' hc⟩

/-- Equivalence $H(\lambda, c) \leftrightarrow H(\lambda)$ for every $c > 0$. -/
theorem hasLongEdgesAt_iff_hasLongEdges {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0)
    {c : ℝ} (hc : 0 < c) :
    HasLongEdgesAt M lam c ↔ HasLongEdges M lam := by
  rw [hasLongEdges_iff]
  exact hasLongEdgesAt_congr M lam hc zero_lt_one

/-! ### 2. Thinning inequality and Lemma 2 for classical WDRCMs -/

/-- Lifting `pairGraph` into `EdgeUniforms` via `indexOfPt` yields an exact slice identity on
`edgeUniformMeasure` for `longEdgeEvent`. -/
private lemma edgeUniformMeasure_preimage_longEdge_eq_infinitePi {d : ℕ} (M : GeneralizedWDRCM d)
    (r c : ℝ) (ξ : MarkedConfig d) :
    let Q : (η : MarkedConfig d) → SimpleGraph η.pts → Prop :=
      fun η G ↦ ∃ a b : η.pts, G.Adj a b ∧ a.1.1 ∈ Metric.ball 0 r ∧ c * r < dist b.1.1 a.1.1
    MeasurableSet {W : Sym2 ξ.pts → ℝ | Q ξ (pairGraph M ξ W)} ∧
      edgeUniformMeasure (Prod.mk ξ ⁻¹' longEdgeEvent M r c) =
        Measure.infinitePi (fun _ : Sym2 ξ.pts ↦ (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))
          {W : Sym2 ξ.pts → ℝ | Q ξ (pairGraph M ξ W)} := by
  classical
  dsimp only
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  let Q : (η : MarkedConfig d) → SimpleGraph η.pts → Prop :=
    fun η G ↦ ∃ a b : η.pts, G.Adj a b ∧ a.1.1 ∈ Metric.ball 0 r ∧ c * r < dist b.1.1 a.1.1
  let f : ξ.pts → ℕ × ℕ := fun a ↦ indexOfPt ξ a.1
  have hf_inj : Injective f := fun a b h ↦ Subtype.ext (injOn_indexOfPt ξ a.2 b.2 h)
  let φ : EdgeUniforms → Sym2 ξ.pts → ℝ := fun U e ↦ U (e.map f)
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (e.map f)
  let liftW : (Sym2 ξ.pts → ℝ) → EdgeUniforms := fun W e ↦
    if h : ∃ a b : ξ.pts, e = s(f a, f b) then W s(h.choose, h.choose_spec.choose) else 0
  have hliftW_meas : Measurable liftW := by
    refine measurable_pi_iff.mpr fun e ↦ ?_
    dsimp only [liftW]
    split_ifs with h
    · exact measurable_pi_apply _
    · exact measurable_const
  let S_W : Set (Sym2 ξ.pts → ℝ) := {W | Q ξ (pairGraph M ξ W)}
  have hE_eq : ∀ ω : WDRCMSample d,
      ω ∈ longEdgeEvent M r c ↔ Q ω.1 (connectionGraph M ω) := fun _ ↦ by
    simp only [longEdgeEvent_def, mem_ofPred_eq, Q]
  have hSW_eq : S_W = liftW ⁻¹' (Prod.mk ξ ⁻¹' longEdgeEvent M r c) := by
    ext W
    simp only [S_W, mem_ofPred_eq, mem_preimage, hE_eq]
    have hg_eq : connectionGraph M (ξ, liftW W) = pairGraph M ξ W := by
      ext a b
      rw [connectionGraph_adj_iff, pairGraph_adj_iff]
      refine and_congr_right fun _ ↦ ?_
      dsimp only [liftW]
      have hex : ∃ a' b' : ξ.pts, s(indexOfPt ξ a.1, indexOfPt ξ b.1) = s(f a', f b') :=
        ⟨a, b, rfl⟩
      split_ifs with h
      · have hsym := h.choose_spec.choose_spec
        have hpair : s(h.choose, h.choose_spec.choose) = s(a, b) :=
          Sym2.map.injective hf_inj (by simpa only [Sym2.map_mk] using hsym.symm)
        rw [hpair]
      · exact absurd hex h
    rw [hg_eq]
  have hSW_meas : MeasurableSet S_W := by
    rw [hSW_eq]
    exact hliftW_meas ((measurable_const.prodMk measurable_id) (measurableSet_longEdgeEvent M r c))
  have hpre : Prod.mk ξ ⁻¹' longEdgeEvent M r c = φ ⁻¹' S_W := by
    ext U
    simp only [mem_preimage, S_W, mem_ofPred_eq, hE_eq]
    have hg_eq : connectionGraph M (ξ, U) = pairGraph M ξ (φ U) := by
      ext a b
      rw [connectionGraph_adj_iff, pairGraph_adj_iff]
      rfl
    rw [hg_eq]
  refine ⟨hSW_meas, ?_⟩
  rw [hpre, ← Measure.map_apply hφ_meas hSW_meas, edgeUniformMeasure_def]
  change (Measure.infinitePi (fun _ : Sym2 (ℕ × ℕ) ↦ μ₀)).map φ S_W =
    (Measure.infinitePi (fun _ : Sym2 ξ.pts ↦ μ₀)) S_W
  rw [Measure.map_infinitePi_infinitePi_of_inj (Sym2.map.injective hf_inj)]

/-- Classical WDRCM $p$-thinning inequality (Section 3 of `arXiv:2311.04023v2`):
for $0 < \lambda \le \lambda'$ and any $r, c \in \mathbb{R}$,
$$\left(\frac{\lambda}{\lambda'}\right)^2 \mathbb{P}_{\lambda'}(L(r, c)) \le
  \mathbb{P}_\lambda(L(r, c)).$$ -/
theorem longEdgeProbReal_classical_thinning_le {d : ℕ} (C : ClassicalWDRCM d)
    {lam lam' : ℝ≥0} (hlam : 0 < lam) (hle : lam ≤ lam') (r c : ℝ) :
    ((lam : ℝ) / (lam' : ℝ)) ^ 2 * longEdgeProbReal C.toGeneralizedWDRCM lam' r c ≤
      longEdgeProbReal C.toGeneralizedWDRCM lam r c := by
  classical
  let M := C.toGeneralizedWDRCM
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [div_self (NNReal.coe_ne_zero.mpr hlam.ne'), one_pow, one_mul]
  let p : ℝ := (lam : ℝ) / (lam' : ℝ)
  have hp0 : 0 < p := div_pos hlam (hlam.trans hlt)
  have hp1 : p < 1 :=
    (div_lt_one (show (0 : ℝ) < lam' from hlam.trans hlt)).mpr (by exact_mod_cast hlt)
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  let P_T : Measure ((ℕ × ℕ) → ℝ) := Measure.infinitePi (fun _ : ℕ × ℕ ↦ μ₀)
  let P_ξ' : Measure (MarkedConfig d) := poissonConfigMeasure lam' (markedLebesgueMeasure d)
  let P_ξ : Measure (MarkedConfig d) := poissonConfigMeasure lam (markedLebesgueMeasure d)
  let L := longEdgeEvent M r c
  have hL : MeasurableSet L := measurableSet_longEdgeEvent M r c
  let Q : (η : MarkedConfig d) → SimpleGraph η.pts → Prop :=
    fun η G ↦ ∃ a b : η.pts, G.Adj a b ∧ a.1.1 ∈ Metric.ball 0 r ∧ c * r < dist b.1.1 a.1.1
  have hslice_bound (ξ' : MarkedConfig d) :
      edgeUniformMeasure (Prod.mk ξ' ⁻¹' L) * (ENNReal.ofReal p) ^ 2 ≤
        ∫⁻ T : (ℕ × ℕ) → ℝ, edgeUniformMeasure (Prod.mk (thinConfig p ξ' T) ⁻¹' L) ∂P_T := by
    let P_W : Measure (Sym2 ξ'.pts → ℝ) := Measure.infinitePi (fun _ : Sym2 ξ'.pts ↦ μ₀)
    obtain ⟨_, hprob'⟩ := edgeUniformMeasure_preimage_longEdge_eq_infinitePi M r c ξ'
    change _ * (ENNReal.ofReal p) ^ 2 ≤ _
    rw [hprob']
    let pairEvent (idx₁ idx₂ : ℕ × ℕ) : Set (Sym2 ξ'.pts → ℝ) :=
      {W' | ∃ (x y : ξ'.pts), indexOfPt ξ' x.1 = idx₁ ∧ indexOfPt ξ' y.1 = idx₂ ∧
        (pairGraph M ξ' W').Adj x y ∧ x.1.1 ∈ Metric.ball 0 r ∧ c * r < dist y.1.1 x.1.1}
    have hm_pair (idx₁ idx₂ : ℕ × ℕ) : MeasurableSet (pairEvent idx₁ idx₂) := by
      cases hx : ptOfShellRank d idx₁ ξ' with
      | none =>
        have hemp : pairEvent idx₁ idx₂ = ∅ := by
          ext W'; simp only [pairEvent, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨x, _, hxi, _⟩
          exact absurd (ptOfShellRank_indexOfPt x.2) (by rw [hxi, hx]; simp)
        rw [hemp]; exact MeasurableSet.empty
      | some x =>
        cases hy : ptOfShellRank d idx₂ ξ' with
        | none =>
          have hemp : pairEvent idx₁ idx₂ = ∅ := by
            ext W'; simp only [pairEvent, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            rintro ⟨_, y, _, hyi, _⟩
            exact absurd (ptOfShellRank_indexOfPt y.2) (by rw [hyi, hy]; simp)
          rw [hemp]; exact MeasurableSet.empty
        | some y =>
          obtain ⟨hxξ, hxi⟩ := ptOfShellRank_eq_some_iff.mp hx
          obtain ⟨hyξ, hyi⟩ := ptOfShellRank_eq_some_iff.mp hy
          by_cases hcond : x ≠ y ∧ x.1 ∈ Metric.ball 0 r ∧ c * r < dist y.1 x.1
          · have heq : pairEvent idx₁ idx₂ =
                {W' : Sym2 ξ'.pts → ℝ |
                  W' s(⟨x, hxξ⟩, ⟨y, hyξ⟩) < C.phi x.2 y.2 (dist x.1 y.1)} := by
              ext W'
              simp only [pairEvent, mem_ofPred_eq]
              constructor
              · rintro ⟨a, b, hai, hbi, hadj, _, _⟩
                have hax : a = ⟨x, hxξ⟩ :=
                  Subtype.ext (injOn_indexOfPt ξ' a.2 hxξ (hai.trans hxi.symm))
                have hby : b = ⟨y, hyξ⟩ :=
                  Subtype.ext (injOn_indexOfPt ξ' b.2 hyξ (hbi.trans hyi.symm))
                subst hax; subst hby
                rw [pairGraph_adj_iff] at hadj
                have h2 := hadj.2
                dsimp only [M] at h2
                rwa [ClassicalWDRCM.toGeneralizedWDRCM_p] at h2
              · intro hltW
                refine ⟨⟨x, hxξ⟩, ⟨y, hyξ⟩, hxi, hyi, ?_, hcond.2.1, hcond.2.2⟩
                rw [pairGraph_adj_iff]
                refine ⟨fun h ↦ hcond.1 (congrArg Subtype.val h), ?_⟩
                dsimp only [M]
                rwa [ClassicalWDRCM.toGeneralizedWDRCM_p]
            rw [heq]
            exact measurableSet_lt (measurable_pi_apply _) measurable_const
          · have hemp : pairEvent idx₁ idx₂ = ∅ := by
              ext W'; simp only [pairEvent, mem_ofPred_eq, mem_empty_iff_false, iff_false]
              rintro ⟨a, b, hai, hbi, hadj, haB, hdist⟩
              have hax : a = ⟨x, hxξ⟩ :=
                Subtype.ext (injOn_indexOfPt ξ' a.2 hxξ (hai.trans hxi.symm))
              have hby : b = ⟨y, hyξ⟩ :=
                Subtype.ext (injOn_indexOfPt ξ' b.2 hyξ (hbi.trans hyi.symm))
              subst hax; subst hby
              exact hcond ⟨fun h ↦ hadj.ne (Subtype.ext h), haB, hdist⟩
            rw [hemp]; exact MeasurableSet.empty
    let decodePair : ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun k ↦
      (Nat.unpair (Nat.unpair k).1, Nat.unpair (Nat.unpair k).2)
    let encodePair : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun q ↦
      Nat.pair (Nat.pair q.1.1 q.1.2) (Nat.pair q.2.1 q.2.2)
    have hdec_enc (q : (ℕ × ℕ) × (ℕ × ℕ)) : decodePair (encodePair q) = q := by
      simp [decodePair, encodePair]
    let A : ℕ → Set (Sym2 ξ'.pts → ℝ) := fun k ↦
      pairEvent (decodePair k).1 (decodePair k).2
    have hmA (k : ℕ) : MeasurableSet (A k) := hm_pair _ _
    let D : ℕ → Set (Sym2 ξ'.pts → ℝ) := disjointed A
    have hmD (k : ℕ) : MeasurableSet (D k) := MeasurableSet.disjointed hmA k
    have hD_disj : Pairwise (Disjoint on D) := disjoint_disjointed A
    have hD_union : ⋃ k : ℕ, D k = {W' : Sym2 ξ'.pts → ℝ | Q ξ' (pairGraph M ξ' W')} := by
      rw [iUnion_disjointed]
      ext W'
      simp only [mem_iUnion, mem_ofPred_eq, Q, A, pairEvent]
      constructor
      · rintro ⟨k, a, b, _, _, hadj, haB, hdist⟩
        exact ⟨a, b, hadj, haB, hdist⟩
      · rintro ⟨a, b, hadj, haB, hdist⟩
        refine ⟨encodePair (indexOfPt ξ' a.1, indexOfPt ξ' b.1), a, b, ?_, ?_, hadj, haB, hdist⟩
        · rw [hdec_enc]
        · rw [hdec_enc]
    let T_event (k : ℕ) : Set ((ℕ × ℕ) → ℝ) :=
      {T | T (decodePair k).1 < p ∧ T (decodePair k).2 < p}
    have hT_meas (k : ℕ) : MeasurableSet (T_event k) :=
      (measurableSet_lt (measurable_pi_apply _) measurable_const).inter
        (measurableSet_lt (measurable_pi_apply _) measurable_const)
    have hT_prob (k : ℕ) (hne : (D k).Nonempty) :
        P_T (T_event k) = (ENNReal.ofReal p) ^ 2 := by
      obtain ⟨W', hW'⟩ := hne
      have hW'A : W' ∈ A k := disjointed_subset A k hW'
      rcases hW'A with ⟨a, b, hai, hbi, hadj, _, _⟩
      have hq_ne : (decodePair k).1 ≠ (decodePair k).2 := by
        rw [← hai, ← hbi]
        exact fun h ↦ hadj.ne (Subtype.ext (injOn_indexOfPt ξ' a.2 b.2 h))
      have hind := (iIndepFun_infinitePi (P := fun _ ↦ μ₀) (X := fun _ t ↦ t)
        (fun _ ↦ measurable_id)).indepFun hq_ne
      have hm1 : MeasurableSet (Iio p) := measurableSet_Iio
      have hm_pre := hind.measure_inter_preimage_eq_mul (Iio p) (Iio p) hm1 hm1
      have hIio : (fun T : (ℕ × ℕ) → ℝ ↦ T (decodePair k).1) ⁻¹' Iio p ∩
          (fun T : (ℕ × ℕ) → ℝ ↦ T (decodePair k).2) ⁻¹' Iio p = T_event k := rfl
      have hmp1 : (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ₀)
          ((fun ω : (ℕ × ℕ) → ℝ ↦ ω (decodePair k).1) ⁻¹' Iio p) = μ₀ (Iio p) :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ μ₀)
          (decodePair k).1).measure_preimage hm1.nullMeasurableSet
      have hmp2 : (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ₀)
          ((fun ω : (ℕ × ℕ) → ℝ ↦ ω (decodePair k).2) ⁻¹' Iio p) = μ₀ (Iio p) :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ μ₀)
          (decodePair k).2).measure_preimage hm1.nullMeasurableSet
      have hμIio : μ₀ (Iio p) = ENNReal.ofReal p := by
        rw [Measure.restrict_apply measurableSet_Iio, show Iio p ∩ Ioo 0 1 = Ioo 0 p by
          ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioo]; constructor
          · rintro ⟨htp, ht0, _⟩; exact ⟨ht0, htp⟩
          · rintro ⟨ht0, htp⟩; exact ⟨htp, ht0, htp.trans hp1⟩,
          Real.volume_Ioo, sub_zero]
      rw [← hIio, hm_pre, hmp1, hmp2, hμIio, sq]
    have hstep (T : (ℕ × ℕ) → ℝ) :
        ∑' k : ℕ, P_W (D k) * (T_event k).indicator (1 : ((ℕ × ℕ) → ℝ) → ℝ≥0∞) T ≤
          edgeUniformMeasure (Prod.mk (thinConfig p ξ' T) ⁻¹' L) := by
      let η := thinConfig p ξ' T
      obtain ⟨hmSη, hprobη⟩ := edgeUniformMeasure_preimage_longEdge_eq_infinitePi M r c η
      change _ ≤ edgeUniformMeasure (Prod.mk η ⁻¹' longEdgeEvent M r c)
      rw [hprobη]
      have hsub : η.pts ⊆ ξ'.pts := fun z hz ↦ by
        dsimp only [η] at hz
        rw [pts_thinConfig] at hz
        exact hz.1
      let incl : η.pts ↪ ξ'.pts :=
        ⟨fun x ↦ ⟨x.1, hsub x.2⟩,
          fun a b h ↦ Subtype.ext (congrArg (Subtype.val : ξ'.pts → MarkedPoint d) h)⟩
      let res : (Sym2 ξ'.pts → ℝ) → (Sym2 η.pts → ℝ) := fun W e ↦ W (e.map incl)
      have hres_meas : Measurable res := measurable_pi_iff.mpr fun e ↦ measurable_pi_apply _
      have hmap_res : P_W.map res = Measure.infinitePi (fun _ : Sym2 η.pts ↦ μ₀) :=
        Measure.map_infinitePi_infinitePi_of_inj (Sym2.map.injective incl.injective)
      rw [← hmap_res, Measure.map_apply hres_meas hmSη]
      let Sη_pre : Set (Sym2 ξ'.pts → ℝ) := res ⁻¹' {W | Q η (pairGraph M η W)}
      have hmSη_pre : MeasurableSet Sη_pre := hres_meas hmSη
      rw [← lintegral_indicator_one hmSη_pre]
      have hpt : ∀ W' : Sym2 ξ'.pts → ℝ,
          ∑' k : ℕ, (D k).indicator (1 : (Sym2 ξ'.pts → ℝ) → ℝ≥0∞) W' *
              (T_event k).indicator (1 : ((ℕ × ℕ) → ℝ) → ℝ≥0∞) T ≤
            Sη_pre.indicator (1 : (Sym2 ξ'.pts → ℝ) → ℝ≥0∞) W' := by
        intro W'
        by_cases hex : ∃ k : ℕ, W' ∈ D k
        · obtain ⟨k, hk⟩ := hex
          have hts : (∑' j : ℕ, (D j).indicator (1 : (Sym2 ξ'.pts → ℝ) → ℝ≥0∞) W' *
              (T_event j).indicator (1 : ((ℕ × ℕ) → ℝ) → ℝ≥0∞) T) =
              (T_event k).indicator (1 : ((ℕ × ℕ) → ℝ) → ℝ≥0∞) T := by
            rw [tsum_eq_single k fun j hjk ↦ ?_]
            · simp [hk]
            · have hnot : W' ∉ D j := fun hj ↦ (hD_disj hjk).le_bot ⟨hj, hk⟩
              simp [hnot]
          rw [hts]
          by_cases hT : T ∈ T_event k
          · have hW'A : W' ∈ A k := disjointed_subset A k hk
            have hSη : W' ∈ Sη_pre := by
              rcases hW'A with ⟨a, b, hai, hbi, hadj, haB, hdist⟩
              have haη : a.1 ∈ η.pts := by
                dsimp only [η]
                rw [pts_thinConfig]
                exact ⟨a.2, hai ▸ hT.1⟩
              have hbη : b.1 ∈ η.pts := by
                dsimp only [η]
                rw [pts_thinConfig]
                exact ⟨b.2, hbi ▸ hT.2⟩
              refine ⟨⟨a.1, haη⟩, ⟨b.1, hbη⟩, ?_, haB, hdist⟩
              rw [pairGraph_adj_iff] at hadj ⊢
              refine ⟨fun h ↦ hadj.1
                (Subtype.ext (congrArg (Subtype.val : η.pts → MarkedPoint d) h)), ?_⟩
              have h2 := hadj.2
              dsimp only [res, M] at h2 ⊢
              rw [ClassicalWDRCM.toGeneralizedWDRCM_p] at h2 ⊢
              exact h2
            simp [hT, hSη]
          · simp [hT]
        · have h0 : (∑' j : ℕ, (D j).indicator (1 : (Sym2 ξ'.pts → ℝ) → ℝ≥0∞) W' *
              (T_event j).indicator (1 : ((ℕ × ℕ) → ℝ) → ℝ≥0∞) T) = 0 := by
            refine tsum_eq_zero_iff.mpr fun j ↦ ?_
            have hnot : W' ∉ D j := fun hj ↦ hex ⟨j, hj⟩
            simp [hnot]
          rw [h0]
          exact bot_le
      calc ∑' k : ℕ, P_W (D k) * (T_event k).indicator (1 : ((ℕ × ℕ) → ℝ) → ℝ≥0∞) T
          = ∑' k : ℕ, ∫⁻ W', (D k).indicator (1 : (Sym2 ξ'.pts → ℝ) → ℝ≥0∞) W' *
              (T_event k).indicator (1 : ((ℕ × ℕ) → ℝ) → ℝ≥0∞) T ∂P_W :=
              tsum_congr fun k ↦ by
                rw [lintegral_mul_const _ (measurable_one.indicator (hmD k)),
                  lintegral_indicator_one (hmD k)]
        _ = ∫⁻ W', ∑' k : ℕ, (D k).indicator (1 : (Sym2 ξ'.pts → ℝ) → ℝ≥0∞) W' *
              (T_event k).indicator (1 : ((ℕ × ℕ) → ℝ) → ℝ≥0∞) T ∂P_W :=
              (lintegral_tsum fun k ↦ ((measurable_one.indicator (hmD k)).mul
                measurable_const).aemeasurable).symm
        _ ≤ ∫⁻ W', Sη_pre.indicator (1 : (Sym2 ξ'.pts → ℝ) → ℝ≥0∞) W' ∂P_W :=
              lintegral_mono hpt
    calc P_W {W' | Q ξ' (pairGraph M ξ' W')} * (ENNReal.ofReal p) ^ 2
        = P_W (⋃ k : ℕ, D k) * (ENNReal.ofReal p) ^ 2 := by rw [hD_union]
      _ = (∑' k : ℕ, P_W (D k)) * (ENNReal.ofReal p) ^ 2 := by rw [measure_iUnion hD_disj hmD]
      _ = ∑' k : ℕ, P_W (D k) * (ENNReal.ofReal p) ^ 2 := ENNReal.tsum_mul_right.symm
      _ = ∑' k : ℕ, P_W (D k) * P_T (T_event k) := by
            refine tsum_congr fun k ↦ ?_
            by_cases hne : (D k).Nonempty
            · rw [hT_prob k hne]
            · have hemp : D k = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
              rw [hemp, measure_empty, zero_mul, zero_mul]
      _ = ∑' k : ℕ, ∫⁻ T, P_W (D k) * (T_event k).indicator (1 : ((ℕ × ℕ) → ℝ) → ℝ≥0∞) T ∂P_T :=
            tsum_congr fun k ↦ by
              rw [lintegral_const_mul _ (measurable_one.indicator (hT_meas k)),
                lintegral_indicator_one (hT_meas k)]
      _ = ∫⁻ T, ∑' k : ℕ, P_W (D k) * (T_event k).indicator (1 : ((ℕ × ℕ) → ℝ) → ℝ≥0∞) T ∂P_T :=
            (lintegral_tsum fun k ↦ (measurable_const.mul
              (measurable_one.indicator (hT_meas k))).aemeasurable).symm
      _ ≤ ∫⁻ T, edgeUniformMeasure (Prod.mk (thinConfig p ξ' T) ⁻¹' L) ∂P_T :=
            lintegral_mono hstep
  have hm_slice : Measurable fun η : MarkedConfig d ↦ edgeUniformMeasure (Prod.mk η ⁻¹' L) := by
    have heq : (fun η : MarkedConfig d ↦ edgeUniformMeasure (Prod.mk η ⁻¹' L)) =
        fun η ↦ ∫⁻ U : EdgeUniforms, L.indicator (1 : WDRCMSample d → ℝ≥0∞) (η, U)
          ∂edgeUniformMeasure := by
      ext η
      have hms : MeasurableSet (Prod.mk η ⁻¹' L) := (measurable_const.prodMk measurable_id) hL
      rw [← lintegral_indicator_one hms]
      rfl
    rw [heq]
    exact (measurable_one.indicator hL).lintegral_prod_right'
  have hm_comp : Measurable fun q : MarkedConfig d × ((ℕ × ℕ) → ℝ) ↦
      edgeUniformMeasure (Prod.mk (thinConfig p q.1 q.2) ⁻¹' L) :=
    hm_slice.comp (measurable_thinConfig p)
  have hmeas_ineq : wdrcmMeasure d lam' L * (ENNReal.ofReal p) ^ 2 ≤ wdrcmMeasure d lam L := by
    calc wdrcmMeasure d lam' L * (ENNReal.ofReal p) ^ 2
        = (∫⁻ ξ', edgeUniformMeasure (Prod.mk ξ' ⁻¹' L) ∂P_ξ') * (ENNReal.ofReal p) ^ 2 := by
            rw [wdrcmMeasure_def, Measure.prod_apply hL]
      _ = ∫⁻ ξ', edgeUniformMeasure (Prod.mk ξ' ⁻¹' L) * (ENNReal.ofReal p) ^ 2 ∂P_ξ' :=
            (lintegral_mul_const _ hm_slice).symm
      _ ≤ ∫⁻ ξ', ∫⁻ T, edgeUniformMeasure (Prod.mk (thinConfig p ξ' T) ⁻¹' L) ∂P_T ∂P_ξ' :=
            lintegral_mono hslice_bound
      _ = ∫⁻ q : MarkedConfig d × ((ℕ × ℕ) → ℝ),
            edgeUniformMeasure (Prod.mk (thinConfig p q.1 q.2) ⁻¹' L) ∂(P_ξ'.prod P_T) :=
            (lintegral_prod _ hm_comp.aemeasurable).symm
      _ = ∫⁻ η, edgeUniformMeasure (Prod.mk η ⁻¹' L) ∂((P_ξ'.prod P_T).map
            (fun q ↦ thinConfig p q.1 q.2)) :=
            (lintegral_map hm_slice (measurable_thinConfig p)).symm
      _ = ∫⁻ η, edgeUniformMeasure (Prod.mk η ⁻¹' L) ∂P_ξ := by
            rw [map_thinConfig_poissonConfigMeasure hlam hlt]
      _ = wdrcmMeasure d lam L := by rw [wdrcmMeasure_def, Measure.prod_apply hL]
  have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hmeas_ineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hp0.le] at htoReal
  rw [longEdgeProbReal_def, longEdgeProbReal_def, Measure.real, Measure.real]
  linarith

/-- **Lemma 2** (`lem:H_does_not_depend_on_lambda` of `arXiv:2311.04023v2`):
for a classical WDRCM `C`, the property $H(\lambda)$ does not depend on $\lambda > 0$. -/
theorem hasLongEdges_classical_congr {d : ℕ} (C : ClassicalWDRCM d)
    {lam lam' : ℝ≥0} (hlam : 0 < lam) (hlam' : 0 < lam') :
    HasLongEdges C.toGeneralizedWDRCM lam ↔ HasLongEdges C.toGeneralizedWDRCM lam' := by
  let M := C.toGeneralizedWDRCM
  have hmono_order : ∀ {a b : ℝ≥0}, 0 < a → a ≤ b →
      (HasLongEdges M a ↔ HasLongEdges M b) := by
    intro a b ha hab
    rw [hasLongEdges_iff, hasLongEdgesAt_iff, hasLongEdges_iff, hasLongEdgesAt_iff]
    constructor
    · intro hHa
      have hbu : atTop.IsBoundedUnder (· ≤ ·) (fun r : ℝ ↦ longEdgeProbReal M b r 1) :=
        Filter.isBoundedUnder_of ⟨1, fun r ↦ longEdgeProbReal_le_one M b r 1⟩
      have hbl : atTop.IsBoundedUnder (· ≥ ·) (fun r : ℝ ↦ longEdgeProbReal M a r 1) :=
        Filter.isBoundedUnder_of ⟨0, fun r ↦ longEdgeProbReal_nonneg M a r 1⟩
      have hev : ∀ᶠ r : ℝ in atTop, longEdgeProbReal M a r 1 ≤ longEdgeProbReal M b r 1 :=
        Eventually.of_forall fun r ↦ longEdgeProbReal_mono M C.isMonotone hab r 1
      exact lt_of_lt_of_le hHa (limsup_le_limsup hev hbl.isCobounded_le hbu)
    · intro hHb
      by_contra hHa
      have ht_a : Tendsto (fun r : ℝ ↦ longEdgeProbReal M a r 1) atTop (nhds 0) :=
        (tendsto_zero_iff_not_pos_limsup_unit
          (fun r ↦ longEdgeProbReal_nonneg M a r 1)
          (fun r ↦ longEdgeProbReal_le_one M a r 1)).mpr hHa
      have hb_pos : 0 < b := ha.trans_le hab
      have hratio : 0 < ((a : ℝ) / (b : ℝ)) ^ 2 := sq_pos_of_pos (div_pos ha hb_pos)
      have ht_div : Tendsto (fun r : ℝ ↦ (((a : ℝ) / (b : ℝ)) ^ 2)⁻¹ *
          longEdgeProbReal M a r 1) atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul ht_a
      have ht_b : Tendsto (fun r : ℝ ↦ longEdgeProbReal M b r 1) atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_div
          (fun r ↦ longEdgeProbReal_nonneg M b r 1) fun r ↦ ?_
        have hthin := longEdgeProbReal_classical_thinning_le C ha hab r 1
        exact (le_inv_mul_iff₀ hratio).mpr hthin
      exact (tendsto_zero_iff_not_pos_limsup_unit
        (fun r ↦ longEdgeProbReal_nonneg M b r 1)
        (fun r ↦ longEdgeProbReal_le_one M b r 1)).mp ht_b hHb
  rcases le_total lam lam' with h | h
  · exact hmono_order hlam h
  · exact (hmono_order hlam' h).symm

/-- Classical WDRCM characterization of $H(\lambda)$ independence in $\lambda > 0$. -/
theorem ClassicalWDRCM.hasLongEdges_iff {d : ℕ} (C : ClassicalWDRCM d)
    {lam lam' : ℝ≥0} (hlam : 0 < lam) (hlam' : 0 < lam') :
    HasLongEdges C.toGeneralizedWDRCM lam ↔ HasLongEdges C.toGeneralizedWDRCM lam' :=
  hasLongEdges_classical_congr C hlam hlam'

end Papers.arxiv_2311_04023
