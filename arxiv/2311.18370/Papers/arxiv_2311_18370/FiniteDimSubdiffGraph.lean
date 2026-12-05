module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Sang Kim, Pham Tien Son, Nguyen Minh
   Tung, Nguyen Van Tuyen, "Coderivatives at infinity of set-valued mappings", arXiv:2311.18370,
   https://arxiv.org/abs/2311.18370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18370.Defs
public import Papers.arxiv_2311_18370.FiniteDimNormalAndSec2

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff

/-!
# Finite-Dimensional Subdifferential Graph and Lipschitz Characterization

Finite-dimensional subdifferential-coderivative graph identity and limiting-subdifferential
Lipschitz characterization used in Sections 3–5 of Kim, Pham, Tung, and Tuyen (`arXiv:2311.18370`).

## Main declarations

- `Papers.arxiv_2311_18370.exists_subdiff_mvt_mem_closedConvex`
- `Papers.arxiv_2311_18370.finiteDim_subdiff_iff_coderivative_graph`
- `Papers.arxiv_2311_18370.finiteDim_subdiff_iff_coderivative_graph_smul`
- `Papers.arxiv_2311_18370.finiteDim_lipschitzOn_iff_subdiff_bound`

## Source correspondence

Anchored to cited finite-dimensional calculus prerequisites in
`main.tex`:
- Section 3.3 (`line 762`, citing Mordukhovich 2018, Theorem 1.23):
  `finiteDim_subdiff_iff_coderivative_graph`, `finiteDim_subdiff_iff_coderivative_graph_smul`.
- Section 4 (`line 1123`, citing Mordukhovich 2018, Theorem 1.22):
  `finiteDim_lipschitzOn_iff_subdiff_bound`.
-/

public section

namespace Papers.arxiv_2311_18370

open Filter Set Metric
open scoped Topology Pointwise InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private lemma norm_le_of_shift_le {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {u₀ : E} (hu : Tendsto u atTop (𝓝 u₀)) (N : ℕ) {c : ℝ}
    (h : ∀ m : ℕ, ‖u (m + N)‖ ≤ c) : ‖u₀‖ ≤ c :=
  le_of_tendsto ((continuous_norm.tendsto u₀).comp (hu.comp (tendsto_add_atTop_nat N)))
    (.of_forall h)

private lemma norm_smul_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} (hw : w ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖t • (‖w‖⁻¹ • w)‖ = t := by
  rw [norm_smul, Real.norm_of_nonneg ht, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hw), mul_one]

private lemma inner_smul_inv_norm_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : E} (hw : w ≠ 0) (t : ℝ) :
    ⟪w, t • (‖w‖⁻¹ • w)⟫_ℝ = t * ‖w‖ := by
  rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.2 hw]

omit [InnerProductSpace ℝ H] in
private lemma norm_withLp2_zero_fst (b : ℝ) :
    ‖WithLp.toLp 2 ((0 : H), b)‖ = |b| := by
  have hsq : ‖WithLp.toLp 2 ((0 : H), b)‖ ^ 2 = |b| ^ 2 := by simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : H), b)), abs_nonneg b]

omit [InnerProductSpace ℝ H] in
private lemma norm_withLp2_le_add (a : H) (b : ℝ) :
    ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + |b| := by
  have heq : WithLp.toLp 2 (a, b) =
      WithLp.toLp 2 (a, (0 : ℝ)) + WithLp.toLp 2 ((0 : H), b) :=
    WithLp.ofLp_injective (p := 2) (Prod.ext (add_zero a).symm (zero_add b).symm)
  have ha : ‖WithLp.toLp 2 (a, (0 : ℝ))‖ = ‖a‖ := by
    have hsq : ‖WithLp.toLp 2 (a, (0 : ℝ))‖ ^ 2 = ‖a‖ ^ 2 := by simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (a, (0 : ℝ))), norm_nonneg a]
  rw [heq, ← ha, ← norm_withLp2_zero_fst (H := H) b]
  exact norm_add_le _ _

private lemma withLp2_norm_fst_le {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    (q : WithLp 2 (α × β)) : ‖q.fst‖ ≤ ‖q‖ := by
  have : ‖q‖ ^ 2 = ‖q.fst‖ ^ 2 + ‖q.snd‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [sq_nonneg ‖q.snd‖, norm_nonneg q.fst, norm_nonneg q]

private lemma withLp2_norm_snd_le {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    (q : WithLp 2 (α × β)) : ‖q.snd‖ ≤ ‖q‖ := by
  have : ‖q‖ ^ 2 = ‖q.fst‖ ^ 2 + ‖q.snd‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [sq_nonneg ‖q.fst‖, norm_nonneg q.snd, norm_nonneg q]

/-- Nonsmooth mean value property on a convex set `D`: if all limiting subgradients of a locally
Lipschitz function `g` on `D` lie in a convex set `S`, then `g p' - g p = ⟪w, p' - p⟫_ℝ` for
some `w ∈ S`. -/
theorem exists_subdiff_mvt_mem_closedConvex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {D : Set E} (hD_conv : Convex ℝ D)
    (hg : ∀ z ∈ D, VariationalAnalysis.IsLocallyLipschitzAt g z)
    {S : Set E} (hS_conv : Convex ℝ S)
    (hsub : ∀ z ∈ D,
      ∀ w ∈ VariationalAnalysis.innerLimitingSubdiff (fun p ↦ (g p : EReal)) z, w ∈ S)
    {p p' : E} (hp : p ∈ D) (hp' : p' ∈ D) (hpp' : p ≠ p') :
    ∃ w ∈ S, g p' - g p = ⟪w, p' - p⟫_ℝ := by
  obtain ⟨z, hz_seg, q, hq_clarke, heq⟩ :=
    VariationalAnalysis.exists_mem_openSegment_inner_clarkeGradSubdiff_eq hpp'
      fun z hz ↦ hg z (hD_conv.segment_subset hp hp' hz)
  have hzD : z ∈ D := hD_conv.segment_subset hp hp' (openSegment_subset_segment ℝ p p' hz_seg)
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff (hg z hzD)]
    at hq_clarke
  exact ⟨q, convexHull_min (fun w hw ↦ hsub z hzD w hw) hS_conv hq_clarke, heq⟩

/-- **Mordukhovich [2018, Theorem 1.23]**: For a lower semicontinuous `EReal`-valued function `f`
on a finite-dimensional real inner product space and `x ∈ dom f`, `u ∈ ∂f(x)` if and only if
`(u, -1) ∈ N_{gph f}(x, f(x))`. -/
theorem finiteDim_subdiff_iff_coderivative_graph [FiniteDimensional ℝ H]
    {f : H → EReal} (hf : LowerSemicontinuous f) {x : H}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) {u : H} :
    (u, (-1 : ℝ)) ∈ prodLimitingNormalCone
        (SetValuedMap.graph (fun z ↦ {r : ℝ | f z = (r : EReal)})) (x, (f x).toReal) ↔
      u ∈ VariationalAnalysis.innerLimitingSubdiff f x := by
  let G : Set (H × ℝ) := SetValuedMap.graph (fun z ↦ {r : ℝ | f z = (r : EReal)})
  have hepi_cl : IsClosed (VariationalAnalysis.epigraph f) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; rintro ⟨x₀, r₀⟩ hx₀
    obtain ⟨y, hy1, hy2⟩ := EReal.exists_between_coe_real (not_le.1 hx₀)
    filter_upwards [(continuous_fst.tendsto (x₀, r₀)).eventually (hf x₀ (y : EReal) hy2),
      (continuous_snd.tendsto (x₀, r₀)).eventually
        (Iio_mem_nhds (EReal.coe_lt_coe_iff.1 hy1))] with ⟨x, r⟩ hxr hrr
    exact not_le.2 ((EReal.coe_lt_coe_iff.2 hrr).trans hxr)
  constructor
  · intro hG
    rcases mem_prodLimitingNormalCone_iff_exists_seq.1 hG with
      ⟨pk, qk, hpk_G, hpk_lim, hqk_lim, hqk_norm⟩
    let zk : ℕ → H := fun k ↦ (pk k).1; let rk : ℕ → ℝ := fun k ↦ (pk k).2
    let uk : ℕ → H := fun k ↦ (qk k).1; let lamk : ℕ → ℝ := fun k ↦ -(qk k).2
    have hlamk_lim : Tendsto lamk atTop (𝓝 (1 : ℝ)) := by
      simpa [lamk] using ((continuous_snd.tendsto _).comp hqk_lim).neg
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hlamk_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    let εSeq : ℕ → ℝ := fun m ↦ min (1 / 4) (((m + N : ℕ) : ℝ) + 1)⁻¹ / 2
    have hε_pos : ∀ m, 0 < εSeq m := fun m ↦ by dsimp [εSeq]; positivity
    have hε_lim : Tendsto εSeq atTop (𝓝 (0 : ℝ)) := squeeze_zero (fun m ↦ (hε_pos m).le)
      (fun m ↦ div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      (by simpa [zero_div] using (tendsto_inv_nat_add_one.comp
        (tendsto_add_atTop_nat N)).div_const 2)
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
    refine (
      VariationalAnalysis.mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
        (EReal.coe_toReal htop hbot).symm).2 ?_
    have hmem_epi : WithLp.toLp 2 (x, (f x).toReal) ∈
        WithLp.ofLp ⁻¹' VariationalAnalysis.epigraph f :=
      le_of_eq (EReal.coe_toReal htop hbot).symm
    have hepi_loc_cl : ∃ r > (0 : ℝ),
        IsClosed ((WithLp.ofLp ⁻¹' VariationalAnalysis.epigraph f) ∩
          Metric.closedBall (WithLp.toLp 2 (x, (f x).toReal)) r) :=
      ⟨1, zero_lt_one, (hepi_cl.preimage e.continuous).inter Metric.isClosed_closedBall⟩
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_eps_pos hmem_epi hepi_loc_cl]
    refine ⟨fun m ↦ WithLp.toLp 2 (zk (m + N), rk (m + N)),
      fun m ↦ WithLp.toLp 2 (uk (m + N), -lamk (m + N)),
      εSeq, hε_pos, hε_lim, fun m ↦ le_of_eq (hpk_G (m + N)),
      e.symm.continuous.tendsto _ |>.comp ((((continuous_fst.tendsto _).comp hpk_lim).comp
        (tendsto_add_atTop_nat N)).prodMk_nhds (((continuous_snd.tendsto _).comp hpk_lim).comp
        (tendsto_add_atTop_nat N))), fun m ↦ ?_,
      e.symm.continuous.tendsto _ |>.comp ((((continuous_fst.tendsto _).comp hqk_lim).comp
        (tendsto_add_atTop_nat N)).prodMk_nhds ((hlamk_lim.comp (tendsto_add_atTop_nat N)).neg))⟩
    set k := m + N
    have hlam_pos : (1 / 2 : ℝ) < lamk k := hN k (Nat.le_add_left N m)
    let ε : ℝ := min (1 / 4) (((k : ℝ) + 1)⁻¹)
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_le : ε ≤ 1 / 4 := min_le_left _ _
    obtain ⟨δ₀, hδ₀, hδ₀_ineq⟩ := (VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1
      (mem_prodFrechetNormalCone_iff_withLp.1
        ((Prod.ext rfl (neg_neg _).symm : qk k = (uk k, -lamk k)) ▸ hqk_norm k))).2
      (ε / 4) (by positivity)
    let δ : ℝ := min (δ₀ / 2) (((k : ℝ) + 1)⁻¹)
    have hδ : 0 < δ := lt_min (half_pos hδ₀) (by positivity)
    have hfk_eq : f (zk k) = (rk k : EReal) := hpk_G k
    have hlt_lsc : (((rk k - δ / 2 : ℝ) : EReal)) < f (zk k) := by
      rw [hfk_eq, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨η₁, hη₁, hη₁_lsc⟩ := Metric.mem_nhds_iff.1 (hf (zk k) _ hlt_lsc)
    let η : ℝ := min (δ / 2) (η₁ / 2)
    have hη : 0 < η := lt_min (half_pos hδ) (half_pos hη₁)
    let B : Set (H × ℝ) :=
      {p : H × ℝ | p ∈ VariationalAnalysis.epigraph f ∧ ‖p.1 - zk k‖ ≤ η ∧ |p.2 - rk k| ≤ δ / 2}
    have hB_comp : IsCompact B := Metric.isCompact_of_isClosed_isBounded
      ((show B = VariationalAnalysis.epigraph f ∩
          ({p : H × ℝ | ‖p.1 - zk k‖ ≤ η} ∩ {p : H × ℝ | |p.2 - rk k| ≤ δ / 2}) by
        ext p; simp only [B, mem_inter_iff, mem_ofPred_eq]) ▸ hepi_cl.inter
          (IsClosed.inter
            (isClosed_le (continuous_fst.sub continuous_const).norm continuous_const)
            (isClosed_le (continuous_snd.sub continuous_const).abs continuous_const)))
      (((Metric.isBounded_closedBall (x := zk k) (r := η)).prod
        (Metric.isBounded_closedBall (x := rk k) (r := δ / 2))).subset fun ⟨z', s'⟩ ⟨_, hz', hs'⟩ ↦
        ⟨Metric.mem_closedBall.2 (by simpa [dist_eq_norm] using hz'),
          Metric.mem_closedBall.2 (by simpa [Real.dist_eq] using hs')⟩)
    let L : H × ℝ → ℝ := fun p ↦ -⟪uk k, p.1 - zk k⟫_ℝ + lamk k * (p.2 - rk k) +
      (ε / 2) * ‖WithLp.toLp 2 (p.1 - zk k, p.2 - rk k)‖
    have hL_cont : Continuous L :=
      ((continuous_const.inner (continuous_fst.sub continuous_const)).neg.add
        (continuous_const.mul (continuous_snd.sub continuous_const))).add
        (continuous_const.mul (e.symm.continuous.comp
          ((continuous_fst.sub continuous_const).prodMk
            (continuous_snd.sub continuous_const))).norm)
    have hzk_B : (zk k, rk k) ∈ B := ⟨le_of_eq (hpk_G k), by simpa using hη.le,
      by simpa using (half_pos hδ).le⟩
    obtain ⟨p', hp'B, hp'Min⟩ := hB_comp.exists_isMinOn ⟨(zk k, rk k), hzk_B⟩ hL_cont.continuousOn
    have hL_zero : L (zk k, rk k) = 0 := by
      have hz0 : WithLp.toLp 2 ((0 : H), (0 : ℝ)) = 0 := rfl; simp [L, hz0]
    have hL_le0 : L p' ≤ 0 := (hp'Min hzk_B).trans_eq hL_zero
    have hs'_lt_f : (((rk k - δ / 2 : ℝ) : EReal)) < f p'.1 := hη₁_lsc (Metric.mem_ball.2 (by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hp'B.2.1.trans (min_le_right _ _)) (half_lt_self hη₁)))
    have hs'_gt : rk k - δ / 2 < p'.2 := EReal.coe_lt_coe_iff.1 (hs'_lt_f.trans_le hp'B.1)
    have hp'_G : p' ∈ G := by
      by_contra hnotG
      have hlt_s' : f p'.1 < (p'.2 : EReal) := lt_of_le_of_ne hp'B.1 hnotG
      have hbot' : f p'.1 ≠ ⊥ := ne_bot_of_gt hs'_lt_f
      have htop' : f p'.1 ≠ ⊤ := ne_top_of_lt hlt_s'
      let t : ℝ := (f p'.1).toReal
      have ht_ge : f p'.1 ≤ (t : EReal) := le_of_eq (EReal.coe_toReal htop' hbot').symm
      have ht_gt_low : rk k - δ / 2 < t := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop' hbot']; exact hs'_lt_f
      have ht_lt_s' : t < p'.2 := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop' hbot']; exact hlt_s'
      have hnorm_diff : ‖WithLp.toLp 2 (p'.1 - zk k, t - rk k)‖ -
          ‖WithLp.toLp 2 (p'.1 - zk k, p'.2 - rk k)‖ ≤ p'.2 - t := by
        have hrev := norm_sub_norm_le
          (WithLp.toLp 2 (p'.1 - zk k, t - rk k)) (WithLp.toLp 2 (p'.1 - zk k, p'.2 - rk k))
        rwa [show WithLp.toLp 2 (p'.1 - zk k, t - rk k) -
              WithLp.toLp 2 (p'.1 - zk k, p'.2 - rk k) = WithLp.toLp 2 ((0 : H), t - p'.2) from
          WithLp.ofLp_injective (p := 2) (Prod.ext (sub_self _) (by simp)),
          norm_withLp2_zero_fst, abs_of_neg (sub_neg.2 ht_lt_s'), neg_sub] at hrev
      exact (show L (p'.1, t) < L p' by dsimp [L]; nlinarith).not_ge (hp'Min
        ⟨ht_ge, hp'B.2.1, abs_le.2 ⟨by linarith, by have := (abs_le.1 hp'B.2.2).2; linarith⟩⟩)
    have hG_ineq := hδ₀_ineq (WithLp.toLp 2 p') hp'_G (by
      have hsub : WithLp.toLp 2 p' - WithLp.toLp 2 ((pk k).1, (pk k).2) =
          WithLp.toLp 2 (p'.1 - zk k, p'.2 - rk k) := rfl
      rw [hsub]
      have h1 := norm_withLp2_le_add (p'.1 - zk k) (p'.2 - rk k)
      have h2 := hp'B.2.1.trans (min_le_left _ _); have h3 := hp'B.2.2
      have h4 : δ ≤ δ₀ / 2 := min_le_left _ _; linarith)
    have hlp_zero : ‖WithLp.toLp 2 (p'.1 - zk k, p'.2 - rk k)‖ = 0 := by
      rw [WithLp.prod_inner_apply] at hG_ineq
      change ⟪uk k, p'.1 - zk k⟫_ℝ + ⟪-lamk k, p'.2 - rk k⟫_ℝ ≤
        (ε / 4) * ‖WithLp.toLp 2 (p'.1 - zk k, p'.2 - rk k)‖ at hG_ineq
      rw [inner_neg_left] at hG_ineq
      simp only [RCLike.inner_apply, conj_trivial] at hG_ineq
      dsimp [L] at hL_le0
      nlinarith [norm_nonneg (WithLp.toLp 2 (p'.1 - zk k, p'.2 - rk k))]
    have hp'_eq : p' = (zk k, rk k) := by
      have h0 := norm_eq_zero.1 hlp_zero
      exact Prod.ext (sub_eq_zero.1 (congrArg (fun q ↦ q.fst) h0))
        (sub_eq_zero.1 (congrArg (fun q ↦ q.snd) h0))
    rw [VariationalAnalysis.mem_epsNormalSet_iff_exists_pos]
    refine ⟨(hε_pos m).le, le_of_eq (hpk_G k), fun ε' hε' ↦
      ⟨min η (δ / 2), lt_min hη (half_pos hδ), fun q' hq'_epi hq'_norm ↦ ?_⟩⟩
    let dq := q' - WithLp.toLp 2 (zk k, rk k)
    have hq'_fst : ‖q'.fst - zk k‖ ≤ η :=
      (withLp2_norm_fst_le dq).trans (hq'_norm.le.trans (min_le_left _ _))
    have hq'_snd : |q'.snd - rk k| ≤ δ / 2 := by
      rw [← Real.norm_eq_abs]
      exact (withLp2_norm_snd_le dq).trans (hq'_norm.le.trans (min_le_right _ _))
    have hL_q' := hL_zero.symm.trans_le (hp'_eq ▸ hp'Min ⟨hq'_epi, hq'_fst, hq'_snd⟩)
    rw [innerSL_apply_apply, WithLp.prod_inner_apply]
    change ⟪uk k, q'.fst - zk k⟫_ℝ + ⟪-lamk k, q'.snd - rk k⟫_ℝ ≤
      (εSeq m + ε') * ‖WithLp.toLp 2 (q'.fst - zk k, q'.snd - rk k)‖
    rw [inner_neg_left, RCLike.inner_apply, conj_trivial]
    dsimp [L] at hL_q'
    have hε_eq : ε / 2 = εSeq m := rfl
    nlinarith [norm_nonneg (WithLp.toLp 2 (q'.fst - zk k, q'.snd - rk k))]
  · intro hu
    rcases VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 hu with
      ⟨_, _, zk, uk, huk_fr, hzk_lim, hval_lim, huk_lim⟩
    rw [mem_prodLimitingNormalCone_iff_exists_seq]
    refine ⟨fun k ↦ (zk k, (f (zk k)).toReal), fun k ↦ (uk k, (-1 : ℝ)), fun k ↦ ?_,
      hzk_lim.prodMk_nhds hval_lim, huk_lim.prodMk_nhds tendsto_const_nhds, fun k ↦ ?_⟩
    · have hk := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 (huk_fr k)
      exact (EReal.coe_toReal hk.2.1 hk.1).symm
    · have hk := huk_fr k
      have hk' := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 hk
      rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
        VariationalAnalysis.mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone
          (EReal.coe_toReal hk'.2.1 hk'.1).symm] at hk
      rw [mem_prodFrechetNormalCone_iff, show prodInnerCLM (uk k) (-1 : ℝ) =
          VariationalAnalysis.epigraphLinear (innerSL ℝ (uk k)) from
        ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by
          simp [VariationalAnalysis.epigraphLinear_apply, sub_eq_add_neg]]
      exact ⟨(EReal.coe_toReal hk'.2.1 hk'.1).symm, fun ε hε ↦
        nhdsWithin_mono (zk k, (f (zk k)).toReal) (fun p (hp : p ∈ G) ↦ le_of_eq hp) (hk.2 ε hε)⟩

/-- Positive scalar multiple version of `finiteDim_subdiff_iff_coderivative_graph`:
for `r > 0`, `(r • u, -r) ∈ N_{gph f}(x, f(x)) ↔ u ∈ ∂f(x)`. -/
theorem finiteDim_subdiff_iff_coderivative_graph_smul [FiniteDimensional ℝ H]
    {f : H → EReal} (hf : LowerSemicontinuous f) {x : H}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) {u : H} {r : ℝ} (hr : 0 < r) :
    (r • u, -r) ∈ prodLimitingNormalCone
        (SetValuedMap.graph (fun z ↦ {r' : ℝ | f z = (r' : EReal)})) (x, (f x).toReal) ↔
      u ∈ VariationalAnalysis.innerLimitingSubdiff f x := by
  rw [← finiteDim_subdiff_iff_coderivative_graph hf hbot htop]
  exact ⟨fun h ↦ (show r⁻¹ • (r • u, -r) = (u, (-1 : ℝ)) by ext <;> simp [hr.ne']) ▸
      smul_mem_prodLimitingNormalCone (inv_nonneg.2 hr.le) h,
    fun h ↦ (show r • (u, (-1 : ℝ)) = (r • u, -r) by ext <;> simp) ▸
      smul_mem_prodLimitingNormalCone hr.le h⟩

/-- **Mordukhovich [2018, Theorem 1.22]**: On an open convex subset `U` of a finite-dimensional
real inner product space, a locally Lipschitz real function `g : H → ℝ` is Lipschitz on `U` with
modulus `ℓ ≥ 0` if and only if every limiting subgradient `w ∈ ∂g(z)` (`z ∈ U`) satisfies
`‖w‖ ≤ ℓ`. -/
theorem finiteDim_lipschitzOn_iff_subdiff_bound [FiniteDimensional ℝ H]
    {g : H → ℝ} {U : Set H} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hg : ∀ z ∈ U, VariationalAnalysis.IsLocallyLipschitzAt g z)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    LipschitzOnWith (Real.toNNReal ℓ) g U ↔
      ∀ z ∈ U, ∀ w ∈ VariationalAnalysis.innerLimitingSubdiff (fun p ↦ (g p : EReal)) z,
        ‖w‖ ≤ ℓ := by
  constructor
  · intro hLip z hz w hw
    rcases VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 hw with
      ⟨_, _, zk, wk, hwk_fr, hzk_lim, _, hwk_lim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hzk_lim.eventually (hU_open.mem_nhds hz))
    refine norm_le_of_shift_le hwk_lim N fun m ↦ ?_
    set k := m + N
    have hzkU : zk k ∈ U := hN k (Nat.le_add_left N m)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_ineq⟩ :=
      (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 (hwk_fr k)).2.2 ε hε
    obtain ⟨r, hr, hball_U⟩ := Metric.mem_nhds_iff.1 (hU_open.mem_nhds hzkU)
    by_cases hw0 : wk k = 0
    · rw [hw0, norm_zero]; linarith
    · let t : ℝ := min (δ / 2) (r / 2)
      have ht : 0 < t := lt_min (half_pos hδ) (half_pos hr)
      let y : H := zk k + t • (‖wk k‖⁻¹ • wk k)
      have hy_sub : y - zk k = t • (‖wk k‖⁻¹ • wk k) := add_sub_cancel_left _ _
      have hy_norm : ‖y - zk k‖ = t := by rw [hy_sub]; exact norm_smul_inv_norm_smul hw0 ht.le
      have hy_U : y ∈ U := hball_U (Metric.mem_ball.2 (by
        rw [dist_eq_norm, hy_norm]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)))
      have h1 := hδ_ineq y (by
        rw [hy_norm]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
      simp only [EReal.toReal_coe, EReal.coe_le_coe_iff] at h1
      have h2 : g y - g (zk k) ≤ ℓ * ‖y - zk k‖ := by
        have hd := hLip.dist_le_mul y hy_U (zk k) hzkU
        rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal ℓ hℓ] at hd
        exact (le_abs_self _).trans hd
      have hinner : ⟪wk k, y - zk k⟫_ℝ = t * ‖wk k‖ := by
        rw [hy_sub]; exact inner_smul_inv_norm_smul hw0 t
      rw [hy_norm] at h1 h2; exact le_of_mul_le_mul_left (by linarith) ht
  · intro hbound
    refine lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal ℓ hℓ]
    by_cases hxy : x = y
    · subst hxy; simp
    · obtain ⟨w, hw_ball, heq⟩ := exists_subdiff_mvt_mem_closedConvex hU_conv hg
        (convex_closedBall (0 : H) ℓ)
        (fun z hz u hu ↦ Metric.mem_closedBall.2 (by
          simpa [dist_zero_right] using hbound z hz u hu)) hx hy hxy
      have hw_norm : ‖w‖ ≤ ℓ := by
        simpa [dist_zero_right] using Metric.mem_closedBall.1 hw_ball
      rw [Real.dist_eq, dist_eq_norm, abs_sub_comm, heq]
      exact (abs_real_inner_le_norm w (y - x)).trans
        (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _))

end Papers.arxiv_2311_18370
