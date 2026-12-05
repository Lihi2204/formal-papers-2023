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
public import Papers.arxiv_2311_18370.FiniteDimSubdiffGraph

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.MordukhovichCriterion

/-!
# Finite-Dimensional Distance-Function Lipschitz and Coderivative Characterization

Finite-dimensional characterization relating local coderivative bounds to local Lipschitz
continuity of the set-distance function `setDistFun` (Mordukhovich [2018, Theorem 3.3(iii)] and
Rockafellar [1985, Theorem 2.3]), plus the local subdifferential equivalence between
`setDistEReal` and `setDistFun` on regions with nonempty values.

## Main declarations

- `Papers.arxiv_2311_18370.finiteDim_setDistFun_lipschitz_of_coderivative_bound`
- `Papers.arxiv_2311_18370.finiteDim_coderivative_bound_of_setDistFun_lipschitz`
- `Papers.arxiv_2311_18370.finiteDim_setDistFun_lipschitz_iff_coderivative`
- `Papers.arxiv_2311_18370.innerLimitingSubdiff_setDistEReal_eq_setDistFun`

## Source correspondence

Anchored to cited finite-dimensional calculus prerequisites in
`main.tex`:
- Section 4 (`lines 1043`, `1058`, `1123`, `1125`, citing Mordukhovich 2018, Theorem 3.3(iii)
  and Rockafellar 1985, Theorem 2.3).
-/

public section

namespace Papers.arxiv_2311_18370

open Filter Set Metric
open scoped Topology Pointwise InnerProductSpace

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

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

private lemma norm_withLp2_zero_fst {A B : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] (b : B) :
    ‖WithLp.toLp 2 ((0 : A), b)‖ = ‖b‖ := by
  have hsq : ‖WithLp.toLp 2 ((0 : A), b)‖ ^ 2 = ‖b‖ ^ 2 := by simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : A), b)), norm_nonneg b]

private lemma norm_withLp2_le_add {A B : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] (a : A) (b : B) :
    ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have heq : WithLp.toLp 2 (a, b) =
      WithLp.toLp 2 (a, (0 : B)) + WithLp.toLp 2 ((0 : A), b) :=
    WithLp.ofLp_injective (p := 2) (Prod.ext (add_zero a).symm (zero_add b).symm)
  have ha : ‖WithLp.toLp 2 (a, (0 : B))‖ = ‖a‖ := by
    have hsq : ‖WithLp.toLp 2 (a, (0 : B))‖ ^ 2 = ‖a‖ ^ 2 := by simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (a, (0 : B))), norm_nonneg a]
  rw [heq, ← ha, ← norm_withLp2_zero_fst (A := A) b]
  exact norm_add_le _ _

private lemma withLp2_norm_fst_le {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    (q : WithLp 2 (α × β)) : ‖q.fst‖ ≤ ‖q‖ := by
  have : ‖q‖ ^ 2 = ‖q.fst‖ ^ 2 + ‖q.snd‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [sq_nonneg ‖q.snd‖, norm_nonneg q.fst, norm_nonneg q]

private lemma withLp2_norm_snd_le {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    (q : WithLp 2 (α × β)) : ‖q.snd‖ ≤ ‖q‖ := by
  have : ‖q‖ ^ 2 = ‖q.fst‖ ^ 2 + ‖q.snd‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [sq_nonneg ‖q.fst‖, norm_nonneg q.snd, norm_nonneg q]

private lemma norm_sub_le_of_mem_add_smul_closedBall
    {S : Set H₂} {z₁ : H₂} {c : ℝ} (hc : 0 ≤ c)
    (hmem : z₁ ∈ S + c • Metric.closedBall (0 : H₂) 1) :
    ∃ z₂ ∈ S, ‖z₁ - z₂‖ ≤ c := by
  rcases Set.mem_add.1 hmem with ⟨z₂, hz₂, w₀, hw₀, hsum⟩
  rcases Set.mem_smul_set.1 hw₀ with ⟨u, hu, rfl⟩
  have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  refine ⟨z₂, hz₂, ?_⟩
  rw [sub_eq_of_eq_add' hsum.symm, norm_smul, Real.norm_of_nonneg hc]; nlinarith

/-- **Mordukhovich [2018, Theorem 3.3(iii)] + Rockafellar [1985, Theorem 2.3] (forward
direction)**: On finite-dimensional real inner product spaces, if `F : H₁ → Set H₂` has closed
graph, `(xBar, yBar) ∈ gph F`, and `‖D*F(x, y)‖ ≤ ℓ` (`0 < ℓ`) on a neighborhood of
`(xBar, yBar)`, then `F` has nonempty values on a neighborhood `U₀` of `xBar` and `setDistFun F`
is Lipschitz with `(x, y)`-moduli `(ℓ, 1)` on `U₀ ×ˢ V₀`. -/
theorem finiteDim_setDistFun_lipschitz_of_coderivative_bound
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F))
    {xBar : H₁} {yBar : H₂} (hxy : (xBar, yBar) ∈ SetValuedMap.graph F)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hbound : ∃ W ∈ 𝓝 (xBar, yBar), ∀ p ∈ SetValuedMap.graph F ∩ W, ∀ u v,
      u ∈ VariationalAnalysis.innerLimitingCoderivative F p.1 p.2 v → ‖u‖ ≤ ℓ * ‖v‖) :
    ∃ U₀ ∈ 𝓝 xBar, ∃ V₀ ∈ 𝓝 yBar,
      (∀ x ∈ U₀, (F x).Nonempty) ∧
      ∀ x ∈ U₀, ∀ x' ∈ U₀, ∀ y ∈ V₀, ∀ y' ∈ V₀,
        |setDistFun F (x, y) - setDistFun F (x', y')| ≤ ℓ * ‖x - x'‖ + ‖y - y'‖ := by
  rcases hbound with ⟨W, hW, hbound_W⟩
  have hker0 : VariationalAnalysis.innerLimitingCoderivative F xBar yBar 0 = {0} := by
    ext u; simp only [mem_singleton_iff]
    refine ⟨fun hu ↦ norm_le_zero_iff.1 ((hbound_W (xBar, yBar)
        ⟨hxy, mem_of_mem_nhds hW⟩ u 0 hu).trans (by simp)), fun hu ↦ ?_⟩
    subst hu; rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative, neg_zero]
    exact zero_mem_prodLimitingNormalCone hxy
  obtain ⟨_, _, U_A, hU_A, V_A, hV_A, L_A, hL_A, hAubin_sub⟩ :=
    VariationalAnalysis.hasAubinPropertyAt_iff_subset_add_closedBall.1
      (VariationalAnalysis.hasAubinPropertyAt_of_innerLimitingCoderivative_zero_eq_singleton_zero
        hxy ⟨Set.univ, univ_mem, by simpa using hF⟩ hker0)
  obtain ⟨UW, hUW, VW, hVW, hUVW⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨r₁, hr₁, hball_UA⟩ := Metric.mem_nhds_iff.1 hU_A
  obtain ⟨r₂, hr₂, hball_VA⟩ := Metric.mem_nhds_iff.1 hV_A
  obtain ⟨r₃, hr₃, hball_UW⟩ := Metric.mem_nhds_iff.1 hUW
  obtain ⟨r₄, hr₄, hball_VW⟩ := Metric.mem_nhds_iff.1 hVW
  let r₀ : ℝ := min (min r₁ r₂) (min r₃ r₄)
  have hr₀ : 0 < r₀ := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
  let r : ℝ := r₀ / (3 * (L_A + 2))
  have hr : 0 < r := by positivity
  have hr_lt_r₀ : r < r₀ := div_lt_self hr₀ (by linarith)
  let U₀ : Set H₁ := Metric.ball xBar r; let V₀ : Set H₂ := Metric.ball yBar r
  have hU₀_UA : U₀ ⊆ U_A := fun x hx ↦ hball_UA (Metric.ball_subset_ball
    (hr_lt_r₀.le.trans ((min_le_left _ _).trans (min_le_left _ _))) hx)
  have hV₀_VA : V₀ ⊆ V_A := fun y hy ↦ hball_VA (Metric.ball_subset_ball
    (hr_lt_r₀.le.trans ((min_le_left _ _).trans (min_le_right _ _))) hy)
  have hFx_cl : ∀ x : H₁, IsClosed (F x) := fun x ↦
    hF.preimage (continuous_const.prodMk continuous_id)
  have hFx_infDist : ∀ x ∈ U₀, (F x).Nonempty ∧ Metric.infDist yBar (F x) ≤ L_A * ‖x - xBar‖ := by
    intro x hx
    obtain ⟨z, hzF, hzw⟩ := norm_sub_le_of_mem_add_smul_closedBall (by positivity)
      (hAubin_sub xBar (hU₀_UA (Metric.mem_ball_self hr)) x (hU₀_UA hx)
        ⟨hxy, hV₀_VA (Metric.mem_ball_self hr)⟩)
    exact ⟨⟨z, hzF⟩, (Metric.infDist_le_dist_of_mem hzF).trans
      (by simpa [dist_eq_norm, norm_sub_rev xBar x] using hzw)⟩
  have hnear_ball : ∀ x ∈ U₀, ∀ y ∈ V₀, ∀ z ∈ VariationalAnalysis.nearestPts (F x) y,
      ‖z - yBar‖ < r₀ := fun x hx y hy z hz ↦ by
    have hx_norm : ‖x - xBar‖ < r := by simpa [U₀, dist_eq_norm] using Metric.mem_ball.1 hx
    have hy_norm : ‖y - yBar‖ < r := by simpa [V₀, dist_eq_norm] using Metric.mem_ball.1 hy
    have hzy : ‖z - y‖ = Metric.infDist y (F x) := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hz).2
    have hinf_y : Metric.infDist y (F x) ≤ ‖y - yBar‖ + Metric.infDist yBar (F x) := by
      have h1 := Metric.infDist_le_infDist_add_dist (x := y) (y := yBar) (s := F x)
      rwa [dist_eq_norm, add_comm] at h1
    have h1 : ‖z - yBar‖ ≤ ‖z - y‖ + ‖y - yBar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - y) (y - yBar)
    have h2 : (L_A + 2) * r < r₀ := by
      dsimp [r]; have : (L_A + 2) * (r₀ / (3 * (L_A + 2))) = r₀ / 3 := by
        field_simp [(by positivity : L_A + 2 ≠ 0)]
      linarith
    have := (hFx_infDist x hx).2; nlinarith
  have hnear_W : ∀ x ∈ U₀, ∀ y ∈ V₀, ∀ z ∈ VariationalAnalysis.nearestPts (F x) y,
      (x, z) ∈ SetValuedMap.graph F ∩ W := fun x hx y hy z hz ↦
    ⟨hz.1, hUVW ⟨hball_UW (Metric.ball_subset_ball
      (hr_lt_r₀.le.trans ((min_le_right _ _).trans (min_le_left _ _))) hx),
      hball_VW (Metric.mem_ball.2 (by
        rw [dist_eq_norm]; exact lt_of_lt_of_le (hnear_ball x hx y hy z hz)
          ((min_le_right _ _).trans (min_le_right _ _))))⟩⟩
  have hdist_lip_A : ∀ x₁ ∈ U₀, ∀ x₂ ∈ U₀, ∀ y₁ ∈ V₀, ∀ y₂ ∈ V₀,
      |setDistFun F (x₁, y₁) - setDistFun F (x₂, y₂)| ≤
        (L_A + 1) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
    have hone : ∀ x₁ ∈ U₀, ∀ x₂ ∈ U₀, ∀ y₁ ∈ V₀, ∀ y₂ ∈ V₀,
        setDistFun F (x₂, y₂) - setDistFun F (x₁, y₁) ≤
          (L_A + 1) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := fun x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ ↦ by
      obtain ⟨z₁, hz₁⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed
        (hFx_infDist x₁ hx₁).1 (hFx_cl x₁) y₁
      obtain ⟨z₂, hz₂F, hz₁₂⟩ := norm_sub_le_of_mem_add_smul_closedBall (by positivity)
        (hAubin_sub x₁ (hU₀_UA hx₁) x₂ (hU₀_UA hx₂) ⟨hz₁.1, hball_VA (Metric.mem_ball.2 (by
          rw [dist_eq_norm]; exact lt_of_lt_of_le (hnear_ball x₁ hx₁ y₁ hy₁ z₁ hz₁)
            ((min_le_left _ _).trans (min_le_right _ _))))⟩)
      have hinf₂ : Metric.infDist y₂ (F x₂) ≤ ‖y₂ - z₂‖ := by
        rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hz₂F
      have hinf₁ : ‖y₁ - z₁‖ = Metric.infDist y₁ (F x₁) := by
        rw [← dist_eq_norm]
        exact (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hz₁).2
      have htri : ‖y₂ - z₂‖ ≤ ‖y₂ - y₁‖ + ‖y₁ - z₁‖ + ‖z₁ - z₂‖ := by
        have h1 := norm_add_le ((y₂ - y₁) + (y₁ - z₁)) (z₁ - z₂)
        have h2 := norm_add_le (y₂ - y₁) (y₁ - z₁)
        simpa [sub_add_sub_cancel] using h1.trans (add_le_add h2 le_rfl)
      simp only [setDistFun_apply]; rw [hinf₁, norm_sub_rev y₂ y₁] at htri
      nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
    exact fun x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ ↦ abs_sub_le_iff.2
      ⟨by have := hone x₂ hx₂ x₁ hx₁ y₂ hy₂ y₁ hy₁
          rwa [norm_sub_rev x₂ x₁, norm_sub_rev y₂ y₁] at this,
        hone x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂⟩
  let D : Set (WithLp 2 (H₁ × H₂)) := WithLp.ofLp ⁻¹' (U₀ ×ˢ V₀)
  let g : WithLp 2 (H₁ × H₂) → ℝ := fun p ↦ setDistFun F (WithLp.ofLp p)
  have hD_open : IsOpen D := (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).continuous
  have hD_conv : Convex ℝ D := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦
    ⟨(convex_ball xBar r) hp₁.1 hp₂.1 ha hb hab, (convex_ball yBar r) hp₁.2 hp₂.2 ha hb hab⟩
  have hg_loc : ∀ p ∈ D, VariationalAnalysis.IsLocallyLipschitzAt g p := fun p hp ↦
    ⟨2 * (L_A + 1), by positivity, D, hD_open.mem_nhds hp, fun p₁ hp₁ p₂ hp₂ ↦ by
      have h1 := hdist_lip_A p₁.fst hp₁.1 p₂.fst hp₂.1 p₁.snd hp₁.2 p₂.snd hp₂.2
      have hfst : ‖p₁.fst - p₂.fst‖ ≤ ‖p₁ - p₂‖ := withLp2_norm_fst_le (p₁ - p₂)
      have hsnd : ‖p₁.snd - p₂.snd‖ ≤ ‖p₁ - p₂‖ := withLp2_norm_snd_le (p₁ - p₂)
      change |setDistFun F (p₁.fst, p₁.snd) - setDistFun F (p₂.fst, p₂.snd)| ≤
        2 * (L_A + 1) * ‖p₁ - p₂‖
      nlinarith⟩
  let Box : Set (WithLp 2 (H₁ × H₂)) := {w | ‖w.fst‖ ≤ ℓ ∧ ‖w.snd‖ ≤ 1}
  have hBox_conv : Convex ℝ Box := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    change ‖a • w₁.fst + b • w₂.fst‖ ≤ ℓ ∧ ‖a • w₁.snd + b • w₂.snd‖ ≤ 1
    exact ⟨(norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        nlinarith [hw₁.1, hw₂.1]),
      (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        nlinarith [hw₁.2, hw₂.2])⟩
  have hsub_bound :
      ∀ p ∈ D, ∀ q ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g z : EReal)) p,
        q ∈ Box := fun p hp q hq ↦ by
    rcases VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 hq with
      ⟨_, _, pk, qk, hqk_fr, hpk_lim, _, hqk_lim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hpk_lim.eventually (hD_open.mem_nhds hp))
    have hqk_step : ∀ m : ℕ, ‖(qk (m + N)).fst‖ ≤ ℓ ∧ ‖(qk (m + N)).snd‖ ≤ 1 := fun m ↦ by
      set k := m + N
      have hpkD : pk k ∈ D := hN k (Nat.le_add_left N m)
      obtain ⟨zk, hzk⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed
        (hFx_infDist (pk k).fst hpkD.1).1 (hFx_cl (pk k).fst) (pk k).snd
      have hzk_dist : ‖(pk k).snd - zk‖ = g (pk k) := by
        dsimp [g]; rw [← dist_eq_norm, show setDistFun F (pk k).ofLp =
          Metric.infDist (pk k).snd (F (pk k).fst) from setDistFun_apply _ _ _]
        exact (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hzk).2
      have hfr := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 (hqk_fr k)
      have hsnd_le : ‖(qk k).snd‖ ≤ 1 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ, hδ_ineq⟩ := hfr.2.2 ε hε
        by_cases hw0 : (qk k).snd = 0
        · rw [hw0, norm_zero]; linarith
        · let t : ℝ := δ / 2
          have ht : 0 < t := half_pos hδ
          let y' : H₂ := (pk k).snd + t • (‖(qk k).snd‖⁻¹ • (qk k).snd)
          let p' : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 ((pk k).fst, y')
          have hp'_sub : p' - pk k =
              WithLp.toLp 2 ((0 : H₁), t • (‖(qk k).snd‖⁻¹ • (qk k).snd)) :=
            WithLp.ofLp_injective (p := 2) (Prod.ext (sub_self _) (add_sub_cancel_left _ _))
          have hp'_norm : ‖p' - pk k‖ = t := by
            rw [hp'_sub, norm_withLp2_zero_fst, norm_smul_inv_norm_smul hw0 ht.le]
          have h1 := hδ_ineq p' (by rw [hp'_norm]; exact half_lt_self hδ)
          simp only [EReal.toReal_coe, EReal.coe_le_coe_iff] at h1
          have h2 : g p' - g (pk k) ≤ t := by
            have hinf := Metric.infDist_le_infDist_add_dist (x := y') (y := (pk k).snd)
              (s := F (pk k).fst)
            have hy'_norm : dist y' (pk k).snd = t := by
              rw [dist_eq_norm, add_sub_cancel_left]; exact norm_smul_inv_norm_smul hw0 ht.le
            dsimp [g, p']
            simp only [setDistFun_def]
            change Metric.infDist y' (F (pk k).fst) - Metric.infDist (pk k).snd (F (pk k).fst) ≤ t
            linarith
          have hinner : ⟪qk k, p' - pk k⟫_ℝ = t * ‖(qk k).snd‖ := by
            rw [hp'_sub, WithLp.prod_inner_apply]
            simp only [inner_zero_right, zero_add]; exact inner_smul_inv_norm_smul hw0 t
          rw [hp'_norm] at h1; exact le_of_mul_le_mul_left (by linarith) ht
      have hcod : (qk k).fst ∈
          VariationalAnalysis.innerRegularCoderivative F (pk k).fst zk (-(qk k).snd) := by
        rw [← mem_prodFrechetNormalCone_graph_iff_innerRegularCoderivative, neg_neg,
          mem_prodFrechetNormalCone_iff_withLp,
          VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
        refine ⟨hzk.1, fun ε hε ↦ ?_⟩
        obtain ⟨δ, hδ, hδ_ineq⟩ := hfr.2.2 (ε / 2) (by positivity)
        refine ⟨δ / 2, half_pos hδ, fun q' hq'_gph hq'_norm ↦ ?_⟩
        let p' : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (q'.fst, (pk k).snd + (q'.snd - zk))
        have hp'_sub : p' - pk k = q' - WithLp.toLp 2 ((pk k).fst, zk) :=
          WithLp.ofLp_injective (p := 2) (Prod.ext rfl (by dsimp [p']; abel))
        have h1 := hδ_ineq p' (by rw [hp'_sub]; exact lt_of_lt_of_le hq'_norm (half_le_self hδ.le))
        simp only [EReal.toReal_coe, EReal.coe_le_coe_iff] at h1
        have hgp'_le : g p' ≤ g (pk k) := by
          dsimp [g, p']
          simp only [setDistFun_def]
          have hinf : Metric.infDist ((pk k).snd + (q'.snd - zk)) (F q'.fst) ≤
              ‖(pk k).snd + (q'.snd - zk) - q'.snd‖ := by
            rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hq'_gph
          have hzk_inf : ‖(pk k).snd - zk‖ = Metric.infDist (pk k).snd (F (pk k).fst) := by
            dsimp [g] at hzk_dist; rwa [setDistFun_def] at hzk_dist
          rwa [show (pk k).snd + (q'.snd - zk) - q'.snd = (pk k).snd - zk by abel, hzk_inf]
            at hinf
        rw [hp'_sub] at h1
        have hq_eq : WithLp.toLp 2 ((qk k).fst, (qk k).snd) = qk k := rfl
        rw [hq_eq]; nlinarith [hε.le, norm_nonneg (q' - WithLp.toLp 2 ((pk k).fst, zk))]
      have h1 := hbound_W ((pk k).fst, zk)
        (hnear_W (pk k).fst hpkD.1 (pk k).snd hpkD.2 zk hzk) (qk k).fst (-(qk k).snd)
        (VariationalAnalysis.innerRegularCoderivative_subset_innerLimitingCoderivative _ _ _ _ hcod)
      rw [norm_neg] at h1; exact ⟨le_trans h1 (mul_le_of_le_one_right hℓ.le hsnd_le), hsnd_le⟩
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
    exact ⟨norm_le_of_shift_le (((ContinuousLinearMap.fst ℝ H₁ H₂).comp
          e.toContinuousLinearMap).continuous.tendsto q |>.comp hqk_lim) N fun m ↦ (hqk_step m).1,
      norm_le_of_shift_le (((ContinuousLinearMap.snd ℝ H₁ H₂).comp
          e.toContinuousLinearMap).continuous.tendsto q |>.comp hqk_lim) N fun m ↦ (hqk_step m).2⟩
  refine ⟨U₀, Metric.ball_mem_nhds xBar hr, V₀, Metric.ball_mem_nhds yBar hr,
    fun x hx ↦ (hFx_infDist x hx).1, fun x hx x' hx' y hy y' hy' ↦ ?_⟩
  let p : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (x, y)
  let p' : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (x', y')
  by_cases hpp' : p = p'
  · have hxy_eq : x = x' := congrArg (fun q ↦ q.fst) hpp'
    have hyy_eq : y = y' := congrArg (fun q ↦ q.snd) hpp'
    subst hxy_eq hyy_eq; simp
  · obtain ⟨q, hq_box, heq⟩ := exists_subdiff_mvt_mem_closedConvex hD_conv hg_loc hBox_conv
      hsub_bound ⟨hx, hy⟩ ⟨hx', hy'⟩ hpp'
    change |g p - g p'| ≤ ℓ * ‖x - x'‖ + ‖y - y'‖
    rw [abs_sub_comm, heq, WithLp.prod_inner_apply]
    have hp1 : (p' - p).fst = x' - x := rfl
    have hp2 : (p' - p).snd = y' - y := rfl
    change |⟪q.fst, (p' - p).fst⟫_ℝ + ⟪q.snd, (p' - p).snd⟫_ℝ| ≤ ℓ * ‖x - x'‖ + ‖y - y'‖
    rw [hp1, hp2]
    have h1 := (abs_add_le ⟪q.fst, x' - x⟫_ℝ ⟪q.snd, y' - y⟫_ℝ).trans
      (add_le_add (abs_real_inner_le_norm q.fst (x' - x)) (abs_real_inner_le_norm q.snd (y' - y)))
    rw [norm_sub_rev x' x, norm_sub_rev y' y] at h1
    nlinarith [hq_box.1, hq_box.2, norm_nonneg (x - x'), norm_nonneg (y - y')]

/-- **Mordukhovich [2018, Theorem 3.3(iii)] + Rockafellar [1985, Theorem 2.3] (converse
direction)**: If `F : H₁ → Set H₂` has closed graph, `F x` is locally nonempty near `xBar`, and
`setDistFun F` is Lipschitz with modulus `ℓ ≥ 0` on a neighborhood of `(xBar, yBar)`, then every
`u ∈ D*F(xBar, yBar)(v)` satisfies `‖u‖ ≤ ℓ * ‖v‖`. -/
theorem finiteDim_coderivative_bound_of_setDistFun_lipschitz
    [CompleteSpace H₁] [CompleteSpace H₂] [ProperSpace H₂]
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F))
    {xBar : H₁} {yBar : H₂} (hne : ∀ᶠ x in 𝓝 xBar, (F x).Nonempty)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hLip : ∃ W ∈ 𝓝 (xBar, yBar), ∀ p ∈ W, ∀ p' ∈ W,
      |setDistFun F p - setDistFun F p'| ≤ ℓ * (‖p.1 - p'.1‖ + ‖p.2 - p'.2‖)) :
    ∀ u v, u ∈ VariationalAnalysis.innerLimitingCoderivative F xBar yBar v →
      ‖u‖ ≤ ℓ * ‖v‖ := by
  rcases hLip with ⟨W, hW, hLip_W⟩
  obtain ⟨UW, hUW, VW, hVW, hUVW⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨r₁, hr₁, hball_U⟩ := Metric.mem_nhds_iff.1 hUW
  obtain ⟨r₂, hr₂, hball_V⟩ := Metric.mem_nhds_iff.1 hVW
  obtain ⟨r₃, hr₃, hball_ne⟩ := Metric.mem_nhds_iff.1 hne
  let r₀ : ℝ := min (min r₁ r₂) r₃
  have hr₀ : 0 < r₀ := lt_min (lt_min hr₁ hr₂) hr₃
  have hle1 : r₀ / 2 ≤ r₁ := by
    linarith [(min_le_left (min r₁ r₂) r₃).trans (min_le_left r₁ r₂)]
  have hle2 : r₀ / 2 ≤ r₂ := by
    linarith [(min_le_left (min r₁ r₂) r₃).trans (min_le_right r₁ r₂)]
  have hFx_cl : ∀ x : H₁, IsClosed (F x) := fun x ↦
    hF.preimage (continuous_const.prodMk continuous_id)
  intro u v hu
  rcases exists_seq_of_innerLimitingCoderivative hu with
    ⟨xk, uk, yk, vk, hpk_gph, hxk_lim, hyk_lim, huk_lim, hvk_lim, hqk_norm⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hxk_lim.eventually (Metric.ball_mem_nhds xBar (half_pos hr₀))).and
      (hyk_lim.eventually (Metric.ball_mem_nhds yBar (half_pos hr₀))))
  refine le_of_tendsto_of_tendsto'
    ((continuous_norm.tendsto u).comp (huk_lim.comp (tendsto_add_atTop_nat N)))
    (tendsto_const_nhds.mul
      ((continuous_norm.tendsto v).comp (hvk_lim.comp (tendsto_add_atTop_nat N))))
    fun m ↦ ?_
  set k := m + N
  have hn := hN k (Nat.le_add_left N m)
  have hxk_r : ‖xk k - xBar‖ < r₀ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hn.1
  have hyk_r : ‖yk k - yBar‖ < r₀ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hn.2
  have hfr := VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1
    (mem_prodFrechetNormalCone_iff_withLp.1 (hqk_norm k))
  by_cases hu0 : uk k = 0
  · dsimp; rw [hu0, norm_zero]; positivity
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_ineq⟩ := hfr.2 (ε / (ℓ + 2)) (by positivity)
    let t : ℝ := min (r₀ / (4 * (ℓ + 1))) (δ / (2 * (ℓ + 1)))
    have ht : 0 < t := lt_min (by positivity) (by positivity)
    let x' : H₁ := xk k + t • (‖uk k‖⁻¹ • uk k)
    have hx'_sub : x' - xk k = t • (‖uk k‖⁻¹ • uk k) := add_sub_cancel_left _ _
    have hx'_norm : ‖x' - xk k‖ = t := by rw [hx'_sub]; exact norm_smul_inv_norm_smul hu0 ht.le
    have hx'_ball : ‖x' - xBar‖ < r₀ := by
      have htri : ‖x' - xBar‖ ≤ ‖x' - xk k‖ + ‖xk k - xBar‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x' - xk k) (xk k - xBar)
      have h2 : r₀ / (4 * (ℓ + 1)) ≤ r₀ / 4 :=
        div_le_div_of_nonneg_left hr₀.le (by positivity) (by linarith)
      have := min_le_left (r₀ / (4 * (ℓ + 1))) (δ / (2 * (ℓ + 1))); linarith
    have hykV : yk k ∈ VW := hball_V (Metric.mem_ball.2 (by
      rw [dist_eq_norm]; exact lt_of_lt_of_le hyk_r hle2))
    have hdist_le : Metric.infDist (yk k) (F x') ≤ ℓ * t := by
      have h0 : setDistFun F (xk k, yk k) = 0 := by
        rw [setDistFun_apply]; exact Metric.infDist_zero_of_mem (hpk_gph k)
      have h1 := hLip_W (x', yk k) (hUVW ⟨hball_U (Metric.mem_ball.2 (by
        rw [dist_eq_norm]
        exact lt_of_lt_of_le hx'_ball ((min_le_left _ _).trans (min_le_left r₁ r₂)))),
        hykV⟩) (xk k, yk k) (hUVW ⟨hball_U (Metric.mem_ball.2 (by
        rw [dist_eq_norm]; exact lt_of_lt_of_le hxk_r hle1)), hykV⟩)
      rw [h0, sub_zero, setDistFun_apply, abs_of_nonneg Metric.infDist_nonneg,
        hx'_norm, sub_self, norm_zero, add_zero] at h1
      exact h1
    obtain ⟨y', hy'⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed
      (hball_ne (Metric.mem_ball.2 (by
        rw [dist_eq_norm]; exact lt_of_lt_of_le hx'_ball (min_le_right _ _)))) (hFx_cl x') (yk k)
    have hy'_norm : ‖y' - yk k‖ ≤ ℓ * t := by
      rw [norm_sub_rev, ← dist_eq_norm,
        (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hy').2]; exact hdist_le
    have htri : ‖WithLp.toLp 2 (x', y') - WithLp.toLp 2 (xk k, yk k)‖ ≤ (ℓ + 1) * t := by
      have h1 := norm_withLp2_le_add (x' - xk k) (y' - yk k)
      change ‖WithLp.toLp 2 (x' - xk k, y' - yk k)‖ ≤ (ℓ + 1) * t; linarith
    have hp'_lt : ‖WithLp.toLp 2 (x', y') - WithLp.toLp 2 (xk k, yk k)‖ < δ := by
      have h3 : (ℓ + 1) * t ≤ δ / 2 := by
        calc (ℓ + 1) * t ≤ (ℓ + 1) * (δ / (2 * (ℓ + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = δ / 2 := by field_simp [(by positivity : ℓ + 1 ≠ 0)]
      linarith
    have hfr_ineq := hδ_ineq (WithLp.toLp 2 (x', y')) hy'.1 hp'_lt
    have hdiff : WithLp.toLp 2 (x', y') - WithLp.toLp 2 (xk k, yk k) =
        WithLp.toLp 2 (x' - xk k, y' - yk k) := rfl
    rw [hdiff, WithLp.prod_inner_apply] at hfr_ineq
    simp only [inner_neg_left, hx'_sub, inner_smul_inv_norm_smul hu0 t] at hfr_ineq
    have hv_inner : ⟪vk k, y' - yk k⟫_ℝ ≤ ‖vk k‖ * (ℓ * t) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy'_norm (norm_nonneg _))
    have heps_mul :
        (ε / (ℓ + 2)) * ‖WithLp.toLp 2 (x', y') - WithLp.toLp 2 (xk k, yk k)‖ ≤ ε * t := by
      calc (ε / (ℓ + 2)) * ‖WithLp.toLp 2 (x', y') - WithLp.toLp 2 (xk k, yk k)‖
          ≤ (ε / (ℓ + 2)) * ((ℓ + 2) * t) :=
            mul_le_mul_of_nonneg_left (by nlinarith [ht]) (by positivity)
        _ = ε * t := by field_simp [(by positivity : ℓ + 2 ≠ 0)]
    rw [← hx'_sub, ← hdiff] at hfr_ineq
    dsimp only [Function.comp_def]
    exact le_of_mul_le_mul_left (by linarith) ht

/-- **Mordukhovich [2018, Theorem 3.3(iii)] + Rockafellar [1985, Theorem 2.3]**: On
finite-dimensional real inner product spaces, for a closed-graph mapping `F : H₁ → Set H₂`,
`(xBar, yBar) ∈ gph F`, and `1 ≤ ℓ`, uniform boundedness `‖D*F(x, y)‖ ≤ ℓ` on a neighborhood of
`(xBar, yBar)` is equivalent to local nonemptiness of `F` around `xBar` together with local
Lipschitz continuity of `setDistFun F` with modulus `ℓ` around `(xBar, yBar)`. -/
theorem finiteDim_setDistFun_lipschitz_iff_coderivative
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F))
    {xBar : H₁} {yBar : H₂} (hxy : (xBar, yBar) ∈ SetValuedMap.graph F)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    (∃ W ∈ 𝓝 (xBar, yBar), ∀ p ∈ SetValuedMap.graph F ∩ W, ∀ u v,
      u ∈ VariationalAnalysis.innerLimitingCoderivative F p.1 p.2 v → ‖u‖ ≤ ℓ * ‖v‖) ↔
    (∀ᶠ x in 𝓝 xBar, (F x).Nonempty) ∧
      (∃ W ∈ 𝓝 (xBar, yBar), ∀ p ∈ W, ∀ p' ∈ W,
        |setDistFun F p - setDistFun F p'| ≤ ℓ * (‖p.1 - p'.1‖ + ‖p.2 - p'.2‖)) := by
  constructor
  · intro hbound
    obtain ⟨U₀, hU₀, V₀, hV₀, hne, hLip⟩ :=
      finiteDim_setDistFun_lipschitz_of_coderivative_bound hF hxy (by linarith) hbound
    refine ⟨Filter.Eventually.mono hU₀ hne, U₀ ×ˢ V₀,
      mem_nhds_prod_iff.2 ⟨U₀, hU₀, V₀, hV₀, Subset.rfl⟩, fun p hp p' hp' ↦ ?_⟩
    have h1 := hLip p.1 hp.1 p'.1 hp'.1 p.2 hp.2 p'.2 hp'.2
    nlinarith [norm_nonneg (p.2 - p'.2)]
  · rintro ⟨hne, W, hW, hLip⟩
    obtain ⟨U_ne, hU_ne_sub, hU_ne_open, hxBar_ne⟩ := _root_.eventually_nhds_iff.1 hne
    refine ⟨(U_ne ×ˢ Set.univ) ∩ interior W,
      Filter.inter_mem
        (mem_nhds_prod_iff.2 ⟨U_ne, hU_ne_open.mem_nhds hxBar_ne, Set.univ, univ_mem, Subset.rfl⟩)
        (interior_mem_nhds.2 hW),
      fun p hp u v hu ↦ finiteDim_coderivative_bound_of_setDistFun_lipschitz hF
        (_root_.eventually_nhds_iff.2 ⟨U_ne, hU_ne_sub, hU_ne_open, hp.2.1.1⟩) (by linarith)
        ⟨interior W, isOpen_interior.mem_nhds hp.2.2,
          fun q hq q' hq' ↦ hLip q (interior_subset hq) q' (interior_subset hq')⟩ u v hu⟩

/-- Where `F` has nonempty values near `p.fst`, the limiting subdifferentials of `setDistEReal F`
and `(setDistFun F : EReal)` agree. -/
theorem innerLimitingSubdiff_setDistEReal_eq_setDistFun
    {F : H₁ → Set H₂} {p : WithLp 2 (H₁ × H₂)}
    (hne : ∀ᶠ x in 𝓝 p.fst, (F x).Nonempty) :
    VariationalAnalysis.innerLimitingSubdiff (fun q : WithLp 2 (H₁ × H₂) ↦
        setDistEReal F (WithLp.ofLp q)) p =
      VariationalAnalysis.innerLimitingSubdiff (fun q : WithLp 2 (H₁ × H₂) ↦
        (setDistFun F (WithLp.ofLp q) : EReal)) p := by
  refine VariationalAnalysis.innerLimitingSubdiff_congr_nhds ?_
  have hfst : Continuous (fun q : WithLp 2 (H₁ × H₂) ↦ q.fst) :=
    (ContinuousLinearMap.fst ℝ H₁ H₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap |>.continuous
  filter_upwards [(hfst.tendsto p).eventually hne] with q hq
  exact setDistEReal_of_nonempty hq _

end Papers.arxiv_2311_18370
