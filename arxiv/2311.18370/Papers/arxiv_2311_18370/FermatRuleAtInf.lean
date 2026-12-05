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
public import Papers.arxiv_2311_18370.CoderivativesAtInf

import Papers.arxiv_2311_18370.FiniteDimSubdiffGraph

/-!
# Fermat's Rule at Infinity for Set-Valued Optimization

Necessary optimality conditions at infinity (Theorem 5.2) for weak efficient values in
finite-dimensional set-valued optimization from Section 5 of Kim, Pham, Tung, and Tuyen
(`arXiv:2311.18370`), verified under standard Lean axioms:

- `Papers.arxiv_2311_18370.fermat_rule_atInf_univ`: unconstrained Fermat rule at infinity
  (Case 1 of Theorem 5.2).
- `Papers.arxiv_2311_18370.fermat_rule_atInf`: constrained Fermat rule at infinity
  (Theorem 5.2) under the constraint qualification
  `coderivativeAtInf F yBar 0 ∩ (-normalConeSetAtInf Ω) = {0}`.

## Main declarations

- `Papers.arxiv_2311_18370.fermat_rule_atInf_univ`
- `Papers.arxiv_2311_18370.fermat_rule_atInf`

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.18370`):
- Section 5 (`\label{Fermatatinfinity}`, lines 1146–1335): Theorem 5.2 (Case 1 and Case 2).
-/

public section

namespace Papers.arxiv_2311_18370

open Filter Set Metric
open scoped Topology Pointwise InnerProductSpace

/-! ### Local Variational and Product Subdifferential Helpers -/

section Helpers

private lemma withLp2_norm_fst_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] (a : H₁) :
    ‖WithLp.toLp 2 (a, (0 : H₂))‖ = ‖a‖ := by
  have hsq : ‖WithLp.toLp 2 (a, (0 : H₂))‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (a, (0 : H₂))), norm_nonneg a]

private lemma withLp2_norm_zero_snd {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] (b : H₂) :
    ‖WithLp.toLp 2 ((0 : H₁), b)‖ = ‖b‖ := by
  have hsq : ‖WithLp.toLp 2 ((0 : H₁), b)‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : H₁), b)), norm_nonneg b]

private lemma withLp2_norm_fst_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] (q : WithLp 2 (H₁ × H₂)) :
    ‖q.fst‖ ≤ ‖q‖ := by
  have hsq : ‖q‖ ^ 2 = ‖q.fst‖ ^ 2 + ‖q.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 q
  nlinarith [sq_nonneg ‖q.snd‖, norm_nonneg q.fst, norm_nonneg q]

private lemma withLp2_norm_snd_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] (q : WithLp 2 (H₁ × H₂)) :
    ‖q.snd‖ ≤ ‖q‖ := by
  have hsq : ‖q‖ ^ 2 = ‖q.fst‖ ^ 2 + ‖q.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 q
  nlinarith [sq_nonneg ‖q.fst‖, norm_nonneg q.snd, norm_nonneg q]

private lemma mem_innerFrechetSubdiff_comp_snd_sub {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {f : H₂ → EReal} {yBar : H₂} {p₀ w : WithLp 2 (H₁ × H₂)}
    (hw : w ∈ VariationalAnalysis.innerFrechetSubdiff
      (fun p : WithLp 2 (H₁ × H₂) ↦ f (p.snd - yBar)) p₀) :
    w.fst = 0 ∧
      w.snd ∈ VariationalAnalysis.innerFrechetSubdiff f (p₀.snd - yBar) := by
  rcases VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 hw with
    ⟨hbot, htop, hineq⟩
  constructor
  · by_contra hne
    have hwn : 0 < ‖w.fst‖ := norm_pos_iff.2 hne
    obtain ⟨δ, hδ, hδ_ineq⟩ := hineq (‖w.fst‖ / 2) (half_pos hwn)
    let t : ℝ := min (δ / 2) 1 / ‖w.fst‖
    have ht_pos : 0 < t := div_pos (lt_min (half_pos hδ) one_pos) hwn
    let h : H₁ := t • w.fst
    have hh_norm : ‖h‖ = min (δ / 2) 1 := by
      dsimp [h, t]
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le,
        div_mul_cancel₀ _ hwn.ne']
    have hh_lt : ‖h‖ < δ := by
      rw [hh_norm]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    let p' : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (p₀.fst + h, p₀.snd)
    have hp'_sub : p' - p₀ = WithLp.toLp 2 (h, (0 : H₂)) :=
      WithLp.ofLp_injective (p := 2) (Prod.ext (add_sub_cancel_left _ _) (sub_self _))
    have hp'_norm : ‖p' - p₀‖ = ‖h‖ := by
      rw [hp'_sub, withLp2_norm_fst_zero]
    have hle := hδ_ineq p' (by rwa [hp'_norm])
    have hp'_snd : p'.snd - yBar = p₀.snd - yBar := rfl
    have hinner : ⟪w, p' - p₀⟫_ℝ = ⟪w.fst, h⟫_ℝ := by
      rw [hp'_sub, WithLp.prod_inner_apply, inner_zero_right, add_zero]
      rfl
    rw [hp'_snd] at hle
    conv_rhs at hle => rw [← EReal.coe_toReal htop hbot]
    rw [EReal.coe_le_coe_iff, hinner, hp'_norm] at hle
    have hww : ⟪w.fst, h⟫_ℝ = t * ‖w.fst‖ ^ 2 := by
      dsimp [h]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hle' : t * ‖w.fst‖ ^ 2 ≤ (‖w.fst‖ / 2) * ‖h‖ := by linarith
    have hnorm_prod : ‖h‖ = t * ‖w.fst‖ := by
      dsimp [h]
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    rw [hnorm_prod] at hle'
    have hmul : ‖w.fst‖ ^ 2 ≤ (‖w.fst‖ / 2) * ‖w.fst‖ := by nlinarith
    nlinarith
  · refine VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.2 ⟨hbot, htop, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hδ_ineq⟩ := hineq ε hε
    refine ⟨δ, hδ, fun y' hy' ↦ ?_⟩
    let p' : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (p₀.fst, y' + yBar)
    have hp'_sub : p' - p₀ = WithLp.toLp 2 ((0 : H₁), y' - (p₀.snd - yBar)) :=
      WithLp.ofLp_injective (p := 2) (Prod.ext (sub_self _) (by dsimp [p']; abel))
    have hp'_norm : ‖p' - p₀‖ = ‖y' - (p₀.snd - yBar)‖ := by
      rw [hp'_sub, withLp2_norm_zero_snd]
    have hle := hδ_ineq p' (by rwa [hp'_norm])
    have hinner : ⟪w, p' - p₀⟫_ℝ = ⟪w.snd, y' - (p₀.snd - yBar)⟫_ℝ := by
      rw [hp'_sub, WithLp.prod_inner_apply, inner_zero_right, zero_add]
      rfl
    have hp'_snd : p'.snd - yBar = y' := by dsimp [p']; abel
    rwa [hinner, hp'_norm, hp'_snd] at hle

private lemma mem_innerLimitingSubdiff_comp_snd_sub {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {f : H₂ → EReal} {yBar : H₂} {p₀ q : WithLp 2 (H₁ × H₂)}
    (hq : q ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun p : WithLp 2 (H₁ × H₂) ↦ f (p.snd - yBar)) p₀) :
    q.fst = 0 ∧
      q.snd ∈ VariationalAnalysis.innerLimitingSubdiff f (p₀.snd - yBar) := by
  rcases VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 hq with
    ⟨hbot, htop, uk, dk, hdk, huk_lim, hval_lim, hdk_lim⟩
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  have hfst_cont : Continuous (fun p : WithLp 2 (H₁ × H₂) ↦ p.fst) :=
    continuous_fst.comp e.continuous
  have hsnd_cont : Continuous (fun p : WithLp 2 (H₁ × H₂) ↦ p.snd) :=
    continuous_snd.comp e.continuous
  have hdk_fst : (fun n ↦ (dk n).fst) = fun _ ↦ (0 : H₁) :=
    funext fun n ↦ (mem_innerFrechetSubdiff_comp_snd_sub (hdk n)).1
  have hq_fst_lim : Tendsto (fun n ↦ (dk n).fst) atTop (𝓝 q.fst) :=
    (hfst_cont.tendsto q).comp hdk_lim
  rw [hdk_fst] at hq_fst_lim
  refine ⟨tendsto_nhds_unique hq_fst_lim tendsto_const_nhds, ?_⟩
  refine VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.2
    ⟨hbot, htop, fun n ↦ (uk n).snd - yBar, fun n ↦ (dk n).snd,
      fun n ↦ (mem_innerFrechetSubdiff_comp_snd_sub (hdk n)).2,
      ((hsnd_cont.tendsto p₀).comp huk_lim).sub tendsto_const_nhds,
      hval_lim, (hsnd_cont.tendsto q).comp hdk_lim⟩

private lemma lowerSemicontinuous_indicatorEReal_add_coe {E : Type*}
    [TopologicalSpace E] {G : Set E} (hG : IsClosed G) {ψ : E → ℝ} (hψ : Continuous ψ) :
    LowerSemicontinuous (fun p ↦ indicatorEReal G p + (ψ p : EReal)) := by
  classical
  have heq : (fun p ↦ indicatorEReal G p + (ψ p : EReal)) =
      fun p ↦ if p ∈ G then (ψ p : EReal) else ⊤ := by
    ext p
    by_cases hp : p ∈ G
    · simp [hp]
    · simp [hp, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  rw [heq]
  intro x a hax
  by_cases hx : x ∈ G
  · simp only [hx, ↓reduceIte] at hax
    have hev : ∀ᶠ y in 𝓝 x, a < (ψ y : EReal) :=
      ((EReal.continuous_coe_iff.2 hψ).tendsto x).eventually (Ioi_mem_nhds hax)
    filter_upwards [hev] with y hy
    by_cases hyG : y ∈ G
    · simpa [hyG] using hy
    · simp only [hyG, ↓reduceIte]
      exact lt_of_lt_of_le hax le_top
  · simp only [hx, ↓reduceIte] at hax
    filter_upwards [hG.isOpen_compl.mem_nhds hx] with y hy
    have hyG : y ∉ G := hy
    simpa [hyG] using hax

private lemma lowerSemicontinuous_indicatorEReal {E : Type*}
    [TopologicalSpace E] {G : Set E} (hG : IsClosed G) :
    LowerSemicontinuous (indicatorEReal G) := by
  simpa only [EReal.coe_zero, add_zero] using
    lowerSemicontinuous_indicatorEReal_add_coe hG
      (continuous_const : Continuous fun _ : E ↦ (0 : ℝ))

private lemma norm_le_of_lipschitzWith_mem_subdiff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {L : NNReal} (hLip : LipschitzWith L g) {x w : E}
    (hw : w ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g z : EReal)) x) :
    ‖w‖ ≤ (L : ℝ) := by
  have hg : ∀ z ∈ (univ : Set E), VariationalAnalysis.IsLocallyLipschitzAt g z := fun z _ ↦
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hLip.locallyLipschitz z
  have hLipOn : LipschitzOnWith (Real.toNNReal (L : ℝ)) g univ := by
    rw [Real.toNNReal_coe, lipschitzOnWith_univ]
    exact hLip
  exact (finiteDim_lipschitzOn_iff_subdiff_bound isOpen_univ convex_univ hg L.coe_nonneg).1
    hLipOn x (mem_univ x) w hw

private lemma exists_coderivativeAtInf_of_approx_normal {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → Set H₂} {K : Set H₂} {yBar e : H₂} {L : NNReal}
    (xk : ℕ → H₁) (yk : ℕ → H₂) (uk : ℕ → H₁) (wk ck : ℕ → H₂)
    (hmem : ∀ k, (uk k, wk k - ck k) ∈ prodLimitingNormalCone (SetValuedMap.graph F) (xk k, yk k))
    (hx_inf : Tendsto (fun k ↦ ‖xk k‖) atTop atTop)
    (hy_lim : Tendsto yk atTop (𝓝 yBar))
    (hu_lim : Tendsto uk atTop (𝓝 (0 : H₁)))
    (hw_lim : Tendsto wk atTop (𝓝 (0 : H₂)))
    (hc_pol : ∀ k, ck k ∈ posPolarCone K)
    (hc_e : ∀ k, ⟪ck k, e⟫_ℝ = 1)
    (hc_bdd : ∀ k, ‖ck k‖ ≤ (L : ℝ)) :
    ∃ cStar ∈ posPolarCone K \ {0}, (0 : H₁) ∈ coderivativeAtInf F yBar cStar := by
  have hc_ball : ∀ k, ck k ∈ Metric.closedBall (0 : H₂) (L : ℝ) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hc_bdd k
  obtain ⟨cStar, _, φ, hφ, hc_lim⟩ :=
    (isCompact_closedBall (0 : H₂) (L : ℝ)).isSeqCompact hc_ball
  have hc_mem : cStar ∈ posPolarCone K :=
    (isClosed_posPolarCone K).mem_of_tendsto hc_lim (.of_forall fun m ↦ hc_pol (φ m))
  have hc_e_lim : ⟪cStar, e⟫_ℝ = 1 := by
    have ht : Tendsto (fun m ↦ ⟪ck (φ m), e⟫_ℝ) atTop (𝓝 ⟪cStar, e⟫_ℝ) :=
      ((continuous_id.inner continuous_const).tendsto cStar).comp hc_lim
    have hconst : (fun m ↦ ⟪ck (φ m), e⟫_ℝ) = fun _ ↦ (1 : ℝ) := funext fun m ↦ hc_e (φ m)
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hc_ne : cStar ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hc_e_lim
    norm_num at hc_e_lim
  refine ⟨cStar, ⟨hc_mem, hc_ne⟩, ?_⟩
  rw [mem_coderivativeAtInf_iff, mem_normalConeAtInf_iff_exists_limiting]
  refine ⟨xk ∘ φ, yk ∘ φ, uk ∘ φ, fun m ↦ wk (φ m) - ck (φ m), fun m ↦ hmem (φ m),
    hx_inf.comp hφ.tendsto_atTop, hy_lim.comp hφ.tendsto_atTop,
    hu_lim.comp hφ.tendsto_atTop, ?_⟩
  simpa using (hw_lim.comp hφ.tendsto_atTop).sub hc_lim

private lemma tendsto_norm_atTop_of_seq_graph_notMem_image {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [ProperSpace H₁] [TopologicalSpace H₂]
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F)) {yBar : H₂}
    (hnot : yBar ∉ SetValuedMap.image F Set.univ)
    {xk : ℕ → H₁} {yk : ℕ → H₂} (hmem : ∀ k, (xk k, yk k) ∈ SetValuedMap.graph F)
    (hy_lim : Tendsto yk atTop (𝓝 yBar)) :
    Tendsto (fun k ↦ ‖xk k‖) atTop atTop := by
  by_contra hnt
  rw [tendsto_atTop_atTop] at hnt
  push Not at hnt
  rcases hnt with ⟨R, hR⟩
  have hfreq : ∃ᶠ k in atTop, ‖xk k‖ < R :=
    Filter.frequently_atTop.2 fun N ↦ let ⟨k, hk, hlt⟩ := hR N; ⟨k, hk, hlt⟩
  obtain ⟨φ, hφ, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hx_ball : ∀ j, xk (φ j) ∈ Metric.closedBall (0 : H₁) R := fun j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hφ_lt j).le
  obtain ⟨xStar, _, ψ, hψ, hx_lim⟩ :=
    (isCompact_closedBall (0 : H₁) R).isSeqCompact hx_ball
  have hy_sub : Tendsto (fun i ↦ yk (φ (ψ i))) atTop (𝓝 yBar) :=
    hy_lim.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hxy_mem : (xStar, yBar) ∈ SetValuedMap.graph F :=
    hF.mem_of_tendsto (hx_lim.prodMk_nhds hy_sub) (.of_forall fun i ↦ hmem (φ (ψ i)))
  exact hnot
    (SetValuedMap.mem_image_iff.2 ⟨xStar, mem_univ xStar, SetValuedMap.mem_graph_iff.1 hxy_mem⟩)

end Helpers

/-! ### Main Theorems: Fermat's Rule at Infinity (Theorem 5.2) -/

/-- **Unconstrained Fermat rule at infinity (Theorem 5.2, Case 1, `main.tex:1226-1301`)**:
If `F : H₁ → Set H₂` has closed graph, `K` is a proper pointed closed convex cone with nonempty
interior, and `yBar ∈ cl F(univ) \ F(univ)` is a weak efficient value on `univ`, then there exists
`cStar ∈ posPolarCone K \ {0}` such that `(0 : H₁) ∈ coderivativeAtInf F yBar cStar`. -/
theorem fermat_rule_atInf_univ
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F))
    {K : Set H₂} (hK : IsPointedClosedConvexCone K)
    {yBar : H₂} (hweak : IsWeakEfficientValue F Set.univ K yBar)
    (hnot : yBar ∉ SetValuedMap.image F Set.univ) :
    ∃ cStar ∈ posPolarCone K \ {0}, (0 : H₁) ∈ coderivativeAtInf F yBar cStar := by
  classical
  rw [isWeakEfficientValue_iff] at hweak
  rcases hweak with ⟨hy_cl, hdisj⟩
  obtain ⟨yk, hyk_img, hyk_lim⟩ := mem_closure_iff_seq_limit.1 hy_cl
  choose xk _ hxk_mem using fun k ↦ SetValuedMap.mem_image_iff.1 (hyk_img k)
  have hmem_graph : ∀ k, (xk k, yk k) ∈ SetValuedMap.graph F := fun k ↦
    SetValuedMap.mem_graph_iff.2 (hxk_mem k)
  have hx_inf : Tendsto (fun k ↦ ‖xk k‖) atTop atTop :=
    tendsto_norm_atTop_of_seq_graph_notMem_image hF hnot hmem_graph hyk_lim
  obtain ⟨e, he⟩ := (isPointedClosedConvexCone_iff.1 hK).2.2.2.1
  let φ : H₂ → ℝ := gerstewitzFun K e
  obtain ⟨L, _, hφ_lip⟩ := gerstewitz_lipschitz hK he
  let G : Set (WithLp 2 (H₁ × H₂)) := WithLp.ofLp ⁻¹' SetValuedMap.graph F
  let eLp := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  have hG_cl : IsClosed G := by
    change IsClosed (eLp ⁻¹' SetValuedMap.graph F)
    exact hF.preimage eLp.continuous
  let ψ : WithLp 2 (H₁ × H₂) → ℝ := fun p ↦ φ (p.snd - yBar)
  have hψ_nonneg : ∀ p ∈ G, 0 ≤ ψ p := by
    intro p hp
    by_contra hlt
    rw [not_le] at hlt
    have hint : yBar - p.snd ∈ interior K := by
      have h1 := (gerstewitzFun_lt_iff hK he (y := p.snd - yBar) (r := 0)).1 hlt
      simpa using h1
    have himg : p.snd ∈ (fun y ↦ yBar - y) '' interior K :=
      ⟨yBar - p.snd, hint, by abel⟩
    have himgF : p.snd ∈ SetValuedMap.image F Set.univ :=
      SetValuedMap.mem_image_iff.2 ⟨p.fst, mem_univ _, SetValuedMap.mem_graph_iff.1 hp⟩
    exact Set.disjoint_left.1 hdisj himg himgF
  have hψ_lip : LipschitzWith L ψ := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    calc dist (ψ p) (ψ q)
        ≤ (L : ℝ) * dist (p.snd - yBar) (q.snd - yBar) := hφ_lip.dist_le_mul _ _
      _ = (L : ℝ) * ‖(p - q).snd‖ := by
          rw [dist_eq_norm, sub_sub_sub_cancel_right]
          rfl
      _ ≤ (L : ℝ) * ‖p - q‖ :=
          mul_le_mul_of_nonneg_left (withLp2_norm_snd_le (p - q)) L.coe_nonneg
      _ = (L : ℝ) * dist p q := by rw [dist_eq_norm]
  have hψ_locLip : ∀ p : WithLp 2 (H₁ × H₂), VariationalAnalysis.IsLocallyLipschitzAt ψ p :=
    fun p ↦ VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      hψ_lip.locallyLipschitz p
  let Φ : WithLp 2 (H₁ × H₂) → EReal := fun p ↦ indicatorEReal G p + (ψ p : EReal)
  have hΦ_lsc : LowerSemicontinuous Φ :=
    lowerSemicontinuous_indicatorEReal_add_coe hG_cl hψ_lip.continuous
  have hΦ_nonneg : ∀ p, ((0 : ℝ) : EReal) ≤ Φ p := fun p ↦ by
    by_cases hp : p ∈ G
    · dsimp [Φ]
      rw [indicatorEReal_of_mem hp, zero_add]
      exact EReal.coe_nonneg.2 (hψ_nonneg p hp)
    · dsimp [Φ]
      rw [indicatorEReal_of_notMem hp, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  let pk : ℕ → WithLp 2 (H₁ × H₂) := fun k ↦ WithLp.toLp 2 (xk k, yk k)
  have hpk_G : ∀ k, pk k ∈ G := hmem_graph
  have hψ_pk_lim : Tendsto (fun k ↦ ψ (pk k)) atTop (𝓝 (0 : ℝ)) := by
    have hsub : Tendsto (fun k ↦ yk k - yBar) atTop (𝓝 (0 : H₂)) := by
      simpa only [sub_self] using hyk_lim.sub (tendsto_const_nhds (x := yBar))
    have hc : Tendsto (fun k ↦ φ (yk k - yBar)) atTop (𝓝 (φ 0)) :=
      (hφ_lip.continuous.tendsto 0).comp hsub
    have hzero : φ 0 = 0 := gerstewitzFun_zero hK he
    rw [hzero] at hc
    exact hc
  by_cases hfreq : ∃ᶠ k in atTop, ψ (pk k) = 0
  · obtain ⟨σ, hσ, hσ_zero⟩ := Filter.extraction_of_frequently_atTop hfreq
    let pBar : ℕ → WithLp 2 (H₁ × H₂) := fun j ↦ pk (σ j)
    have hpBar_G : ∀ j, pBar j ∈ G := fun j ↦ hpk_G (σ j)
    have hstep : ∀ j, ∃ cStar : H₂,
        cStar ∈ posPolarCone K ∧ ⟪cStar, e⟫_ℝ = 1 ∧ ‖cStar‖ ≤ (L : ℝ) ∧
        ((0 : H₁), -cStar) ∈ prodLimitingNormalCone (SetValuedMap.graph F)
          ((pBar j).fst, (pBar j).snd) := fun j ↦ by
      have hmin : IsLocalMin Φ (pBar j) := Filter.Eventually.of_forall fun z ↦ by
        have hz : ((0 : ℝ) : EReal) ≤ Φ z := hΦ_nonneg z
        have hp0 : Φ (pBar j) = ((0 : ℝ) : EReal) := by
          dsimp [Φ]
          rw [indicatorEReal_of_mem (hpBar_G j), zero_add, hσ_zero j]
          rfl
        rwa [hp0]
      have h0_sub : (0 : WithLp 2 (H₁ × H₂)) ∈
          VariationalAnalysis.innerLimitingSubdiff Φ (pBar j) :=
        fermat_rule_localMin
          (by
            dsimp [Φ]
            rw [indicatorEReal_of_mem (hpBar_G j), zero_add]
            exact EReal.coe_ne_bot _)
          (by
            dsimp [Φ]
            rw [indicatorEReal_of_mem (hpBar_G j), zero_add]
            exact EReal.coe_ne_top _)
          hmin
      have hG_lsc :
          VariationalAnalysis.IsLocallyLowerSemicontinuousAt (indicatorEReal G) (pBar j) :=
        (lowerSemicontinuous_indicatorEReal hG_cl).isLocallyLowerSemicontinuousAt
          (by rw [indicatorEReal_of_mem (hpBar_G j)]; exact EReal.zero_ne_bot)
          (by rw [indicatorEReal_of_mem (hpBar_G j)]; exact EReal.zero_ne_top)
      have hsum_sub := subdiff_add_coe_subset hG_lsc (hψ_locLip (pBar j)) h0_sub
      rcases hsum_sub with ⟨v, hv, q, hq, hvq⟩
      rw [(subdiff_indicatorEReal_eq_normalCone (hpBar_G j)).1] at hv
      have hq' : q ∈ VariationalAnalysis.innerLimitingSubdiff
          (fun p : WithLp 2 (H₁ × H₂) ↦ (φ (p.snd - yBar) : EReal)) (pBar j) := hq
      obtain ⟨hq_fst, hq_snd⟩ :=
        mem_innerLimitingSubdiff_comp_snd_sub (f := fun z ↦ (φ z : EReal)) hq'
      have hq_snd' : q.snd ∈ VariationalAnalysis.innerLimitingSubdiff
          (fun z ↦ (gerstewitzFun K e z : EReal)) ((pBar j).snd - yBar) := hq_snd
      have hc_spec := gerstewitz_subdiff_eq hK he ((pBar j).snd - yBar)
      have hq_mem : q.snd ∈ {cStar ∈ posPolarCone K |
          ⟪cStar, e⟫_ℝ = 1 ∧
          ⟪cStar, (pBar j).snd - yBar⟫_ℝ = gerstewitzFun K e ((pBar j).snd - yBar)} := by
        rwa [← hc_spec]
      have hq_norm : ‖q.snd‖ ≤ (L : ℝ) := norm_le_of_lipschitzWith_mem_subdiff hφ_lip hq_snd'
      have hv_eq : v = WithLp.toLp 2 ((0 : H₁), -q.snd) := by
        have hv' : v = -q := eq_neg_of_add_eq_zero_left hvq
        rw [hv']
        exact WithLp.ofLp_injective (p := 2) (Prod.ext (by simp [hq_fst]) rfl)
      have hv_norm : ((0 : H₁), -q.snd) ∈ prodLimitingNormalCone (SetValuedMap.graph F)
          ((pBar j).fst, (pBar j).snd) := by
        have hp_eta : WithLp.toLp 2 ((pBar j).fst, (pBar j).snd) = pBar j :=
          WithLp.ofLp_injective (p := 2) rfl
        rw [mem_prodLimitingNormalCone_iff_withLp, ← hv_eq, hp_eta]
        exact hv
      exact ⟨q.snd, hq_mem.1, hq_mem.2.1, hq_norm, hv_norm⟩
    choose ck hc_pol hc_e hc_bdd hnorm using hstep
    exact exists_coderivativeAtInf_of_approx_normal (fun j ↦ (pBar j).fst) (fun j ↦ (pBar j).snd)
      (fun _ ↦ 0) (fun _ ↦ 0) ck (fun j ↦ by simpa using hnorm j)
      (hx_inf.comp hσ.tendsto_atTop) (hyk_lim.comp hσ.tendsto_atTop)
      tendsto_const_nhds tendsto_const_nhds hc_pol hc_e hc_bdd
  · rw [Filter.not_frequently] at hfreq
    obtain ⟨N, hN⟩ := eventually_atTop.1 hfreq
    let p' : ℕ → WithLp 2 (H₁ × H₂) := fun j ↦ pk (j + N)
    let ε : ℕ → ℝ := fun j ↦ ψ (p' j)
    have hε_pos : ∀ j, 0 < ε j := fun j ↦
      lt_of_le_of_ne (hψ_nonneg (p' j) (hpk_G (j + N)))
        (Ne.symm (hN (j + N) (Nat.le_add_left N j)))
    have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := hψ_pk_lim.comp (tendsto_add_atTop_nat N)
    have hekeland : ∀ j : ℕ, ∃ pBar : WithLp 2 (H₁ × H₂),
        Φ pBar ≠ ⊤ ∧ dist pBar (p' j) ≤ Real.sqrt (ε j) ∧
        ∀ z : WithLp 2 (H₁ × H₂), z ≠ pBar →
          Φ pBar < Φ z + (((Real.sqrt (ε j)) * dist z pBar : ℝ) : EReal) := fun j ↦ by
      have hδ : 0 < Real.sqrt (ε j) := Real.sqrt_pos.2 (hε_pos j)
      have hx0 : Φ (p' j) ≤ ((0 : ℝ) : EReal) + (ε j : EReal) := by
        dsimp [Φ, ε]
        rw [indicatorEReal_of_mem (hpk_G (j + N)), zero_add]
      obtain ⟨pBar, htop, hdist, _, hstrict⟩ :=
        ekeland_variational_principle hΦ_lsc hΦ_nonneg (hε_pos j) hδ hx0
      have hdiv : ε j / Real.sqrt (ε j) = Real.sqrt (ε j) :=
        (div_eq_iff hδ.ne').2 (Real.mul_self_sqrt (hε_pos j).le).symm
      rw [hdiv] at hstrict
      exact ⟨pBar, htop, hdist, hstrict⟩
    choose pBar hpBar_top hpBar_dist hpBar_strict using hekeland
    have hpBar_G : ∀ j, pBar j ∈ G := fun j ↦ by
      by_contra hnotG
      apply hpBar_top j
      dsimp [Φ]
      rw [indicatorEReal_of_notMem hnotG, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    have hsqrt_lim : Tendsto (fun j ↦ Real.sqrt (ε j)) atTop (𝓝 (0 : ℝ)) := by
      rw [← Real.sqrt_zero]
      exact (Real.continuous_sqrt.tendsto 0).comp hε_lim
    have hpBar_x_inf : Tendsto (fun j ↦ ‖(pBar j).fst‖) atTop atTop := by
      have h1 : Tendsto (fun j ↦ ‖(p' j).fst‖ + (-Real.sqrt (ε j))) atTop atTop :=
        (hx_inf.comp (tendsto_add_atTop_nat N)).atTop_add hsqrt_lim.neg
      refine tendsto_atTop_mono (fun j ↦ ?_) h1
      have hdiff : ‖(p' j).fst‖ - ‖(pBar j).fst‖ ≤ ‖(pBar j - p' j).fst‖ := by
        change ‖(p' j).fst‖ - ‖(pBar j).fst‖ ≤ ‖(pBar j).fst - (p' j).fst‖
        rw [norm_sub_rev]
        exact norm_sub_norm_le (p' j).fst (pBar j).fst
      have hle : ‖(pBar j - p' j).fst‖ ≤ Real.sqrt (ε j) :=
        (withLp2_norm_fst_le (pBar j - p' j)).trans (by simpa [dist_eq_norm] using hpBar_dist j)
      linarith
    have hpBar_y_lim : Tendsto (fun j ↦ (pBar j).snd) atTop (𝓝 yBar) := by
      have hp'_y_lim : Tendsto (fun j ↦ ‖(p' j).snd - yBar‖) atTop (𝓝 (0 : ℝ)) :=
        tendsto_iff_norm_sub_tendsto_zero.1 (hyk_lim.comp (tendsto_add_atTop_nat N))
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) (by simpa only [add_zero] using hsqrt_lim.add hp'_y_lim))
      have htri := norm_add_le ((pBar j).snd - (p' j).snd) ((p' j).snd - yBar)
      rw [sub_add_sub_cancel] at htri
      have hle : ‖(pBar j).snd - (p' j).snd‖ ≤ Real.sqrt (ε j) :=
        (withLp2_norm_snd_le (pBar j - p' j)).trans (by simpa [dist_eq_norm] using hpBar_dist j)
      linarith
    have hstep : ∀ j, ∃ (u : H₁) (w2 cStar : H₂),
        ‖u‖ ≤ Real.sqrt (ε j) ∧ ‖w2‖ ≤ Real.sqrt (ε j) ∧
        cStar ∈ posPolarCone K ∧ ⟪cStar, e⟫_ℝ = 1 ∧ ‖cStar‖ ≤ (L : ℝ) ∧
        (u, w2 - cStar) ∈ prodLimitingNormalCone (SetValuedMap.graph F)
          ((pBar j).fst, (pBar j).snd) := fun j ↦ by
      let gNorm : WithLp 2 (H₁ × H₂) → ℝ := fun z ↦ Real.sqrt (ε j) * ‖z - pBar j‖
      have hmin : IsLocalMin (fun z ↦ Φ z + (gNorm z : EReal)) (pBar j) :=
        Filter.Eventually.of_forall fun z ↦ by
          by_cases hz : z = pBar j
          · subst hz; simp [gNorm]
          · have hlt := hpBar_strict j z hz
            dsimp [gNorm]
            rw [dist_eq_norm] at hlt
            simpa [gNorm] using hlt.le
      have hpBar_bot : Φ (pBar j) ≠ ⊥ := by
        dsimp [Φ]; rw [indicatorEReal_of_mem (hpBar_G j), zero_add]; exact EReal.coe_ne_bot _
      have h0_sub : (0 : WithLp 2 (H₁ × H₂)) ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ Φ z + (gNorm z : EReal)) (pBar j) :=
        fermat_rule_localMin
          (by simp [gNorm, hpBar_bot])
          (by simp [gNorm, hpBar_top j])
          hmin
      have hgNorm_lip : LipschitzWith (Real.toNNReal (Real.sqrt (ε j))) gNorm := by
        refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
        rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.dist_eq, dist_eq_norm]
        dsimp [gNorm]
        rw [← mul_sub]
        calc |Real.sqrt (ε j) * (‖z₁ - pBar j‖ - ‖z₂ - pBar j‖)|
            = Real.sqrt (ε j) * |‖z₁ - pBar j‖ - ‖z₂ - pBar j‖| := by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          _ ≤ Real.sqrt (ε j) * ‖(z₁ - pBar j) - (z₂ - pBar j)‖ :=
              mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg _)
          _ = Real.sqrt (ε j) * ‖z₁ - z₂‖ := by rw [sub_sub_sub_cancel_right]
      have hgNorm_locLip : VariationalAnalysis.IsLocallyLipschitzAt gNorm (pBar j) :=
        VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
          hgNorm_lip.locallyLipschitz (pBar j)
      have hsum₁ := subdiff_add_coe_subset (hΦ_lsc.isLocallyLowerSemicontinuousAt hpBar_bot
        (hpBar_top j)) hgNorm_locLip h0_sub
      rcases hsum₁ with ⟨a, ha, w, hw, haw⟩
      have hw_norm : ‖w‖ ≤ Real.sqrt (ε j) := by
        simpa [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using
          norm_le_of_lipschitzWith_mem_subdiff hgNorm_lip hw
      have hG_lsc :
          VariationalAnalysis.IsLocallyLowerSemicontinuousAt (indicatorEReal G) (pBar j) :=
        (lowerSemicontinuous_indicatorEReal hG_cl).isLocallyLowerSemicontinuousAt
          (by rw [indicatorEReal_of_mem (hpBar_G j)]; exact EReal.zero_ne_bot)
          (by rw [indicatorEReal_of_mem (hpBar_G j)]; exact EReal.zero_ne_top)
      have hsum₂ := subdiff_add_coe_subset hG_lsc (hψ_locLip (pBar j)) ha
      rcases hsum₂ with ⟨v, hv, q, hq, hvq⟩
      rw [(subdiff_indicatorEReal_eq_normalCone (hpBar_G j)).1] at hv
      have hq' : q ∈ VariationalAnalysis.innerLimitingSubdiff
          (fun p : WithLp 2 (H₁ × H₂) ↦ (φ (p.snd - yBar) : EReal)) (pBar j) := hq
      obtain ⟨hq_fst, hq_snd⟩ :=
        mem_innerLimitingSubdiff_comp_snd_sub (f := fun z ↦ (φ z : EReal)) hq'
      have hq_snd' : q.snd ∈ VariationalAnalysis.innerLimitingSubdiff
          (fun z ↦ (gerstewitzFun K e z : EReal)) ((pBar j).snd - yBar) := hq_snd
      have hc_spec := gerstewitz_subdiff_eq hK he ((pBar j).snd - yBar)
      have hq_mem : q.snd ∈ {cStar ∈ posPolarCone K |
          ⟪cStar, e⟫_ℝ = 1 ∧
          ⟪cStar, (pBar j).snd - yBar⟫_ℝ = gerstewitzFun K e ((pBar j).snd - yBar)} := by
        rwa [← hc_spec]
      have hq_norm : ‖q.snd‖ ≤ (L : ℝ) := norm_le_of_lipschitzWith_mem_subdiff hφ_lip hq_snd'
      have hv_eq : v = WithLp.toLp 2 (-w.fst, -w.snd - q.snd) := by
        have hv' : v = -w - q := by
          have h1 : v + q = a := hvq
          have h2 : a + w = 0 := haw
          have hsum : v + q + w = 0 := by rw [h1, h2]
          exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left hsum)
        rw [hv']
        exact WithLp.ofLp_injective (p := 2) (Prod.ext (by simp [hq_fst]) rfl)
      have hv_norm : (-w.fst, -w.snd - q.snd) ∈ prodLimitingNormalCone (SetValuedMap.graph F)
          ((pBar j).fst, (pBar j).snd) := by
        have hp_eta : WithLp.toLp 2 ((pBar j).fst, (pBar j).snd) = pBar j :=
          WithLp.ofLp_injective (p := 2) rfl
        rw [mem_prodLimitingNormalCone_iff_withLp, ← hv_eq, hp_eta]
        exact hv
      exact ⟨-w.fst, -w.snd, q.snd,
        (norm_neg w.fst).symm ▸ (withLp2_norm_fst_le w).trans hw_norm,
        (norm_neg w.snd).symm ▸ (withLp2_norm_snd_le w).trans hw_norm,
        hq_mem.1, hq_mem.2.1, hq_norm, hv_norm⟩
    choose uk wk ck hu_bdd hw_bdd hc_pol hc_e hc_bdd hnorm using hstep
    have hu_lim : Tendsto uk atTop (𝓝 (0 : H₁)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ by simpa using hu_bdd j) hsqrt_lim)
    have hw_lim : Tendsto wk atTop (𝓝 (0 : H₂)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ by simpa using hw_bdd j) hsqrt_lim)
    exact exists_coderivativeAtInf_of_approx_normal (fun j ↦ (pBar j).fst) (fun j ↦ (pBar j).snd)
      uk wk ck hnorm hpBar_x_inf hpBar_y_lim hu_lim hw_lim hc_pol hc_e hc_bdd

/-- **Fermat's rule at infinity (Theorem 5.2, `main.tex:1191-1200`)**:
If `F : H₁ → Set H₂` has closed graph, `Ω ⊆ H₁` is closed, `K ⊆ H₂` is a proper pointed closed
convex cone with nonempty interior, `yBar ∈ cl F(Ω) \ F(Ω)` is a weak efficient value for `(P)`,
and the constraint qualification at infinity `D*F(∞, yBar)(0) ∩ (-N_Ω(∞)) = {0}` holds, then
there exists `cStar ∈ posPolarCone K \ {0}` such that `(0 : H₁) ∈ D*F(∞, yBar)(cStar) + N_Ω(∞)`. -/
theorem fermat_rule_atInf
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F))
    {Ω : Set H₁} (hΩ : IsClosed Ω)
    {K : Set H₂} (hK : IsPointedClosedConvexCone K)
    {yBar : H₂} (hweak : IsWeakEfficientValue F Ω K yBar)
    (hnot : yBar ∉ SetValuedMap.image F Ω)
    (hCQ : coderivativeAtInf F yBar 0 ∩ (-normalConeSetAtInf Ω) = {0}) :
    ∃ cStar ∈ posPolarCone K \ {0},
      (0 : H₁) ∈ coderivativeAtInf F yBar cStar + normalConeSetAtInf Ω := by
  let F' : H₁ → Set H₂ := setValuedAdd F (indicatorMap Ω)
  have hgraph' : SetValuedMap.graph F' = SetValuedMap.graph F ∩ (Ω ×ˢ Set.univ) := by
    ext ⟨x, y⟩
    simp only [F', SetValuedMap.mem_graph_iff, mem_setValuedAdd_iff, mem_indicatorMap_iff,
      mem_inter_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨y₁, hy₁, y₂, ⟨hx, hy₂⟩, hsum⟩ ↦ ⟨by rw [hsum, hy₂, add_zero]; exact hy₁, hx⟩,
      fun ⟨hy, hx⟩ ↦ ⟨y, hy, 0, ⟨hx, rfl⟩, (add_zero y).symm⟩⟩
  have hF' : IsClosed (SetValuedMap.graph F') := by
    rw [hgraph']
    exact hF.inter (hΩ.prod isClosed_univ)
  have himg' : SetValuedMap.image F' Set.univ = SetValuedMap.image F Ω := by
    ext y
    simp only [F', SetValuedMap.mem_image_iff, mem_univ, true_and, mem_setValuedAdd_iff,
      mem_indicatorMap_iff]
    exact ⟨fun ⟨x, y₁, hy₁, y₂, ⟨hx, hy₂⟩, hsum⟩ ↦ ⟨x, hx, by rw [hsum, hy₂, add_zero]; exact hy₁⟩,
      fun ⟨x, hx, hy⟩ ↦ ⟨x, y, hy, 0, ⟨hx, rfl⟩, (add_zero y).symm⟩⟩
  have hweak' : IsWeakEfficientValue F' Set.univ K yBar := by
    rw [isWeakEfficientValue_iff, himg']
    exact isWeakEfficientValue_iff.1 hweak
  have hnot' : yBar ∉ SetValuedMap.image F' Set.univ := by
    rwa [himg']
  obtain ⟨cStar, hcStar, h0_cod⟩ := fermat_rule_atInf_univ hF' hK hweak' hnot'
  have hgraph_ind : IsClosed (SetValuedMap.graph (indicatorMap Ω : H₁ → Set H₂)) := by
    have heq : SetValuedMap.graph (indicatorMap Ω : H₁ → Set H₂) = Ω ×ˢ ({0} : Set H₂) := by
      ext ⟨x, y⟩
      simp
    rw [heq]
    exact hΩ.prod isClosed_singleton
  have hbdd : ∃ (R ρ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ρ ∧ V ∈ 𝓝 yBar ∧
      ∀ x : H₁, R < ‖x‖ → ∀ y₁ ∈ F x, ∀ y₂ ∈ (indicatorMap Ω : H₁ → Set H₂) x,
        y₁ + y₂ ∈ V → ‖y₁‖ < ρ ∧ ‖y₂‖ < ρ := by
    refine ⟨1, ‖yBar‖ + 2, Metric.ball yBar 1, zero_lt_one, by positivity,
      Metric.ball_mem_nhds yBar one_pos, fun x _ y₁ _ y₂ hy₂ hV ↦ ?_⟩
    have hy₂0 : y₂ = 0 := (mem_indicatorMap_iff.1 hy₂).2
    rw [hy₂0, add_zero] at hV
    have hdist : ‖y₁ - yBar‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hV
    have hy₁_lt : ‖y₁‖ < ‖yBar‖ + 2 := by
      have htri := norm_add_le (y₁ - yBar) yBar
      rw [sub_add_cancel] at htri
      linarith
    exact ⟨hy₁_lt, by simp only [hy₂0, norm_zero]; positivity⟩
  have hjel : ∀ p ∈ jelonekSumSet F (indicatorMap Ω) yBar, p = (yBar, 0) := by
    rintro ⟨y₁, y₂⟩ hp
    rcases mem_jelonekSumSet_iff.1 hp with ⟨hsum, xk, y1k, y2k, _, hy2k, _, _, hy2_lim⟩
    have hconst : y2k = fun _ ↦ (0 : H₂) := funext fun k ↦ (mem_indicatorMap_iff.1 (hy2k k)).2
    rw [hconst] at hy2_lim
    have hy20 : y₂ = 0 := tendsto_nhds_unique hy2_lim tendsto_const_nhds
    have hy1y : y₁ = yBar := by simpa [hy20] using hsum
    exact Prod.ext hy1y hy20
  have hCQ' : ∀ p ∈ jelonekSumSet F (indicatorMap Ω) yBar,
      coderivativeAtInf F p.1 0 ∩ (-coderivativeAtInf (indicatorMap Ω) p.2 0) = {0} := by
    intro p hp
    rw [hjel p hp, coderivativeAtInf_indicatorMap_eq_normalConeSetAtInf]
    exact hCQ
  obtain ⟨p, hp_jel, hp_sum⟩ :=
    coderivativeAtInf_setValuedAdd_subset hF hgraph_ind hbdd hCQ' cStar h0_cod
  rw [hjel p hp_jel, coderivativeAtInf_indicatorMap_eq_normalConeSetAtInf] at hp_sum
  exact ⟨cStar, hcStar, hp_sum⟩

end Papers.arxiv_2311_18370
