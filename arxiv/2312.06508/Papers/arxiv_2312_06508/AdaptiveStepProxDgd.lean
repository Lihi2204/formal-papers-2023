module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, Changxin Liu, Sindri Magnusson,
   Mikael Johansson, "Asynchronous Distributed Optimization with Delay-free Parameters",
   arXiv:2312.06508 (v2), https://arxiv.org/abs/2312.06508. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06508.AdaptiveStepDefs

import Papers.arxiv_2312_06508.OptimalityGap

/-!
# Adaptive-Step Asynchronous Prox-DGD (`thm:adapt_step`)

Formalizes Theorem 3 (`thm:adapt_step`, `arxiv.tex:761-777`,
`1724-1793`):
- Step-wise contraction (`norm_asyncAdaptProxDgdIter_succ_apply_sub_le`),
- Total-asynchrony convergence (`tendsto_asyncAdaptProxDgdIter_of_totalAsync_cleared`,
  `tendsto_asyncAdaptProxDgdIter_of_totalAsync`),
- Partial-asynchrony linear convergence
  (`tendsto_and_norm_asyncAdaptProxDgdIter_sub_le_of_partialAsync_cleared`,
  `tendsto_and_norm_asyncAdaptProxDgdIter_sub_le_of_partialAsync`), and
- Specialization of literal `\eqref{eq:adapt_DGDxiupdate}` when $h_i \equiv 0$
  (`tendsto_and_norm_asyncAdaptProxDgdLiteralIter_zeroReg`).

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Formalization note: `\eqref{eq:adapt_DGDxiupdate}` (`arxiv.tex:763`) and `\eqref{eq:fp_adapt}`
(`arxiv.tex:1738`) write `\prox_{\alpha h_i}`, whereas `\ref{append:proof_thm_adapt_step}`
(`arxiv.tex:1742-1743`) uses `\gamma_i \alpha (\nabla f_i + g_i)` with `g_i \in \partial h_i`,
matching `\prox_{\gamma_i \alpha h_i}` (`adaptProxDgdBlockStep`). Both agree when $h_i \equiv 0$
(`asyncAdaptProxDgdLiteralIter_eq_of_zero_reg`).
-/

public section

namespace Papers.arxiv_2312_06508

open scoped InnerProductSpace RealInnerProductSpace NNReal

/-! ### Step Contraction and Theorem 3 (`thm:adapt_step`) -/

section Theorem3Adapt

private lemma existsUnique_fixedPt_proxDgdOp_of_pos {n d : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ}
    (hp : AsmProb f h L) (hsc : AsmStrongConvexity f μ) {α : ℝ} (hα : 0 < α) :
    ∃! xStar : NetState n d, proxDgdOp W α f h xStar = xStar := by
  obtain ⟨xStar, hxStar⟩ :=
    (asmOptSolExist_iff.mp (asmOptSolExist_of_strongConvexity hW hp hsc)) α hα
  have hxStar_fp := (proxDgdOp_eq_self_iff_isMinOn hW hα hp xStar).mpr hxStar
  refine ⟨xStar, hxStar_fp, fun y hy ↦ ?_⟩
  let μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  have hμ_pos : 0 < μmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hsc.mu_pos i
  have hnet_sc : StrongConvexOn Set.univ μmin (netCost f) :=
    strongConvexOn_netCost hsc.strong_convex fun i ↦ Finset.inf'_le μ (Finset.mem_univ i)
  have hquad_cvx : ConvexOn ℝ Set.univ (fun z : NetState n d ↦ (1 / (2 * α)) * ⟪z, z -
    mixOp W z⟫_ℝ) := by
    have h0 := convexOn_penalizedSmooth (d := d) hW hα (f := fun _ _ ↦ (0 : ℝ))
      (fun _ ↦ convexOn_const 0 convex_univ)
    rwa [show (fun z : NetState n d ↦ (1 / (2 * α)) * ⟪z, z - mixOp W z⟫_ℝ) =
      penalizedSmooth W α (fun _ _ ↦ (0 : ℝ)) from funext fun z ↦ by
      rw [penalizedSmooth_def, netCost_def]; simp]
  have hpen_sc : StrongConvexOn Set.univ μmin (penalizedSmooth W α f) := by
    rw [show penalizedSmooth W α f = fun z : NetState n d ↦
      netCost f z + (1 / (2 * α)) * ⟪z, z -
        mixOp W z⟫_ℝ from funext fun z ↦ penalizedSmooth_def W α f z,
      strongConvexOn_iff_convex]
    rw [strongConvexOn_iff_convex] at hnet_sc
    rw [show (fun x ↦ netCost f x + (1 / (2 * α)) * ⟪x, x - mixOp W x⟫_ℝ - μmin / 2 * ‖x‖ ^ 2) =
      fun x ↦ (netCost f x - μmin / 2 * ‖x‖ ^ 2) +
        (1 / (2 * α)) * ⟪x, x - mixOp W x⟫_ℝ by ext z; ring]
    exact hnet_sc.add hquad_cvx
  have hsc_in := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ fun z _ ↦
    hasGradientAt_penalizedSmooth hW.isSymm hα.ne' hp.f_diff z).mp hpen_sc xStar (Set.mem_univ _)
      y (Set.mem_univ _)
  have hsub_x := ((proxDgdOp_eq_self_tfae hW hα hp xStar).out 1 2).mp hxStar_fp
  have hsub_y := ((proxDgdOp_eq_self_tfae hW hα hp y).out 1 2).mp hy
  have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (NetState n d)) hsub_x
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ (NetState n d)) hsub_y)
  have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (NetState n d)) hsub_y
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ (NetState n d)) hsub_x)
  simp only [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at h1 h2
  have hnsq : ‖y - xStar‖ ^ 2 ≤ 0 := by
    have : ⟪penalizedSmoothGrad W α f y - penalizedSmoothGrad W α f xStar, y - xStar⟫_ℝ ≤ 0 := by
      rw [inner_sub_left, show ⟪penalizedSmoothGrad W α f y, y - xStar⟫_ℝ =
        -⟪penalizedSmoothGrad W α f y, xStar - y⟫_ℝ by rw [← inner_neg_right, neg_sub]]
      linarith
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnsq (sq_nonneg _))))

private lemma subdiff_inner_sub_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → EReal} (hprop : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (u₁ u₂ : E) :
    let p₁ := TauCeti.proximalMap φ τ₁ u₁; let p₂ := TauCeti.proximalMap φ τ₂ u₂
    0 ≤ ⟪(τ₁ : ℝ)⁻¹ • (u₁ - p₁) - (τ₂ : ℝ)⁻¹ • (u₂ - p₂), p₁ - p₂⟫_ℝ := by
  intro p₁ p₂
  have hm₁ := TauCeti.smul_sub_proximalMap_mem_subdifferential hprop hconv hlsc hτ₁ u₁
  have hm₂ := TauCeti.smul_sub_proximalMap_mem_subdifferential hprop hconv hlsc hτ₂ u₂
  have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hm₁
    (TauCeti.apply_proximalMap_ne_top hprop hconv hlsc hτ₂ u₂)
  have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hm₂
    (TauCeti.apply_proximalMap_ne_top hprop hconv hlsc hτ₁ u₁)
  change (φ p₁).toReal + ⟪p₂ - p₁, (τ₁ : ℝ)⁻¹ • (u₁ - p₁)⟫_ℝ ≤ (φ p₂).toReal at h1
  change (φ p₂).toReal + ⟪p₁ - p₂, (τ₂ : ℝ)⁻¹ • (u₂ - p₂)⟫_ℝ ≤ (φ p₁).toReal at h2
  rw [show p₂ - p₁ = -(p₁ - p₂) by abel, inner_neg_left] at h1; rw [inner_sub_left]
  linarith [real_inner_comm (p₁ - p₂) ((τ₁ : ℝ)⁻¹ • (u₁ - p₁)),
    real_inner_comm (p₁ - p₂) ((τ₂ : ℝ)⁻¹ • (u₂ - p₂))]

private lemma adaptStep_grad_inner_ge {d : ℕ} {f : LocalSpace d → ℝ} {μ α γᵢ wii : ℝ}
    (hcvx : ConvexOn ℝ Set.univ f) (hsc : StrongConvexOn Set.univ μ f)
    (hdiff : Differentiable ℝ f) (hα : 0 < α) (hγᵢ : 0 < γᵢ) (xi xPlus xStar : LocalSpace d)
    (hCl : γᵢ * (2 * α * ⟪gradient f xPlus - gradient f xi, xPlus - xi⟫_ℝ +
      (1 - wii) * ‖xPlus - xi‖ ^ 2) ≤ ‖xPlus - xi‖ ^ 2) :
    (μ / 2) * ‖xPlus - xStar‖ ^ 2 - (1 + γᵢ * (wii - 1)) / (2 * γᵢ * α) * ‖xPlus - xi‖ ^ 2 ≤
      ⟪gradient f xi - gradient f xStar, xPlus - xStar⟫_ℝ := by
  have hsc_f := hsc.add_inner_add_half_le_of_hasFDerivAt
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdiff xStar).hasGradientAt) xPlus
  have hcvx1 := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    fun w _ ↦ (hdiff w).hasGradientAt).mp hcvx xPlus (Set.mem_univ _) xi (Set.mem_univ _)
  have hcvx2 := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    fun w _ ↦ (hdiff w).hasGradientAt).mp hcvx xi (Set.mem_univ _) xStar (Set.mem_univ _)
  have hden : 0 < 2 * γᵢ * α := by positivity
  have hdiv : ⟪gradient f xPlus - gradient f xi, xPlus - xi⟫_ℝ ≤
      (1 + γᵢ * (wii - 1)) / (2 * γᵢ * α) * ‖xPlus - xi‖ ^ 2 :=
    calc ⟪gradient f xPlus - gradient f xi, xPlus - xi⟫_ℝ
        = (2 * γᵢ * α)⁻¹ * (2 * γᵢ * α * ⟪gradient f xPlus - gradient f xi, xPlus - xi⟫_ℝ) := by
          field_simp [hden.ne']
      _ ≤ (2 * γᵢ * α)⁻¹ * ((1 + γᵢ * (wii - 1)) * ‖xPlus - xi‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hden.le)
      _ = (1 + γᵢ * (wii - 1)) / (2 * γᵢ * α) * ‖xPlus - xi‖ ^ 2 := by ring
  rw [inner_sub_left, show ⟪gradient f xi, xPlus - xStar⟫_ℝ = ⟪gradient f xi, xPlus - xi⟫_ℝ +
    ⟪gradient f xi, xi - xStar⟫_ℝ by rw [← inner_add_right, sub_add_sub_cancel]]
  rw [show ⟪gradient f xPlus, xi - xPlus⟫_ℝ = -⟪gradient f xPlus, xPlus - xi⟫_ℝ by
    rw [← inner_neg_right, neg_sub]] at hcvx1
  rw [show ⟪gradient f xi, xStar - xi⟫_ℝ = -⟪gradient f xi, xi - xStar⟫_ℝ by
    rw [← inner_neg_right, neg_sub]] at hcvx2
  rw [inner_sub_left] at hdiv; linarith

private lemma adaptStep_mix_inner_le {n d : ℕ} [NeZero n] (i : Fin n) {wtilde : Fin n → ℝ}
    (hw_nn : ∀ j, 0 ≤ wtilde j) (hw_sum : ∑ j, wtilde j = 1) (z xStar : NetState n d)
    (xPlus : LocalSpace d) : ∑ j : Fin n, wtilde j * ⟪z j - xStar j, xPlus - xStar i⟫_ℝ ≤
      (1 / 2 : ℝ) * ((Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖z r - xStar r‖) ^ 2 +
        ‖xPlus - xStar i‖ ^ 2 - wtilde i * ‖xPlus - z i‖ ^ 2) := by
  let M := Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖z r - xStar r‖
  have hleM : ∀ j, ‖z j - xStar j‖ ^ 2 ≤ M ^ 2 := fun j ↦
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg (z 0 - xStar 0)).trans (Finset.le_sup'
      (fun r ↦ ‖z r - xStar r‖) (Finset.mem_univ 0)))).mpr
      (Finset.le_sup' (fun r ↦ ‖z r - xStar r‖) (Finset.mem_univ j))
  have hne : ∀ j ∈ Finset.univ.erase i, wtilde j * ⟪z j - xStar j, xPlus - xStar i⟫_ℝ ≤
      wtilde j * ((1 / 2 : ℝ) * (M ^ 2 + ‖xPlus - xStar i‖ ^ 2)) := fun j _ ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn j)
    have hsq := sq_nonneg ‖(z j - xStar j) - (xPlus - xStar i)‖
    rw [norm_sub_sq_real] at hsq; linarith [hleM j]
  have heq : wtilde i * ⟪z i - xStar i, xPlus - xStar i⟫_ℝ ≤
      wtilde i * ((1 / 2 : ℝ) * (M ^ 2 + ‖xPlus - xStar i‖ ^ 2 - ‖xPlus - z i‖ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn i)
    have h := norm_sub_sq_real (xPlus - xStar i) (z i - xStar i)
    rw [show (xPlus - xStar i) - (z i - xStar i) = xPlus - z i by abel] at h
    linarith [hleM i, real_inner_comm (xPlus - xStar i) (z i - xStar i)]
  have her : ∑ j ∈ Finset.univ.erase i, wtilde j = 1 - wtilde i := by
    linarith [Finset.add_sum_erase Finset.univ wtilde (Finset.mem_univ i), hw_sum]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ wtilde j * ⟪z j - xStar j, xPlus - xStar i⟫_ℝ)
    (Finset.mem_univ i)]
  calc wtilde i * ⟪z i - xStar i, xPlus - xStar i⟫_ℝ +
        ∑ j ∈ Finset.univ.erase i, wtilde j * ⟪z j - xStar j, xPlus - xStar i⟫_ℝ
      ≤ wtilde i * ((1 / 2 : ℝ) * (M ^ 2 + ‖xPlus - xStar i‖ ^ 2 - ‖xPlus - z i‖ ^ 2)) +
        ∑ j ∈ Finset.univ.erase i, wtilde j * ((1 / 2 : ℝ) * (M ^ 2 + ‖xPlus - xStar i‖ ^ 2)) :=
        add_le_add heq (Finset.sum_le_sum hne)
    _ = wtilde i * ((1 / 2 : ℝ) * (M ^ 2 + ‖xPlus - xStar i‖ ^ 2 - ‖xPlus - z i‖ ^ 2)) +
        (1 - wtilde i) * ((1 / 2 : ℝ) * (M ^ 2 + ‖xPlus - xStar i‖ ^ 2)) := by
        rw [← Finset.sum_mul, her]
    _ = (1 / 2 : ℝ) * (M ^ 2 + ‖xPlus - xStar i‖ ^ 2 - wtilde i * ‖xPlus - z i‖ ^ 2) := by ring

/-- Core step-contraction inequality `\eqref{eq:key_adapt}` (`arxiv.tex:1732`, `1740-1793`). -/
theorem norm_asyncAdaptProxDgdIter_succ_apply_sub_le {n d : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ}
    (hp : AsmProb f h L) (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ}
    (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s))
    (hSelf : Optimization.HasZeroSelfDelay K (effTimestamp G s))
    {α : ℝ} (hα : 0 < α) {γmin : Fin n → ℝ} (hγmin_pos : ∀ i, 0 < γmin i)
    {γ : Fin n → ℕ → ℝ} (hγmin_le : ∀ i k, k ∈ K i → γmin i ≤ γ i k) (x₀ : NetState n d)
    (hCond : adaptStepCondCleared W α f K γ (asyncAdaptProxDgdIter G W α f h K s γ x₀))
    (hγUb : ∀ i k, k ∈ K i → γ i k * (1 - W i i) ≤ 1)
    {xStar : NetState n d} (hxStar : proxDgdOp W α f h xStar = xStar)
    {k : ℕ} {i : Fin n} (hk : k ∈ K i) :
    ‖asyncAdaptProxDgdIter G W α f h K s γ x₀ (k + 1) i - xStar i‖ ≤
      adaptStepRate α γmin μ * Finset.univ.sup' Finset.univ_nonempty (fun j ↦
        ‖asyncAdaptProxDgdIter G W α f h K s γ x₀ (effTimestamp G s i j k) j - xStar j‖) := by
  let x := asyncAdaptProxDgdIter G W α f h K s γ x₀
  let z : NetState n d := WithLp.toLp 2 fun j ↦ x (effTimestamp G s i j k) j
  let xPlus := x (k + 1) i; let γᵢ := γ i k
  obtain ⟨hγᵢ_pos, hCleared⟩ := adaptStepCondCleared_iff.mp hCond i k hk
  have hUb := hγUb i k hk
  have hz_self : z i = x k i := by
    dsimp [z]; rw [(Optimization.hasZeroSelfDelay_iff.mp hSelf) i k hk]
  let τ₁ := Real.toNNReal (γᵢ * α); let τ₂ := Real.toNNReal α
  have hτ₁ : 0 < τ₁ := Real.toNNReal_pos.mpr (mul_pos hγᵢ_pos hα); have hτ₂ : 0 < τ₂ :=
    Real.toNNReal_pos.mpr hα
  have hτ₁_coe : (τ₁ : ℝ) = γᵢ * α := Real.coe_toNNReal _ (mul_pos hγᵢ_pos hα).le
  have hτ₂_coe : (τ₂ : ℝ) = α := Real.coe_toNNReal _ hα.le
  let u := z i + γᵢ • ((mixOp W z) i - α • gradient (f i) (z i) - z i)
  let uStar := (mixOp W xStar) i - α • gradient (f i) (xStar i)
  have hxPlus_prox : xPlus = TauCeti.proximalMap (h i) τ₁ u :=
    (asyncAdaptProxDgdIter_succ_of_mem W α f h hCausal γ x₀ hk).trans
      (adaptProxDgdBlockStep_apply W α f h _ z i)
  have hxStar_prox : xStar i = TauCeti.proximalMap (h i) τ₂ uStar := by
    conv_lhs => rw [← hxStar]; exact proxDgdOp_apply hp.h_proper hp.h_lsc hp.h_convex W hα f xStar i
  let gPlus := (τ₁ : ℝ)⁻¹ • (u - xPlus); let gStar := (τ₂ : ℝ)⁻¹ • (uStar - xStar i)
  let wtilde : Fin n → ℝ := fun j ↦ if j = i then 1 + γᵢ * (W i i - 1) else γᵢ * W i j
  have hw_eq : wtilde i = 1 + γᵢ * (W i i - 1) := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hw_ne : ∀ j ∈ Finset.univ.erase i, wtilde j = γᵢ * W i j := fun j hj ↦
    ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hj h).elim
  have hw_sum : ∑ j, wtilde j = 1 := by
    have hrow : ∑ j ∈ Finset.univ.erase i, W i j = 1 - W i i := by
      linarith [Finset.add_sum_erase Finset.univ (W i) (Finset.mem_univ i), hW.row_sum i]
    rw [← Finset.add_sum_erase Finset.univ wtilde (Finset.mem_univ i), hw_eq,
      Finset.sum_congr rfl hw_ne, ← Finset.mul_sum, hrow]; ring
  have hw_nn : ∀ j, 0 ≤ wtilde j := fun j ↦ by
    by_cases hji : j = i
    · subst hji; rw [hw_eq]; linarith
    · rw [show wtilde j = γᵢ * W i j from ite_eq_right_iff.mpr fun h ↦ absurd h hji]
      exact mul_nonneg hγᵢ_pos.le (hW.nonneg i j)
  have hw_comb : ∀ v : NetState n d, v i + γᵢ • ((mixOp W v) i - v i) =
    ∑ j : Fin n, wtilde j • v j := fun v ↦ by
    have hsm : ∀ j ∈ Finset.univ.erase i, wtilde j • v j = γᵢ • (W i j • v j) := fun j hj ↦ by
      rw [hw_ne j hj, smul_smul]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ wtilde j • v j) (Finset.mem_univ i),
      Finset.sum_congr rfl hsm, ← Finset.smul_sum, hw_eq, add_smul, one_smul, ← smul_smul,
      sub_smul, one_smul, smul_sub, mixOp_apply,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ W i j • v j) (Finset.mem_univ i), smul_sub,
        smul_add]; abel
  have hxPlus_vec : xPlus =
    ∑ j : Fin n, wtilde j • z j - (γᵢ * α) • (gradient (f i) (z i) + gPlus) := by
    have hu_eq : xPlus = u - (γᵢ * α) • gPlus := by
      dsimp [gPlus]; rw [hτ₁_coe, smul_inv_smul₀ (mul_pos hγᵢ_pos hα).ne']; abel
    rw [hu_eq, ← hw_comb z]; dsimp [u]; simp only [smul_add, smul_sub, smul_smul]; abel
  have hxStar_vec : xStar i =
    ∑ j : Fin n, wtilde j • xStar j - (γᵢ * α) • (gradient (f i) (xStar i) + gStar) := by
    have huStar_eq : xStar i = uStar - α • gStar := by
      dsimp [gStar]; rw [hτ₂_coe, smul_inv_smul₀ hα.ne']; abel
    have hmix_eq : (mixOp W xStar) i - xStar i = α • (gradient (f i) (xStar i) + gStar) :=
      calc (mixOp W xStar) i - xStar i
          = (uStar + α • gradient (f i) (xStar i)) - (uStar - α • gStar) := by
            dsimp [uStar]; rw [← huStar_eq]; abel
        _ = α • (gradient (f i) (xStar i) + gStar) := by rw [smul_add]; abel
    rw [← hw_comb xStar, hmix_eq, smul_smul]; abel
  have hexp : ‖xPlus - xStar i‖ ^ 2 = ∑ j : Fin n, wtilde j * ⟪z j - xStar j, xPlus - xStar i⟫_ℝ -
      (γᵢ * α) * ⟪gradient (f i) (z i) +
        gPlus - gradient (f i) (xStar i) - gStar, xPlus - xStar i⟫_ℝ := by
    have hsub : xPlus - xStar i = ∑ j : Fin n, wtilde j • (z j - xStar j) -
        (γᵢ * α) • (gradient (f i) (z i) + gPlus - gradient (f i) (xStar i) - gStar) := by
      nth_rw 1 [hxPlus_vec, hxStar_vec]; simp only [smul_add, smul_sub,
        Finset.sum_sub_distrib]; abel
    rw [← real_inner_self_eq_norm_sq]; nth_rw 1 [hsub]
    rw [inner_sub_left, sum_inner, real_inner_smul_left]; simp_rw [real_inner_smul_left]
  have hsubdiff :=
    subdiff_inner_sub_nonneg (hp.h_proper i) (hp.h_convex i) (hp.h_lsc i) hτ₁ hτ₂ u uStar
  rw [← hxPlus_prox, ← hxStar_prox] at hsubdiff; change 0 ≤
    ⟪gPlus - gStar, xPlus - xStar i⟫_ℝ at hsubdiff
  have hgrad := adaptStep_grad_inner_ge (hp.f_convex i) (hsc.strong_convex i) (hp.f_diff i)
    hα hγᵢ_pos (z i) xPlus (xStar i) (by rwa [hz_self])
  have hgrad_all : (μ i / 2) * ‖xPlus - xStar i‖ ^ 2 - wtilde i / (2 * γᵢ * α) * ‖xPlus - z i‖ ^ 2 ≤
      ⟪gradient (f i) (z i) + gPlus - gradient (f i) (xStar i) - gStar, xPlus - xStar i⟫_ℝ := by
    rw [show gradient (f i) (z i) + gPlus - gradient (f i) (xStar i) - gStar =
      (gradient (f i) (z i) - gradient (f i) (xStar i)) +
        (gPlus - gStar) by abel, inner_add_left, hw_eq]
    linarith
  have hmix := adaptStep_mix_inner_le i hw_nn hw_sum z xStar xPlus
  let M := Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖z r - xStar r‖
  have hM_nn : 0 ≤ M :=
    (norm_nonneg (z 0 - xStar 0)).trans (Finset.le_sup' (fun r ↦ ‖z r -
      xStar r‖) (Finset.mem_univ 0))
  have hcancel : (γᵢ * α) * (wtilde i / (2 * γᵢ * α) * ‖xPlus - z i‖ ^ 2) =
      (1 / 2 : ℝ) * (wtilde i * ‖xPlus - z i‖ ^ 2) :=
    calc (γᵢ * α) * (wtilde i / (2 * γᵢ * α) * ‖xPlus - z i‖ ^ 2)
        = (wtilde i * ‖xPlus - z i‖ ^ 2) * (((γᵢ * α) * 1) / ((γᵢ * α) * 2)) := by ring
      _ = (1 / 2 : ℝ) * (wtilde i * ‖xPlus - z i‖ ^ 2) := by
        rw [mul_div_mul_left 1 2 (mul_pos hγᵢ_pos hα).ne']; ring
  have hmul_g : (1 + γᵢ * α * μ i) * ‖xPlus - xStar i‖ ^ 2 ≤ M ^ 2 := by
    have hcomb := mul_le_mul_of_nonneg_left hgrad_all (mul_pos hγᵢ_pos hα).le; rw [mul_sub,
      hcancel] at hcomb
    have halg : 2 * ((1 / 2 : ℝ) * ‖xPlus - xStar i‖ ^ 2 +
        (γᵢ * α) * ((μ i / 2) * ‖xPlus - xStar i‖ ^ 2)) =
          (1 + γᵢ * α * μ i) * ‖xPlus - xStar i‖ ^ 2 := by ring
    linarith
  have hinf_le := (Finset.inf'_le (fun r ↦ γmin r * μ r) (Finset.mem_univ i)).trans
    (mul_le_mul_of_nonneg_right (hγmin_le i k hk) (hsc.mu_pos i).le)
  have hden_pos : 0 < 1 + α * Finset.univ.inf' Finset.univ_nonempty (fun r ↦ γmin r * μ r) := by
    have := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ mul_pos (hγmin_pos r)
      (hsc.mu_pos r); positivity
  have hrate_sq : (1 +
    α * Finset.univ.inf' Finset.univ_nonempty (fun r ↦ γmin r * μ r)) * ‖xPlus - xStar i‖ ^ 2 ≤
      M ^ 2 :=
    (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)).trans hmul_g
  have hdiv_sq : ‖xPlus - xStar i‖ ^ 2 ≤ (adaptStepRate α γmin μ * M) ^ 2 := by
    rw [mul_pow, adaptStepRate_def, Real.sq_sqrt (by positivity), one_div, inv_mul_eq_div,
      le_div_iff₀ hden_pos]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (adaptStepRate_nonneg α γmin μ) hM_nn)).mp hdiv_sq

private lemma adaptStep_onTrajectory {n d : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ} (hp : AsmProb f h L)
    (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s))
    (hSelf : Optimization.HasZeroSelfDelay K (effTimestamp G s)) {α : ℝ} (hα : 0 < α)
    {γmin : Fin n → ℝ} (hγmin_pos : ∀ i, 0 < γmin i) {γ : Fin n → ℕ → ℝ}
    (hγmin_le : ∀ i k, k ∈ K i → γmin i ≤ γ i k) (x₀ : NetState n d)
    (hCond : adaptStepCondCleared W α f K γ (asyncAdaptProxDgdIter G W α f h K s γ x₀))
    (hγUb : ∀ i k, k ∈ K i → γ i k * (1 - W i i) ≤ 1)
    {xStar : NetState n d} (hxStar : proxDgdOp W α f h xStar = xStar) :
    ∀ (k : ℕ) (i : Fin n), k ∈ K i → ‖adaptStepMap W α f h γ k (fun j ↦ asyncIterTV
        (adaptStepMap W α f h γ) K (effTimestamp G s) (WithLp.ofLp x₀)
        (effTimestamp G s i j k) j) i - WithLp.ofLp xStar i‖ ≤
      adaptStepRate α γmin μ * ‖(fun j ↦ asyncIterTV (adaptStepMap W α f h γ) K
        (effTimestamp G s) (WithLp.ofLp x₀) (effTimestamp G s i j k) j) - WithLp.ofLp xStar‖ :=
  fun k i hk ↦ by
  simp only [asyncAdaptProxDgdIter_ofLp_apply]
  have hlhs : adaptStepMap W α f h γ k (fun j ↦
      asyncAdaptProxDgdIter G W α f h K s γ x₀ (effTimestamp G s i j k) j) i =
      asyncAdaptProxDgdIter G W α f h K s γ x₀ (k + 1) i := by
    rw [adaptStepMap_def]
    exact (asyncAdaptProxDgdIter_succ_of_mem W α f h hCausal γ x₀ hk).symm
  rw [hlhs]
  refine (norm_asyncAdaptProxDgdIter_succ_apply_sub_le hW hp hsc hCausal hSelf hα
    hγmin_pos hγmin_le x₀ hCond hγUb hxStar hk).trans_eq ?_
  congr 1; have hbm := blockMaxNorm_eq_sup' (WithLp.toLp 2 (fun j ↦
    asyncAdaptProxDgdIter G W α f h K s γ x₀ (effTimestamp G s i j k) j) - xStar)
  rw [blockMaxNorm_def] at hbm; exact hbm.symm

/-- **Theorem 3 (`thm:adapt_step`, cleared total asynchrony)**: convergence under cleared
adaptive steps. -/
theorem tendsto_asyncAdaptProxDgdIter_of_totalAsync_cleared {n d : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ}
    (hp : AsmProb f h L) (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ} (hTA : AsmTotalAsync G K s) {α : ℝ} (hα : 0 < α)
    {γmin : Fin n → ℝ} (hγmin_pos : ∀ i, 0 < γmin i) {γ : Fin n → ℕ → ℝ}
    (hγmin_le : ∀ i k, k ∈ K i → γmin i ≤ γ i k) (x₀ : NetState n d)
    (hCond : adaptStepCondCleared W α f K γ (asyncAdaptProxDgdIter G W α f h K s γ x₀))
    (hγUb : ∀ i k, k ∈ K i → γ i k * (1 - W i i) ≤ 1) :
    ∃ xStar : NetState n d, proxDgdOp W α f h xStar = xStar ∧ (∀ y, proxDgdOp W α f h y = y →
      y = xStar) ∧
      Filter.Tendsto (asyncAdaptProxDgdIter G W α f h K s γ x₀) Filter.atTop (nhds xStar) := by
  obtain ⟨xStar, hxStar, hxStar_uniq⟩ := existsUnique_fixedPt_proxDgdOp_of_pos hW hp hsc hα
  have hSelf : Optimization.HasZeroSelfDelay K (effTimestamp G s) :=
    Optimization.hasZeroSelfDelay_iff.mpr fun i k hk ↦ by rw [effTimestamp_self, hTA.s_self i k hk]
  have hlim := tendsto_asyncIterTV_of_isTotallyAsynchronous (T := adaptStepMap W α f h γ)
    hTA.isCausalSchedule hTA.isTotallyAsynchronous (adaptStepRate_nonneg α γmin μ)
    (adaptStepRate_lt_one hα hγmin_pos hsc.mu_pos) (WithLp.ofLp x₀)
    (adaptStep_onTrajectory hW hp hsc hTA.isCausalSchedule hSelf hα hγmin_pos hγmin_le x₀ hCond
      hγUb hxStar)
  refine ⟨xStar, hxStar, hxStar_uniq, tendsto_netState_iff_ofLp.mpr ?_⟩
  simpa only [Function.comp_def, asyncAdaptProxDgdIter_ofLp] using hlim

/-- **Theorem 3 (`thm:adapt_step`, total asynchrony)**: convergence under
`\eqref{eq:adapt_step}`. -/
theorem tendsto_asyncAdaptProxDgdIter_of_totalAsync {n d : ℕ} [NeZero n] (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : G.Connected) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ} (hp : AsmProb f h L)
    (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hTA : AsmTotalAsync G K s) {α : ℝ} (hα : 0 < α) {γmin : Fin n → ℝ}
    (hγmin_pos : ∀ i, 0 < γmin i) {γ : Fin n → ℕ → ℝ}
    (hγmin_le : ∀ i k, k ∈ K i → γmin i ≤ γ i k) (x₀ : NetState n d)
    (hCond : adaptStepCond W α f K γ (asyncAdaptProxDgdIter G W α f h K s γ x₀)) :
    ∃ xStar : NetState n d, proxDgdOp W α f h xStar = xStar ∧ (∀ y, proxDgdOp W α f h y = y →
      y = xStar) ∧
      Filter.Tendsto (asyncAdaptProxDgdIter G W α f h K s γ x₀) Filter.atTop (nhds xStar) :=
  tendsto_asyncAdaptProxDgdIter_of_totalAsync_cleared hW hp hsc hTA hα hγmin_pos hγmin_le x₀
    (adaptStepCondCleared_of_adaptStepCond hn hG hW hα hp hCond)
    (adaptStepCond_step_bound hn hG hW hα hp hCond)

/-- **Theorem 3 (`thm:adapt_step`, cleared partial asynchrony)**: linear convergence rate. -/
theorem tendsto_and_norm_asyncAdaptProxDgdIter_sub_le_of_partialAsync_cleared {n d B D : ℕ}
    [NeZero n] {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ} (hp : AsmProb f h L)
    (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hPA : AsmPartialAsync G B D K s) {α : ℝ} (hα : 0 < α) {γmin : Fin n → ℝ}
    (hγmin_pos : ∀ i, 0 < γmin i) {γ : Fin n → ℕ → ℝ}
    (hγmin_le : ∀ i k, k ∈ K i → γmin i ≤ γ i k) (x₀ : NetState n d)
    (hCond : adaptStepCondCleared W α f K γ (asyncAdaptProxDgdIter G W α f h K s γ x₀))
    (hγUb : ∀ i k, k ∈ K i → γ i k * (1 - W i i) ≤ 1) :
    ∃ xStar : NetState n d, proxDgdOp W α f h xStar = xStar ∧ (∀ y, proxDgdOp W α f h y = y →
      y = xStar) ∧
      Filter.Tendsto (asyncAdaptProxDgdIter G W α f h K s γ x₀) Filter.atTop (nhds xStar) ∧
      ∀ k : ℕ, blockMaxNorm (asyncAdaptProxDgdIter G W α f h K s γ x₀ k - xStar) ≤
        (adaptStepRate α γmin μ) ^ (k / (B + D + 1)) * blockMaxNorm (x₀ - xStar) := by
  obtain ⟨xStar, hxStar, hxStar_uniq, hlim⟩ := tendsto_asyncAdaptProxDgdIter_of_totalAsync_cleared
    hW hp hsc hPA.to_asmTotalAsync hα hγmin_pos hγmin_le x₀ hCond hγUb
  refine ⟨xStar, hxStar, hxStar_uniq, hlim, fun k ↦ ?_⟩
  rw [blockMaxNorm_def, blockMaxNorm_def, WithLp.ofLp_sub, WithLp.ofLp_sub,
    asyncAdaptProxDgdIter_ofLp]
  exact norm_asyncIterTV_sub_le_pow_div_of_isPartiallyAsynchronous (T := adaptStepMap W α f h γ)
    hPA.isPartiallyAsynchronous (adaptStepRate_nonneg α γmin μ)
    (adaptStepRate_lt_one hα hγmin_pos hsc.mu_pos).le (WithLp.ofLp x₀)
    (adaptStep_onTrajectory hW hp hsc hPA.isPartiallyAsynchronous.isCausalSchedule
      hPA.hasZeroSelfDelay hα hγmin_pos hγmin_le x₀ hCond hγUb hxStar) k

/-- **Theorem 3 (`thm:adapt_step`, partial asynchrony)**: linear convergence under
`\eqref{eq:adapt_step}`. -/
theorem tendsto_and_norm_asyncAdaptProxDgdIter_sub_le_of_partialAsync {n d B D : ℕ} [NeZero n]
    (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hG : G.Connected) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L μ : Fin n → ℝ} (hp : AsmProb f h L) (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s) {α : ℝ} (hα : 0 < α)
    {γmin : Fin n → ℝ} (hγmin_pos : ∀ i, 0 < γmin i) {γ : Fin n → ℕ → ℝ}
    (hγmin_le : ∀ i k, k ∈ K i → γmin i ≤ γ i k) (x₀ : NetState n d)
    (hCond : adaptStepCond W α f K γ (asyncAdaptProxDgdIter G W α f h K s γ x₀)) :
    ∃ xStar : NetState n d, proxDgdOp W α f h xStar = xStar ∧ (∀ y, proxDgdOp W α f h y = y →
      y = xStar) ∧
      Filter.Tendsto (asyncAdaptProxDgdIter G W α f h K s γ x₀) Filter.atTop (nhds xStar) ∧
      ∀ k : ℕ, blockMaxNorm (asyncAdaptProxDgdIter G W α f h K s γ x₀ k - xStar) ≤
        (adaptStepRate α γmin μ) ^ (k / (B + D + 1)) * blockMaxNorm (x₀ - xStar) :=
  tendsto_and_norm_asyncAdaptProxDgdIter_sub_le_of_partialAsync_cleared hW hp hsc hPA hα
    hγmin_pos hγmin_le x₀ (adaptStepCondCleared_of_adaptStepCond hn hG hW hα hp hCond)
    (adaptStepCond_step_bound hn hG hW hα hp hCond)

/-- Specialization of Theorem 3 to literal `\eqref{eq:adapt_DGDxiupdate}` when $h_i \equiv 0$. -/
theorem tendsto_and_norm_asyncAdaptProxDgdLiteralIter_zeroReg {n d B D : ℕ} [NeZero n]
    (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hG : G.Connected) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ} {L μ : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s) {α : ℝ} (hα : 0 < α)
    {γmin : Fin n → ℝ} (hγmin_pos : ∀ i, 0 < γmin i) {γ : Fin n → ℕ → ℝ}
    (hγmin_le : ∀ i k, k ∈ K i → γmin i ≤ γ i k) (x₀ : NetState n d)
    (hCond : adaptStepCond W α f K γ (asyncAdaptProxDgdLiteralIter G W α f (fun _ _ ↦ 0) K s γ x₀))
      :
    ∃ xStar : NetState n d, proxDgdOp W α f (fun _ _ ↦ 0) xStar = xStar ∧
      (∀ y, proxDgdOp W α f (fun _ _ ↦ 0) y = y → y = xStar) ∧
      Filter.Tendsto (asyncAdaptProxDgdLiteralIter G W α f (fun _ _ ↦ 0) K s γ x₀)
        Filter.atTop (nhds xStar) ∧ ∀ k : ℕ, blockMaxNorm
          (asyncAdaptProxDgdLiteralIter G W α f (fun _ _ ↦ 0) K s γ x₀ k - xStar) ≤
        (adaptStepRate α γmin μ) ^ (k / (B + D + 1)) * blockMaxNorm (x₀ - xStar) := by
  rw [asyncAdaptProxDgdLiteralIter_eq_of_zero_reg] at hCond ⊢
  exact tendsto_and_norm_asyncAdaptProxDgdIter_sub_le_of_partialAsync hn hG hW hp hsc hPA hα
    hγmin_pos hγmin_le x₀ hCond

end Theorem3Adapt

end Papers.arxiv_2312_06508
