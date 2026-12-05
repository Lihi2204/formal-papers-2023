module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, Changxin Liu, Sindri Magnusson,
   Mikael Johansson, "Asynchronous Distributed Optimization with Delay-free Parameters",
   arXiv:2312.06508 (v2), https://arxiv.org/abs/2312.06508. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06508.WitnessSetup

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Verified Counterexamples for `arXiv:2312.06508v2` Formalization Notes

Provides compiling counterexamples under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for the discrepancies documented in
`Papers/arxiv_2312_06508/README.md` (`## Formalization Notes`):
- `\eqref{eq:rhodgdatc}` (`erratum_dgdAtcRate_zero_attained`): `dgdAtcRate L μ α = 0` attained
  in Theorem 6 (`thm:partialATC`);
- `\eqref{eq:adapt_DGDxiupdate}` and `\eqref{eq:fp_adapt}`
  (`erratum_adaptStep_unscaledProx_not_fixedPt`): literal unscaled `\prox_{\alpha h_i}` diverges
  from the unique `proxDgdOp` fixed point when $h_i \ne 0$ and $\gamma_i \ne 1$;
- Lemma 3 (`lemma:DGDATCoptimalitygap`, `erratum_dgdAtc_without_posDef`): without $W \succ 0$
  (moved to Section IV-B in `v2`), `dgdAtcOp W 3 f` has no fixed points and at $\alpha = 1$
  the fixed point violates $F(\mathbf{x}^\star) \le F_{\mathrm{opt}}$.

(See `ShrinkErrorCounterexample` for `erratum_shrinkErrorAdapt_counterexample`.)
-/

public section

namespace Papers.arxiv_2312_06508

open scoped InnerProductSpace RealInnerProductSpace

private lemma hasGradientAt_half_norm_sub_sq_ce {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c x : E) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2) (x - c) x := by
  have hsub : HasFDerivAt (fun z : E ↦ z - c) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const c
  have hfd : HasFDerivAt (fun z ↦ ⟪z - c, z - c⟫_ℝ) (innerSL ℝ ((2 : ℝ) • (x - c))) x := by
    refine (hsub.inner ℝ hsub).congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      real_inner_smul_left]
    rw [real_inner_comm (x - c) v, two_mul]
  simp_rw [real_inner_self_eq_norm_sq] at hfd
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ((hfd.const_mul (1 / 2 : ℝ)).congr_fderiv ?_)
  ext v; simp

private lemma convexOn_half_norm_sub_sq_ce {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : E) :
    ConvexOn ℝ Set.univ (fun z ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2) :=
  (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    fun z _ ↦ hasGradientAt_half_norm_sub_sq_ce c z).mpr fun x _ y _ ↦ by
    rw [show (y - c) - (x - c) = y - x by abel, real_inner_self_eq_norm_sq]
    exact sq_nonneg _

private lemma strongConvexOn_half_norm_sub_sq_ce {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : E) :
    StrongConvexOn Set.univ 1 (fun z ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2) :=
  (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    fun z _ ↦ hasGradientAt_half_norm_sub_sq_ce c z).mpr fun x _ y _ ↦ by
    rw [show (y - c) - (x - c) = y - x by abel, real_inner_self_eq_norm_sq, one_mul]

/-- **Formalization Note 1 (`eq:rhodgdatc`, Theorem 6 `thm:partialATC`, `arxiv.tex:1124`)**:
All hypotheses of Theorem 6 (`thm:partialATC`) and Lemma 3 (`lemma:DGDATCoptimalitygap`) hold on
$K_2$ with $f_i(x) = \frac{1}{2}\|x\|^2$, $h_i \equiv 0$, $L_i = \mu_i = 1$, and
$\alpha = 1 \in (0, 2)$, yet `dgdAtcRate L μ α = 0`, refuting the strict positivity claim
$\hat{\rho} \in (0, 1)$. -/
theorem erratum_dgdAtcRate_zero_attained :
    let f : Fin 2 → LocalSpace 1 → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let L : Fin 2 → ℝ := fun _ ↦ 1
    let μ : Fin 2 → ℝ := fun _ ↦ 1
    let α : ℝ := 1
    2 ≤ 2 ∧ twoNodeGraph.Connected ∧
      IsAveragingMatrix twoNodeGraph twoNodeLazyMatrix ∧ twoNodeLazyMatrix.PosDef ∧
      AsmProb f (fun _ _ ↦ 0) L ∧
      Bornology.IsBounded {z : LocalSpace 1 | IsMinOn (consensusObj f (fun _ _ ↦ 0)) Set.univ z} ∧
      AsmStrongConvexity f μ ∧
      AsmPartialAsync twoNodeGraph 1 1 altActiveSet delayedThenCyclicTimestamp ∧
      dgdAtcStepCond L α ∧
      dgdAtcRate L μ α = 0 ∧ dgdAtcRate L μ α ∉ Set.Ioo (0 : ℝ) 1 := by
  intro f L μ α
  have hp : AsmProb f (fun _ _ ↦ 0) L := by
    refine ⟨fun _ ↦ by simpa [f] using convexOn_half_norm_sub_sq_ce (0 : LocalSpace 1),
      fun _ x ↦ by
        simpa [f] using (hasGradientAt_half_norm_sub_sq_ce (0 : LocalSpace 1) x).differentiableAt,
      fun _ ↦ one_pos, fun _ x y ↦ ?_,
      fun _ ↦ TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
      fun _ ↦ lowerSemicontinuous_const,
      fun _ ⟨_, r₁⟩ h1 ⟨_, r₂⟩ h2 a b ha hb _ ↦ by
        simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul,
          EReal.coe_nonneg] at h1 h2 ⊢
        exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2),
      fun _ ↦ ⟨0, fun x ↦ EReal.coe_nonneg.mpr (by dsimp [f]; positivity)⟩,
      ⟨0, by
        rw [consensusObj_def, netObj_eq_sum, Fin.sum_univ_two]
        simp only [add_zero, ← EReal.coe_add]
        exact EReal.coe_ne_top _, fun z _ ↦ by
        change consensusObj f (fun _ _ ↦ 0) 0 ≤ consensusObj f (fun _ _ ↦ 0) z
        simp only [consensusObj_def, netObj_eq_sum, consensusVec_apply, f, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Fin.sum_univ_two,
          EReal.coe_zero]
        exact EReal.coe_nonneg.mpr (by positivity)⟩⟩
    have hg : ∀ z : LocalSpace 1, gradient (fun u : LocalSpace 1 ↦ 2⁻¹ * ‖u‖ ^ 2) z = z :=
      fun z ↦ by simpa [one_div, sub_zero] using
        (hasGradientAt_half_norm_sub_sq_ce (0 : LocalSpace 1) z).gradient
    simp only [f, L, one_div, hg, one_mul, le_rfl]
  have hbd : Bornology.IsBounded
      {z : LocalSpace 1 | IsMinOn (consensusObj f (fun _ _ ↦ 0)) Set.univ z} := by
    refine (Bornology.isBounded_singleton (x := (0 : LocalSpace 1))).subset fun z hz ↦ ?_
    have h0 := hz (Set.mem_univ (0 : LocalSpace 1))
    change consensusObj f (fun _ _ ↦ 0) z ≤ consensusObj f (fun _ _ ↦ 0) 0 at h0
    simp only [consensusObj_def, netObj_eq_sum, consensusVec_apply, f, Fin.sum_univ_two,
      add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      EReal.coe_zero] at h0
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
    have hz0 : ‖z‖ ^ 2 ≤ 0 := by linarith
    exact Set.mem_singleton_iff.mpr
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz0 (sq_nonneg _))))
  have hsc : AsmStrongConvexity f μ :=
    ⟨fun _ ↦ one_pos, fun _ ↦ by
      simpa [f] using strongConvexOn_half_norm_sub_sq_ce (0 : LocalSpace 1)⟩
  have hrate : dgdAtcRate L μ α = 0 := by
    rw [dgdAtcRate_def]; simp [L, μ, α]; norm_num
  exact ⟨le_rfl, connected_twoNodeGraph, isAveragingMatrix_twoNodeLazyMatrix,
    posDef_twoNodeLazyMatrix, hp, hbd, hsc, asmPartialAsync_alt,
    dgdAtcStepCond_iff.mpr ⟨one_pos, fun _ ↦ by norm_num [L]⟩,
    hrate, fun hmem ↦ by linarith [hrate ▸ hmem.1]⟩

private lemma localSpace1_norm_sq (x : LocalSpace 1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma proximalMap_coord0 {τ : NNReal} (hτ : 0 < τ) (u : LocalSpace 1) :
    TauCeti.proximalMap (fun z : LocalSpace 1 ↦ ((z 0 : ℝ) : EReal)) τ u =
      u - (τ : ℝ) • (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  let φ : LocalSpace 1 → EReal := fun z ↦ ((z 0 : ℝ) : EReal)
  let e₀ : LocalSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have he0_0 : e₀ 0 = 1 := rfl
  have hprop : TauCeti.IsProper φ :=
    TauCeti.isProper_coe (fun z : LocalSpace 1 ↦ z 0)
  have hlsc : LowerSemicontinuous φ :=
    (EReal.continuous_coe_iff.mpr
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).lowerSemicontinuous
  have hconv : Convex ℝ {p : LocalSpace 1 × ℝ | φ p.1 ≤ p.2} := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, φ, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
    nlinarith
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hτ,
    TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
  have hτ_ne : (τ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hτ.ne'
  have hsub : (τ : ℝ)⁻¹ • (u - (u - (τ : ℝ) • e₀)) = e₀ := by
    rw [sub_sub_cancel, inv_smul_smul₀ hτ_ne]
  have hinn : innerₗ (LocalSpace 1) (z - (u - (τ : ℝ) • e₀))
      ((τ : ℝ)⁻¹ • (u - (u - (τ : ℝ) • e₀))) =
      z 0 - (u - (τ : ℝ) • e₀) 0 := by
    rw [hsub, innerₗ_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, he0_0, one_mul]
  rw [hinn]
  dsimp only [φ]
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

private noncomputable abbrev ceE0 : LocalSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
private noncomputable abbrev ceF : Fin 2 → LocalSpace 1 → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
private noncomputable abbrev ceH : Fin 2 → LocalSpace 1 → EReal := fun _ x ↦ ((x 0 : ℝ) : EReal)
private noncomputable abbrev ceX : ℕ → NetState 2 1 :=
  asyncAdaptProxDgdLiteralIter twoNodeGraph twoNodeMetroMatrix 1 ceF ceH
    (fun _ ↦ Set.univ) (fun _ _ k ↦ k) (fun _ _ ↦ 1 / 4) 0

private lemma ceE0_apply0 : ceE0.ofLp 0 = 1 := rfl

private lemma ceGradF (i : Fin 2) (z : LocalSpace 1) : gradient (ceF i) z = z := by
  simpa only [sub_zero] using (hasGradientAt_half_norm_sub_sq_ce (0 : LocalSpace 1) z).gradient

private lemma cePropH (i : Fin 2) : TauCeti.IsProper (ceH i) :=
  TauCeti.isProper_coe (fun z : LocalSpace 1 ↦ z 0)

private lemma ceLscH (i : Fin 2) : LowerSemicontinuous (ceH i) :=
  (EReal.continuous_coe_iff.mpr
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).lowerSemicontinuous

private lemma ceConvH (i : Fin 2) : Convex ℝ {p : LocalSpace 1 × ℝ | ceH i p.1 ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb _
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, ceH, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
  nlinarith

private lemma ceAsmProb : AsmProb ceF ceH (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ by simpa only [sub_zero] using convexOn_half_norm_sub_sq_ce (0 : LocalSpace 1),
    fun _ z ↦ by
      simpa only [sub_zero] using
        (hasGradientAt_half_norm_sub_sq_ce (0 : LocalSpace 1) z).differentiableAt,
    fun _ ↦ one_pos, fun i u v ↦ ?_, cePropH, ceLscH, ceConvH,
    fun _ ↦ ⟨-(1 / 2 : ℝ), fun z ↦ ?_⟩,
    ⟨-ceE0, ?_, fun z _ ↦ ?_⟩⟩
  · rw [ceGradF i u, ceGradF i v, one_mul]
  · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [ceF, ceH]
    rw [localSpace1_norm_sq z]
    nlinarith [sq_nonneg (z 0 + 1)]
  · rw [consensusObj_def, netObj_eq_sum, Fin.sum_univ_two]
    simp only [consensusVec_apply, ceF, ceH, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  · change consensusObj ceF ceH (-ceE0) ≤ consensusObj ceF ceH z
    rw [consensusObj_def, netObj_eq_sum, consensusObj_def, netObj_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [consensusVec_apply, ceF, ceH, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [norm_neg, localSpace1_norm_sq, PiLp.neg_apply]
    nlinarith [sq_nonneg (z 0 + 1)]

private lemma ceNormE0 : ‖ceE0‖ = 1 := by
  have hsq : ‖ceE0‖ ^ 2 = 1 := by
    rw [localSpace1_norm_sq ceE0]
    change (1 : ℝ) ^ 2 = 1
    norm_num
  nlinarith [norm_nonneg ceE0]

private lemma ceBmSmul (a : ℝ) : blockMaxNorm (consensusVec 2 (a • ceE0)) = |a| := by
  rw [blockMaxNorm_eq_sup']
  have heq : ∀ i : Fin 2, ‖consensusVec 2 (a • ceE0) i‖ = |a| := fun i ↦ by
    rw [consensusVec_apply, norm_smul, Real.norm_eq_abs, ceNormE0, mul_one]
  simp_rw [heq]
  exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
    (Finset.le_sup' (fun _ : Fin 2 ↦ |a|) (Finset.mem_univ 0))

private lemma ceFixedPt :
    proxDgdOp twoNodeMetroMatrix 1 ceF ceH (consensusVec 2 (-ceE0)) = consensusVec 2 (-ceE0) := by
  refine PiLp.ext fun i ↦ ?_
  rw [proxDgdOp_apply cePropH ceLscH ceConvH twoNodeMetroMatrix one_pos ceF _ i,
    mixOp_consensusVec isAveragingMatrix_twoNodeMetroMatrix.row_sum (-ceE0),
    consensusVec_apply, ceGradF i (-ceE0), one_smul, sub_self, Real.toNNReal_one]
  simpa [ceE0] using proximalMap_coord0 one_pos (0 : LocalSpace 1)

private lemma ceFixedPtUniq (y : NetState 2 1) (hy : proxDgdOp twoNodeMetroMatrix 1 ceF ceH y = y) :
    y = consensusVec 2 (-ceE0) := by
  have hcoord : ∀ i : Fin 2, y i = (mixOp twoNodeMetroMatrix y) i - y i - ceE0 := fun i ↦ by
    have hi := congrArg (fun u : NetState 2 1 ↦ u i) hy.symm
    rw [proxDgdOp_apply cePropH ceLscH ceConvH twoNodeMetroMatrix one_pos ceF y i,
      ceGradF i (y i), one_smul, Real.toNNReal_one] at hi
    dsimp only [ceH] at hi
    simpa [ceE0] using hi.trans (proximalMap_coord0 one_pos ((mixOp twoNodeMetroMatrix y) i - y i))
  have h0 := congrArg (fun u : LocalSpace 1 ↦ u 0) (hcoord 0)
  have h1 := congrArg (fun u : LocalSpace 1 ↦ u 0) (hcoord 1)
  simp only [mixOp_apply, Fin.sum_univ_two, twoNodeMetroMatrix_apply, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  have hy0 : (y 0) 0 = -1 := by linarith
  have hy1 : (y 1) 0 = -1 := by linarith
  refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
  fin_cases j
  fin_cases i
  · simpa [ceE0_apply0] using hy0
  · simpa [ceE0_apply0] using hy1

private lemma ceClosedForm (hCausal : Optimization.IsCausalSchedule (fun _ ↦ Set.univ)
    (effTimestamp twoNodeGraph (fun _ _ k ↦ k))) (k : ℕ) :
    ceX k = consensusVec 2 ((4 * ((3 / 4 : ℝ) ^ k - 1)) • ceE0) := by
  induction k with
  | zero =>
    dsimp only [ceX]
    rw [asyncAdaptProxDgdLiteralIter_zero]
    refine PiLp.ext fun _ ↦ PiLp.ext fun j ↦ ?_
    fin_cases j
    simp
  | succ k ih =>
    refine PiLp.ext fun i ↦ ?_
    have hsucc := asyncAdaptProxDgdLiteralIter_succ_of_mem (G := twoNodeGraph)
      twoNodeMetroMatrix 1 ceF ceH hCausal (fun _ _ ↦ 1 / 4) 0 (i := i) (Set.mem_univ k)
    change ceX (k + 1) i = _ at hsucc
    have heff : (WithLp.toLp 2 fun j ↦ ceX (effTimestamp twoNodeGraph (fun _ _ k ↦ k) i j k) j) =
        ceX k := by
      refine PiLp.ext fun j ↦ ?_
      change ceX (effTimestamp twoNodeGraph (fun _ _ k ↦ k) i j k) j = ceX k j
      by_cases hij : i = j
      · subst hij; rw [effTimestamp_self]
      · rw [effTimestamp_of_adj twoNodeGraph (fun _ _ k ↦ k) hij]
    rw [hsucc, heff, ih, adaptProxDgdLiteralBlockStep_apply,
      mixOp_consensusVec isAveragingMatrix_twoNodeMetroMatrix.row_sum, consensusVec_apply,
      ceGradF i _]
    rw [one_smul, Real.toNNReal_one]
    have hprox := proximalMap_coord0 one_pos ((4 * ((3 / 4 : ℝ) ^ k - 1)) • ceE0 +
      (1 / 4 : ℝ) • ((4 * ((3 / 4 : ℝ) ^ k - 1)) • ceE0 - (4 * ((3 / 4 : ℝ) ^ k - 1)) • ceE0 -
        (4 * ((3 / 4 : ℝ) ^ k - 1)) • ceE0))
    dsimp only [ceH] at hprox ⊢
    rw [hprox]
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    simp only [consensusVec_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      NNReal.coe_one, mul_one]
    ring

private lemma ceTendsto (hclosed : ∀ k : ℕ, ceX k = consensusVec 2 ((4 * ((3 / 4 : ℝ) ^ k - 1)) •
    ceE0)) : Filter.Tendsto ceX Filter.atTop (nhds (consensusVec 2 ((-4 : ℝ) • ceE0))) := by
  rw [tendsto_netState_iff_blockMaxNorm, Metric.tendsto_atTop]
  have hpow_le : ∀ k : ℕ, (3 / 4 : ℝ) ^ k ≤ 4 / ((k : ℝ) + 4) := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ']
      have hstep1 : (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ k ≤ (3 / 4 : ℝ) * (4 / ((k : ℝ) + 4)) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      have hstep2 : (3 / 4 : ℝ) * (4 / ((k : ℝ) + 4)) ≤ 4 / (((k + 1 : ℕ) : ℝ) + 4) := by
        rw [show (3 / 4 : ℝ) * (4 / ((k : ℝ) + 4)) = 3 / ((k : ℝ) + 4) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        linarith
      exact hstep1.trans hstep2
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / ε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hsub : ceX k - consensusVec 2 ((-4 : ℝ) • ceE0) =
      consensusVec 2 ((4 * (3 / 4 : ℝ) ^ k) • ceE0) := by
    rw [hclosed k]
    refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
    fin_cases j
    simp; ring
  have hbm : blockMaxNorm (ceX k - consensusVec 2 ((-4 : ℝ) • ceE0)) = 4 * (3 / 4 : ℝ) ^ k := by
    rw [hsub, ceBmSmul, abs_of_nonneg (by positivity)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (blockMaxNorm_nonneg _), hbm]
  calc 4 * (3 / 4 : ℝ) ^ k
      ≤ 4 * (4 / ((k : ℝ) + 4)) := mul_le_mul_of_nonneg_left (hpow_le k) (by norm_num)
    _ = 16 / ((k : ℝ) + 4) := by ring
    _ ≤ 16 / (N : ℝ) := by
        refine div_le_div_of_nonneg_left (by norm_num) ?_ ?_
        · exact lt_trans (div_pos (by norm_num) hε) hN
        · have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          linarith
    _ < ε := (div_lt_iff₀ (lt_trans (div_pos (by norm_num) hε) hN)).mpr
        ((div_lt_iff₀ hε).mp hN |>.trans_eq (mul_comm _ _))

/-- **Formalization Note 2 (`eq:adapt_DGDxiupdate`, `eq:fp_adapt`, Theorem 3 `thm:adapt_step`,
`arxiv.tex:763, 766–773, 1728, 1738, 1742–1743`)**:
All hypotheses of Theorem 3 (`thm:adapt_step`) hold on $K_2$ with $f_i(x) = \frac{1}{2}\|x\|^2$,
$h_i(x) = x$, $\alpha = 1$, $K_i = \mathbb{N}_0$, $s_{ij}^k = k$, $\gamma_i^k = 1/4$, and
$x_0 = 0$, yet the literal unscaled update `asyncAdaptProxDgdLiteralIter` (`\prox_{\alpha h_i}`)
is non-stationary, converges to `consensusVec 2 ((-4 : ℝ) • e₀)` instead of the unique fixed
point `consensusVec 2 (-e₀)` of `proxDgdOp`, and violates the linear rate bound at `k = 4`. -/
theorem erratum_adaptStep_unscaledProx_not_fixedPt :
    let e₀ : LocalSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let f : Fin 2 → LocalSpace 1 → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let h : Fin 2 → LocalSpace 1 → EReal := fun _ x ↦ ((x 0 : ℝ) : EReal)
    let L : Fin 2 → ℝ := fun _ ↦ 1
    let μ : Fin 2 → ℝ := fun _ ↦ 1
    let α : ℝ := 1
    let K : Fin 2 → Set ℕ := fun _ ↦ Set.univ
    let s : Fin 2 → Fin 2 → ℕ → ℕ := fun _ _ k ↦ k
    let γ : Fin 2 → ℕ → ℝ := fun _ _ ↦ 1 / 4
    let γmin : Fin 2 → ℝ := fun _ ↦ 1 / 4
    let x := asyncAdaptProxDgdLiteralIter twoNodeGraph twoNodeMetroMatrix α f h K s γ 0
    let xStar : NetState 2 1 := consensusVec 2 (-e₀)
    let xLim : NetState 2 1 := consensusVec 2 ((-4 : ℝ) • e₀)
    2 ≤ 2 ∧ twoNodeGraph.Connected ∧
      IsAveragingMatrix twoNodeGraph twoNodeMetroMatrix ∧
      AsmProb f h L ∧
      AsmStrongConvexity f μ ∧
      AsmPartialAsync twoNodeGraph 0 0 K s ∧
      0 < α ∧ (∀ i, 0 < γmin i) ∧ (∀ i k, k ∈ K i → γmin i ≤ γ i k) ∧
      adaptStepCond twoNodeMetroMatrix α f K γ x ∧
      (∀ k i, x (k + 1) i ≠ x k i) ∧
      proxDgdOp twoNodeMetroMatrix α f h xStar = xStar ∧
      (∀ y : NetState 2 1, proxDgdOp twoNodeMetroMatrix α f h y = y → y = xStar) ∧
      (∀ k : ℕ, x k = consensusVec 2 ((4 * ((3 / 4 : ℝ) ^ k - 1)) • e₀)) ∧
      Filter.Tendsto x Filter.atTop (nhds xLim) ∧
      xLim ≠ xStar ∧
      (adaptStepRate α γmin μ) ^ 4 * blockMaxNorm (0 - xStar) < blockMaxNorm (x 4 - xStar) := by
  intro e₀ f h L μ α K s γ γmin x xStar xLim
  have hp : AsmProb f h L := ceAsmProb
  have hsc : AsmStrongConvexity f μ :=
    ⟨fun _ ↦ one_pos, fun _ ↦ by
      simpa [f] using strongConvexOn_half_norm_sub_sq_ce (0 : LocalSpace 1)⟩
  have hPA : AsmPartialAsync twoNodeGraph 0 0 K s :=
    ⟨fun _ k ↦ ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Set.mem_univ k⟩,
      fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hCond : adaptStepCond twoNodeMetroMatrix α f K γ x :=
    adaptStepCond_of_le_const (by decide) connected_twoNodeGraph
      isAveragingMatrix_twoNodeMetroMatrix one_pos hp
      (fun _ _ _ ↦ by dsimp only [γ]; norm_num)
      (fun i _ _ ↦ by rw [twoNodeMetroMatrix_apply i i]; dsimp only [α, γ, L]; norm_num) x
  have hclosed : ∀ k : ℕ, x k = consensusVec 2 ((4 * ((3 / 4 : ℝ) ^ k - 1)) • e₀) :=
    ceClosedForm hPA.to_asmTotalAsync.isCausalSchedule
  have hnonstat : ∀ k i, x (k + 1) i ≠ x k i := fun k i heq ↦ by
    have hc := congrArg (fun v : LocalSpace 1 ↦ v 0) heq
    rw [hclosed (k + 1), hclosed k] at hc
    simp only [consensusVec_apply, PiLp.smul_apply, smul_eq_mul] at hc
    have he0 : e₀.ofLp 0 = 1 := rfl
    rw [he0, mul_one, mul_one] at hc
    have hpow : (3 / 4 : ℝ) ^ k = 0 := by rw [pow_succ'] at hc; linarith
    exact absurd hpow (pow_ne_zero k (by norm_num))
  have hne : xLim ≠ xStar := fun heq ↦ by
    have h0 := congrArg (fun u : NetState 2 1 ↦ u 0 0) heq
    simp only [xLim, xStar, consensusVec_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul] at h0
    have he0 : e₀.ofLp 0 = 1 := rfl
    rw [he0] at h0
    norm_num at h0
  have hviol : (adaptStepRate α γmin μ) ^ 4 * blockMaxNorm (0 - xStar) <
      blockMaxNorm (x 4 - xStar) := by
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ γmin i * μ i) = (1 / 4 : ℝ) :=
      le_antisymm ((Finset.inf'_le (fun i ↦ γmin i * μ i) (Finset.mem_univ 0)).trans_eq
        (by dsimp [γmin, μ]; norm_num))
        (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by dsimp [γmin, μ]; norm_num)
    have hrate_val : (adaptStepRate α γmin μ) ^ 4 = (16 / 25 : ℝ) := by
      rw [adaptStepRate_def, hinf]
      dsimp only [α]
      rw [show (1 : ℝ) / (1 + 1 * (1 / 4 : ℝ)) = 4 / 5 by norm_num,
        show Real.sqrt (4 / 5) ^ 4 = (Real.sqrt (4 / 5) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have hbm0 : blockMaxNorm (0 - xStar) = 1 := by
      have h0 : (0 : NetState 2 1) - xStar = consensusVec 2 ((1 : ℝ) • e₀) :=
        PiLp.ext fun i ↦ by simp [xStar]
      rw [h0, ceBmSmul, abs_one]
    have hbm4 : blockMaxNorm (x 4 - xStar) = (111 / 64 : ℝ) := by
      have h4 : x 4 - xStar = consensusVec 2 ((-111 / 64 : ℝ) • e₀) := by
        rw [hclosed 4]
        refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
        fin_cases j
        simp only [PiLp.sub_apply, consensusVec_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul, xStar]
        norm_num
      rw [h4, ceBmSmul]
      norm_num
    rw [hrate_val, hbm0, hbm4]
    norm_num
  exact ⟨le_rfl, connected_twoNodeGraph, isAveragingMatrix_twoNodeMetroMatrix, hp, hsc, hPA,
    one_pos, fun _ ↦ by dsimp [γmin]; norm_num, fun _ _ _ ↦ le_rfl, hCond, hnonstat,
    ceFixedPt, ceFixedPtUniq, hclosed, ceTendsto hclosed, hne, hviol⟩

/-- **Formalization Note 4 (Lemma 3 `lemma:DGDATCoptimalitygap`, `arxiv.tex:1044-1046, 1104,
1837`)**: in `v2`, `W.PosDef` was moved to Section IV-B (`arxiv.tex:1104`) after Lemma 3, even
though Appendix H (`arxiv.tex:1837`) still assumes `W ≻ 0`. On $K_2$ with the non-PSD averaging
matrix $W = \bigl(\begin{smallmatrix}1/4 & 3/4\\ 3/4 & 1/4\end{smallmatrix}\bigr)$ and
$f_0(x) = \frac{1}{2}\|x - e_0\|^2$, $f_1(x) = \frac{1}{2}\|x + e_0\|^2$, $h_i \equiv 0$, all
explicit hypotheses of Lemma 3 hold, yet `dgdAtcOp W 3 f` has no fixed points, and at
$\alpha = 1 \in (0, 2/\max_i L_i)$ the fixed point $(-e_0/2, e_0/2)$ violates
$F(\mathbf{x}^\star) \le F_{\mathrm{opt}}$ ($9/4 > 1$). -/
theorem erratum_dgdAtc_without_posDef :
    let e₀ : LocalSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let W : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = j then 1 / 4 else 3 / 4
    let f : Fin 2 → LocalSpace 1 → ℝ := fun i x ↦
      if i = 0 then (1 / 2 : ℝ) * ‖x - e₀‖ ^ 2 else (1 / 2 : ℝ) * ‖x - (-e₀)‖ ^ 2
    let L : Fin 2 → ℝ := fun _ ↦ 1
    let xStar : NetState 2 1 :=
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (-1 / 2 : ℝ) • e₀ else (1 / 2 : ℝ) • e₀
    2 ≤ 2 ∧ twoNodeGraph.Connected ∧ IsAveragingMatrix twoNodeGraph W ∧ ¬ W.PosDef ∧
      AsmProb f (fun _ _ ↦ 0) L ∧
      Bornology.IsBounded {z : LocalSpace 1 | IsMinOn (consensusObj f (fun _ _ ↦ 0)) Set.univ z} ∧
      (Function.fixedPoints (dgdAtcOp W 3 f) = ∅) ∧
      dgdAtcStepCond L 1 ∧ dgdAtcOp W 1 f xStar = xStar ∧
      IsMinOn (consensusObj f (fun _ _ ↦ 0)) Set.univ (0 : LocalSpace 1) ∧
      optVal f (fun _ _ ↦ 0) (0 : LocalSpace 1) < netCost f xStar := by
  intro e₀ W f L xStar
  let c : Fin 2 → LocalSpace 1 := fun i ↦ if i = 0 then e₀ else -e₀
  have hf_eq : ∀ i x, f i x = (1 / 2 : ℝ) * ‖x - c i‖ ^ 2 := fun i x ↦ by
    fin_cases i <;> rfl
  have hf_grad : ∀ i z, gradient (f i) z = z - c i := fun i z ↦ by
    have heq : f i = fun u ↦ (1 / 2 : ℝ) * ‖u - c i‖ ^ 2 := funext (hf_eq i)
    rw [heq]; exact (hasGradientAt_half_norm_sub_sq_ce (c i) z).gradient
  have hW : IsAveragingMatrix twoNodeGraph W := by
    refine ⟨fun i j ↦ by dsimp [W]; split_ifs <;> norm_num,
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
      fun i ↦ by fin_cases i <;> simp [W, Fin.sum_univ_two] <;> norm_num,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [W]⟩
  have hnotPD : ¬ W.PosDef := fun hPD ↦ by
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    have hv : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [v] at h0
    have hpos := hPD.dotProduct_mulVec_pos hv
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, v, W] at hpos; norm_num at hpos
  have hcons_val : ∀ z : LocalSpace 1, consensusObj f (fun _ _ ↦ 0) z =
      (((z 0) ^ 2 + 1 : ℝ) : EReal) := fun z ↦ by
    rw [consensusObj_def, netObj_eq_sum, Fin.sum_univ_two]
    have hf0 : f 0 z = (1 / 2 : ℝ) * ‖z - e₀‖ ^ 2 := rfl
    have hf1 : f 1 z = (1 / 2 : ℝ) * ‖z - (-e₀)‖ ^ 2 := rfl
    have he0 : e₀ 0 = 1 := rfl
    simp only [consensusVec_apply, add_zero, hf0, hf1, localSpace1_norm_sq, PiLp.sub_apply,
      PiLp.neg_apply, he0, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring
  have hmin0 : IsMinOn (consensusObj f (fun _ _ ↦ 0)) Set.univ (0 : LocalSpace 1) := fun z _ ↦ by
    change consensusObj f (fun _ _ ↦ 0) 0 ≤ consensusObj f (fun _ _ ↦ 0) z
    rw [hcons_val, hcons_val, EReal.coe_le_coe_iff]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    nlinarith [sq_nonneg (z 0)]
  have hp : AsmProb f (fun _ _ ↦ 0) L :=
    ⟨fun i ↦ by
      rw [show f i = fun u ↦ (1 / 2 : ℝ) * ‖u - c i‖ ^ 2 from funext (hf_eq i)]
      exact convexOn_half_norm_sub_sq_ce (c i),
      fun i x ↦ by
      rw [show f i = fun u ↦ (1 / 2 : ℝ) * ‖u - c i‖ ^ 2 from funext (hf_eq i)]
      exact (hasGradientAt_half_norm_sub_sq_ce (c i) x).differentiableAt,
      fun _ ↦ one_pos,
      fun i x y ↦ by rw [hf_grad, hf_grad, one_mul, show (x - c i) - (y - c i) = x - y by abel],
      fun _ ↦ TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
      fun _ ↦ lowerSemicontinuous_const,
      fun _ ⟨_, r₁⟩ h1 ⟨_, r₂⟩ h2 a b ha hb _ ↦ by
        simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul,
          EReal.coe_nonneg] at h1 h2 ⊢
        exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2),
      fun i ↦ ⟨0, fun x ↦ EReal.coe_nonneg.mpr (by rw [hf_eq i]; positivity)⟩,
      ⟨0, by rw [hcons_val]; exact EReal.coe_ne_top _, hmin0⟩⟩
  have hbd : Bornology.IsBounded
      {z : LocalSpace 1 | IsMinOn (consensusObj f (fun _ _ ↦ 0)) Set.univ z} :=
    (Bornology.isBounded_singleton (x := (0 : LocalSpace 1))).subset fun z hz ↦ by
      have hle : consensusObj f (fun _ _ ↦ 0) z ≤ consensusObj f (fun _ _ ↦ 0) 0 :=
        hz (Set.mem_univ (0 : LocalSpace 1))
      rw [hcons_val, hcons_val, EReal.coe_le_coe_iff] at hle
      simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add] at hle
      have hz_eq : z 0 = 0 := by nlinarith [sq_nonneg (z 0)]
      exact Set.mem_singleton_iff.mpr (PiLp.ext fun j ↦ by fin_cases j; exact hz_eq)
  have hW00 : W 0 0 = 1 / 4 := rfl
  have hW01 : W 0 1 = 3 / 4 := rfl
  have hW10 : W 1 0 = 3 / 4 := rfl
  have hW11 : W 1 1 = 1 / 4 := rfl
  have hc0 : c 0 = e₀ := rfl
  have hc1 : c 1 = -e₀ := rfl
  have he0 : e₀ 0 = 1 := rfl
  have hempty : Function.fixedPoints (dgdAtcOp W 3 f) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun x hx ↦ by
      have hx0 : (dgdAtcOp W 3 f x 0) 0 = (x 0) 0 := congrArg (fun u : NetState 2 1 ↦ u 0 0) hx
      have hx1 : (dgdAtcOp W 3 f x 1) 0 = (x 1) 0 := congrArg (fun u : NetState 2 1 ↦ u 1 0) hx
      rw [dgdAtcOp_apply, Fin.sum_univ_two] at hx0 hx1
      simp only [hW00, hW01, hW10, hW11, hf_grad, hc0, hc1, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, he0] at hx0 hx1
      linarith
  have hfix : dgdAtcOp W 1 f xStar = xStar := PiLp.ext fun i ↦ PiLp.ext fun j ↦ by
    fin_cases j
    change (dgdAtcOp W 1 f xStar i) 0 = (xStar i) 0
    rw [dgdAtcOp_apply, Fin.sum_univ_two]
    have hxS0 : xStar 0 = (-1 / 2 : ℝ) • e₀ := rfl
    have hxS1 : xStar 1 = (1 / 2 : ℝ) • e₀ := rfl
    fin_cases i
    · change (W 0 0 • (xStar 0 - (1 : ℝ) • gradient (f 0) (xStar 0)) +
        W 0 1 • (xStar 1 - (1 : ℝ) • gradient (f 1) (xStar 1))) 0 = (xStar 0) 0
      rw [hW00, hW01, hf_grad, hf_grad, hc0, hc1, hxS0, hxS1]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, he0]
      norm_num
    · change (W 1 0 • (xStar 0 - (1 : ℝ) • gradient (f 0) (xStar 0)) +
        W 1 1 • (xStar 1 - (1 : ℝ) • gradient (f 1) (xStar 1))) 0 = (xStar 1) 0
      rw [hW10, hW11, hf_grad, hf_grad, hc0, hc1, hxS0, hxS1]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, he0]
      norm_num
  have hlt : optVal f (fun _ _ ↦ 0) (0 : LocalSpace 1) < netCost f xStar := by
    rw [optVal_def, hcons_val, EReal.toReal_coe, netCost_def, Fin.sum_univ_two]
    have hf0 : f 0 (xStar 0) = (1 / 2 : ℝ) * ‖xStar 0 - e₀‖ ^ 2 := rfl
    have hf1 : f 1 (xStar 1) = (1 / 2 : ℝ) * ‖xStar 1 - (-e₀)‖ ^ 2 := rfl
    have hxS0 : xStar 0 = (-1 / 2 : ℝ) • e₀ := rfl
    have hxS1 : xStar 1 = (1 / 2 : ℝ) • e₀ := rfl
    rw [hf0, hf1, localSpace1_norm_sq, localSpace1_norm_sq, hxS0, hxS1]
    simp only [PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      he0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    norm_num
  exact ⟨le_rfl, connected_twoNodeGraph, hW, hnotPD, hp, hbd, hempty,
    dgdAtcStepCond_iff.mpr ⟨one_pos, fun _ ↦ by norm_num [L]⟩, hfix, hmin0, hlt⟩

end Papers.arxiv_2312_06508
