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

public import Papers.arxiv_2312_06508.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Asynchronous DGD-ATC for Smooth Consensus Optimization

Formalization of Bertsekas Proposition B.9, DGD-ATC fixed-point characterization, Lemma 3
(`lemma:DGDATCoptimalitygap`), block pseudo-contractivity and nonexpansiveness of `dgdAtcOp`,
Theorems 5–7 (`thm:totalATC`, `thm:partialATC`, `thm:adaptATC`), and the step-size /
contraction-rate comparison with Prox-DGD (`arXiv:2312.06508v2`, Section IV, Appendices H–K),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Formalization note: In `(eq:rhodgdatc)` (`arxiv.tex:1124`, Theorem 6 `thm:partialATC`,
`arXiv:2312.06508v2`), the paper writes $\hat{\rho} \in (0, 1)$, whereas $\hat{\rho} = 0$ is
attained when $\mu_i = L_i = \alpha = 1$; the exact range is $\hat{\rho} \in [0, 1)$
(`dgdAtcRate_mem_Ico`).
-/

public section

namespace Papers.arxiv_2312_06508

open scoped InnerProductSpace RealInnerProductSpace NNReal

/-! ### Bertsekas Proposition B.9: Compactness of Convex Sublevel Sets -/

/-- **Bertsekas Proposition B.9**: if a convex real-valued function $\varphi$ on a
finite-dimensional real normed space has a nonempty bounded sublevel set
$\{y : \varphi(y) \le c_0\}$, then every sublevel set $\{y : \varphi(y) \le c\}$ is compact. -/
theorem convex_sublevel_isCompact_of_isBounded_sublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ) {c₀ : ℝ}
    (hne : {y | φ y ≤ c₀}.Nonempty) (hbd : Bornology.IsBounded {y | φ y ≤ c₀})
    (c : ℝ) : IsCompact {y | φ y ≤ c} := by
  have hcont : Continuous φ := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le hcont continuous_const, ?_⟩
  by_contra hunbd
  obtain ⟨x₀, hx₀⟩ := hne; change φ x₀ ≤ c₀ at hx₀; obtain ⟨R, hR⟩ := hbd.subset_closedBall x₀
  let s : ℝ := max R 0 + 1; have hs_pos : 0 < s := by positivity
  have hy_exists : ∀ k : ℕ, ∃ y : E, φ y ≤ c ∧ (k : ℝ) + 1 ≤ ‖y - x₀‖ := fun k ↦ by
    by_contra hno; push Not at hno
    exact hunbd ((Metric.isBounded_closedBall (x := x₀) (r := (k : ℝ) + 1)).subset fun y hy ↦
      Metric.mem_closedBall.mpr (dist_eq_norm y x₀ ▸ (hno y hy).le))
  choose y hy_sub hy_norm using hy_exists
  let u : ℕ → E := fun k ↦ ‖y k - x₀‖⁻¹ • (y k - x₀)
  have hu_sphere : ∀ k, u k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    simp [u, norm_smul, inv_mul_cancel₀ (lt_of_lt_of_le (by positivity) (hy_norm k)).ne']
  obtain ⟨uLim, huLim_mem, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hu_sphere
  let t : ℕ → ℝ := fun k ↦ s / ‖y (ψ k) - x₀‖
  have ht_lim : Filter.Tendsto t Filter.atTop (nhds 0) := by
    have ht_le : ∀ k, t k ≤ s / ((k : ℝ) + 1) := fun k ↦ by
      have hψk : (k : ℝ) ≤ ψ k := Nat.cast_le.mpr (hψ_mono.id_le k)
      exact div_le_div_of_nonneg_left hs_pos.le (by positivity) (by linarith [hy_norm (ψ k)])
    exact squeeze_zero (fun k ↦ div_nonneg hs_pos.le (norm_nonneg _)) ht_le (by
      simpa using tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have hev_le : ∀ᶠ k in Filter.atTop, φ (x₀ + s • u (ψ k)) ≤ (1 - t k) * c₀ + t k * c := by
    filter_upwards [ht_lim.eventually (Iio_mem_nhds zero_lt_one)] with k hk
    have ht0 : 0 ≤ t k := div_nonneg hs_pos.le (norm_nonneg _)
    rw [show x₀ + s • u (ψ k) = (1 - t k) • x₀ + t k • y (ψ k) by
      dsimp only [u, t]; rw [smul_smul, ← div_eq_mul_inv, sub_smul, one_smul, smul_sub]; abel]
    simpa only [smul_eq_mul] using (hconv.2 (Set.mem_univ x₀) (Set.mem_univ (y (ψ k)))
      (sub_nonneg.mpr hk.le) ht0 (sub_add_cancel 1 (t k))).trans (add_le_add
        (mul_le_mul_of_nonneg_left hx₀ (sub_nonneg.mpr hk.le))
        (mul_le_mul_of_nonneg_left (hy_sub (ψ k)) ht0))
  have hrhs_lim : Filter.Tendsto (fun k ↦ (1 - t k) * c₀ + t k * c) Filter.atTop (nhds c₀) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).mul_const c₀).add
      (ht_lim.mul_const c)
  have hlim_c0 : φ (x₀ + s • uLim) ≤ c₀ :=
    le_of_tendsto_of_tendsto (hcont.continuousAt.tendsto.comp
      (tendsto_const_nhds.add (hψ_lim.const_smul s))) hrhs_lim hev_le
  have hle_R : ‖(x₀ + s • uLim) - x₀‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hR hlim_c0
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le, show ‖uLim‖ = 1 by
    simpa [Metric.mem_sphere, dist_zero_right] using huLim_mem, mul_one] at hle_R
  linarith [le_max_left R 0]

variable {n d : ℕ}

/-! ### DGD-ATC Fixed-Point Characterization and Continuity -/

/-- Fixed points of the synchronous DGD-ATC operator coincide with stationary points of the
penalized objective $\mathcal{L}_\alpha(\mathbf{x})$. -/
theorem dgdAtcOp_eq_self_iff_atcSmoothGrad_eq_zero {W : Matrix (Fin n) (Fin n) ℝ}
    (hPD : W.PosDef) {α : ℝ} (hα : α ≠ 0) (f : Fin n → LocalSpace d → ℝ)
    (xStar : NetState n d) :
    dgdAtcOp W α f xStar = xStar ↔ atcSmoothGrad W α f xStar = 0 := by
  refine ⟨fun hfix ↦ ?_, fun hgrad ↦ ?_⟩
  · have hinv := congrArg (mixOp W⁻¹) hfix
    rw [dgdAtcOp_def, mixOp_inv_mul_cancel hPD] at hinv
    rw [atcSmoothGrad_def, show mixOp W⁻¹ xStar - xStar = -(α • netGrad f xStar) by
      rw [← hinv]; abel, smul_neg, inv_smul_smul₀ hα, add_neg_cancel]
  · rw [atcSmoothGrad_def] at hgrad
    have hsmul := congrArg (α • ·) hgrad
    simp only [smul_add, smul_inv_smul₀ hα, smul_zero] at hsmul
    rw [dgdAtcOp_def, show xStar - α • netGrad f xStar = mixOp W⁻¹ xStar by
      rw [← add_zero (xStar - α • netGrad f xStar), ← hsmul]; abel, mixOp_mul_inv_cancel hPD]

/-- Fixed points of `dgdAtcOp W α f` are global minimizers of `atcSmoothObj W α f` and vice
versa. -/
theorem dgdAtcOp_eq_self_iff_isMinOn {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) (hPD : W.PosDef) {α : ℝ} (hα : 0 < α)
    {f : Fin n → LocalSpace d → ℝ} {L : Fin n → ℝ} (hp : AsmProb f (fun _ _ ↦ 0) L)
    (xStar : NetState n d) :
    dgdAtcOp W α f xStar = xStar ↔ IsMinOn (atcSmoothObj W α f) Set.univ xStar := by
  rw [dgdAtcOp_eq_self_iff_atcSmoothGrad_eq_zero hPD hα.ne' f xStar]
  exact (isMinOn_iff_gradient_eq_zero_of_convexOn (convexOn_atcSmoothObj hW hPD hα hp.f_convex)
    (hasGradientAt_atcSmoothObj hW.isSymm hα.ne' hp.f_diff) xStar).symm

/-- Continuity of the synchronous DGD-ATC operator under Lipschitz local gradients. -/
theorem continuous_dgdAtcOp (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    {f : Fin n → LocalSpace d → ℝ} {L : Fin n → ℝ} (hp : AsmProb f (fun _ _ ↦ 0) L) :
    Continuous (dgdAtcOp W α f) := by
  have hgrad : Continuous (netGrad f) :=
    (funext (netGrad_def f)).symm ▸ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (hp.lipschitzWith_grad i).continuous.comp ((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 _)))
  exact (funext (dgdAtcOp_def W α f)).symm ▸
    (mixOp W).continuous.comp (continuous_id.sub (hgrad.const_smul α))

/-- The fixed-point set of `dgdAtcOp W α f` is closed in `NetState n d`. -/
theorem isClosed_fixedPoints_dgdAtcOp (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    {f : Fin n → LocalSpace d → ℝ} {L : Fin n → ℝ} (hp : AsmProb f (fun _ _ ↦ 0) L) :
    IsClosed (Function.fixedPoints (dgdAtcOp W α f)) :=
  isClosed_eq (continuous_dgdAtcOp W α hp) continuous_id

/-! ### Lemma 3: Fixed-Point Existence and Optimality Gap for DGD-ATC -/

private lemma consensusObj_zeroReg (f : Fin n → LocalSpace d → ℝ) (z : LocalSpace d) :
    consensusObj f (fun _ _ ↦ 0) z = ((∑ i : Fin n, f i z : ℝ) : EReal) := by
  rw [consensusObj_def, netObj_def, TauCeti.erealCompositeObj_def, netReg_def, netCost_def]
  simp

private lemma optVal_zeroReg (f : Fin n → LocalSpace d → ℝ) (zOpt : LocalSpace d) :
    optVal f (fun _ _ ↦ 0) zOpt = ∑ i : Fin n, f i zOpt := by
  rw [optVal_def, consensusObj_zeroReg, EReal.toReal_coe]

private lemma atcSmoothObj_consensusVec {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) (hPD : W.PosDef) (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    (z : LocalSpace d) : atcSmoothObj W α f (consensusVec n z) = ∑ i : Fin n, f i z := by
  simp [atcSmoothObj_def, mixOp_inv_consensusVec hW hPD, netCost_def]

private lemma isMinOn_consensusObj_iff (f : Fin n → LocalSpace d → ℝ) (y : LocalSpace d) :
    IsMinOn (consensusObj f (fun _ _ ↦ 0)) Set.univ y ↔
      ∀ z, ∑ i : Fin n, f i y ≤ ∑ i : Fin n, f i z := by
  have h (z) : (consensusObj f (fun _ _ ↦ 0) y ≤ consensusObj f (fun _ _ ↦ 0) z) ↔
      ∑ i : Fin n, f i y ≤ ∑ i : Fin n, f i z := by
    rw [consensusObj_zeroReg, consensusObj_zeroReg, EReal.coe_le_coe_iff]
  exact ⟨fun hy z ↦ (h z).mp (hy (Set.mem_univ z)), fun hy z _ ↦ (h z).mpr (hy z)⟩

private lemma networkCost_consensusProj_le [NeZero n] {f : Fin n → LocalSpace d → ℝ}
    {L : Fin n → ℝ} (hp : AsmProb f (fun _ _ ↦ 0) L) (x : NetState n d) :
    let Lmax := Finset.univ.sup' Finset.univ_nonempty L
    netCost f (consensusProj x) ≤ netCost f x +
      ‖netGrad f x‖ * ‖x - consensusProj x‖ + Lmax / 2 * ‖x - consensusProj x‖ ^ 2 := by
  intro Lmax
  have hLmax_pos : 0 < Lmax := (hp.smooth_pos 0).trans_le (Finset.le_sup' L (Finset.mem_univ 0))
  have hlip := lipschitzWith_netGrad (M := fun i ↦ ⟨L i, (hp.smooth_pos i).le⟩)
    hp.lipschitzWith_grad (M_max := ⟨Lmax, hLmax_pos.le⟩)
    fun i ↦ Subtype.mk_le_mk.mpr (Finset.le_sup' L (Finset.mem_univ i))
  have hhg : TauCeti.HasLipschitzGrad Lmax (netCost f) (netGrad f) :=
    ⟨hLmax_pos.le, fun z ↦ by
      simpa [netGrad_def] using hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hasGradientAt_netCost (fun i y ↦ hp.f_hasGradientAt i y) z),
      fun u v ↦ by
        have h := hlip.dist_le_mul u v; rw [dist_eq_norm, dist_eq_norm] at h
        rw [netGrad_def, netGrad_def]; exact h⟩
  have hdesc := hhg.apply_le_add_inner_add_div_norm_sq x (consensusProj x)
  rw [norm_sub_rev (consensusProj x) x] at hdesc
  linarith [show ⟪netGrad f x, consensusProj x - x⟫_ℝ ≤ ‖netGrad f x‖ * ‖x - consensusProj x‖ by
    simpa [norm_sub_rev] using real_inner_le_norm (netGrad f x) (consensusProj x - x)]

private lemma norm_netGrad_sq_le [NeZero n] {f : Fin n → LocalSpace d → ℝ} {L : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) {fLow : ℝ} (hfLow : ∀ i y, fLow ≤ f i y)
    (x : NetState n d) :
    let Lmax := Finset.univ.sup' Finset.univ_nonempty L
    ‖netGrad f x‖ ^ 2 ≤ 2 * Lmax * (netCost f x - n * fLow) := by
  intro Lmax
  have hcoord (i : Fin n) : ‖gradient (f i) (x i)‖ ^ 2 ≤ 2 * Lmax * (f i (x i) - fLow) := by
    have hLi := hp.smooth_pos i
    have hdesc := TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq ⟨hLi.le,
      fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hp.f_hasGradientAt i z), hp.f_smooth i⟩
      (x i) (x i - (L i)⁻¹ • gradient (f i) (x i))
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLi.le), mul_pow] at hdesc
    have hid : -((L i)⁻¹ * ‖gradient (f i) (x i)‖ ^ 2) + L i / 2 * ((L i)⁻¹ ^ 2 *
        ‖gradient (f i) (x i)‖ ^ 2) = -(‖gradient (f i) (x i)‖ ^ 2 / (2 * L i)) := by
      field_simp [hLi.ne']; ring
    exact ((div_le_iff₀' (by positivity : 0 < 2 * L i)).mp
      (by linarith [hfLow i (x i - (L i)⁻¹ • gradient (f i) (x i))])).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Finset.le_sup' L (Finset.mem_univ i)) zero_le_two) (sub_nonneg.mpr (hfLow i (x i))))
  refine (le_of_eq (by rw [PiLp.norm_sq_eq_of_L2]; simp [netGrad_def])).trans
    ((Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord i).trans_eq ?_)
  simp [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, netCost_def]; ring

/-- **Lemma 3 (existence)**: under `AsmProb` with $h_i \equiv 0$, a positive-definite averaging
matrix $W$, and a bounded optimal consensus solution set, `dgdAtcOp W α f` admits at least one
fixed point. -/
theorem dgdAtc_fixedPoints_nonempty {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hn : 2 ≤ n) (hG : G.Connected) (hW : IsAveragingMatrix G W) (hPD : W.PosDef)
    {α : ℝ} (hα : 0 < α) {f : Fin n → LocalSpace d → ℝ} {L : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L)
    (hbd_opt : Bornology.IsBounded
      {z : LocalSpace d | IsMinOn (consensusObj f (fun _ _ ↦ 0)) Set.univ z}) :
    (Function.fixedPoints (dgdAtcOp W α f)).Nonempty := by
  have : NeZero n := ⟨by omega⟩; obtain ⟨zOpt, _, hzOpt_min⟩ := hp.opt_nonempty
  let fOpt := optVal f (fun _ _ ↦ 0) zOpt
  have hfOpt_eq : fOpt = ∑ i : Fin n, f i zOpt := optVal_zeroReg f zOpt
  let Lmax := Finset.univ.sup' Finset.univ_nonempty L
  have hLmax_pos : 0 < Lmax := (hp.smooth_pos 0).trans_le (Finset.le_sup' L (Finset.mem_univ 0))
  choose c hc using hp.bdd_below; let fLow := Finset.univ.inf' Finset.univ_nonempty c
  have hfLow (i y) : fLow ≤ f i y :=
    (Finset.inf'_le c (Finset.mem_univ i)).trans (by simpa using hc i y)
  let β := mixingBeta W hW.isHermitian hn; have hβ_lt : β < 1 := mixingBeta_lt_one hn hG hW
  let C : Set (NetState n d) := {x | atcSmoothObj W α f x ≤ fOpt}
  have hcz_mem : consensusVec n zOpt ∈ C :=
    (atcSmoothObj_consensusVec hW hPD α f zOpt).le.trans hfOpt_eq.symm.le
  have hcont_atc : Continuous (atcSmoothObj W α f) := continuousOn_univ.mp
    ((convexOn_atcSmoothObj hW hPD hα hp.f_convex).continuousOn isOpen_univ)
  let R₁ := Real.sqrt (2 * α * (fOpt - n * fLow) / (1 - β))
  let C₀ := fOpt + Real.sqrt (2 * Lmax * (fOpt - n * fLow)) * R₁ + Lmax / 2 * R₁ ^ 2
  let φ : LocalSpace d → ℝ := fun y ↦ ∑ i : Fin n, f i y
  have hφ_conv : ConvexOn ℝ Set.univ φ := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simpa [φ, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib] using Finset.sum_le_sum
      fun i _ ↦ (hp.f_convex i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
  have hsub_eq : {y : LocalSpace d | φ y ≤ fOpt} =
      {z : LocalSpace d | IsMinOn (consensusObj f (fun _ _ ↦ 0)) Set.univ z} := by
    ext y; simp only [Set.mem_ofPred_eq, isMinOn_consensusObj_iff]
    exact ⟨fun hy z ↦ (hy.trans hfOpt_eq.le).trans ((isMinOn_consensusObj_iff f zOpt).mp
      hzOpt_min z), fun hy ↦ (hy zOpt).trans hfOpt_eq.symm.le⟩
  obtain ⟨R₂, hR₂⟩ := (convex_sublevel_isCompact_of_isBounded_sublevel hφ_conv
    ⟨zOpt, show φ zOpt ≤ fOpt from hfOpt_eq.symm.le⟩
    (hsub_eq ▸ hbd_opt) C₀).isBounded.subset_closedBall (0 : LocalSpace d)
  let R₂' := max R₂ 0
  have hC_sub : C ⊆ Metric.closedBall (0 : NetState n d) (R₁ + Real.sqrt n * R₂') := fun x hx ↦ by
    change atcSmoothObj W α f x ≤ fOpt at hx; rw [atcSmoothObj_def] at hx
    have hquad_nn := inner_mixOp_inv_sub_nonneg hW hPD x
    have hcost_le : netCost f x ≤ fOpt := by
      linarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * α)) hquad_nn]
    have hquad_le : ⟪x, mixOp W⁻¹ x - x⟫_ℝ ≤ 2 * α * (fOpt - n * fLow) := by
      have hge : (n : ℝ) * fLow ≤ netCost f x := by
        simpa [netCost_def] using
          Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hfLow i (x i)
      have h2 := mul_le_mul_of_nonneg_left (show 1 / (2 * α) * ⟪x, mixOp W⁻¹ x - x⟫_ℝ ≤
        fOpt - n * fLow by linarith) (by positivity : 0 ≤ 2 * α)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * α ≠ 0), one_mul] at h2
    have hgap_le : ‖x - consensusProj x‖ ≤ R₁ := Real.sqrt_sq (norm_nonneg (x - consensusProj x)) ▸
      Real.sqrt_le_sqrt ((le_div_iff₀ (sub_pos.mpr hβ_lt)).mpr (by
        nlinarith [one_sub_mixingBeta_mul_norm_sq_le_inner_inv hn hG hW hPD x,
          mul_le_mul_of_nonneg_right hβ_lt.le hquad_nn]))
    have hgrad_le : ‖netGrad f x‖ ≤ Real.sqrt (2 * Lmax * (fOpt - n * fLow)) :=
      Real.sqrt_sq (norm_nonneg (netGrad f x)) ▸ Real.sqrt_le_sqrt ((norm_netGrad_sq_le hp hfLow x)
        |>.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hcost_le _) (by positivity)))
    have hbar_le : φ (avgNode x) ≤ C₀ := by
      rw [show φ (avgNode x) = netCost f (consensusProj x) by
        simp [φ, netCost_def]]; dsimp only [C₀]
      linarith [networkCost_consensusProj_le hp x,
        mul_le_mul hgrad_le hgap_le (norm_nonneg _) (Real.sqrt_nonneg _),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgap_le 2)
          (by positivity : 0 ≤ Lmax / 2)]
    have havg_norm : ‖avgNode x‖ ≤ R₂' :=
      (dist_zero_right (avgNode x) ▸ Metric.mem_closedBall.mp (hR₂ hbar_le)).trans (le_max_left _ 0)
    have hproj_norm : ‖consensusProj x‖ ≤ Real.sqrt n * R₂' := le_of_sq_le_sq (by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      simpa using mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) havg_norm 2) (Nat.cast_nonneg n)) (by positivity)
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [show ‖x‖ ≤ ‖x - consensusProj x‖ + ‖consensusProj x‖ by
      simpa [sub_add_cancel] using norm_add_le (x - consensusProj x) (consensusProj x)]
  obtain ⟨xStar, _, hxStar_min⟩ := (Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_le hcont_atc continuous_const, (Metric.isBounded_closedBall (x := (0 : NetState n d))
      (r := R₁ + Real.sqrt n * R₂')).subset hC_sub⟩).exists_isMinOn ⟨_, hcz_mem⟩
    hcont_atc.continuousOn
  refine ⟨xStar, (dgdAtcOp_eq_self_iff_isMinOn hW hPD hα hp xStar).mpr fun y _ ↦ ?_⟩
  exact if hy : y ∈ C then hxStar_min hy else (hxStar_min hcz_mem).trans (by
    rw [atcSmoothObj_consensusVec hW hPD α f zOpt, ← hfOpt_eq]; exact (lt_of_not_ge hy).le)

/-- **Lemma 3 (optimality gap)**: for any fixed point `xStar` of `dgdAtcOp W α f`,
$F(\mathbf{x}^\star) \le F_{\mathrm{opt}}$, consensus deviation satisfies
$\|\mathbf{x}^\star - \bar{\mathbf{x}}^\star\| \le \frac{\alpha}{1-\beta}
\sqrt{2 L_{\max}(F_{\mathrm{opt}} - n \underline{f})}$, and the averaged cost satisfies
$F_{\mathrm{opt}} \le F(\bar{\mathbf{x}}^\star) \le F_{\mathrm{opt}} + \bigl(\frac{\alpha}{1-\beta}
+ \frac{L_{\max} \alpha^2}{2(1-\beta)^2}\bigr) \cdot 2 L_{\max}(F_{\mathrm{opt}} -
n \underline{f})$. -/
theorem dgdAtc_optimalityGap {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hn : 2 ≤ n) (hG : G.Connected) (hW : IsAveragingMatrix G W) (hPD : W.PosDef)
    {α : ℝ} (hα : 0 < α) {f : Fin n → LocalSpace d → ℝ} {L : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) {zOpt : LocalSpace d}
    (hzOpt : IsMinOn (consensusObj f (fun _ _ ↦ 0)) Set.univ zOpt)
    {xStar : NetState n d} (hxStar : dgdAtcOp W α f xStar = xStar)
    (fLow : ℝ) (hfLow : ∀ i x, fLow ≤ f i x) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let β := mixingBeta W hW.isHermitian hn
    let Lmax := Finset.univ.sup' hne L
    let fOpt := optVal f (fun _ _ ↦ 0) zOpt
    netCost f xStar ≤ fOpt ∧
      ‖xStar - consensusProj xStar‖ ≤
        (α / (1 - β)) * Real.sqrt (2 * Lmax * (fOpt - n * fLow)) ∧
      (∀ i, ‖xStar i - avgNode xStar‖ ≤
        (α / (1 - β)) * Real.sqrt (2 * Lmax * (fOpt - n * fLow))) ∧
      fOpt ≤ netCost f (consensusProj xStar) ∧
      netCost f (consensusProj xStar) ≤
        fOpt + (α / (1 - β) + Lmax * α ^ 2 / (2 * (1 - β) ^ 2)) *
          (2 * Lmax * (fOpt - n * fLow)) := by
  have : NeZero n := ⟨by omega⟩; intro hne β Lmax fOpt
  have hβ_lt : β < 1 := mixingBeta_lt_one hn hG hW
  have hLmax_pos : 0 < Lmax := (hp.smooth_pos 0).trans_le (Finset.le_sup' L (Finset.mem_univ 0))
  have hcost_le : netCost f xStar ≤ fOpt := by
    have h2 : atcSmoothObj W α f xStar ≤ atcSmoothObj W α f (consensusVec n zOpt) :=
      ((dgdAtcOp_eq_self_iff_isMinOn hW hPD hα hp xStar).mp hxStar) (Set.mem_univ _)
    rw [atcSmoothObj_consensusVec hW hPD α f zOpt, ← optVal_zeroReg f zOpt, atcSmoothObj_def] at h2
    linarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * α))
      (inner_mixOp_inv_sub_nonneg hW hPD xStar)]
  have hgrad_sq : ‖netGrad f xStar‖ ^ 2 ≤ 2 * Lmax * (fOpt - n * fLow) :=
    (norm_netGrad_sq_le hp hfLow xStar).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hcost_le _) (by positivity))
  have hnorm_sub_mix : ‖xStar - mixOp W xStar‖ ≤ α * ‖netGrad f xStar‖ := by
    have hsub_mix : xStar - mixOp W xStar = -(α • mixOp W (netGrad f xStar)) := by
      conv_lhs => arg 1; rw [← hxStar, dgdAtcOp_def]
      rw [map_sub, map_smul]; abel
    rw [hsub_mix, norm_neg, norm_smul, Real.norm_of_nonneg hα.le]
    exact mul_le_mul_of_nonneg_left (norm_mixOp_le_of_posDef hW hPD _) hα.le
  have hcons_grad : ‖xStar - consensusProj xStar‖ ≤ (α / (1 - β)) * ‖netGrad f xStar‖ := by
    have h1 := (one_sub_mixingBeta_mul_norm_le_norm_sub_mixOp hn hG hW xStar).trans hnorm_sub_mix
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hβ_lt)]; linarith
  have hcons_le : ‖xStar - consensusProj xStar‖ ≤
      (α / (1 - β)) * Real.sqrt (2 * Lmax * (fOpt - n * fLow)) :=
    hcons_grad.trans (mul_le_mul_of_nonneg_left (Real.sqrt_sq (norm_nonneg (netGrad f xStar)) ▸
      Real.sqrt_le_sqrt hgrad_sq) (div_nonneg hα.le (sub_nonneg.mpr hβ_lt.le)))
  have hopt_le_proj : fOpt ≤ netCost f (consensusProj xStar) := by
    rw [show fOpt = ∑ i : Fin n, f i zOpt from optVal_zeroReg f zOpt]
    simpa [netCost_def] using (isMinOn_consensusObj_iff f zOpt).mp hzOpt _
  have hfun_le : netCost f (consensusProj xStar) ≤
      fOpt + (α / (1 - β) + Lmax * α ^ 2 / (2 * (1 - β) ^ 2)) *
        (2 * Lmax * (fOpt - n * fLow)) := by
    have h1_pos : 0 < 1 - β := sub_pos.mpr hβ_lt
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcons_grad 2)
      (by positivity : 0 ≤ Lmax / 2)
    rw [mul_pow, show Lmax / 2 * ((α / (1 - β)) ^ 2 * ‖netGrad f xStar‖ ^ 2) =
      (Lmax * α ^ 2 / (2 * (1 - β) ^ 2)) * ‖netGrad f xStar‖ ^ 2 by
      field_simp [h1_pos.ne']] at h2
    linarith [networkCost_consensusProj_le hp xStar,
      show ‖netGrad f xStar‖ * ‖xStar - consensusProj xStar‖ ≤ (α / (1 - β)) *
        ‖netGrad f xStar‖ ^ 2 by nlinarith [norm_nonneg (netGrad f xStar)],
      mul_le_mul_of_nonneg_left hgrad_sq
        (by positivity : 0 ≤ α / (1 - β) + Lmax * α ^ 2 / (2 * (1 - β) ^ 2))]
  exact ⟨hcost_le, hcons_le, fun i ↦ (norm_node_sub_avgNode_le xStar i).trans hcons_le,
    hopt_le_proj, hfun_le⟩

/-! ### Core Contraction and Nonexpansiveness of `dgdAtcOp` -/

private lemma dgdAtcOp_sub_apply (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x y : NetState n d) (i : Fin n) :
    dgdAtcOp W α f x i - dgdAtcOp W α f y i =
      ∑ j : Fin n, W i j • ((x j - y j) - α • (gradient (f j) (x j) - gradient (f j) (y j))) := by
  rw [dgdAtcOp_apply, dgdAtcOp_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_sub]; congr 1; simp only [smul_sub]; abel

private lemma norm_grad_step_sq_add_le {f : Fin n → LocalSpace d → ℝ} {L : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) {α : ℝ} (hα : 0 ≤ α) (j : Fin n) (u v : LocalSpace d) :
    ‖(u - v) - α • (gradient (f j) u - gradient (f j) v)‖ ^ 2 +
      (α * (2 - α * L j) / L j) * ‖gradient (f j) u - gradient (f j) v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
  let Δx := u - v; let Δg := gradient (f j) u - gradient (f j) v; have hLj := hp.smooth_pos j
  have hbh : ‖Δg‖ ^ 2 ≤ L j * ⟪Δg, Δx⟫_ℝ := baillon_haddad_of_hasGradientAt
    (hp.f_convex j) (hp.f_hasGradientAt j) (hp.lipschitzWith_grad j) v u
  have hexp : ‖Δx - α • Δg‖ ^ 2 = ‖Δx‖ ^ 2 - 2 * α * ⟪Δx, Δg⟫_ℝ + α ^ 2 * ‖Δg‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα, mul_pow]; ring
  rw [show ‖Δx - α • Δg‖ ^ 2 + (α * (2 - α * L j) / L j) * ‖Δg‖ ^ 2 =
      ‖Δx‖ ^ 2 + (2 * α / L j) * (‖Δg‖ ^ 2 - L j * ⟪Δg, Δx⟫_ℝ) by
    rw [hexp, real_inner_comm Δx Δg]; field_simp [hLj.ne']; ring]
  linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * α / L j) (sub_nonpos.mpr hbh)]

private lemma norm_grad_step_le {f : Fin n → LocalSpace d → ℝ} {L : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) {α : ℝ} (hα : dgdAtcStepCond L α)
    (j : Fin n) (u v : LocalSpace d) :
    ‖(u - v) - α • (gradient (f j) u - gradient (f j) v)‖ ≤ ‖u - v‖ := by
  obtain ⟨hα_pos, hα_lt⟩ := dgdAtcStepCond_iff.mp hα
  have h2a : 0 ≤ α * (2 - α * L j) / L j := div_nonneg (mul_nonneg hα_pos.le
    (sub_nonneg.mpr ((lt_div_iff₀ (hp.smooth_pos j)).mp (hα_lt j)).le)) (hp.smooth_pos j).le
  exact le_of_sq_le_sq (by
    linarith [norm_grad_step_sq_add_le hp hα_pos.le j u v,
      mul_nonneg h2a (sq_nonneg ‖gradient (f j) u - gradient (f j) v‖)]) (norm_nonneg _)

private lemma blockMaxNorm_dgdAtcOp_sub_le_of_step {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) {c : ℝ} (hc : 0 ≤ c) (x y : NetState n d)
    (hstep : ∀ j, ‖(x j - y j) - α • (gradient (f j) (x j) - gradient (f j) (y j))‖ ≤
      c * ‖x j - y j‖) :
    blockMaxNorm (dgdAtcOp W α f x - dgdAtcOp W α f y) ≤ c * blockMaxNorm (x - y) := by
  refine (blockMaxNorm_le_iff (mul_nonneg hc (blockMaxNorm_nonneg (x - y)))).mpr fun i ↦ ?_
  change ‖dgdAtcOp W α f x i - dgdAtcOp W α f y i‖ ≤ c * blockMaxNorm (x - y)
  rw [dgdAtcOp_sub_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, hW.row_sum i, one_mul]))
  rw [norm_smul, Real.norm_of_nonneg (hW.nonneg i j)]
  exact mul_le_mul_of_nonneg_left ((hstep j).trans
    (mul_le_mul_of_nonneg_left (norm_node_le_blockMaxNorm (x - y) j) hc)) (hW.nonneg i j)

/-- Block nonexpansiveness of the synchronous DGD-ATC operator under the delay-free step-size
condition `dgdAtcStepCond L α`. -/
theorem dgdAtcOp_nonexpansive {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ} {L : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) {α : ℝ} (hα : dgdAtcStepCond L α)
    (x y : NetState n d) :
    blockMaxNorm (dgdAtcOp W α f x - dgdAtcOp W α f y) ≤ blockMaxNorm (x - y) := by
  simpa using blockMaxNorm_dgdAtcOp_sub_le_of_step hW α f zero_le_one x y fun j ↦ by
    simpa using norm_grad_step_le hp hα j (x j) (y j)

/-- The synchronous DGD-ATC operator is `dgdAtcRate L μ α`-block pseudo-contractive under strong
convexity and `dgdAtcStepCond L α`. Note `dgdAtcRate L μ α ∈ Set.Ico 0 1` (it can equal `0`). -/
theorem dgdAtcOp_block_pseudoContractive [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {L μ : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) (hsc : AsmStrongConvexity f μ)
    {α : ℝ} (hα : dgdAtcStepCond L α) :
    Optimization.IsBlockPseudoContractive (dgdAtcRate L μ α)
      (fun u : Fin n → LocalSpace d ↦ WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 u))) := by
  obtain ⟨hα_pos, hα_lt⟩ := dgdAtcStepCond_iff.mp hα
  rw [Optimization.isBlockPseudoContractive_iff]
  refine ⟨dgdAtcRate_nonneg L μ α, dgdAtcRate_lt_one hp.smooth_pos hsc.mu_pos hα,
    fun u uStar huStar ↦ ?_⟩
  let x : NetState n d := WithLp.toLp 2 u; let xStar : NetState n d := WithLp.toLp 2 uStar
  have hxStar : dgdAtcOp W α f xStar = xStar := WithLp.ofLp_injective 2 huStar
  let m := Finset.univ.inf' Finset.univ_nonempty fun i ↦ μ i * (2 - α * L i)
  have hres : blockMaxNorm (dgdAtcOp W α f x - dgdAtcOp W α f xStar) ≤
      dgdAtcRate L μ α * blockMaxNorm (x - xStar) := by
    refine blockMaxNorm_dgdAtcOp_sub_le_of_step hW α f (dgdAtcRate_nonneg L μ α) x xStar fun j ↦ ?_
    by_cases h0 : x j = xStar j
    · simp [h0]
    · let Δx := x j - xStar j; let Δg := gradient (f j) (x j) - gradient (f j) (xStar j)
      have h2a : 0 < 2 - α * L j := by linarith [(lt_div_iff₀ (hp.smooth_pos j)).mp (hα_lt j)]
      have hbh : ‖Δg‖ ^ 2 ≤ L j * ⟪Δg, Δx⟫_ℝ := baillon_haddad_of_hasGradientAt
        (hp.f_convex j) (hp.f_hasGradientAt j) (hp.lipschitzWith_grad j) (xStar j) (x j)
      have hsc_inner : μ j * ‖Δx‖ ^ 2 ≤ ⟪Δg, Δx⟫_ℝ := by
        simpa [Δx, Δg] using (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
          fun z _ ↦ hp.f_hasGradientAt j z).mp (hsc.strong_convex j)
          (xStar j) (Set.mem_univ _) (x j) (Set.mem_univ _)
      have hexp : ‖Δx - α • Δg‖ ^ 2 = ‖Δx‖ ^ 2 - 2 * α * ⟪Δg, Δx⟫_ℝ + α ^ 2 * ‖Δg‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm Δx Δg, norm_smul,
          Real.norm_of_nonneg hα_pos.le, mul_pow]; ring
      have hle : 1 - α * (μ j * (2 - α * L j)) ≤ 1 - α * m := by
        linarith [mul_le_mul_of_nonneg_left
          (Finset.inf'_le (fun i ↦ μ i * (2 - α * L i)) (Finset.mem_univ j)) hα_pos.le]
      have hsq : ‖Δx - α • Δg‖ ^ 2 ≤ (1 - α * m) * ‖Δx‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hbh (sq_nonneg α),
          mul_le_mul_of_nonneg_left hsc_inner (mul_pos hα_pos h2a).le,
          mul_le_mul_of_nonneg_right hle (sq_nonneg ‖Δx‖)]
      have hrad_nn : 0 ≤ 1 - α * m := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hsq)
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h0)))
      refine le_of_sq_le_sq ?_ (mul_nonneg (dgdAtcRate_nonneg L μ α) (norm_nonneg _))
      rwa [mul_pow, dgdAtcRate_def, Real.sq_sqrt hrad_nn]
  rw [hxStar] at hres; simpa [x, xStar, blockMaxNorm_def] using hres

/-- Direct `NetState` contraction form of `dgdAtcOp_block_pseudoContractive`. -/
theorem blockMaxNorm_dgdAtcOp_sub_le [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {L μ : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) (hsc : AsmStrongConvexity f μ)
    {α : ℝ} (hα : dgdAtcStepCond L α) {xStar : NetState n d}
    (hxStar : dgdAtcOp W α f xStar = xStar) (x : NetState n d) :
    blockMaxNorm (dgdAtcOp W α f x - xStar) ≤ dgdAtcRate L μ α * blockMaxNorm (x - xStar) := by
  simpa [blockMaxNorm_def] using (Optimization.isBlockPseudoContractive_iff.mp
    (dgdAtcOp_block_pseudoContractive hW hp hsc hα)).2.2 (WithLp.ofLp x) (WithLp.ofLp xStar)
    (congrArg WithLp.ofLp hxStar)

/-! ### Theorems 5–7 and Contraction-Rate Comparison -/

/-- Existence and uniqueness of the fixed point of `dgdAtcOp W α f` under `AsmProb`,
`AsmStrongConvexity`, and a positive-definite averaging matrix $W$. -/
theorem existsUnique_fixedPt_dgdAtcOp_of_strongConvexity [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) (hPD : W.PosDef)
    {α : ℝ} (hα : 0 < α) {f : Fin n → LocalSpace d → ℝ} {L μ : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) (hsc : AsmStrongConvexity f μ) :
    ∃! xStar : NetState n d, dgdAtcOp W α f xStar = xStar := by
  let μmin := Finset.univ.inf' Finset.univ_nonempty μ
  have hμ_pos : 0 < μmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hsc.mu_pos i
  have hnet_sc : StrongConvexOn Set.univ μmin (netCost f) :=
    strongConvexOn_netCost hsc.strong_convex
      fun i ↦ Finset.inf'_le μ (Finset.mem_univ i)
  have hquad_cvx : ConvexOn ℝ Set.univ
      (fun z : NetState n d ↦ (1 / (2 * α)) * ⟪z, mixOp W⁻¹ z - z⟫_ℝ) := by
    convert convexOn_atcSmoothObj (d := d) hW hPD hα (f := fun _ _ ↦ (0 : ℝ))
      fun _ ↦ convexOn_const 0 convex_univ using 1
    ext z; simp [atcSmoothObj_def, netCost_def]
  have hatc_sc : StrongConvexOn Set.univ μmin (atcSmoothObj W α f) := by
    rw [strongConvexOn_iff_convex] at hnet_sc ⊢
    rw [show (fun z : NetState n d ↦ atcSmoothObj W α f z - μmin / (2 : ℝ) * ‖z‖ ^ 2) =
      fun z ↦ (netCost f z - μmin / (2 : ℝ) * ‖z‖ ^ 2) +
        (1 / (2 * α)) * ⟪z, mixOp W⁻¹ z - z⟫_ℝ from funext fun z ↦ by rw [atcSmoothObj_def]; ring]
    exact hnet_sc.add hquad_cvx
  obtain ⟨xStar, hxStar_min, hxStar_uniq⟩ := existsUnique_isMinOn_of_strongConvexOn hμ_pos hatc_sc
  exact ⟨xStar, (dgdAtcOp_eq_self_iff_isMinOn hW hPD hα hp xStar).mpr hxStar_min, fun y hy ↦
    hxStar_uniq y ((dgdAtcOp_eq_self_iff_isMinOn hW hPD hα hp y).mp hy)⟩

/-- **Theorem 5 (`thm:totalATC`)**: under `AsmProb` (with $h_i \equiv 0$), `AsmStrongConvexity`,
`AsmTotalAsync`, a positive-definite averaging matrix $W$, and the delay-free step-size condition
`dgdAtcStepCond L α`, the asynchronous DGD-ATC iterates converge to the unique fixed point of
`dgdAtcOp W α f`. -/
theorem tendsto_asyncDgdAtcIter_of_totalAsync [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) (hPD : W.PosDef)
    {f : Fin n → LocalSpace d → ℝ} {L μ : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) (hsc : AsmStrongConvexity f μ)
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (hTA : AsmTotalAsync G K s)
    {α : ℝ} (hα : dgdAtcStepCond L α) (x₀ : NetState n d) :
    ∃ xStar : NetState n d,
      (dgdAtcOp W α f xStar = xStar ∧ ∀ y, dgdAtcOp W α f y = y → y = xStar) ∧
      Filter.Tendsto (asyncDgdAtcIter G W α f K s x₀) Filter.atTop (nhds xStar) := by
  obtain ⟨hα_pos, _⟩ := dgdAtcStepCond_iff.mp hα
  obtain ⟨xStar, hxStar, hxStar_uniq⟩ :=
    existsUnique_fixedPt_dgdAtcOp_of_strongConvexity hW hPD hα_pos hp hsc
  exact ⟨xStar, ⟨hxStar, hxStar_uniq⟩, tendsto_netState_iff_ofLp.mpr (by
    simpa [asyncDgdAtcIter_def] using Optimization.tendsto_asyncIter_of_isTotallyAsynchronous
      hTA.isCausalSchedule hTA.isTotallyAsynchronous
      (dgdAtcOp_block_pseudoContractive hW hp hsc hα) (congrArg WithLp.ofLp hxStar)
      (WithLp.ofLp x₀))⟩

private lemma eq_of_convex_comb_norm {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) {β : ℝ} {v : ι → E} (hv : ∀ i ∈ s, ‖v i‖ ≤ β)
    {a : ι → ℝ} (ha_pos : ∀ i ∈ s, 0 < a i) (ha_sum : ∑ i ∈ s, a i = 1)
    (hcomb : ‖∑ i ∈ s, a i • v i‖ = β) : ∀ i ∈ s, ∀ j ∈ s, v i = v j := by
  let w : E := ∑ i ∈ s, a i • v i
  have hsum_sq : ∑ i ∈ s, a i * ‖v i - w‖ ^ 2 ≤ 0 := by
    rw [Finset.sum_congr rfl fun i _ ↦ show a i * ‖v i - w‖ ^ 2 =
        a i * ‖v i‖ ^ 2 - 2 * ⟪a i • v i, w⟫_ℝ + a i * β ^ 2 by
      rw [norm_sub_sq_real, real_inner_smul_left, hcomb]; ring]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ha_sum, one_mul,
      ← Finset.mul_sum, ← sum_inner]
    have hle_sum : ∑ i ∈ s, a i * ‖v i‖ ^ 2 ≤ β ^ 2 := (Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv i hi) 2)
        (ha_pos i hi).le).trans_eq (by rw [← Finset.sum_mul, ha_sum, one_mul])
    change (∑ i ∈ s, a i * ‖v i‖ ^ 2) - 2 * ⟪w, w⟫_ℝ + β ^ 2 ≤ 0
    linarith [show ⟪w, w⟫_ℝ = β ^ 2 by rw [real_inner_self_eq_norm_sq, hcomb]]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
    mul_nonneg (ha_pos i hi).le (sq_nonneg _)).mp (le_antisymm hsum_sq
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha_pos i hi).le (sq_nonneg _)))
  have hvw : ∀ i ∈ s, v i = w := fun i hi ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hterm i hi)).resolve_left (ha_pos i hi).ne')))
  exact fun i hi j hj ↦ (hvw i hi).trans (hvw j hj).symm

private lemma dgdAtcOp_condC [NeZero n] {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.Connected) (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ}
    {L : Fin n → ℝ} (hp : AsmProb f (fun _ _ ↦ 0) L) {α : ℝ} (hα : dgdAtcStepCond L α)
    (u uStar : Fin n → LocalSpace d)
    (huStar : uStar ∈ Function.fixedPoints
      (fun v ↦ WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 v))))
    (hmin : ∀ y ∈ Function.fixedPoints
      (fun v ↦ WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 v))), ‖u - uStar‖ ≤ ‖u - y‖)
    (hpos : 0 < ‖u - uStar‖) :
    ∃ i ∈ Optimization.maxBlockCoordSet u uStar,
      ∀ y ∈ Optimization.maxBlockCylinder u uStar,
        WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 y)) i ≠ y i := by
  classical
  by_contra hno; push Not at hno; let S := Optimization.maxBlockCoordSet u uStar
  choose y hy using fun i : Fin n ↦ show ∃ y : Fin n → LocalSpace d,
      i ∈ S → y ∈ Optimization.maxBlockCylinder u uStar ∧
        WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 y)) i = y i from
    if hi : i ∈ S then let ⟨y, h1, h2⟩ := hno i hi; ⟨y, fun _ ↦ ⟨h1, h2⟩⟩
    else ⟨u, fun h ↦ absurd h hi⟩
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i : Fin n ↦ ‖u i - uStar i‖
  have hi₀_mem : i₀ ∈ S := by
    simpa [S, Optimization.mem_maxBlockCoordSet_iff, blockMaxNorm_def, ← hi₀] using
      (blockMaxNorm_eq_sup' (WithLp.toLp 2 u - WithLp.toLp 2 uStar)).symm
  have hxStar := WithLp.ofLp_injective 2 huStar
  have hstep_adj : ∀ i ∈ S, ∀ j : Fin n, G.Adj i j → j ∈ S := fun i hiS j hadj ↦ by
    by_contra hjS; obtain ⟨hy_cyl, hy_fix⟩ := hy i hiS
    obtain ⟨hy_eq, hy_lt⟩ := Optimization.mem_maxBlockCylinder_iff.mp hy_cyl
    have hyk_le : ∀ k : Fin n, ‖y i k - uStar k‖ ≤ ‖u - uStar‖ := fun k ↦ if hk : k ∈ S then
      by rw [hy_eq k hk]; exact le_of_eq (Optimization.mem_maxBlockCoordSet_iff.mp hk)
      else (hy_lt k hk).le
    have hsum_strict : ∑ k : Fin n, W i k * ‖y i k - uStar k‖ < ‖u - uStar‖ :=
      (Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hyk_le k) (hW.nonneg i k))
        ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hy_lt j hjS)
          (hW.pos_of_adj hadj)⟩).trans_eq (by rw [← Finset.sum_mul, hW.row_sum i, one_mul])
    have hsum_le : ‖u - uStar‖ ≤ ∑ k : Fin n, W i k * ‖y i k - uStar k‖ := by
      rw [← Optimization.mem_maxBlockCoordSet_iff.mp hiS, ← hy_eq i hiS, ← hy_fix,
        show WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 (y i))) i - uStar i =
          dgdAtcOp W α f (WithLp.toLp 2 (y i)) i - dgdAtcOp W α f (WithLp.toLp 2 uStar) i by
          rw [hxStar], dgdAtcOp_sub_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (hW.nonneg i k)]
      exact mul_le_mul_of_nonneg_left (norm_grad_step_le hp hα k (y i k) (uStar k))
        (hW.nonneg i k)
    linarith
  have hS_univ : ∀ j : Fin n, j ∈ S := fun j ↦ by
    have hreach := (SimpleGraph.reachable_iff_reflTransGen i₀ j).mp (hG i₀ j)
    induction hreach with | refl => exact hi₀_mem | tail _ hadj ih => exact hstep_adj _ ih _ hadj
  have hfix_u : u ∈ Function.fixedPoints
      (fun v ↦ WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 v))) := funext fun i ↦ by
    obtain ⟨hy_eq, _⟩ := Optimization.mem_maxBlockCylinder_iff.mp (hy i (hS_univ i)).1
    simpa [show y i = u from funext fun j ↦ hy_eq j (hS_univ j)] using (hy i (hS_univ i)).2
  linarith [hmin u hfix_u, show ‖u - u‖ = 0 by simp]

private lemma dgdAtcOp_condD {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ} {L : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) {α : ℝ} (hα : dgdAtcStepCond L α)
    (u : Fin n → LocalSpace d) (i : Fin n)
    (hTne : WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 u)) i ≠ u i)
    (uStar : Fin n → LocalSpace d)
    (huStar : uStar ∈ Function.fixedPoints
      (fun v ↦ WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 v)))) :
    ‖WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 u)) i - uStar i‖ < ‖u - uStar‖ := by
  classical
  obtain ⟨hα_pos, hα_lt⟩ := dgdAtcStepCond_iff.mp hα
  have hxStar := WithLp.ofLp_injective 2 huStar
  have hnonexp : ‖WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 u)) i - uStar i‖ ≤ ‖u - uStar‖ := by
    have h := dgdAtcOp_nonexpansive hW hp hα (WithLp.toLp 2 u) (WithLp.toLp 2 uStar)
    rw [blockMaxNorm_def, blockMaxNorm_def, hxStar] at h
    exact (norm_le_pi_norm (WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 u)) - uStar) i).trans h
  refine lt_of_le_of_ne hnonexp fun heq ↦ ?_
  let Nbar : Finset (Fin n) := Finset.univ.filter fun j ↦ G.Adj i j ∨ i = j
  have hiN : i ∈ Nbar := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr rfl⟩
  have hW_pos : ∀ j ∈ Nbar, 0 < W i j := fun j hj ↦
    (Finset.mem_filter.mp hj).2.elim (fun h ↦ hW.pos_of_adj h) (fun h ↦ h ▸ hW.diag_pos i)
  have hW_zero : ∀ j ∉ Nbar, W i j = 0 := fun j hj ↦
    (hW.eq_zero_iff i j).mpr (by simpa [Nbar, not_or] using hj)
  have hW_sum : ∑ j ∈ Nbar, W i j = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ Nbar) fun j _ hj ↦ hW_zero j hj, hW.row_sum i]
  let v : Fin n → LocalSpace d := fun j ↦
    (u j - uStar j) - α • (gradient (f j) (u j) - gradient (f j) (uStar j))
  have hv_norm : ∀ j ∈ Nbar, ‖v j‖ ≤ ‖u - uStar‖ := fun j _ ↦
    (norm_grad_step_le hp hα j (u j) (uStar j)).trans (norm_le_pi_norm (u - uStar) j)
  have hcomb_eq : ∑ j ∈ Nbar, W i j • v j =
      WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 u)) i - uStar i := by
    rw [Finset.sum_subset (Finset.subset_univ Nbar) fun j _ hj ↦ by simp [hW_zero j hj]]
    simpa [hxStar, v] using
      (dgdAtcOp_sub_apply W α f (WithLp.toLp 2 u) (WithLp.toLp 2 uStar) i).symm
  have hsum_c : ∑ j ∈ Nbar, W i j • v j = v i := by
    have hall := eq_of_convex_comb_norm Nbar hv_norm hW_pos hW_sum (hcomb_eq ▸ heq)
    rw [← one_smul ℝ (v i), ← hW_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hall j hj i hiN]
  have hbound := (norm_grad_step_sq_add_le hp hα_pos.le i (u i) (uStar i)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (u - uStar) i) 2)
  change ‖v i‖ ^ 2 + _ ≤ _ at hbound; rw [← hsum_c, hcomb_eq, heq] at hbound
  have hgi : gradient (f i) (u i) = gradient (f i) (uStar i) := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [div_pos (mul_pos hα_pos (sub_pos.mpr
      ((lt_div_iff₀ (hp.smooth_pos i)).mp (hα_lt i)))) (hp.smooth_pos i)] :
      ‖gradient (f i) (u i) - gradient (f i) (uStar i)‖ ^ 2 ≤ 0) (sq_nonneg _))))
  exact hTne (sub_left_inj.mp (by rw [← hcomb_eq, hsum_c]; simp [v, hgi]))

/-- **Theorem 6 (`thm:partialATC`, asymptotic part)**: under `AsmProb` (with $h_i \equiv 0$), a
bounded optimal consensus solution set, a positive-definite averaging matrix $W$ on a connected
graph $G$ ($n \ge 2$), `AsmPartialAsync`, and `dgdAtcStepCond L α`, the asynchronous DGD-ATC
iterates converge to a fixed point of `dgdAtcOp W α f`. -/
theorem exists_fixedPt_tendsto_asyncDgdAtcIter_of_partialAsync {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n) (hG : G.Connected) (hW : IsAveragingMatrix G W)
    (hPD : W.PosDef) {f : Fin n → LocalSpace d → ℝ} {L : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L)
    (hbd_opt : Bornology.IsBounded
      {z : LocalSpace d | IsMinOn (consensusObj f (fun _ _ ↦ 0)) Set.univ z})
    {B D : ℕ} {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s)
    {α : ℝ} (hα : dgdAtcStepCond L α) (x₀ : NetState n d) :
    ∃ xStar : NetState n d, dgdAtcOp W α f xStar = xStar ∧
      Filter.Tendsto (asyncDgdAtcIter G W α f K s x₀) Filter.atTop (nhds xStar) := by
  have : NeZero n := ⟨by omega⟩; obtain ⟨hα_pos, _⟩ := dgdAtcStepCond_iff.mp hα
  let T : (Fin n → LocalSpace d) → (Fin n → LocalSpace d) :=
    fun u ↦ WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 u))
  have hcontT : Continuous T := (PiLp.continuous_ofLp 2 _).comp
    ((continuous_dgdAtcOp W α hp).comp (PiLp.continuous_toLp 2 _))
  obtain ⟨x₀Star, hx₀Star⟩ := dgdAtc_fixedPoints_nonempty hn hG hW hPD hα_pos hp hbd_opt
  have hneT : (Function.fixedPoints T).Nonempty := ⟨_, congrArg WithLp.ofLp hx₀Star⟩
  have hnonexpT : ∀ u, ∀ uStar ∈ Function.fixedPoints T, ‖T u - uStar‖ ≤ ‖u - uStar‖ :=
    fun u uStar huStar ↦ by
      simpa [T, blockMaxNorm_def, WithLp.ofLp_injective 2 huStar] using
        dgdAtcOp_nonexpansive hW hp hα (WithLp.toLp 2 u) (WithLp.toLp 2 uStar)
  obtain ⟨uStar, huStar_mem, huStar_lim⟩ :=
    Optimization.exists_fixedPt_tendsto_asyncIter_of_isPartiallyAsynchronous
      hPA.isPartiallyAsynchronous hPA.hasZeroSelfDelay hneT
      (isClosed_eq hcontT continuous_id) hcontT hnonexpT
      (dgdAtcOp_condC hG hW hp hα) (dgdAtcOp_condD hW hp hα) (WithLp.ofLp x₀)
  refine ⟨WithLp.toLp 2 uStar, WithLp.ofLp_injective 2 huStar_mem, ?_⟩
  rw [tendsto_netState_iff_ofLp]; simpa [asyncDgdAtcIter_def] using huStar_lim

/-- **Theorem 6 (`thm:partialATC`, linear rate)**: adding `AsmStrongConvexity`, the asynchronous
DGD-ATC iterates converge geometrically at rate `dgdAtcRate L μ α` per `(B + D + 1)` window. -/
theorem norm_asyncDgdAtcIter_sub_le_of_partialAsync [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {L μ : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) (hsc : AsmStrongConvexity f μ)
    {B D : ℕ} {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s)
    {α : ℝ} (hα : dgdAtcStepCond L α) {xStar : NetState n d}
    (hxStar : dgdAtcOp W α f xStar = xStar) (x₀ : NetState n d) (k : ℕ) :
    blockMaxNorm (asyncDgdAtcIter G W α f K s x₀ k - xStar) ≤
      (dgdAtcRate L μ α) ^ (k / (B + D + 1)) * blockMaxNorm (x₀ - xStar) := by
  simpa [asyncDgdAtcIter_def, blockMaxNorm_def] using
    Optimization.norm_asyncIter_sub_le_pow_div_of_isPartiallyAsynchronous
      hPA.isPartiallyAsynchronous (dgdAtcOp_block_pseudoContractive hW hp hsc hα)
      (congrArg WithLp.ofLp hxStar) (WithLp.ofLp x₀) k

/-- **Theorem 7 (`thm:adaptATC`)**: for every causal schedule `(K, s)` (including `AsmPartialAsync`
and `AsmTotalAsync`) and any `m`, once `delayEpoch G K s m ≤ k`, the asynchronous DGD-ATC error
contracts by `(dgdAtcRate L μ α) ^ m`. -/
theorem norm_asyncDgdAtcIter_sub_le_of_delayEpoch [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {L μ : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) (hsc : AsmStrongConvexity f μ)
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s))
    {α : ℝ} (hα : dgdAtcStepCond L α) {xStar : NetState n d}
    (hxStar : dgdAtcOp W α f xStar = xStar) (x₀ : NetState n d) {m k : ℕ}
    (hk : delayEpoch G K s m ≤ (k : ℕ∞)) :
    blockMaxNorm (asyncDgdAtcIter G W α f K s x₀ k - xStar) ≤
      (dgdAtcRate L μ α) ^ m * blockMaxNorm (x₀ - xStar) := by
  rw [delayEpoch_def] at hk
  simpa [asyncDgdAtcIter_def, blockMaxNorm_def] using
    Optimization.norm_asyncIter_sub_le_pow_of_asyncEpoch_le hCausal
      (dgdAtcOp_block_pseudoContractive hW hp hsc hα) (congrArg WithLp.ofLp hxStar)
      (WithLp.ofLp x₀) hk

/-- Every delay-free Prox-DGD step size satisfies the DGD-ATC step-size condition. -/
theorem dgdAtcStepCond_of_proxDgdStepCond {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {L : Fin n → ℝ} (hL : ∀ i, 0 < L i) {α : ℝ}
    (hα : proxDgdStepCond W L α) : dgdAtcStepCond L α := by
  obtain ⟨hα_pos, hα_lt⟩ := proxDgdStepCond_iff.mp hα
  exact dgdAtcStepCond_iff.mpr ⟨hα_pos, fun i ↦ (hα_lt i).trans_le
    (div_le_div_of_nonneg_right (by linarith [hW.le_one i i]) (hL i).le)⟩

/-- Comparison of linear contraction factors: `dgdAtcRate L μ α ≤ proxDgdRate W L μ α`. -/
theorem dgdAtcRate_le_proxDgdRate [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {L μ : Fin n → ℝ}
    (hL : ∀ i, 0 ≤ L i) (hμ : ∀ i, 0 ≤ μ i) {α : ℝ} (hα : 0 ≤ α) :
    dgdAtcRate L μ α ≤ proxDgdRate W L μ α := by
  rw [dgdAtcRate_def, proxDgdRate_def]; refine Real.sqrt_le_sqrt ?_
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i * (2 - α * L i / W i i)) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i * (2 - α * L i)) :=
    Finset.le_inf' Finset.univ_nonempty _ fun i hi ↦
      (Finset.inf'_le (fun j ↦ μ j * (2 - α * L j / W j j)) hi).trans
        (mul_le_mul_of_nonneg_left (by
          linarith [le_div_self (mul_nonneg hα (hL i)) (hW.diag_pos i) (hW.le_one i i)])
          (hμ i))
  linarith [mul_le_mul_of_nonneg_left hinf hα]

/-- Corrected contraction-rate range `(eq:rhodgdatc)`: `dgdAtcRate L μ α ∈ Set.Ico 0 1`
(attaining `0` when `μ i = L i = α = 1`). -/
theorem dgdAtcRate_mem_Ico [NeZero n] {L μ : Fin n → ℝ} (hL : ∀ i, 0 < L i) (hμ : ∀ i, 0 < μ i)
    {α : ℝ} (hα : dgdAtcStepCond L α) : dgdAtcRate L μ α ∈ Set.Ico 0 1 :=
  ⟨dgdAtcRate_nonneg L μ α, dgdAtcRate_lt_one hL hμ hα⟩

/-- **Theorem 6 (`thm:partialATC`, combined)**: under `AsmProb` (with $h_i \equiv 0$),
`AsmStrongConvexity`, positive-definite averaging matrix $W$, `AsmPartialAsync`, and
`dgdAtcStepCond L α`, the asynchronous DGD-ATC iterates converge to the unique fixed point `xStar`
at linear rate `(dgdAtcRate L μ α) ^ (k / (B + D + 1))`. -/
theorem tendsto_and_norm_asyncDgdAtcIter_sub_le_of_partialAsync [NeZero n]
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    (hPD : W.PosDef) {f : Fin n → LocalSpace d → ℝ} {L μ : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) (hsc : AsmStrongConvexity f μ)
    {B D : ℕ} {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s)
    {α : ℝ} (hα : dgdAtcStepCond L α) (x₀ : NetState n d) :
    ∃ xStar : NetState n d,
      dgdAtcOp W α f xStar = xStar ∧
      (∀ y, dgdAtcOp W α f y = y → y = xStar) ∧
      Filter.Tendsto (asyncDgdAtcIter G W α f K s x₀) Filter.atTop (nhds xStar) ∧
      ∀ k : ℕ, blockMaxNorm (asyncDgdAtcIter G W α f K s x₀ k - xStar) ≤
        (dgdAtcRate L μ α) ^ (k / (B + D + 1)) * blockMaxNorm (x₀ - xStar) := by
  obtain ⟨hα_pos, _⟩ := dgdAtcStepCond_iff.mp hα
  obtain ⟨xStar, hxStar, hxStar_uniq⟩ :=
    existsUnique_fixedPt_dgdAtcOp_of_strongConvexity hW hPD hα_pos hp hsc
  obtain ⟨y, hy, hlim⟩ :=
    tendsto_asyncDgdAtcIter_of_totalAsync hW hPD hp hsc hPA.to_asmTotalAsync hα x₀
  rw [hxStar_uniq y hy.1] at hlim
  exact ⟨xStar, hxStar, hxStar_uniq, hlim,
    fun k ↦ norm_asyncDgdAtcIter_sub_le_of_partialAsync hW hp hsc hPA hα hxStar x₀ k⟩

/-- Delay-adaptive DGD-ATC contraction bound in terms of `realizedEpochCount` $m^k$. -/
theorem norm_asyncDgdAtcIter_sub_le_realizedEpochCount [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {L μ : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) (hsc : AsmStrongConvexity f μ)
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s))
    {α : ℝ} (hα : dgdAtcStepCond L α) {xStar : NetState n d}
    (hxStar : dgdAtcOp W α f xStar = xStar) (x₀ : NetState n d) (k : ℕ) :
    blockMaxNorm (asyncDgdAtcIter G W α f K s x₀ k - xStar) ≤
      (dgdAtcRate L μ α) ^ (realizedEpochCount G K s k) * blockMaxNorm (x₀ - xStar) :=
  norm_asyncDgdAtcIter_sub_le_of_delayEpoch hW hp hsc hCausal hα hxStar x₀
    (delayEpoch_realizedEpochCount_le k)

/-- **Theorem 7 (`thm:adaptATC`, with fixed-point existence)**: under `AsmProb` ($h_i \equiv 0$),
`AsmStrongConvexity`, positive-definite averaging matrix $W$, and `dgdAtcStepCond L α`, the
unique fixed point `xStar` satisfies `‖x^k - x^⋆‖_∞^b ≤ \hat{ρ}^m ‖x^0 - x^⋆‖_∞^b` whenever
`delayEpoch G K s m ≤ k`. -/
theorem exists_fixedPt_norm_asyncDgdAtcIter_sub_le_of_delayEpoch [NeZero n]
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    (hPD : W.PosDef) {f : Fin n → LocalSpace d → ℝ} {L μ : Fin n → ℝ}
    (hp : AsmProb f (fun _ _ ↦ 0) L) (hsc : AsmStrongConvexity f μ)
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s))
    {α : ℝ} (hα : dgdAtcStepCond L α) (x₀ : NetState n d) :
    ∃ xStar : NetState n d,
      dgdAtcOp W α f xStar = xStar ∧
      (∀ y, dgdAtcOp W α f y = y → y = xStar) ∧
      ∀ m k : ℕ, delayEpoch G K s m ≤ (k : ℕ∞) →
        blockMaxNorm (asyncDgdAtcIter G W α f K s x₀ k - xStar) ≤
          (dgdAtcRate L μ α) ^ m * blockMaxNorm (x₀ - xStar) := by
  obtain ⟨hα_pos, _⟩ := dgdAtcStepCond_iff.mp hα
  obtain ⟨xStar, hxStar, hxStar_uniq⟩ :=
    existsUnique_fixedPt_dgdAtcOp_of_strongConvexity hW hPD hα_pos hp hsc
  exact ⟨xStar, hxStar, hxStar_uniq,
    fun m k hk ↦ norm_asyncDgdAtcIter_sub_le_of_delayEpoch hW hp hsc hCausal hα hxStar x₀ hk⟩

end Papers.arxiv_2312_06508
