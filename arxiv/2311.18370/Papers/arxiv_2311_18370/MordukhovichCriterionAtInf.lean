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
public import Papers.arxiv_2311_18370.FiniteDimDistLipschitz
public import Papers.arxiv_2311_18370.CoderivativesAtInf

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Mordukhovich's Criterion at Infinity

Mordukhovich's coderivative criterion at infinity from Section 4 of Kim, Pham, Tung, and
Tuyen (`arXiv:2311.18370`), together with the limiting and horizon subdifferential cluster
sets `distSubdiffLim` and `distHorizonSubdiffLim`, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18370.distSubdiffLim`
- `Papers.arxiv_2311_18370.distHorizonSubdiffLim`
- `Papers.arxiv_2311_18370.norm_le_of_mem_distSubdiffLim`
- `Papers.arxiv_2311_18370.mordukhovich_criterion_atInf_tfae`
- `Papers.arxiv_2311_18370.mordukhovich_criterion_atInf`

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.18370`):
- Section 4 (`\label{Thm45}`, lines 1002–1132): `distSubdiffLim`,
  `distHorizonSubdiffLim`, `norm_le_of_mem_distSubdiffLim`,
  `mordukhovich_criterion_atInf_tfae`, and `mordukhovich_criterion_atInf`.

## Formalization Notes

In Theorem 4.5 (`main.tex` lines 1008–1021, 1117–1119, 1131), the same symbol `ℓ` is reused
between condition `(ii)` (Lipschitz-like modulus) and condition `(iii)` / the bound
`‖u‖ ≤ ℓ` on `ℱ`. Using `(ii)`'s modulus `ℓ` directly fails in `(ii) ⇒ (iii)` and `‖u‖ ≤ ℓ`
both when `ℓ < 1` (`y`-modulus of `d_F` is `1`) and when `ℓ ≥ 1` (sum norm vs. Euclidean `L²`
product norm); see `README.md#formalization-notes` Item 6 for compiling counterexamples. Here
`thm45_2_imp_3` uses
`ℓ + 1`, and `norm_le_of_mem_distSubdiffLim` / `mordukhovich_criterion_atInf` establish
`‖w‖ ≤ ℓ` for any `(R, ℓ, V)` satisfying the Euclidean `L²` neighborhood condition `(iii)`.
-/

public section

namespace Papers.arxiv_2311_18370

open Filter Set Metric
open scoped Topology Pointwise InnerProductSpace

/-! ### Private Variational Helpers -/

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private lemma tendsto_norm_atTop_of_gt {E : Type*} [NormedAddCommGroup E]
    {xk : ℕ → E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : ∀ k : ℕ, (k : ℝ) + 1 < ‖xk k‖) :
    Tendsto (fun j ↦ ‖xk (φ j)‖) atTop atTop :=
  tendsto_atTop_mono (fun j ↦ (hx (φ j)).le) (tendsto_atTop_add_const_right atTop (1 : ℝ)
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))

private lemma tendsto_of_mem_ball_inv {E : Type*} [NormedAddCommGroup E] {yBar : E}
    {zk : ℕ → E} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz : ∀ k : ℕ, zk k ∈ Metric.ball yBar (((k : ℝ) + 1)⁻¹)) :
    Tendsto (zk ∘ φ) atTop (𝓝 yBar) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun j ↦ (Metric.mem_ball.1 (hz (φ j))).le) (tendsto_inv_nat_add_one.comp hφ.tendsto_atTop))

private lemma mem_sphere_smul_inv_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} (hw : 0 < ‖w‖) : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ hw.ne']

private lemma norm_smul_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} (hw : w ≠ 0) {t : ℝ} (ht : 0 ≤ t) : ‖t • (‖w‖⁻¹ • w)‖ = t := by
  rw [norm_smul, Real.norm_of_nonneg ht, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hw), mul_one]

private lemma inner_smul_inv_norm_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : E} (hw : w ≠ 0) (t : ℝ) :
    ⟪w, t • (‖w‖⁻¹ • w)⟫_ℝ = t * ‖w‖ := by
  rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.2 hw]

private lemma withLp2_norm_fst_le {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    (q : WithLp 2 (α × β)) : ‖q.fst‖ ≤ ‖q‖ := by
  have : ‖q‖ ^ 2 = ‖q.fst‖ ^ 2 + ‖q.snd‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [sq_nonneg ‖q.snd‖, norm_nonneg q.fst, norm_nonneg q]

private lemma withLp2_norm_snd_le {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    (q : WithLp 2 (α × β)) : ‖q.snd‖ ≤ ‖q‖ := by
  have : ‖q‖ ^ 2 = ‖q.fst‖ ^ 2 + ‖q.snd‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [sq_nonneg ‖q.fst‖, norm_nonneg q.snd, norm_nonneg q]

private lemma norm_withLp2_zero_fst {A B : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] (b : B) : ‖WithLp.toLp 2 ((0 : A), b)‖ = ‖b‖ := by
  nlinarith [show ‖WithLp.toLp 2 ((0 : A), b)‖ ^ 2 = ‖b‖ ^ 2 by simp,
    norm_nonneg (WithLp.toLp 2 ((0 : A), b)), norm_nonneg b]

private lemma norm_withLp2_zero_snd {A B : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] (a : A) : ‖WithLp.toLp 2 (a, (0 : B))‖ = ‖a‖ := by
  nlinarith [show ‖WithLp.toLp 2 (a, (0 : B))‖ ^ 2 = ‖a‖ ^ 2 by simp,
    norm_nonneg (WithLp.toLp 2 (a, (0 : B))), norm_nonneg a]

private lemma norm_withLp2_le_add {A B : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  rw [show WithLp.toLp 2 (a, b) = WithLp.toLp 2 (a, (0 : B)) + WithLp.toLp 2 ((0 : A), b) from
    WithLp.ofLp_injective (p := 2) (Prod.ext (add_zero a).symm (zero_add b).symm)]
  exact (norm_add_le _ _).trans (by rw [norm_withLp2_zero_snd, norm_withLp2_zero_fst])

private lemma isClosed_val_of_isClosed_graph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {F : X → Set Y} (hF : IsClosed (SetValuedMap.graph F)) (x : X) :
    IsClosed (F x) := hF.preimage (continuous_const.prodMk continuous_id)


private lemma lowerSemicontinuous_coe_add {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} (hg : Continuous g) {h : X → EReal} (hh : LowerSemicontinuous h) :
    LowerSemicontinuous (fun x ↦ (g x : EReal) + h x) :=
  (EReal.continuous_coe_iff.2 hg).lowerSemicontinuous.add' hh fun x ↦
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top (g x))) (Or.inl (EReal.coe_ne_bot (g x)))

private lemma weighted_ekeland_variational_principle
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    {φ : H₁ × H₂ → EReal} (hφ : LowerSemicontinuous φ) {m a b ε δ : ℝ}
    (hm : ∀ p, (m : EReal) ≤ φ p) (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hδ : 0 < δ)
    {p₀ : H₁ × H₂} (hp₀ : φ p₀ ≤ (m : EReal) + (ε : EReal)) :
    ∃ pBar : H₁ × H₂, φ pBar ≠ ⊤ ∧ a * ‖pBar.1 - p₀.1‖ + b * ‖pBar.2 - p₀.2‖ ≤ δ ∧
      φ pBar + (((ε / δ) * (a * ‖pBar.1 - p₀.1‖ + b * ‖pBar.2 - p₀.2‖) : ℝ) : EReal) ≤ φ p₀ ∧
      ∀ p : H₁ × H₂, p ≠ pBar → φ pBar <
        φ p + (((ε / δ) * (a * ‖p.1 - pBar.1‖ + b * ‖p.2 - pBar.2‖) : ℝ) : EReal) := by
  let e1 := WithLp.prodContinuousLinearEquiv 1 ℝ H₁ H₂
  let T : WithLp 1 (H₁ × H₂) → H₁ × H₂ := fun q ↦ (a⁻¹ • q.fst, b⁻¹ • q.snd)
  have hT_cont : Continuous T :=
    (continuous_const.smul ((ContinuousLinearMap.fst ℝ H₁ H₂).comp
      e1.toContinuousLinearMap).continuous).prodMk
      (continuous_const.smul ((ContinuousLinearMap.snd ℝ H₁ H₂).comp
        e1.toContinuousLinearMap).continuous)
  let q₀ : WithLp 1 (H₁ × H₂) := WithLp.toLp 1 (a • p₀.1, b • p₀.2)
  have hT_q₀ : T q₀ = p₀ := Prod.ext (inv_smul_smul₀ ha.ne' _) (inv_smul_smul₀ hb.ne' _)
  have hdist : ∀ q₁ q₂ : WithLp 1 (H₁ × H₂),
      dist q₁ q₂ = a * ‖(T q₁).1 - (T q₂).1‖ + b * ‖(T q₁).2 - (T q₂).2‖ := fun q₁ q₂ ↦ by
    rw [WithLp.prod_dist_eq_of_L1, dist_eq_norm, dist_eq_norm]; dsimp [T]; congr 1
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le),
        ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb.le),
        ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  obtain ⟨qBar, htop, hle_d, hdec, hmin⟩ := ekeland_variational_principle
    (hφ.comp hT_cont) (fun q ↦ hm (T q)) hε hδ (x₀ := q₀) (by dsimp; rw [hT_q₀]; exact hp₀)
  have hdist₀ : a * ‖(T qBar).1 - p₀.1‖ + b * ‖(T qBar).2 - p₀.2‖ = dist qBar q₀ := by
    rw [← hT_q₀, hdist qBar q₀]
  refine ⟨T qBar, htop, hdist₀ ▸ hle_d,
    by rw [hdist₀]; simpa only [Function.comp_apply, hT_q₀] using hdec, fun p hp ↦ ?_⟩
  let q : WithLp 1 (H₁ × H₂) := WithLp.toLp 1 (a • p.1, b • p.2)
  have hTq : T q = p := Prod.ext (inv_smul_smul₀ ha.ne' _) (inv_smul_smul₀ hb.ne' _)
  rw [← hTq, ← hdist q qBar]; simpa [hTq] using hmin q (fun hq ↦ hp (by rw [← hTq, hq]))

private lemma isLocallyLipschitzAt_of_global_lip {E : Type*} [SeminormedAddCommGroup E]
    {g : E → ℝ} {K : ℝ} (hK : 0 ≤ K) (hLip : ∀ x y : E, |g x - g y| ≤ K * ‖x - y‖) (x : E) :
    VariationalAnalysis.IsLocallyLipschitzAt g x :=
  VariationalAnalysis.isLocallyLipschitzAt_iff.2 ⟨K,
    VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
      ⟨hK, Set.univ, Filter.univ_mem, fun a _ b _ ↦ hLip a b⟩⟩

private lemma weighted_prod_lip {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (x₀ : H₁) (y₀ : H₂)
    (p q : WithLp 2 (H₁ × H₂)) :
    |(α₁ * ‖p.fst - x₀‖ + α₂ * ‖p.snd - y₀‖) - (α₁ * ‖q.fst - x₀‖ + α₂ * ‖q.snd - y₀‖)| ≤
      α₁ * ‖p.fst - q.fst‖ + α₂ * ‖p.snd - q.snd‖ := by
  have ha1 : |‖p.fst - x₀‖ - ‖q.fst - x₀‖| ≤ ‖p.fst - q.fst‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (p.fst - x₀) (q.fst - x₀)
  have ha2 : |‖p.snd - y₀‖ - ‖q.snd - y₀‖| ≤ ‖p.snd - q.snd‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (p.snd - y₀) (q.snd - y₀)
  rw [show (α₁ * ‖p.fst - x₀‖ + α₂ * ‖p.snd - y₀‖) - (α₁ * ‖q.fst - x₀‖ + α₂ * ‖q.snd - y₀‖) =
      α₁ * (‖p.fst - x₀‖ - ‖q.fst - x₀‖) + α₂ * (‖p.snd - y₀‖ - ‖q.snd - y₀‖) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hα₁, abs_mul, abs_of_nonneg hα₂]; gcongr

private lemma subdiff_norm_clm_sub_of_ne {H₁ H₂ E : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : WithLp 2 (H₁ × H₂) →L[ℝ] E) {z : E} {pBar g : WithLp 2 (H₁ × H₂)} (hp : L pBar ≠ z)
    (hg : ∀ q, ‖L pBar - z‖⁻¹ * ⟪L pBar - z, L q⟫_ℝ = ⟪g, q⟫_ℝ) :
    VariationalAnalysis.innerLimitingSubdiff
      (fun p : WithLp 2 (H₁ × H₂) ↦ (‖L p - z‖ : EReal)) pBar = {g} := by
  have hne : L pBar - z ≠ 0 := sub_ne_zero.2 hp
  have hcd : ContDiffAt ℝ 1 (fun p : WithLp 2 (H₁ × H₂) ↦ ‖L p - z‖) pBar :=
    (contDiffAt_norm (𝕜 := ℝ) hne).comp pBar (L.contDiff.contDiffAt.sub contDiffAt_const)
  have hfd : HasFDerivAt (fun p : WithLp 2 (H₁ × H₂) ↦ ‖L p - z‖) (innerSL ℝ g) pBar := by
    refine ((TauCeti.hasFDerivAt_norm_of_ne hne).comp pBar
      (L.hasFDerivAt.sub_const z)).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
    rw [ContinuousLinearMap.comp_apply]
    change ‖L pBar - z‖⁻¹ • innerSL ℝ (L pBar - z) (L q) = innerSL ℝ g q
    rw [smul_eq_mul, innerSL_apply_apply, innerSL_apply_apply, hg q]
  ext w; rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd, hfd.fderiv,
    mem_singleton_iff]
  exact ⟨fun h ↦ ext_inner_right ℝ fun y ↦ by
    simpa only [innerSL_apply_apply] using DFunLike.congr_fun h y, fun h ↦ h ▸ rfl⟩

private lemma subdiff_fst_norm_sub_of_ne {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {x' : H₁} {pBar : WithLp 2 (H₁ × H₂)} (hp : pBar.fst ≠ x') :
    VariationalAnalysis.innerLimitingSubdiff
      (fun p : WithLp 2 (H₁ × H₂) ↦ (‖p.fst - x'‖ : EReal)) pBar =
      {WithLp.toLp 2 (‖pBar.fst - x'‖⁻¹ • (pBar.fst - x'), (0 : H₂))} :=
  subdiff_norm_clm_sub_of_ne ((ContinuousLinearMap.fst ℝ H₁ H₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap) hp fun q ↦ by
      simp [WithLp.prod_inner_apply, inner_smul_left]


private lemma subdiff_dir_norm_le {H₁ H₂ E : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : WithLp 2 (H₁ × H₂) → ℝ} {p₀ w : WithLp 2 (H₁ × H₂)} {c : ℝ} (hc : 0 ≤ c)
    (hw : w ∈ VariationalAnalysis.innerLimitingSubdiff (fun p ↦ (g p : EReal)) p₀)
    (proj : WithLp 2 (H₁ × H₂) → E) (hcont : Continuous proj) (inj : E → WithLp 2 (H₁ × H₂))
    (hinj_norm : ∀ d : E, ‖inj d‖ = ‖d‖)
    (hinj_inner : ∀ (u : WithLp 2 (H₁ × H₂)) (d : E), ⟪u, inj d⟫_ℝ = ⟪proj u, d⟫_ℝ)
    (hlip : ∀ (p : WithLp 2 (H₁ × H₂)) (d : E), |g (p + inj d) - g p| ≤ c * ‖d‖) :
    ‖proj w‖ ≤ c := by
  rcases VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 hw with
    ⟨_, _, pk, wk, hwk_fr, _, _, hwk_lim⟩
  refine le_of_tendsto ((continuous_norm.tendsto _).comp (hcont.tendsto w |>.comp hwk_lim))
    (.of_forall fun k ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
  dsimp only [Function.comp_apply]
  by_cases hw0 : proj (wk k) = 0
  · rw [hw0, norm_zero]; linarith
  · obtain ⟨δ, hδ, hδ_ineq⟩ :=
      (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 (hwk_fr k)).2.2 ε hε
    let t : ℝ := δ / 2; have ht : 0 < t := half_pos hδ
    let dir : E := t • (‖proj (wk k)‖⁻¹ • proj (wk k))
    have hdir_norm : ‖dir‖ = t := norm_smul_inv_norm_smul hw0 ht.le
    have hdiff : pk k + inj dir - pk k = inj dir := add_sub_cancel_left _ _
    have hnorm : ‖pk k + inj dir - pk k‖ = t := by rw [hdiff, hinj_norm, hdir_norm]
    have h1 := hδ_ineq (pk k + inj dir) (by rw [hnorm]; exact half_lt_self hδ)
    simp only [EReal.toReal_coe, EReal.coe_le_coe_iff] at h1
    have h2 : g (pk k + inj dir) - g (pk k) ≤ c * t :=
      (le_abs_self _).trans (by simpa [hdir_norm] using hlip (pk k) dir)
    have hinner : ⟪wk k, pk k + inj dir - pk k⟫_ℝ = t * ‖proj (wk k)‖ := by
      rw [hdiff, hinj_inner]; exact inner_smul_inv_norm_smul hw0 t
    rw [hnorm] at h1; exact le_of_mul_le_mul_left (by linarith) ht

private lemma subdiff_lipschitz_prod_norm_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g : WithLp 2 (H₁ × H₂) → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hg : ∀ p q, |g p - g q| ≤ c₁ * ‖p.fst - q.fst‖ + c₂ * ‖p.snd - q.snd‖)
    {p₀ w : WithLp 2 (H₁ × H₂)}
    (hw : w ∈ VariationalAnalysis.innerLimitingSubdiff (fun p ↦ (g p : EReal)) p₀) :
    ‖w.fst‖ ≤ c₁ ∧ ‖w.snd‖ ≤ c₂ := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  refine ⟨subdiff_dir_norm_le hc₁ hw (fun q ↦ q.fst)
      ((ContinuousLinearMap.fst ℝ H₁ H₂).comp e.toContinuousLinearMap).continuous
      (fun d ↦ WithLp.toLp 2 (d, (0 : H₂))) norm_withLp2_zero_snd
      (fun u d ↦ by simp [WithLp.prod_inner_apply]) (fun p d ↦ by
        simpa using hg (p + WithLp.toLp 2 (d, (0 : H₂))) p),
    subdiff_dir_norm_le hc₂ hw (fun q ↦ q.snd)
      ((ContinuousLinearMap.snd ℝ H₁ H₂).comp e.toContinuousLinearMap).continuous
      (fun d ↦ WithLp.toLp 2 ((0 : H₁), d)) norm_withLp2_zero_fst
      (fun u d ↦ by simp [WithLp.prod_inner_apply]) (fun p d ↦ by
        simpa using hg (p + WithLp.toLp 2 ((0 : H₁), d)) p)⟩

private lemma ekeland_graph_coderivative_step
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F))
    {x₀ : H₁} {y₀ : H₂} (hy₀ : y₀ ∈ F x₀)
    {g₁ : WithLp 2 (H₁ × H₂) → ℝ} (hg₁_cont : Continuous g₁)
    (hg₁_nn : ∀ p, 0 ≤ g₁ p) (hg₁_lip : ∀ p q, |g₁ p - g₁ q| ≤ ‖p - q‖)
    {a b ε δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hδ : 0 < δ)
    (hinit : g₁ (WithLp.toLp 2 (x₀, y₀)) ≤ ε) :
    ∃ (pBar : H₁ × H₂) (w₁ w₂ : WithLp 2 (H₁ × H₂)),
      pBar ∈ SetValuedMap.graph F ∧ a * ‖pBar.1 - x₀‖ + b * ‖pBar.2 - y₀‖ ≤ δ ∧
      w₁ ∈ VariationalAnalysis.innerLimitingSubdiff (fun p ↦ (g₁ p : EReal))
        (WithLp.toLp 2 pBar) ∧
      ‖w₂.fst‖ ≤ (ε / δ) * a ∧ ‖w₂.snd‖ ≤ (ε / δ) * b ∧
      -(w₁.fst + w₂.fst) ∈
        VariationalAnalysis.innerLimitingCoderivative F pBar.1 pBar.2 (w₁.snd + w₂.snd) := by
  let φ : H₁ × H₂ → EReal := fun p ↦
    (g₁ (WithLp.toLp 2 p) : EReal) + indicatorEReal (SetValuedMap.graph F) p
  have hφ_lsc : LowerSemicontinuous φ := lowerSemicontinuous_coe_add
    (hg₁_cont.comp (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous)
    (by simpa only [indicatorEReal_def] using
      VariationalAnalysis.isClosed_lowerSemicontinuous_charIndicator hF)
  have hφ_init : φ (x₀, y₀) ≤ ((0 : ℝ) : EReal) + (ε : EReal) := by
    change (g₁ (WithLp.toLp 2 (x₀, y₀)) : EReal) + indicatorEReal (SetValuedMap.graph F) (x₀, y₀) ≤
      ((0 : ℝ) : EReal) + (ε : EReal)
    rw [indicatorEReal_of_mem (SetValuedMap.mem_graph_iff.2 hy₀), add_zero, EReal.coe_zero,
      zero_add, EReal.coe_le_coe_iff]; exact hinit
  obtain ⟨pBar, hpBar_top, hpBar_dist, _, hpBar_min⟩ := weighted_ekeland_variational_principle
    hφ_lsc (fun p ↦ by by_cases hp : p ∈ SetValuedMap.graph F <;> simp [φ, hp, hg₁_nn])
    ha hb hε hδ hφ_init
  have hpBar_gph : pBar ∈ SetValuedMap.graph F := by
    by_contra hnot_gph; apply hpBar_top; simp [φ, hnot_gph]
  let ΩLp : Set (WithLp 2 (H₁ × H₂)) := WithLp.ofLp ⁻¹' SetValuedMap.graph F
  let pLp : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 pBar
  have hpLp : pLp ∈ ΩLp := hpBar_gph
  let c : ℝ := ε / δ; have hc : 0 ≤ c := div_nonneg hε.le hδ.le
  let g₂ : WithLp 2 (H₁ × H₂) → ℝ := fun p ↦ c * (a * ‖p.fst - pBar.1‖ + b * ‖p.snd - pBar.2‖)
  have hg₂_prod : ∀ p q : WithLp 2 (H₁ × H₂),
      |g₂ p - g₂ q| ≤ (c * a) * ‖p.fst - q.fst‖ + (c * b) * ‖p.snd - q.snd‖ := fun p q ↦ by
    dsimp [g₂]; rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    calc c * |a * ‖p.fst - pBar.1‖ + b * ‖p.snd - pBar.2‖ -
          (a * ‖q.fst - pBar.1‖ + b * ‖q.snd - pBar.2‖)|
        ≤ c * (a * ‖p.fst - q.fst‖ + b * ‖p.snd - q.snd‖) :=
          mul_le_mul_of_nonneg_left (weighted_prod_lip ha.le hb.le pBar.1 pBar.2 p q) hc
      _ = (c * a) * ‖p.fst - q.fst‖ + (c * b) * ‖p.snd - q.snd‖ := by ring
  have hind_eq : ∀ q : WithLp 2 (H₁ × H₂),
      indicatorEReal ΩLp q = indicatorEReal (SetValuedMap.graph F) q.ofLp := fun q ↦ by
    by_cases hqm : q.ofLp ∈ SetValuedMap.graph F
    · rw [indicatorEReal_of_mem (show q ∈ ΩLp from hqm), indicatorEReal_of_mem hqm]
    · rw [indicatorEReal_of_notMem (show q ∉ ΩLp from hqm), indicatorEReal_of_notMem hqm]
  have hmin : IsLocalMin (fun p : WithLp 2 (H₁ × H₂) ↦
      indicatorEReal ΩLp p + (g₁ p : EReal) + (g₂ p : EReal)) pLp :=
    .of_forall fun q ↦ by
      dsimp only
      by_cases hq : WithLp.ofLp q = pBar
      · rw [show q = pLp from WithLp.ofLp_injective (p := 2) hq]
      · have hlt := hpBar_min (WithLp.ofLp q) hq
        change (g₁ (WithLp.toLp 2 pBar) : EReal) + indicatorEReal (SetValuedMap.graph F) pBar <
          (g₁ q : EReal) + indicatorEReal (SetValuedMap.graph F) q.ofLp + (g₂ q : EReal) at hlt
        have hbar : indicatorEReal ΩLp pLp + (g₁ pLp : EReal) + (g₂ pLp : EReal) =
            (g₁ (WithLp.toLp 2 pBar) : EReal) + indicatorEReal (SetValuedMap.graph F) pBar := by
          rw [hind_eq pLp, show g₂ pLp = 0 by simp [g₂, pLp], EReal.coe_zero, add_zero, add_comm]
        rw [hbar, hind_eq q, add_comm (indicatorEReal (SetValuedMap.graph F) q.ofLp) (g₁ q : EReal)]
        exact hlt.le
  have hfermat : (0 : WithLp 2 (H₁ × H₂)) ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun p ↦ indicatorEReal ΩLp p + (g₁ p : EReal) + (g₂ p : EReal)) pLp :=
    fermat_rule_localMin (by simp [pLp, hpLp]) (by simp [pLp, hpLp]) hmin
  let fs : Fin 3 → WithLp 2 (H₁ × H₂) → EReal
    | 0 => indicatorEReal ΩLp | 1 => fun p ↦ (g₁ p : EReal) | 2 => fun p ↦ (g₂ p : EReal)
  rw [show (fun p ↦ indicatorEReal ΩLp p + (g₁ p : EReal) + (g₂ p : EReal)) =
      fun p ↦ ∑ l : Fin 3, fs l p from funext fun p ↦ by
    simp [Fin.sum_univ_three, fs, add_assoc]] at hfermat
  have hfs0_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt (fs 0) pLp := by
    change VariationalAnalysis.IsLocallyLowerSemicontinuousAt (indicatorEReal ΩLp) pLp
    rw [indicatorEReal_def]
    exact VariationalAnalysis.isLocallyLowerSemicontinuousAt_charIndicator hpLp ⟨1, zero_lt_one,
      (hF.preimage (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).continuous).inter
        Metric.isClosed_closedBall⟩
  have hfs_lip : ∀ l ≠ (0 : Fin 3), ∃ g : WithLp 2 (H₁ × H₂) → ℝ,
      VariationalAnalysis.IsLocallyLipschitzAt g pLp ∧ ∀ᶠ p in 𝓝 pLp, fs l p = (g p : EReal) := by
    intro l hl; fin_cases l
    · exact absurd rfl hl
    · exact ⟨g₁, isLocallyLipschitzAt_of_global_lip zero_le_one
        (fun p q ↦ by simpa using hg₁_lip p q) _, .of_forall fun _ ↦ rfl⟩
    · refine ⟨g₂, isLocallyLipschitzAt_of_global_lip (K := c * a + c * b) (by positivity)
        (fun p q ↦ ?_) _, .of_forall fun _ ↦ rfl⟩
      have hf : ‖p.fst - q.fst‖ ≤ ‖p - q‖ := by
        simpa [WithLp.ofLp_sub] using withLp2_norm_fst_le (p - q)
      have hs : ‖p.snd - q.snd‖ ≤ ‖p - q‖ := by
        simpa [WithLp.ofLp_sub] using withLp2_norm_snd_le (p - q)
      have hm1 := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ c * a)
      have hm2 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ c * b)
      linarith [hg₂_prod p q]
  have hsum_sub := subdiff_finset_sum_subset (0 : Fin 3) hfs0_lsc hfs_lip hfermat
  rw [Fin.sum_univ_three] at hsum_sub
  rcases Set.mem_add.1 hsum_sub with ⟨w01, hw01, w₂, hw₂, hw_sum⟩
  rcases Set.mem_add.1 hw01 with ⟨w₀, hw₀, w₁, hw₁, hw01_sum⟩
  have hw₀_nc : w₀ ∈ VariationalAnalysis.innerLimitingNormalCone ΩLp pLp := by
    have h := (subdiff_indicatorEReal_eq_normalCone hpLp).1; rwa [← h]
  have hw₂_bd := subdiff_lipschitz_prod_norm_le (by positivity) (by positivity) hg₂_prod hw₂
  refine ⟨pBar, w₁, w₂, hpBar_gph, hpBar_dist, hw₁, hw₂_bd.1, hw₂_bd.2, ?_⟩
  rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative,
    mem_prodLimitingNormalCone_iff_withLp]
  have hw₀_eq : WithLp.toLp 2 (-(w₁.fst + w₂.fst), -(w₁.snd + w₂.snd)) = w₀ := by
    have hneg : w₀ = -(w₁ + w₂) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_assoc, hw01_sum, hw_sum])
    rw [hneg]
    exact WithLp.ofLp_injective (p := 2) rfl
  rwa [hw₀_eq]

private lemma exists_cluster_coderivativeAtInf
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → Set H₂} {yBar : H₂}
    {xBar : ℕ → H₁} {yBar_pt : ℕ → H₂} {uk : ℕ → H₁} {vk : ℕ → H₂}
    (hcod : ∀ k, uk k ∈ VariationalAnalysis.innerLimitingCoderivative F (xBar k) (yBar_pt k) (vk k))
    (hx : Tendsto (fun k ↦ ‖xBar k‖) atTop atTop) (hy : Tendsto yBar_pt atTop (𝓝 yBar))
    {C₁ C₂ : ℝ} (huk : ∀ k, ‖uk k‖ ≤ C₁) (hvk : ∀ k, ‖vk k‖ ≤ C₂) :
    ∃ (φ : ℕ → ℕ) (u : H₁) (v : H₂), StrictMono φ ∧ u ∈ coderivativeAtInf F yBar v ∧
      Tendsto (uk ∘ φ) atTop (𝓝 u) ∧ Tendsto (vk ∘ φ) atTop (𝓝 v) := by
  obtain ⟨u, _, φ₁, hφ₁, hu_lim⟩ := (isCompact_closedBall (0 : H₁) C₁).isSeqCompact
    fun k ↦ Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact huk k)
  obtain ⟨v, _, φ₂, hφ₂, hv_lim⟩ := (isCompact_closedBall (0 : H₂) C₂).isSeqCompact
    fun j ↦ Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact hvk (φ₁ j))
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ : Tendsto ψ atTop atTop := hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop
  exact ⟨ψ, u, v, hφ₁.comp hφ₂, mem_coderivativeAtInf_iff_exists_limiting.2
    ⟨xBar ∘ ψ, uk ∘ ψ, yBar_pt ∘ ψ, vk ∘ ψ, fun i ↦ hcod (ψ i),
      hx.comp hψ, hy.comp hψ, hv_lim, hu_lim.comp hφ₂.tendsto_atTop⟩,
    hu_lim.comp hφ₂.tendsto_atTop, hv_lim⟩


/-! ### 1. Theorem 4.5: Mordukhovich's Criterion at Infinity -/

section Theorem45

section ClusterDefs

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Limiting subdifferential cluster set `ℱ` of `setDistEReal F` along `(x, y) →_{gph F} (∞, yBar)`
(`main.tex:1024`). -/
def distSubdiffLim (F : H₁ → Set H₂) (yBar : H₂) : Set (WithLp 2 (H₁ × H₂)) :=
  {w | ∃ (xk : ℕ → H₁) (yk : ℕ → H₂) (wk : ℕ → WithLp 2 (H₁ × H₂)),
    (∀ k, (xk k, yk k) ∈ SetValuedMap.graph F) ∧
      (∀ k, wk k ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun p : WithLp 2 (H₁ × H₂) ↦ setDistEReal F (WithLp.ofLp p))
        (WithLp.toLp 2 (xk k, yk k))) ∧
      Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 yBar) ∧
      Tendsto wk atTop (𝓝 w)}

theorem distSubdiffLim_def (F : H₁ → Set H₂) (yBar : H₂) :
    distSubdiffLim F yBar =
      {w | ∃ (xk : ℕ → H₁) (yk : ℕ → H₂) (wk : ℕ → WithLp 2 (H₁ × H₂)),
        (∀ k, (xk k, yk k) ∈ SetValuedMap.graph F) ∧
          (∀ k, wk k ∈ VariationalAnalysis.innerLimitingSubdiff
            (fun p : WithLp 2 (H₁ × H₂) ↦ setDistEReal F (WithLp.ofLp p))
            (WithLp.toLp 2 (xk k, yk k))) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 yBar) ∧
          Tendsto wk atTop (𝓝 w)} := by rfl

@[simp]
theorem mem_distSubdiffLim_iff {F : H₁ → Set H₂} {yBar : H₂} {w : WithLp 2 (H₁ × H₂)} :
    w ∈ distSubdiffLim F yBar ↔
      ∃ (xk : ℕ → H₁) (yk : ℕ → H₂) (wk : ℕ → WithLp 2 (H₁ × H₂)),
        (∀ k, (xk k, yk k) ∈ SetValuedMap.graph F) ∧
          (∀ k, wk k ∈ VariationalAnalysis.innerLimitingSubdiff
            (fun p : WithLp 2 (H₁ × H₂) ↦ setDistEReal F (WithLp.ofLp p))
            (WithLp.toLp 2 (xk k, yk k))) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 yBar) ∧
          Tendsto wk atTop (𝓝 w) := Iff.rfl

/-- Singular (horizon) subdifferential cluster set `ℱ^∞` of `setDistEReal F` along
`(x, y) →_{gph F} (∞, yBar)` and `r ↘ 0` (`main.tex:1026`). -/
def distHorizonSubdiffLim (F : H₁ → Set H₂) (yBar : H₂) : Set (WithLp 2 (H₁ × H₂)) :=
  {w | ∃ (xk : ℕ → H₁) (yk : ℕ → H₂) (wk : ℕ → WithLp 2 (H₁ × H₂)) (rk : ℕ → ℝ),
    (∀ k, (xk k, yk k) ∈ SetValuedMap.graph F) ∧ (∀ k, 0 < rk k) ∧ Tendsto rk atTop (𝓝 0) ∧
      (∀ k, wk k ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun p : WithLp 2 (H₁ × H₂) ↦ setDistEReal F (WithLp.ofLp p))
        (WithLp.toLp 2 (xk k, yk k))) ∧
      Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 yBar) ∧
      Tendsto (fun k ↦ rk k • wk k) atTop (𝓝 w)}

theorem distHorizonSubdiffLim_def (F : H₁ → Set H₂) (yBar : H₂) :
    distHorizonSubdiffLim F yBar =
      {w | ∃ (xk : ℕ → H₁) (yk : ℕ → H₂) (wk : ℕ → WithLp 2 (H₁ × H₂)) (rk : ℕ → ℝ),
        (∀ k, (xk k, yk k) ∈ SetValuedMap.graph F) ∧ (∀ k, 0 < rk k) ∧ Tendsto rk atTop (𝓝 0) ∧
          (∀ k, wk k ∈ VariationalAnalysis.innerLimitingSubdiff
            (fun p : WithLp 2 (H₁ × H₂) ↦ setDistEReal F (WithLp.ofLp p))
            (WithLp.toLp 2 (xk k, yk k))) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 yBar) ∧
          Tendsto (fun k ↦ rk k • wk k) atTop (𝓝 w)} := by rfl

@[simp]
theorem mem_distHorizonSubdiffLim_iff {F : H₁ → Set H₂} {yBar : H₂} {w : WithLp 2 (H₁ × H₂)} :
    w ∈ distHorizonSubdiffLim F yBar ↔
      ∃ (xk : ℕ → H₁) (yk : ℕ → H₂) (wk : ℕ → WithLp 2 (H₁ × H₂)) (rk : ℕ → ℝ),
        (∀ k, (xk k, yk k) ∈ SetValuedMap.graph F) ∧ (∀ k, 0 < rk k) ∧ Tendsto rk atTop (𝓝 0) ∧
          (∀ k, wk k ∈ VariationalAnalysis.innerLimitingSubdiff
            (fun p : WithLp 2 (H₁ × H₂) ↦ setDistEReal F (WithLp.ofLp p))
            (WithLp.toLp 2 (xk k, yk k))) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 yBar) ∧
          Tendsto (fun k ↦ rk k • wk k) atTop (𝓝 w) := Iff.rfl

end ClusterDefs

section Theorem45Inner

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

private lemma norm_subdiff_le_of_distFun_lip_on_nhds
    {F : H₁ → Set H₂} {a : H₁} {b : H₂} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hne : ∀ᶠ x in 𝓝 a, (F x).Nonempty)
    {W : Set (WithLp 2 (H₁ × H₂))} (hW : W ∈ 𝓝 (WithLp.toLp 2 (a, b)))
    (hLip : LipschitzOnWith (Real.toNNReal ℓ)
      (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) W)
    {w : WithLp 2 (H₁ × H₂)}
    (hw : w ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun p : WithLp 2 (H₁ × H₂) ↦ setDistEReal F (WithLp.ofLp p)) (WithLp.toLp 2 (a, b))) :
    ‖w‖ ≤ ℓ := by
  obtain ⟨δ, hδ, hball_W⟩ := Metric.mem_nhds_iff.1 hW
  let p₀ : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (a, b)
  let U : Set (WithLp 2 (H₁ × H₂)) := Metric.ball p₀ δ
  have hLip_U : LipschitzOnWith (Real.toNNReal ℓ)
      (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) U := hLip.mono hball_W
  have hg_loc : ∀ z ∈ U, VariationalAnalysis.IsLocallyLipschitzAt
      (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) z := fun z hz ↦
    VariationalAnalysis.isLocallyLipschitzAt_iff.2 ⟨(Real.toNNReal ℓ : ℝ),
      VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
        ⟨U, Metric.isOpen_ball.mem_nhds hz, hLip_U⟩⟩
  have hsub := (finiteDim_lipschitzOn_iff_subdiff_bound Metric.isOpen_ball
    (convex_ball p₀ δ) hg_loc hℓ).1 hLip_U
  have hw_fun : w ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun p : WithLp 2 (H₁ × H₂) ↦ (setDistFun F (WithLp.ofLp p) : EReal)) p₀ := by
    rwa [← innerLimitingSubdiff_setDistEReal_eq_setDistFun (F := F) (p := p₀) hne]
  exact hsub p₀ (Metric.mem_ball_self hδ) w hw_fun

omit [FiniteDimensional ℝ H₂] in
private lemma exists_coderivative_bound_of_ker_zero
    {F : H₁ → Set H₂} {yBar : H₂} (hker0 : coderivativeAtInf F yBar 0 = {0}) :
    ∃ ℓ_star > (0 : ℝ), ∀ (u : H₁) (v : H₂), u ∈ coderivativeAtInf F yBar v →
      ‖u‖ ≤ ℓ_star * ‖v‖ := by
  by_contra hnot; push Not at hnot
  choose uk vk huk_mem huk_gt using fun k : ℕ ↦ hnot ((k : ℝ) + 1) (by positivity)
  have huk_pos : ∀ k : ℕ, 0 < ‖uk k‖ := fun k ↦
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (huk_gt k)
  let u' : ℕ → H₁ := fun k ↦ ‖uk k‖⁻¹ • uk k; let v' : ℕ → H₂ := fun k ↦ ‖uk k‖⁻¹ • vk k
  obtain ⟨u, hu_sph, φ, hφ, hu_lim⟩ := (isCompact_sphere (0 : H₁) 1).isSeqCompact
    fun k ↦ mem_sphere_smul_inv_norm (huk_pos k)
  have hv_lim : Tendsto (fun j ↦ v' (φ j)) atTop (𝓝 (0 : H₂)) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) (show Tendsto (fun j ↦ ((φ j : ℝ) + 1)⁻¹) atTop (𝓝 0) from
        tendsto_inv_nat_add_one.comp hφ.tendsto_atTop))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_le_iff₀ (huk_pos (φ j)), mul_comm, le_inv_mul_iff₀ (by positivity)]
    exact (huk_gt (φ j)).le
  have hu_ker : u ∈ coderivativeAtInf F yBar 0 := mem_coderivativeAtInf_iff.2
    ((isClosed_normalConeAtInf _ _).mem_of_tendsto (hu_lim.prodMk_nhds hv_lim.neg)
      (.of_forall fun j ↦ mem_coderivativeAtInf_iff.1
        (smul_mem_coderivativeAtInf (inv_nonneg.2 (norm_nonneg _)) (huk_mem (φ j)))))
  rw [hker0, mem_singleton_iff] at hu_ker
  rw [Metric.mem_sphere, dist_zero_right, hu_ker, norm_zero] at hu_sph
  exact zero_ne_one hu_sph

private lemma thm45_cond3_of_coderivative_bound
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F)) {yBar : H₂}
    {R ℓ₀ : ℝ} {V : Set H₂} (hR : 0 < R) (hℓ₀ : 0 < ℓ₀) (hV : V ∈ 𝓝 yBar)
    (hbound : ∀ p ∈ SetValuedMap.graph F ∩ ({x : H₁ | R < ‖x‖} ×ˢ V), ∀ u v,
      u ∈ VariationalAnalysis.innerLimitingCoderivative F p.1 p.2 v → ‖u‖ ≤ ℓ₀ * ‖v‖) :
    ∃ (R' ℓ : ℝ) (V' : Set H₂), 0 < R' ∧ 0 < ℓ ∧ V' ∈ 𝓝 yBar ∧
      ∀ a : H₁, ∀ b : H₂, (a, b) ∈ SetValuedMap.graph F → R' < ‖a‖ → b ∈ V' →
        (∀ᶠ x in 𝓝 a, (F x).Nonempty) ∧
          ∃ W ∈ 𝓝 (WithLp.toLp 2 (a, b)),
            LipschitzOnWith (Real.toNNReal ℓ)
              (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) W := by
  refine ⟨R, ℓ₀ + 1, interior V, hR, by positivity, interior_mem_nhds.2 hV,
    fun a b hab haR hbV ↦ ?_⟩
  have hW_nhds : ({x : H₁ | R < ‖x‖} ×ˢ interior V) ∈ 𝓝 (a, b) :=
    ((isOpen_lt continuous_const continuous_norm).prod isOpen_interior).mem_nhds ⟨haR, hbV⟩
  obtain ⟨U₀, hU₀, V₀, hV₀, hne, hLip⟩ := finiteDim_setDistFun_lipschitz_of_coderivative_bound
    hF hab hℓ₀ ⟨{x : H₁ | R < ‖x‖} ×ˢ interior V, hW_nhds,
      fun p hp u v hu ↦ hbound p ⟨hp.1, hp.2.1, interior_subset hp.2.2⟩ u v hu⟩
  refine ⟨Filter.Eventually.mono hU₀ hne, WithLp.ofLp ⁻¹' (U₀ ×ˢ V₀), ?_, ?_⟩
  · exact (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).continuous.continuousAt.preimage_mem_nhds
      (mem_nhds_prod_iff.2 ⟨U₀, hU₀, V₀, hV₀, Subset.rfl⟩)
  · refine lipschitzOnWith_iff_dist_le_mul.2 fun p hp p' hp' ↦ ?_
    rw [Real.coe_toNNReal (ℓ₀ + 1) (by positivity), Real.dist_eq, dist_eq_norm]
    have h1 := hLip p.fst hp.1 p'.fst hp'.1 p.snd hp.2 p'.snd hp'.2
    have hsnd : ‖p.snd - p'.snd‖ ≤ ‖p - p'‖ := withLp2_norm_snd_le (p - p')
    have hmul : ℓ₀ * ‖p.fst - p'.fst‖ ≤ ℓ₀ * ‖p - p'‖ :=
      mul_le_mul_of_nonneg_left (withLp2_norm_fst_le (p - p')) hℓ₀.le
    change |setDistFun F (p.fst, p.snd) - setDistFun F (p'.fst, p'.snd)| ≤ (ℓ₀ + 1) * ‖p - p'‖
    linarith

private lemma thm45_1_imp_3
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F)) {yBar : H₂}
    (hker0 : coderivativeAtInf F yBar 0 = {0}) :
    ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 yBar ∧
      ∀ a : H₁, ∀ b : H₂, (a, b) ∈ SetValuedMap.graph F → R < ‖a‖ → b ∈ V →
        (∀ᶠ x in 𝓝 a, (F x).Nonempty) ∧
          ∃ W ∈ 𝓝 (WithLp.toLp 2 (a, b)),
            LipschitzOnWith (Real.toNNReal ℓ)
              (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) W := by
  obtain ⟨ℓ_star, hℓ_star, hcod_bd⟩ := exists_coderivative_bound_of_ker_zero hker0
  let ℓ₀ : ℝ := ℓ_star + 1; have hℓ₀_gt : ℓ_star < ℓ₀ := by linarith
  have hcod_near : ∃ (R : ℝ) (V : Set H₂), 0 < R ∧ V ∈ 𝓝 yBar ∧
      ∀ p ∈ SetValuedMap.graph F ∩ ({x : H₁ | R < ‖x‖} ×ˢ V), ∀ u v,
        u ∈ VariationalAnalysis.innerLimitingCoderivative F p.1 p.2 v → ‖u‖ ≤ ℓ₀ * ‖v‖ := by
    by_contra hnot; push Not at hnot
    choose pk hpk uk vk hk_cod hk_gt using fun k : ℕ ↦
      hnot ((k : ℝ) + 1) (Metric.ball yBar (((k : ℝ) + 1)⁻¹)) (by positivity)
        (Metric.ball_mem_nhds yBar (by positivity))
    have huk_pos : ∀ k : ℕ, 0 < ‖uk k‖ := fun k ↦
      lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hk_gt k)
    let u' : ℕ → H₁ := fun k ↦ ‖uk k‖⁻¹ • uk k; let v' : ℕ → H₂ := fun k ↦ ‖uk k‖⁻¹ • vk k
    have hv'_ball : ∀ k, v' k ∈ Metric.closedBall (0 : H₂) ℓ₀⁻¹ := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_le_iff₀ (huk_pos k), mul_comm ‖uk k‖ ℓ₀⁻¹]
      exact ((lt_inv_mul_iff₀ (by positivity : 0 < ℓ₀)).2 (hk_gt k)).le
    obtain ⟨u, hu_sph, φ₁, hφ₁, hu_lim⟩ := (isCompact_sphere (0 : H₁) 1).isSeqCompact
      fun k ↦ mem_sphere_smul_inv_norm (huk_pos k)
    obtain ⟨v, _, φ₂, hφ₂, hv_lim⟩ :=
      (isCompact_closedBall (0 : H₂) ℓ₀⁻¹).isSeqCompact (fun j ↦ hv'_ball (φ₁ j))
    let ψ : ℕ → ℕ := φ₁ ∘ φ₂; have hψ_mono : StrictMono ψ := hφ₁.comp hφ₂
    have hu_cod : u ∈ coderivativeAtInf F yBar v :=
      mem_coderivativeAtInf_iff_exists_limiting.2 ⟨fun i ↦ (pk (ψ i)).1, u' ∘ ψ,
        fun i ↦ (pk (ψ i)).2, v' ∘ ψ, fun i ↦
        VariationalAnalysis.smul_mem_innerLimitingCoderivative
          (inv_nonneg.2 (norm_nonneg _)) (hk_cod (ψ i)),
        tendsto_norm_atTop_of_gt (xk := fun k ↦ (pk k).1) hψ_mono fun k ↦ (hpk k).2.1,
        tendsto_of_mem_ball_inv (zk := fun k ↦ (pk k).2) hψ_mono fun k ↦ (hpk k).2.2,
        hv_lim, hu_lim.comp hφ₂.tendsto_atTop⟩
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    have hv_le : ‖v‖ ≤ ℓ₀⁻¹ := le_of_tendsto ((continuous_norm.tendsto v).comp hv_lim)
      (.of_forall fun i ↦ by
        change ‖v' (ψ i)‖ ≤ ℓ₀⁻¹
        simpa [Metric.mem_closedBall, dist_zero_right] using hv'_ball (ψ i))
    have hcontra : ℓ_star * ℓ₀⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]; exact hℓ₀_gt
    linarith [hcod_bd u v hu_cod, mul_le_mul_of_nonneg_left hv_le hℓ_star.le]
  rcases hcod_near with ⟨R, V, hR, hV, hbound⟩
  exact thm45_cond3_of_coderivative_bound hF hR (by positivity) hV hbound

private lemma thm45_3_imp_1
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F)) {yBar : H₂}
    (hy : yBar ∈ jelonekSet F)
    (h3 : ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 yBar ∧
      ∀ a : H₁, ∀ b : H₂, (a, b) ∈ SetValuedMap.graph F → R < ‖a‖ → b ∈ V →
        (∀ᶠ x in 𝓝 a, (F x).Nonempty) ∧
          ∃ W ∈ 𝓝 (WithLp.toLp 2 (a, b)),
            LipschitzOnWith (Real.toNNReal ℓ)
              (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) W) :
    coderivativeAtInf F yBar 0 = {0} := by
  rcases h3 with ⟨R, ℓ, V, _, hℓ, hV, hcond⟩
  ext u; simp only [mem_singleton_iff]; constructor
  · intro hu
    rcases mem_coderivativeAtInf_iff_exists_limiting.1 hu with
      ⟨xk, uk, yk, vk, hcod, hx_inf, hy_lim, hv_lim, hu_lim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hx_inf.eventually (eventually_gt_atTop R)).and (hy_lim.eventually hV))
    have hbound : ∀ m : ℕ, ‖uk (m + N)‖ ≤ ℓ * ‖vk (m + N)‖ := fun m ↦ by
      set k := m + N; have hk := hN k (Nat.le_add_left N m)
      have hpk_gph : (xk k, yk k) ∈ SetValuedMap.graph F := by
        rcases exists_seq_of_innerLimitingCoderivative (hcod k) with
          ⟨xn, _, yn, _, hmem, hxn_lim, hyn_lim, _, _, _⟩
        exact hF.mem_of_tendsto (hxn_lim.prodMk_nhds hyn_lim) (.of_forall hmem)
      obtain ⟨hne, W, hW, hLip⟩ := hcond (xk k) (yk k) hpk_gph hk.1 hk.2
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
      have hW_prod : e '' W ∈ 𝓝 (xk k, yk k) := by
        rw [show (xk k, yk k) = e (WithLp.toLp 2 (xk k, yk k)) from rfl]
        exact e.toHomeomorph.isOpenMap.image_mem_nhds hW
      have hLip_prod : ∀ p ∈ e '' W, ∀ p' ∈ e '' W,
          |setDistFun F p - setDistFun F p'| ≤ ℓ * (‖p.1 - p'.1‖ + ‖p.2 - p'.2‖) := by
        rintro p ⟨q, hq, rfl⟩ p' ⟨q', hq', rfl⟩
        have h1 := hLip.dist_le_mul q hq q' hq'
        rw [Real.dist_eq, Real.coe_toNNReal ℓ hℓ.le, dist_eq_norm,
          show q - q' = WithLp.toLp 2 (q.fst - q'.fst, q.snd - q'.snd) from rfl] at h1
        change |setDistFun F q.ofLp - setDistFun F q'.ofLp| ≤
          ℓ * (‖q.fst - q'.fst‖ + ‖q.snd - q'.snd‖)
        exact h1.trans (mul_le_mul_of_nonneg_left (norm_withLp2_le_add _ _) hℓ.le)
      exact finiteDim_coderivative_bound_of_setDistFun_lipschitz hF hne hℓ.le
        ⟨e '' W, hW_prod, hLip_prod⟩ (uk k) (vk k) (hcod k)
    have hlim_zero : Tendsto (fun m : ℕ ↦ ℓ * ‖vk (m + N)‖) atTop (𝓝 0) := by
      simpa using ((continuous_norm.tendsto 0).comp
        (hv_lim.comp (tendsto_add_atTop_nat N))).const_mul ℓ
    exact norm_le_zero_iff.1 (le_of_tendsto_of_tendsto'
      ((continuous_norm.tendsto u).comp (hu_lim.comp (tendsto_add_atTop_nat N)))
      hlim_zero hbound)
  · rintro rfl
    rcases mem_jelonekSet_iff.1 hy with ⟨xk, yk, hyk, hx_inf, hyk_lim⟩
    rw [mem_coderivativeAtInf_iff, neg_zero, mem_normalConeAtInf_iff]
    exact ⟨xk, yk, fun _ ↦ 0, fun _ ↦ 0, fun k ↦ mem_prodFrechetNormalCone_iff_withLp.2
      (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 (hyk k)),
      hx_inf, hyk_lim, tendsto_const_nhds, tendsto_const_nhds⟩

private lemma thm45_3_imp_4
    {F : H₁ → Set H₂} {yBar : H₂} (hy : yBar ∈ jelonekSet F)
    (h3 : ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 yBar ∧
      ∀ a : H₁, ∀ b : H₂, (a, b) ∈ SetValuedMap.graph F → R < ‖a‖ → b ∈ V →
        (∀ᶠ x in 𝓝 a, (F x).Nonempty) ∧
          ∃ W ∈ 𝓝 (WithLp.toLp 2 (a, b)),
            LipschitzOnWith (Real.toNNReal ℓ)
              (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) W) :
    distHorizonSubdiffLim F yBar = {0} := by
  rcases h3 with ⟨R, ℓ, V, _, hℓ, hV, hcond⟩
  ext w; rw [mem_distHorizonSubdiffLim_iff, mem_singleton_iff]; constructor
  · rintro ⟨xk, yk, wk, rk, hpk_gph, hrk_pos, hrk_lim, hwk_sub, hx_inf, hy_lim, hw_lim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hx_inf.eventually (eventually_gt_atTop R)).and (hy_lim.eventually hV))
    have hbound : ∀ m : ℕ, ‖rk (m + N) • wk (m + N)‖ ≤ rk (m + N) * ℓ := fun m ↦ by
      set k := m + N; have hk := hN k (Nat.le_add_left N m)
      obtain ⟨hne, W, hW, hLip⟩ := hcond (xk k) (yk k) (hpk_gph k) hk.1 hk.2
      rw [norm_smul, Real.norm_of_nonneg (hrk_pos k).le]
      exact mul_le_mul_of_nonneg_left
        (norm_subdiff_le_of_distFun_lip_on_nhds hℓ.le hne hW hLip (hwk_sub k)) (hrk_pos k).le
    have hlim_zero : Tendsto (fun m : ℕ ↦ rk (m + N) * ℓ) atTop (𝓝 0) := by
      simpa using (hrk_lim.comp (tendsto_add_atTop_nat N)).mul_const ℓ
    exact norm_le_zero_iff.1 (le_of_tendsto_of_tendsto'
      ((continuous_norm.tendsto w).comp (hw_lim.comp (tendsto_add_atTop_nat N)))
      hlim_zero hbound)
  · rintro rfl
    rcases mem_jelonekSet_iff.1 hy with ⟨xk, yk, hyk, hx_inf, hyk_lim⟩
    refine ⟨xk, yk, fun _ ↦ 0, fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹, hyk, fun _ ↦ by positivity,
      tendsto_inv_nat_add_one, fun k ↦ ?_, hx_inf, hyk_lim, by simp⟩
    refine fermat_rule_localMin (setDistEReal_ne_bot F _) (by
      change setDistEReal F (xk k, yk k) ≠ ⊤
      rw [setDistEReal_eq_zero_of_mem (hyk k)]; exact EReal.coe_ne_top 0)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    change setDistEReal F (xk k, yk k) ≤ setDistEReal F (WithLp.ofLp p)
    rw [setDistEReal_eq_zero_of_mem (hyk k)]; exact setDistEReal_nonneg F _

omit [FiniteDimensional ℝ H₁] in
private lemma innerRegularCoderivative_mem_innerFrechetSubdiff_setDistEReal
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F))
    {x : H₁} {z : H₂} (hxz : (x, z) ∈ SetValuedMap.graph F)
    {u : H₁} {v : H₂} (hv : ‖v‖ ≤ 1)
    (hu : u ∈ VariationalAnalysis.innerRegularCoderivative F x z v) :
    WithLp.toLp 2 (u, -v) ∈ VariationalAnalysis.innerFrechetSubdiff
      (fun p : WithLp 2 (H₁ × H₂) ↦ setDistEReal F (WithLp.ofLp p)) (WithLp.toLp 2 (x, z)) := by
  let p₀ : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (x, z)
  let w : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (u, -v)
  have hxz_F : z ∈ F x := SetValuedMap.mem_graph_iff.1 hxz
  have hnc := mem_prodFrechetNormalCone_iff_withLp.1
    (mem_prodFrechetNormalCone_graph_iff_innerRegularCoderivative.2 hu)
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨setDistEReal_ne_bot F (x, z), by
    change setDistEReal F (x, z) ≠ ⊤
    rw [setDistEReal_eq_zero_of_mem hxz_F]; exact EReal.coe_ne_top 0, fun ε hε ↦ ?_⟩
  let M : ℝ := ‖u‖ + ‖v‖ + 1; have hM : 0 < M := by positivity
  obtain ⟨δ, hδ, hδ_ineq⟩ :=
    (VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 hnc).2 (ε / (M + 2))
      (by positivity)
  refine ⟨δ / (M + 3), by positivity, fun p hp_norm ↦ ?_⟩
  have hp₀_zero : (setDistEReal F (WithLp.ofLp p₀)).toReal = 0 := by
    change (setDistEReal F (x, z)).toReal = 0
    rw [setDistEReal_eq_zero_of_mem hxz_F, EReal.toReal_zero]
  rw [hp₀_zero, zero_add]
  by_cases hFp : (F p.fst).Nonempty
  · change (((⟪w, p - p₀⟫_ℝ - ε * ‖p - p₀‖ : ℝ) : EReal)) ≤ setDistEReal F (p.fst, p.snd)
    rw [setDistEReal_of_nonempty hFp, EReal.coe_le_coe_iff, setDistFun_apply]
    obtain ⟨z', hz'⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed hFp
      (isClosed_val_of_isClosed_graph hF p.fst) p.snd
    have hz'_dist : ‖p.snd - z'‖ = Metric.infDist p.snd (F p.fst) := by
      rw [← dist_eq_norm, (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hz').2]
    rw [← hz'_dist]
    by_cases hfar : M * ‖p - p₀‖ ≤ ‖p.snd - z'‖
    · have hw_le : ‖w‖ ≤ M := by
        have h1 := norm_withLp2_le_add u (-v); rw [norm_neg] at h1; dsimp [w, M]; linarith
      linarith [real_inner_le_norm w (p - p₀),
        mul_le_mul_of_nonneg_right hw_le (norm_nonneg (p - p₀)),
        mul_nonneg hε.le (norm_nonneg (p - p₀))]
    · rw [not_le] at hfar
      let q : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (p.fst, z')
      have hq_norm : ‖q - p₀‖ ≤ (M + 2) * ‖p - p₀‖ := by
        have h1 := norm_withLp2_le_add (p.fst - x) (z' - z)
        have hfst : ‖p.fst - x‖ ≤ ‖p - p₀‖ := withLp2_norm_fst_le (p - p₀)
        have hsnd : ‖p.snd - z‖ ≤ ‖p - p₀‖ := withLp2_norm_snd_le (p - p₀)
        have htri : ‖z' - z‖ ≤ ‖p.snd - z'‖ + ‖p.snd - z‖ := by
          have := norm_add_le (z' - p.snd) (p.snd - z)
          rwa [sub_add_sub_cancel, norm_sub_rev z' p.snd] at this
        change ‖WithLp.toLp 2 (p.fst - x, z' - z)‖ ≤ (M + 2) * ‖p - p₀‖; linarith
      have hq_lt : ‖q - p₀‖ < δ := by
        have h1 : (M + 2) * ‖p - p₀‖ < (M + 2) * (δ / (M + 3)) :=
          mul_lt_mul_of_pos_left hp_norm (by positivity)
        have h2 : (M + 2) * (δ / (M + 3)) < δ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
        linarith
      have hnc_q := hδ_ineq q hz'.1 hq_lt
      have hsplit : p - p₀ = (q - p₀) + WithLp.toLp 2 ((0 : H₁), p.snd - z') :=
        WithLp.ofLp_injective (p := 2) (Prod.ext (by simp [q]) (by simp [q]))
      have hinner_split : ⟪w, p - p₀⟫_ℝ = ⟪w, q - p₀⟫_ℝ + ⟪-v, p.snd - z'⟫_ℝ := by
        rw [hsplit, inner_add_right, WithLp.prod_inner_apply]; simp [w]
      have hinner_tail : ⟪-v, p.snd - z'⟫_ℝ ≤ ‖p.snd - z'‖ :=
        (real_inner_le_norm (-v) (p.snd - z')).trans
          (by rw [norm_neg]; exact mul_le_of_le_one_left (norm_nonneg _) hv)
      have heps_q : (ε / (M + 2)) * ‖q - p₀‖ ≤ ε * ‖p - p₀‖ := by
        calc (ε / (M + 2)) * ‖q - p₀‖ ≤ (ε / (M + 2)) * ((M + 2) * ‖p - p₀‖) :=
              mul_le_mul_of_nonneg_left hq_norm (by positivity)
          _ = ε * ‖p - p₀‖ := by field_simp [(by positivity : M + 2 ≠ 0)]
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hFp
    change _ ≤ setDistEReal F (p.fst, p.snd); rw [setDistEReal_of_empty hFp]; exact le_top

private lemma innerLimitingCoderivative_mem_innerLimitingSubdiff_setDistEReal
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F))
    {x : H₁} {z : H₂} (hxz : (x, z) ∈ SetValuedMap.graph F)
    {u : H₁} {v : H₂} (hv : ‖v‖ < 1)
    (hu : u ∈ VariationalAnalysis.innerLimitingCoderivative F x z v) :
    WithLp.toLp 2 (u, -v) ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun p : WithLp 2 (H₁ × H₂) ↦ setDistEReal F (WithLp.ofLp p)) (WithLp.toLp 2 (x, z)) := by
  rcases exists_seq_of_innerLimitingCoderivative hu with
    ⟨xk, uk, yk, vk, hpk_gph, hxk_lim, hyk_lim, huk_lim, hvk_lim, hfr_cod⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hvk_lim.eventually (Metric.ball_mem_nhds v (sub_pos.2 hv)))
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
  have hxz_F : z ∈ F x := SetValuedMap.mem_graph_iff.1 hxz
  have htop : setDistEReal F (x, z) ≠ ⊤ := by
    rw [setDistEReal_eq_zero_of_mem hxz_F]; exact EReal.coe_ne_top 0
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  refine ⟨setDistEReal_ne_bot F _, htop, fun m ↦ WithLp.toLp 2 (xk (m + N), yk (m + N)),
    fun m ↦ WithLp.toLp 2 (uk (m + N), -vk (m + N)), fun m ↦ ?_, ?_, ?_, ?_⟩
  · have hv_le : ‖vk (m + N)‖ ≤ 1 := by
      have hball : ‖vk (m + N) - v‖ < 1 - ‖v‖ := by
        simpa [dist_eq_norm] using Metric.mem_ball.1 (hN (m + N) (Nat.le_add_left N m))
      have htri := norm_add_le (vk (m + N) - v) v; rw [sub_add_cancel] at htri; linarith
    exact innerRegularCoderivative_mem_innerFrechetSubdiff_setDistEReal hF (hpk_gph (m + N)) hv_le
      (mem_prodFrechetNormalCone_graph_iff_innerRegularCoderivative.1 (hfr_cod (m + N)))
  · exact e.symm.continuous.tendsto (x, z) |>.comp
      ((hxk_lim.comp (tendsto_add_atTop_nat N)).prodMk_nhds
        (hyk_lim.comp (tendsto_add_atTop_nat N)))
  · have heq : ∀ m : ℕ, (setDistEReal F (xk (m + N), yk (m + N))).toReal =
        (setDistEReal F (x, z)).toReal := fun m ↦ by
      rw [setDistEReal_eq_zero_of_mem (SetValuedMap.mem_graph_iff.1 (hpk_gph (m + N))),
        setDistEReal_eq_zero_of_mem hxz_F]
    simpa only [heq] using tendsto_const_nhds
  · exact e.symm.continuous.tendsto (u, -v) |>.comp
      ((huk_lim.comp (tendsto_add_atTop_nat N)).prodMk_nhds
        ((hvk_lim.comp (tendsto_add_atTop_nat N)).neg))

private lemma thm45_4_imp_3
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F)) {yBar : H₂}
    (h4 : distHorizonSubdiffLim F yBar = {0}) :
    ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 yBar ∧
      ∀ a : H₁, ∀ b : H₂, (a, b) ∈ SetValuedMap.graph F → R < ‖a‖ → b ∈ V →
        (∀ᶠ x in 𝓝 a, (F x).Nonempty) ∧
          ∃ W ∈ 𝓝 (WithLp.toLp 2 (a, b)),
            LipschitzOnWith (Real.toNNReal ℓ)
              (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) W := by
  have hsub_bd : ∃ (R₀ ℓ₀ : ℝ) (V₀ : Set H₂), 0 < R₀ ∧ 0 < ℓ₀ ∧ V₀ ∈ 𝓝 yBar ∧
      ∀ (x : H₁) (z : H₂), (x, z) ∈ SetValuedMap.graph F → R₀ < ‖x‖ → z ∈ V₀ →
        ∀ w ∈ VariationalAnalysis.innerLimitingSubdiff
          (fun p : WithLp 2 (H₁ × H₂) ↦ setDistEReal F (WithLp.ofLp p))
          (WithLp.toLp 2 (x, z)), ‖w‖ ≤ ℓ₀ := by
    by_contra hnot; push Not at hnot
    choose xk zk hk_gph hxR hzV wk hwk_sub hwk_gt using fun k : ℕ ↦
      hnot ((k : ℝ) + 1) ((k : ℝ) + 1) (Metric.ball yBar (((k : ℝ) + 1)⁻¹))
        (by positivity) (by positivity) (Metric.ball_mem_nhds yBar (by positivity))
    have hwk_pos : ∀ k : ℕ, 0 < ‖wk k‖ := fun k ↦ lt_trans (by positivity) (hwk_gt k)
    let rk : ℕ → ℝ := fun k ↦ ‖wk k‖⁻¹
    obtain ⟨w, hw_sph, φ, hφ, hw_lim⟩ := (isCompact_sphere (0 : WithLp 2 (H₁ × H₂)) 1).isSeqCompact
      fun k ↦ mem_sphere_smul_inv_norm (hwk_pos k)
    have hrk_lim : Tendsto (rk ∘ φ) atTop (𝓝 0) := squeeze_zero
      (fun _ ↦ inv_nonneg.2 (norm_nonneg _)) (fun j ↦ inv_anti₀ (by positivity) (hwk_gt (φ j)).le)
      (tendsto_inv_nat_add_one.comp hφ.tendsto_atTop)
    have hw_mem : w ∈ distHorizonSubdiffLim F yBar := mem_distHorizonSubdiffLim_iff.2
      ⟨xk ∘ φ, zk ∘ φ, wk ∘ φ, rk ∘ φ, fun j ↦ hk_gph (φ j),
        fun j ↦ inv_pos.2 (hwk_pos (φ j)), hrk_lim, fun j ↦ hwk_sub (φ j),
        tendsto_norm_atTop_of_gt (xk := xk) hφ hxR,
        tendsto_of_mem_ball_inv (zk := zk) hφ hzV, hw_lim⟩
    rw [h4, mem_singleton_iff] at hw_mem
    rw [Metric.mem_sphere, dist_zero_right, hw_mem, norm_zero] at hw_sph
    exact zero_ne_one hw_sph
  rcases hsub_bd with ⟨R₀, ℓ₀, V₀, hR₀, hℓ₀, hV₀, hsub⟩
  refine thm45_cond3_of_coderivative_bound hF hR₀ (by positivity : 0 < 2 * ℓ₀) hV₀
    fun p hp u v hu ↦ ?_
  by_cases hv0 : v = 0
  · subst hv0
    have hu0 : u = 0 := norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ by
      let c : ℝ := ℓ₀ / ε + 1
      have hsub_t0 := innerLimitingCoderivative_mem_innerLimitingSubdiff_setDistEReal hF hp.1
        (by simp) (VariationalAnalysis.smul_mem_innerLimitingCoderivative (c := c)
          (by positivity) hu)
      rw [smul_zero, neg_zero] at hsub_t0
      have hfst : c * ‖u‖ ≤ ‖WithLp.toLp 2 (c • u, (0 : H₂))‖ := by
        have h := withLp2_norm_fst_le (WithLp.toLp 2 (c • u, (0 : H₂)))
        rwa [show (WithLp.toLp 2 (c • u, (0 : H₂))).fst = c • u from rfl,
          norm_smul, Real.norm_of_nonneg (by positivity)] at h
      have heq : ℓ₀ + ε = c * ε := by dsimp [c]; field_simp [hε.ne']
      have h2 : c * ‖u‖ ≤ c * ε :=
        (hfst.trans (hsub p.1 p.2 hp.1 hp.2.1 hp.2.2 _ hsub_t0)).trans (by linarith)
      exact (le_of_mul_le_mul_left h2 (by positivity)).trans (by linarith))
    simp [hu0]
  · let t : ℝ := (2 * ‖v‖)⁻¹; have ht : 0 < t := inv_pos.2 (mul_pos two_pos (norm_pos_iff.2 hv0))
    have htv : ‖t • v‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, show t * ‖v‖ = 1 / 2 by
        dsimp [t]; field_simp [norm_ne_zero_iff.2 hv0]]
      norm_num
    have hsub_t := hsub p.1 p.2 hp.1 hp.2.1 hp.2.2 (WithLp.toLp 2 (t • u, -(t • v)))
      (innerLimitingCoderivative_mem_innerLimitingSubdiff_setDistEReal hF hp.1 htv
        (VariationalAnalysis.smul_mem_innerLimitingCoderivative ht.le hu))
    have h1 : t * ‖u‖ ≤ ℓ₀ := by
      have hfst := withLp2_norm_fst_le (WithLp.toLp 2 (t • u, -(t • v)))
      rw [show (WithLp.toLp 2 (t • u, -(t • v))).fst = t • u from rfl,
        norm_smul, Real.norm_of_nonneg ht.le] at hfst
      exact hfst.trans hsub_t
    calc ‖u‖ = (2 * ‖v‖) * (t * ‖u‖) := by dsimp [t]; field_simp [norm_ne_zero_iff.2 hv0]
      _ ≤ (2 * ‖v‖) * ℓ₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * ℓ₀) * ‖v‖ := by ring

private lemma thm45_1_and_3_imp_2
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F)) {yBar : H₂}
    (hker0 : coderivativeAtInf F yBar 0 = {0})
    (h3 : ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 yBar ∧
      ∀ a : H₁, ∀ b : H₂, (a, b) ∈ SetValuedMap.graph F → R < ‖a‖ → b ∈ V →
        (∀ᶠ x in 𝓝 a, (F x).Nonempty) ∧
          ∃ W ∈ 𝓝 (WithLp.toLp 2 (a, b)),
            LipschitzOnWith (Real.toNNReal ℓ)
              (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) W) :
    ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ IsOpen V ∧ yBar ∈ V ∧
      IsOpen (SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖}) ∧
      ∀ x ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
      ∀ x' ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
        (F x ∩ V) ⊆ F x' + closedBall 0 (ℓ * ‖x - x'‖) := by
  obtain ⟨ℓ_star, hℓ_star, hcod_bd⟩ := exists_coderivative_bound_of_ker_zero hker0
  let ℓ : ℝ := ℓ_star + 1; have hℓ : 0 < ℓ := by positivity
  have hAubin : IsLipschitzLikeAtInfWith F yBar ℓ := by
    by_contra hnot
    rw [isLipschitzLikeAtInfWith_iff] at hnot; push Not at hnot; simp only [Set.not_subset] at hnot
    have hfail : ∀ k : ℕ, ∃ (x x' : H₁) (y y' : H₂), (k : ℝ) + 1 < ‖x‖ ∧ (k : ℝ) + 1 < ‖x'‖ ∧
        y ∈ F x ∧ dist y yBar < ((k : ℝ) + 1)⁻¹ ∧ y' ∈ F x' ∧ dist y' yBar < ((k : ℝ) + 1)⁻¹ ∧
        ℓ * ‖x - x'‖ < Metric.infDist y (F x') := fun k ↦ by
      obtain ⟨x, ⟨_, hxR⟩, x', ⟨hx'_img, hx'R⟩, y, ⟨hyF, hy_b⟩, hy_not⟩ :=
        hnot ((k : ℝ) + 1) (Metric.ball yBar (((k : ℝ) + 1)⁻¹)) (by positivity) hℓ
          (Metric.ball_mem_nhds yBar (by positivity))
      obtain ⟨y', hy'_b, hy'_inv⟩ := SetValuedMap.mem_image_iff.1 hx'_img
      have hy'F : y' ∈ F x' := SetValuedMap.mem_inv_iff.1 hy'_inv
      refine ⟨x, x', y, y', hxR, hx'R, hyF, Metric.mem_ball.1 hy_b, hy'F, Metric.mem_ball.1 hy'_b,
        ?_⟩
      by_contra hle; rw [not_lt] at hle
      obtain ⟨z, hz⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed ⟨y', hy'F⟩
        (isClosed_val_of_isClosed_graph hF x') y
      have hyz : ‖y - z‖ ≤ ℓ * ‖x - x'‖ := by
        rwa [← dist_eq_norm, (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hz).2]
      exact hy_not (Set.mem_add.2 ⟨z, hz.1, y - z,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hyz, add_sub_cancel _ _⟩)
    choose xk x'k yk y'k hxk_norm _ hyk hyk_yBar hy'k hy'k_yBar hinf_gt using hfail
    let rk : ℕ → ℝ := fun k ↦ ℓ * ‖xk k - x'k k‖
    have hrk_pos : ∀ k, 0 < rk k := fun k ↦ by
      by_contra hle; rw [not_lt] at hle
      have hx_eq : xk k = x'k k := sub_eq_zero.1 (norm_eq_zero.1
        ((mul_eq_zero.1 (le_antisymm hle (by positivity))).resolve_left hℓ.ne'))
      have hgt := hinf_gt k
      rw [hx_eq, sub_self, norm_zero, mul_zero, Metric.infDist_zero_of_mem (hx_eq ▸ hyk k)] at hgt
      exact lt_irrefl 0 hgt
    have hrk_ub : ∀ k, rk k < 2 * ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      have h2 : dist yBar (y'k k) < ((k : ℝ) + 1)⁻¹ := by rw [dist_comm]; exact hy'k_yBar k
      linarith [hinf_gt k, Metric.infDist_le_dist_of_mem (hy'k k) (x := yk k),
        dist_triangle (yk k) yBar (y'k k), hyk_yBar k]
    have hstep : ∀ k : ℕ, ∃ (xBar : H₁) (yBar_pt : H₂) (u : H₁) (v : H₂),
        Real.sqrt (rk k) * ‖xBar - xk k‖ + ‖yBar_pt - yk k‖ ≤ rk k ∧
        u ∈ VariationalAnalysis.innerLimitingCoderivative F xBar yBar_pt v ∧
        ℓ - Real.sqrt (rk k) ≤ ‖u‖ ∧ ‖u‖ ≤ ℓ + Real.sqrt (rk k) ∧ ‖v‖ ≤ 1 := fun k ↦ by
      have hrk_k : 0 < rk k := hrk_pos k
      let fstL := ((ContinuousLinearMap.fst ℝ H₁ H₂).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap)
      obtain ⟨pBar, w₁, w₂, hpBar_gph, hdist, hw₁, hw₂_fst, hw₂_snd, hcod⟩ :=
        ekeland_graph_coderivative_step hF (hyk k) (g₁ := fun p ↦ ‖p.fst - x'k k‖)
          (fstL.continuous.sub continuous_const).norm (fun _ ↦ norm_nonneg _)
          (fun a b ↦ (abs_norm_sub_norm_le _ _).trans (by
            simpa [sub_sub_sub_cancel_right] using withLp2_norm_fst_le (a - b)))
          (Real.sqrt_pos.2 hrk_k) one_pos (mul_pos (inv_pos.2 hℓ) hrk_k) hrk_k
          (by dsimp [rk]; rw [← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul])
      have hyBar_b : pBar.2 ∈ Metric.closedBall (yk k) (rk k) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        linarith [show 0 ≤ Real.sqrt (rk k) * ‖pBar.1 - xk k‖ by positivity]
      have hxBar_ne : pBar.1 ≠ x'k k := fun heq ↦ by
        have hmem_F : pBar.2 ∈ F (x'k k) := by
          rw [← heq]; exact SetValuedMap.mem_graph_iff.1 hpBar_gph
        have hdist_r : dist (yk k) pBar.2 ≤ rk k := by
          rw [dist_comm]; exact Metric.mem_closedBall.1 hyBar_b
        linarith [hinf_gt k, Metric.infDist_le_dist_of_mem hmem_F (x := yk k)]
      rw [subdiff_fst_norm_sub_of_ne hxBar_ne, mem_singleton_iff] at hw₁
      rw [mul_div_cancel_right₀ ℓ⁻¹ hrk_k.ne'] at hw₂_fst hw₂_snd; rw [mul_one] at hw₂_snd
      have hw₁_fst : w₁.fst = ‖pBar.1 - x'k k‖⁻¹ • (pBar.1 - x'k k) := by rw [hw₁]; rfl
      have hw₁_snd : w₁.snd = 0 := by rw [hw₁]; rfl
      let u : H₁ := ℓ • (-(w₁.fst + w₂.fst)); let v : H₂ := ℓ • (w₁.snd + w₂.snd)
      have he_norm : ‖ℓ • (‖pBar.1 - x'k k‖⁻¹ • (pBar.1 - x'k k))‖ = ℓ :=
        norm_smul_inv_norm_smul (sub_ne_zero.2 hxBar_ne) hℓ.le
      have hw₂_mul : ‖ℓ • w₂.fst‖ ≤ Real.sqrt (rk k) := by
        rw [norm_smul, Real.norm_of_nonneg hℓ.le]
        exact (mul_le_mul_of_nonneg_left hw₂_fst hℓ.le).trans_eq
          (by rw [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul])
      have hu_eq : u = -(ℓ • (‖pBar.1 - x'k k‖⁻¹ • (pBar.1 - x'k k))) - ℓ • w₂.fst := by
        dsimp [u]; rw [hw₁_fst, smul_neg, smul_add]; abel
      refine ⟨pBar.1, pBar.2, u, v, by simpa using hdist,
        VariationalAnalysis.smul_mem_innerLimitingCoderivative hℓ.le hcod, ?_, ?_, ?_⟩
      · have htri := norm_sub_norm_le (-(ℓ • (‖pBar.1 - x'k k‖⁻¹ • (pBar.1 - x'k k)))) (ℓ • w₂.fst)
        rw [← hu_eq, norm_neg, he_norm] at htri; linarith
      · rw [hu_eq, sub_eq_add_neg]
        exact (norm_add_le _ _).trans (by rw [norm_neg, norm_neg, he_norm]; linarith)
      · dsimp [v]; rw [hw₁_snd, zero_add, norm_smul, Real.norm_of_nonneg hℓ.le]
        exact (mul_le_mul_of_nonneg_left hw₂_snd hℓ.le).trans_eq (mul_inv_cancel₀ hℓ.ne')
    choose xBar yBar_pt uk vk hdist_le hcod_mem huk_lb huk_ub hvk_ub using hstep
    have hrk_lim : Tendsto rk atTop (𝓝 0) := squeeze_zero (fun k ↦ (hrk_pos k).le)
      (fun k ↦ (hrk_ub k).le) (by simpa using tendsto_inv_nat_add_one.const_mul (2 : ℝ))
    have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (rk k)) atTop (𝓝 0) := by simpa using hrk_lim.sqrt
    have hsqrt_le2 : ∀ k : ℕ, Real.sqrt (rk k) ≤ 2 := fun k ↦ by
      have hr2 : rk k ≤ 2 := (hrk_ub k).le.trans (by
        have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith)
      exact (Real.sqrt_le_sqrt hr2).trans (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    have hxBar_inf : Tendsto (fun k ↦ ‖xBar k‖) atTop atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_)
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
      have h1 : ‖xBar k - xk k‖ ≤ Real.sqrt (rk k) := by
        have hpos : 0 ≤ ‖yBar_pt k - yk k‖ := norm_nonneg _
        have hmul : Real.sqrt (rk k) * ‖xBar k - xk k‖ ≤ Real.sqrt (rk k) * Real.sqrt (rk k) := by
          rw [Real.mul_self_sqrt (hrk_pos k).le]; linarith [hdist_le k]
        exact le_of_mul_le_mul_left hmul (Real.sqrt_pos.2 (hrk_pos k))
      have htri := norm_sub_norm_le (xk k) (xBar k)
      rw [norm_sub_rev (xk k) (xBar k)] at htri; linarith [hxk_norm k, hsqrt_le2 k]
    have hyBar_lim : Tendsto yBar_pt atTop (𝓝 yBar) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
        (by simpa using hrk_lim.add tendsto_inv_nat_add_one))
      have h1 : dist (yBar_pt k) (yk k) ≤ rk k := by
        rw [dist_eq_norm]; linarith [hdist_le k, show 0 ≤ Real.sqrt (rk k) * ‖xBar k - xk k‖ by
          positivity]
      exact (dist_triangle (yBar_pt k) (yk k) yBar).trans (add_le_add h1 (hyk_yBar k).le)
    obtain ⟨φ, u, v, hφ, hu_cod, hu_lim, hv_lim⟩ := exists_cluster_coderivativeAtInf
      hcod_mem hxBar_inf hyBar_lim (C₁ := ℓ + 2) (C₂ := 1)
      (fun k ↦ (huk_ub k).trans (by linarith [hsqrt_le2 k])) hvk_ub
    have hu_norm : ‖u‖ = ℓ := le_antisymm
      (le_of_tendsto_of_tendsto' ((continuous_norm.tendsto u).comp hu_lim)
        (by simpa using tendsto_const_nhds.add (hsqrt_lim.comp hφ.tendsto_atTop))
        fun i ↦ huk_ub (φ i))
      (le_of_tendsto_of_tendsto'
        (by simpa using tendsto_const_nhds.sub (hsqrt_lim.comp hφ.tendsto_atTop))
        ((continuous_norm.tendsto u).comp hu_lim) fun i ↦ huk_lb (φ i))
    have hv_norm : ‖v‖ ≤ 1 :=
      le_of_tendsto ((continuous_norm.tendsto v).comp hv_lim) (.of_forall fun i ↦ hvk_ub (φ i))
    linarith [hcod_bd u v hu_cod, mul_le_of_le_one_right hℓ_star.le hv_norm]
  rcases isLipschitzLikeAtInfWith_iff.1 hAubin with ⟨R₁, V₁, hR₁, _, hV₁, hsub₁⟩
  rcases h3 with ⟨R₂, ℓ₂, V₂, _, hℓ₂, hV₂, hcond₂⟩
  let R : ℝ := max R₁ R₂; let V : Set H₂ := interior (V₁ ∩ V₂)
  have hV_open : IsOpen V := isOpen_interior
  have hyV : yBar ∈ V := mem_interior_iff_mem_nhds.2 (inter_mem hV₁ hV₂)
  have hopen_dom : IsOpen (SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖}) := by
    rw [isOpen_iff_mem_nhds]; rintro a ⟨ha_img, haR⟩
    obtain ⟨b, hbV, ha_inv⟩ := SetValuedMap.mem_image_iff.1 ha_img
    have hbF : b ∈ F a := SetValuedMap.mem_inv_iff.1 ha_inv
    obtain ⟨hne, W, hW, hLip⟩ :=
      hcond₂ a b hbF (lt_of_le_of_lt (le_max_right _ _) haR) (interior_subset hbV).2
    obtain ⟨ε, hε, hball_V⟩ := Metric.mem_nhds_iff.1 (hV_open.mem_nhds hbV)
    obtain ⟨r₁, hr₁, hball_W⟩ := Metric.mem_nhds_iff.1 hW
    obtain ⟨r₂, hr₂, hball_R⟩ := Metric.mem_nhds_iff.1
      ((isOpen_lt continuous_const continuous_norm).mem_nhds haR)
    obtain ⟨r₃, hr₃, hball_ne⟩ := Metric.mem_nhds_iff.1 hne
    let η : ℝ := min (min r₁ r₂) (min r₃ (ε / (2 * ℓ₂)))
    have hη : 0 < η := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ (by positivity))
    refine mem_of_superset (Metric.ball_mem_nhds a hη) fun x hx ↦ ⟨?_, ?_⟩
    · have hx_ne : (F x).Nonempty := hball_ne (Metric.ball_subset_ball
        ((min_le_right _ _).trans (min_le_left _ _)) hx)
      have hdiff_eq : WithLp.toLp 2 (x, b) - WithLp.toLp 2 (a, b) =
          WithLp.toLp 2 (x - a, (0 : H₂)) :=
        WithLp.ofLp_injective (p := 2) (Prod.ext rfl (sub_self b))
      have hx_W : WithLp.toLp 2 (x, b) ∈ W := hball_W (Metric.mem_ball.2 (by
        rw [dist_eq_norm, hdiff_eq, norm_withLp2_zero_snd, ← dist_eq_norm]
        exact (Metric.mem_ball.1 hx).trans_le ((min_le_left _ _).trans (min_le_left _ _))))
      have hdist_lt : Metric.infDist b (F x) < ε := by
        have h1 := hLip.dist_le_mul (WithLp.toLp 2 (x, b)) hx_W
          (WithLp.toLp 2 (a, b)) (hball_W (Metric.mem_ball_self hr₁))
        have h0 : setDistFun F (a, b) = 0 := by
          rw [setDistFun_apply]; exact Metric.infDist_zero_of_mem hbF
        rw [Real.dist_eq, h0, sub_zero, setDistFun_apply, abs_of_nonneg Metric.infDist_nonneg,
          Real.coe_toNNReal ℓ₂ hℓ₂.le, dist_eq_norm, hdiff_eq, norm_withLp2_zero_snd] at h1
        have hxa : ‖x - a‖ < ε / (2 * ℓ₂) := by
          rw [← dist_eq_norm]
          exact (Metric.mem_ball.1 hx).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hmul : ℓ₂ * ‖x - a‖ < ℓ₂ * (ε / (2 * ℓ₂)) := mul_lt_mul_of_pos_left hxa hℓ₂
        have hhalf : ℓ₂ * (ε / (2 * ℓ₂)) = ε / 2 := by field_simp [hℓ₂.ne']
        linarith
      obtain ⟨y, hy⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed hx_ne
        (isClosed_val_of_isClosed_graph hF x) b
      exact SetValuedMap.mem_image_iff.2 ⟨y, hball_V (Metric.mem_ball.2 (by
        rw [dist_comm, (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hy).2]
        exact hdist_lt)), SetValuedMap.mem_inv_iff.2 hy.1⟩
    · exact hball_R (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx)
  refine ⟨R, ℓ, V, lt_max_of_lt_left hR₁, hℓ, hV_open, hyV, hopen_dom,
    fun x hx x' hx' y ⟨hyF, hyV⟩ ↦ ?_⟩
  have hV_sub₁ : V ⊆ V₁ := interior_subset.trans inter_subset_left
  exact hsub₁ x ⟨SetValuedMap.image_mono hV_sub₁ hx.1, lt_of_le_of_lt (le_max_left R₁ R₂) hx.2⟩
    x' ⟨SetValuedMap.image_mono hV_sub₁ hx'.1, lt_of_le_of_lt (le_max_left R₁ R₂) hx'.2⟩
    ⟨hyF, hV_sub₁ hyV⟩

omit [FiniteDimensional ℝ H₁] in
private lemma thm45_2_imp_3
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F)) {yBar : H₂}
    (h2 : ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ IsOpen V ∧ yBar ∈ V ∧
      IsOpen (SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖}) ∧
      ∀ x ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
      ∀ x' ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
        (F x ∩ V) ⊆ F x' + closedBall 0 (ℓ * ‖x - x'‖)) :
    ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 yBar ∧
      ∀ a : H₁, ∀ b : H₂, (a, b) ∈ SetValuedMap.graph F → R < ‖a‖ → b ∈ V →
        (∀ᶠ x in 𝓝 a, (F x).Nonempty) ∧
          ∃ W ∈ 𝓝 (WithLp.toLp 2 (a, b)),
            LipschitzOnWith (Real.toNNReal ℓ)
              (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) W := by
  rcases h2 with ⟨R, ℓ, V, hR, hℓ, hV_open, hyBarV, hdom_open, hsub⟩
  let ℓ' : ℝ := ℓ + 1; have hℓ' : 0 < ℓ' := by positivity
  refine ⟨R, ℓ', V, hR, hℓ', hV_open.mem_nhds hyBarV, fun a b hab haR hbV ↦ ?_⟩
  have ha_dom : a ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖} :=
    ⟨SetValuedMap.mem_image_iff.2 ⟨b, hbV, SetValuedMap.mem_inv_iff.2 hab⟩, haR⟩
  obtain ⟨ε, hε, hball_V⟩ := Metric.mem_nhds_iff.1 (hV_open.mem_nhds hbV)
  obtain ⟨η₀, hη₀, hball_dom⟩ := Metric.mem_nhds_iff.1 (hdom_open.mem_nhds ha_dom)
  let η : ℝ := min η₀ (ε / (3 * (ℓ + 1))); have hη : 0 < η := lt_min hη₀ (by positivity)
  have hne : ∀ᶠ x in 𝓝 a, (F x).Nonempty := Filter.eventually_of_mem (Metric.ball_mem_nhds a hη)
    fun x hx ↦ by
      obtain ⟨y₀, _, h⟩ := SetValuedMap.mem_image_iff.1
        (hball_dom (Metric.ball_subset_ball (min_le_left _ _) hx)).1
      exact ⟨y₀, SetValuedMap.mem_inv_iff.1 h⟩
  let W : Set (WithLp 2 (H₁ × H₂)) := WithLp.ofLp ⁻¹' (Metric.ball a η ×ˢ Metric.ball b (ε / 3))
  have hW_nhds : W ∈ 𝓝 (WithLp.toLp 2 (a, b)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).continuous.continuousAt.preimage_mem_nhds
      (mem_nhds_prod_iff.2 ⟨Metric.ball a η, Metric.ball_mem_nhds a hη,
        Metric.ball b (ε / 3), Metric.ball_mem_nhds b (by positivity), Subset.rfl⟩)
  refine ⟨hne, W, hW_nhds, ?_⟩
  have hone : ∀ p₁ ∈ W, ∀ p₂ ∈ W,
      setDistFun F (WithLp.ofLp p₂) - setDistFun F (WithLp.ofLp p₁) ≤ ℓ' * ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂
    have hx₁_dom := hball_dom (Metric.ball_subset_ball (min_le_left _ _) hp₁.1)
    have hx₂_dom := hball_dom (Metric.ball_subset_ball (min_le_left _ _) hp₂.1)
    have hp₁_b : dist p₁.snd b < ε / 3 := Metric.mem_ball.1 hp₁.2
    rcases Set.mem_add.1 (hsub a ha_dom p₁.fst hx₁_dom ⟨hab, hbV⟩) with
      ⟨b₁, hb₁_F, w₀, hw₀_ball, hsum₀⟩
    have hbb₁ : dist b b₁ < ε / 3 := by
      rw [dist_eq_norm, sub_eq_of_eq_add' hsum₀.symm]
      have h1 : ‖w₀‖ ≤ ℓ * ‖a - p₁.fst‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hw₀_ball
      have h2 : ‖a - p₁.fst‖ < ε / (3 * (ℓ + 1)) := by
        rw [← dist_eq_norm, dist_comm]
        exact (Metric.mem_ball.1 hp₁.1).trans_le (min_le_right _ _)
      have h3 : ℓ * (ε / (3 * (ℓ + 1))) < ε / 3 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      nlinarith
    have hinf_y₁ : Metric.infDist p₁.snd (F p₁.fst) < 2 * ε / 3 := by
      linarith [Metric.infDist_le_dist_of_mem hb₁_F (x := p₁.snd), dist_triangle p₁.snd b b₁]
    obtain ⟨z₁, hz₁⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed ⟨b₁, hb₁_F⟩
      (isClosed_val_of_isClosed_graph hF p₁.fst) p₁.snd
    have hz₁_dist : dist p₁.snd z₁ < 2 * ε / 3 := by
      rwa [(VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hz₁).2]
    have hz₁_V : z₁ ∈ V := hball_V (Metric.mem_ball.2 (by
      have htri := dist_triangle z₁ p₁.snd b; rw [dist_comm z₁ p₁.snd] at htri; linarith))
    rcases Set.mem_add.1 (hsub p₁.fst hx₁_dom p₂.fst hx₂_dom ⟨hz₁.1, hz₁_V⟩) with
      ⟨z₂, hz₂_F, w₁, hw₁_ball, hsum₁⟩
    have hzz : ‖z₁ - z₂‖ ≤ ℓ * ‖p₁.fst - p₂.fst‖ := by
      rw [sub_eq_of_eq_add' hsum₁.symm]
      simpa [Metric.mem_closedBall, dist_zero_right] using hw₁_ball
    have htri : dist p₂.snd z₂ ≤ dist p₂.snd p₁.snd + dist p₁.snd z₁ + dist z₁ z₂ := by
      linarith [dist_triangle p₂.snd p₁.snd z₂, dist_triangle p₁.snd z₁ z₂]
    rw [dist_eq_norm p₂.snd p₁.snd, norm_sub_rev p₂.snd p₁.snd, dist_eq_norm z₁ z₂,
      (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hz₁).2] at htri
    change setDistFun F (p₂.fst, p₂.snd) - setDistFun F (p₁.fst, p₁.snd) ≤ ℓ' * ‖p₁ - p₂‖
    rw [setDistFun_apply, setDistFun_apply]
    have hfst : ‖p₁.fst - p₂.fst‖ ≤ ‖p₁ - p₂‖ := withLp2_norm_fst_le (p₁ - p₂)
    have hsnd : ‖p₁.snd - p₂.snd‖ ≤ ‖p₁ - p₂‖ := withLp2_norm_snd_le (p₁ - p₂)
    have hmul : ℓ * ‖p₁.fst - p₂.fst‖ ≤ ℓ * ‖p₁ - p₂‖ := mul_le_mul_of_nonneg_left hfst hℓ.le
    dsimp [ℓ']; linarith [Metric.infDist_le_dist_of_mem hz₂_F (x := p₂.snd)]
  refine lipschitzOnWith_iff_dist_le_mul.2 fun p₁ hp₁ p₂ hp₂ ↦ ?_
  rw [Real.coe_toNNReal ℓ' hℓ'.le, Real.dist_eq, dist_eq_norm]
  exact abs_sub_le_iff.2 ⟨by have h := hone p₂ hp₂ p₁ hp₁; rwa [norm_sub_rev p₂ p₁] at h,
    hone p₁ hp₁ p₂ hp₂⟩

end Theorem45Inner

/-- Uniform bound on `distSubdiffLim F yBar` (`ℱ`) under condition `(iii)` of Theorem 4.5. -/
theorem norm_le_of_mem_distSubdiffLim
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → Set H₂} {yBar : H₂} {R ℓ : ℝ} {V : Set H₂}
    (hℓ : 0 ≤ ℓ) (hV : V ∈ 𝓝 yBar)
    (hcond : ∀ a : H₁, ∀ b : H₂, (a, b) ∈ SetValuedMap.graph F → R < ‖a‖ → b ∈ V →
      (∀ᶠ x in 𝓝 a, (F x).Nonempty) ∧
        ∃ W ∈ 𝓝 (WithLp.toLp 2 (a, b)),
          LipschitzOnWith (Real.toNNReal ℓ)
            (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) W) :
    ∀ w ∈ distSubdiffLim F yBar, ‖w‖ ≤ ℓ := by
  intro w hw
  rcases mem_distSubdiffLim_iff.1 hw with ⟨xk, yk, wk, hpk_gph, hwk_sub, hx_inf, hy_lim, hw_lim⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hx_inf.eventually (eventually_gt_atTop R)).and (hy_lim.eventually hV))
  refine le_of_tendsto ((continuous_norm.tendsto w).comp (hw_lim.comp (tendsto_add_atTop_nat N)))
    (.of_forall fun m ↦ ?_)
  have hk := hN (m + N) (Nat.le_add_left N m)
  obtain ⟨hne, W, hW, hLip⟩ := hcond (xk (m + N)) (yk (m + N)) (hpk_gph (m + N)) hk.1 hk.2
  exact norm_subdiff_le_of_distFun_lip_on_nhds hℓ hne hW hLip (hwk_sub (m + N))

/-- **Theorem 4.5 (`main.tex:1002-1132`, Mordukhovich's criterion at infinity)**:
For a closed-graph set-valued mapping `F : H₁ → Set H₂` between finite-dimensional real inner
product spaces and `yBar ∈ J(F)`, the following are equivalent:
(i) `D*F(∞, yBar)(0) = {0}`;
(ii) `F` is Lipschitz-like around `(∞, yBar)` with open localized inverse image `F⁻¹(V) \ B_R`;
(iii) `F` has locally nonempty values and `setDistFun F` is locally Lipschitz around each point of
`gph F ∩ ((H₁ \ B_R) ×ˢ V)`;
(iv) `distHorizonSubdiffLim F yBar = {0}` (`ℱ^∞ = {0}`). -/
theorem mordukhovich_criterion_atInf_tfae
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F))
    {yBar : H₂} (hy : yBar ∈ jelonekSet F) :
    List.TFAE
      [coderivativeAtInf F yBar 0 = {0},
       ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ IsOpen V ∧ yBar ∈ V ∧
         IsOpen (SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖}) ∧
         ∀ x ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
         ∀ x' ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
           (F x ∩ V) ⊆ F x' + closedBall 0 (ℓ * ‖x - x'‖),
       ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 yBar ∧
         ∀ a : H₁, ∀ b : H₂, (a, b) ∈ SetValuedMap.graph F → R < ‖a‖ → b ∈ V →
           (∀ᶠ x in 𝓝 a, (F x).Nonempty) ∧
             ∃ W ∈ 𝓝 (WithLp.toLp 2 (a, b)),
               LipschitzOnWith (Real.toNNReal ℓ)
                 (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) W,
       distHorizonSubdiffLim F yBar = {0}] := by
  tfae_have 1 → 3 := thm45_1_imp_3 hF
  tfae_have 3 → 1 := thm45_3_imp_1 hF hy
  tfae_have 3 → 4 := thm45_3_imp_4 hy
  tfae_have 4 → 3 := thm45_4_imp_3 hF
  tfae_have 1 → 2 := fun h1 ↦ thm45_1_and_3_imp_2 hF h1 (thm45_1_imp_3 hF h1)
  tfae_have 2 → 3 := thm45_2_imp_3 hF
  tfae_finish

/-- **Theorem 4.5 (`main.tex:1002-1132`, full statement)**: Combines the
4-way equivalence `mordukhovich_criterion_atInf_tfae` of `(i)–(iv)` with the uniform bound
`‖w‖ ≤ ℓ` for every `w ∈ distSubdiffLim F yBar` (`ℱ`) whenever `(R, ℓ, V)` witnesses `(iii)`. -/
theorem mordukhovich_criterion_atInf
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F))
    {yBar : H₂} (hy : yBar ∈ jelonekSet F) :
    List.TFAE
      [coderivativeAtInf F yBar 0 = {0},
       ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ IsOpen V ∧ yBar ∈ V ∧
         IsOpen (SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖}) ∧
         ∀ x ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
         ∀ x' ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
           (F x ∩ V) ⊆ F x' + closedBall 0 (ℓ * ‖x - x'‖),
       ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 yBar ∧
         ∀ a : H₁, ∀ b : H₂, (a, b) ∈ SetValuedMap.graph F → R < ‖a‖ → b ∈ V →
           (∀ᶠ x in 𝓝 a, (F x).Nonempty) ∧
             ∃ W ∈ 𝓝 (WithLp.toLp 2 (a, b)),
               LipschitzOnWith (Real.toNNReal ℓ)
                 (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) W,
       distHorizonSubdiffLim F yBar = {0}] ∧
      (∀ {R ℓ : ℝ} {V : Set H₂}, 0 ≤ ℓ → V ∈ 𝓝 yBar →
        (∀ a : H₁, ∀ b : H₂, (a, b) ∈ SetValuedMap.graph F → R < ‖a‖ → b ∈ V →
          (∀ᶠ x in 𝓝 a, (F x).Nonempty) ∧
            ∃ W ∈ 𝓝 (WithLp.toLp 2 (a, b)),
              LipschitzOnWith (Real.toNNReal ℓ)
                (fun p : WithLp 2 (H₁ × H₂) ↦ setDistFun F (WithLp.ofLp p)) W) →
        ∀ w ∈ distSubdiffLim F yBar, ‖w‖ ≤ ℓ) :=
  ⟨mordukhovich_criterion_atInf_tfae hF hy,
    fun hℓ hV hcond ↦ norm_le_of_mem_distSubdiffLim hℓ hV hcond⟩

end Theorem45

end Papers.arxiv_2311_18370
