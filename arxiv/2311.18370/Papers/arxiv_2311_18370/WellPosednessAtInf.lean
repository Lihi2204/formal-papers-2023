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

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Well-Posedness at Infinity: Coderivative Nonsingularity and Aubin Property

Well-posedness characterizations from Section 4 of Kim, Pham, Tung, and Tuyen
(`arXiv:2311.18370`), verified under standard Lean axioms:
- Equivalent characterizations of coderivative nonsingularity at infinity
  (`coderivative_nonsingular_tfae`: linear openness, metric regularity, and inverse
  Lipschitz-like behavior at infinity).
- Distance-function Lipschitz characterization of the Lipschitz-like (Aubin) property at
  infinity (`isLipschitzLikeAtInf_iff_setDistFun_lipschitz`).

## Main declarations

- `Papers.arxiv_2311_18370.coderivative_nonsingular_tfae`
- `Papers.arxiv_2311_18370.isLipschitzLikeAtInf_iff_setDistFun_lipschitz`

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.18370`):
- Section 4 (`\label{Section4}`, lines 784–976):
  - Theorem 4.1 (`\label{DL41}`, lines 790–905): `coderivative_nonsingular_tfae`.
  - Proposition 4.3 (`\label{Prop43}`, lines 921–976):
    `isLipschitzLikeAtInf_iff_setDistFun_lipschitz`.

## Formalization Notes

In the proof of Proposition 4.3 (`main.tex` lines 938–963), `(i) ⇒ (ii)` asserts the same
Lipschitz modulus `ℓ` for `d_F`, which fails when `ℓ < 1` because `d_F(x, ·)` only has
`y`-modulus `1` (see `README.md#formalization-notes` Item 6);
`isLipschitzLikeAtInf_iff_setDistFun_lipschitz`
uses `max ℓ 1`.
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


private lemma isClosed_inv_of_isClosed_graph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {F : X → Set Y} (hF : IsClosed (SetValuedMap.graph F)) (y : Y) :
    IsClosed (SetValuedMap.inv F y) := hF.preimage (continuous_id.prodMk continuous_const)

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


private lemma subdiff_snd_norm_sub_of_ne {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {z : H₂} {pBar : WithLp 2 (H₁ × H₂)} (hp : pBar.snd ≠ z) :
    VariationalAnalysis.innerLimitingSubdiff
      (fun p : WithLp 2 (H₁ × H₂) ↦ (‖p.snd - z‖ : EReal)) pBar =
      {WithLp.toLp 2 ((0 : H₁), ‖pBar.snd - z‖⁻¹ • (pBar.snd - z))} :=
  subdiff_norm_clm_sub_of_ne ((ContinuousLinearMap.snd ℝ H₁ H₂).comp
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


/-! ### 1. Theorem 4.1: Coderivative Nonsingularity and Well-Posedness at Infinity -/

section Theorem41

private lemma isMetricallyRegularAtInf_of_isLinearlyOpenAtInf
    {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [NormedAddCommGroup H₂] [ProperSpace H₂]
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F)) {yBar : H₂}
    (hopen : IsLinearlyOpenAtInf F yBar) : IsMetricallyRegularAtInf F yBar := by
  rcases isLinearlyOpenAtInf_iff.1 hopen with ⟨R, μ, ε, V, hR, hμ, hε, hV, hsub⟩
  refine isMetricallyRegularAtInf_iff.2 ⟨R, μ⁻¹, μ * (ε / 2), V, hR, inv_pos.2 hμ,
    by positivity, hV, fun x hxR y hyV hFx hinf ↦ ?_⟩
  let r : ℝ := μ⁻¹ * Metric.infDist y (F x)
  have hr_nn : 0 ≤ r := mul_nonneg (inv_nonneg.2 hμ.le) Metric.infDist_nonneg
  have hr_lt : r < ε := by
    have h1 : μ⁻¹ * Metric.infDist y (F x) < μ⁻¹ * (μ * (ε / 2)) :=
      mul_lt_mul_of_pos_left hinf (inv_pos.2 hμ)
    rw [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul] at h1; linarith
  obtain ⟨y', hy'⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed hFx
    (isClosed_val_of_isClosed_graph hF x) y
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · have hinf0 : Metric.infDist y (F x) = 0 :=
      (mul_eq_zero.1 hr0.symm).resolve_left (inv_pos.2 hμ).ne'
    have hy_eq : y = y' := dist_eq_zero.1 (by
      rw [(VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hy').2, hinf0])
    have hx_inv : x ∈ SetValuedMap.inv F y := SetValuedMap.mem_inv_iff.2 (hy_eq ▸ hy'.1)
    exact ⟨⟨x, hx_inv⟩, by rw [Metric.infDist_zero_of_mem hx_inv, hinf0, mul_zero]⟩
  · have hy_dist : ‖y - y'‖ = μ * r := by
      rw [← dist_eq_norm, (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hy').2]
      dsimp [r]; rw [← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]
    obtain ⟨x', hx'_ball, hx'_mem⟩ := SetValuedMap.mem_image_iff.1 (hsub x hxR r ⟨hr_pos, hr_lt⟩
      ⟨Set.mem_add.2 ⟨y', hy'.1, y - y',
        by simp [Metric.mem_closedBall, dist_zero_right, hy_dist], add_sub_cancel _ _⟩, hyV⟩)
    have hx'_inv : x' ∈ SetValuedMap.inv F y := SetValuedMap.mem_inv_iff.2 hx'_mem
    refine ⟨⟨x', hx'_inv⟩, (Metric.infDist_le_dist_of_mem hx'_inv).trans ?_⟩
    rw [dist_comm]; simpa [Metric.mem_closedBall, r] using hx'_ball

private lemma isInverseLipschitzLikeAtInf_of_isMetricallyRegularAtInf
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [ProperSpace H₁] [SeminormedAddCommGroup H₂]
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F)) {yBar : H₂}
    (hreg : IsMetricallyRegularAtInf F yBar) : IsInverseLipschitzLikeAtInf F yBar := by
  rcases isMetricallyRegularAtInf_iff.1 hreg with ⟨R, ℓ, γ, V, hR, hℓ, hγ, hV, hreg_ineq⟩
  obtain ⟨ε₀, hε₀, hball_V⟩ := Metric.mem_nhds_iff.1 hV
  let ε : ℝ := min ε₀ (γ / 2); have hε : 0 < ε := lt_min hε₀ (half_pos hγ)
  refine isInverseLipschitzLikeAtInf_iff.2
    ⟨R, ℓ, Metric.ball yBar (ε / 2), hR, hℓ, Metric.ball_mem_nhds yBar (half_pos hε),
      fun y' hy' y hy x ⟨hx_inv, hxR⟩ ↦ ?_⟩
  have hyV : y ∈ V := hball_V (Metric.ball_subset_ball
    ((half_lt_self hε).le.trans (min_le_left _ _)) hy)
  have hy'_dist : dist y y' < γ := by
    have htri := dist_triangle y yBar y'
    have h1 : dist y yBar < ε / 2 := Metric.mem_ball.1 hy
    have h2 : dist yBar y' < ε / 2 := by rw [dist_comm]; exact Metric.mem_ball.1 hy'
    have h3 : ε ≤ γ / 2 := min_le_right _ _; linarith
  have hinf_y : Metric.infDist y (F x) ≤ ‖y' - y‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_dist_of_mem (SetValuedMap.mem_inv_iff.1 hx_inv)
  obtain ⟨hinv_ne, hinf_le⟩ := hreg_ineq x hxR y hyV ⟨y', SetValuedMap.mem_inv_iff.1 hx_inv⟩
    (lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (SetValuedMap.mem_inv_iff.1 hx_inv)) hy'_dist)
  obtain ⟨z, hz⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed hinv_ne
    (isClosed_inv_of_isClosed_graph hF y) x
  have hxz : ‖x - z‖ ≤ ℓ * ‖y' - y‖ := by
    rw [← dist_eq_norm, (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hz).2]
    exact hinf_le.trans (mul_le_mul_of_nonneg_left hinf_y hℓ.le)
  exact Set.mem_add.2 ⟨z, hz.1, x - z,
    by simpa [Metric.mem_closedBall, dist_zero_right] using hxz, add_sub_cancel _ _⟩

section Theorem41Inner

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

omit [FiniteDimensional ℝ H₁] in
private lemma exists_pos_norm_le_coderivativeAtInf_of_ker_eq_zero
    {F : H₁ → Set H₂} {yBar : H₂} (hker : kerCoderivativeAtInf F yBar = {0}) :
    ∃ μ > (0 : ℝ), ∀ v : H₂, ‖v‖ = 1 → ∀ u ∈ coderivativeAtInf F yBar v, μ ≤ ‖u‖ := by
  by_contra hnot; push Not at hnot
  choose vk hvk_norm uk huk_mem huk_lt using fun k : ℕ ↦ hnot (((k : ℝ) + 1)⁻¹) (by positivity)
  obtain ⟨v, hv_sph, φ, hφ, hv_lim⟩ := (isCompact_sphere (0 : H₂) 1).isSeqCompact
    fun k ↦ by rw [Metric.mem_sphere, dist_zero_right]; exact hvk_norm k
  have hu_lim : Tendsto (fun j ↦ uk (φ j)) atTop (𝓝 (0 : H₁)) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (huk_lt (φ j)).le) (tendsto_inv_nat_add_one.comp hφ.tendsto_atTop))
  have hv_ker : v ∈ kerCoderivativeAtInf F yBar := mem_kerCoderivativeAtInf_iff.2
    (mem_coderivativeAtInf_iff.2 ((isClosed_normalConeAtInf _ _).mem_of_tendsto
      (hu_lim.prodMk_nhds hv_lim.neg)
      (.of_forall fun j ↦ mem_coderivativeAtInf_iff.1 (huk_mem (φ j)))))
  rw [hker, mem_singleton_iff] at hv_ker
  rw [Metric.mem_sphere, dist_zero_right, hv_ker, norm_zero] at hv_sph
  exact zero_ne_one hv_sph

private lemma isLinearlyOpenAtInf_of_ker_eq_zero
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F)) {yBar : H₂}
    (hker : kerCoderivativeAtInf F yBar = {0}) : IsLinearlyOpenAtInf F yBar := by
  obtain ⟨μ_star, hμ_star, hμ_lb⟩ := exists_pos_norm_le_coderivativeAtInf_of_ker_eq_zero hker
  let μ : ℝ := μ_star / 2; have hμ : 0 < μ := half_pos hμ_star
  by_contra hnot
  rw [isLinearlyOpenAtInf_iff] at hnot; push Not at hnot; simp only [Set.not_subset] at hnot
  have hfail : ∀ k : ℕ, ∃ x : H₁, ∃ r : ℝ, ∃ y z : H₂,
      (k : ℝ) + 1 < ‖x‖ ∧ r ∈ Ioo (0 : ℝ) (((k : ℝ) + 1)⁻¹) ∧
      y ∈ F x ∧ ‖z - y‖ ≤ μ * r ∧ dist z yBar < ((k : ℝ) + 1)⁻¹ ∧
      z ∉ SetValuedMap.image F (closedBall x r) := fun k ↦ by
    obtain ⟨x, hxR, r, hr, z, hz, hz_not⟩ :=
      hnot ((k : ℝ) + 1) μ (((k : ℝ) + 1)⁻¹) (Metric.ball yBar (((k : ℝ) + 1)⁻¹))
        (by positivity) hμ (by positivity) (Metric.ball_mem_nhds yBar (by positivity))
    rcases Set.mem_add.1 hz.1 with ⟨y, hy, w, hw, hyw⟩
    refine ⟨x, r, y, z, hxR, hr, hy, ?_, Metric.mem_ball.1 hz.2, hz_not⟩
    rw [← hyw, add_sub_cancel_left]; simpa [Metric.mem_closedBall, dist_zero_right] using hw
  choose xk rk yk zk hxk_norm hrk hyk hzk_yk hzk_yBar hzk_not using hfail
  have hstep : ∀ k : ℕ, ∃ (xBar : H₁) (yBar_pt : H₂) (u : H₁) (v : H₂),
      ‖xBar - xk k‖ + Real.sqrt (rk k) * ‖yBar_pt - yk k‖ ≤ rk k ∧
      u ∈ VariationalAnalysis.innerLimitingCoderivative F xBar yBar_pt v ∧
      ‖u‖ ≤ μ ∧ 1 - μ * Real.sqrt (rk k) ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + μ * Real.sqrt (rk k) := fun k ↦ by
    have hrk_pos : 0 < rk k := (hrk k).1
    let sndL := ((ContinuousLinearMap.snd ℝ H₁ H₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap)
    obtain ⟨pBar, w₁, w₂, hpBar_gph, hdist, hw₁, hw₂_fst, hw₂_snd, hcod⟩ :=
      ekeland_graph_coderivative_step hF (hyk k) (g₁ := fun p ↦ ‖p.snd - zk k‖)
        (sndL.continuous.sub continuous_const).norm (fun _ ↦ norm_nonneg _)
        (fun a b ↦ (abs_norm_sub_norm_le _ _).trans (by
          simpa [sub_sub_sub_cancel_right] using withLp2_norm_snd_le (a - b)))
        one_pos (Real.sqrt_pos.2 hrk_pos) (mul_pos hμ hrk_pos) hrk_pos
        (by simpa [norm_sub_rev] using hzk_yk k)
    have hxBar_ball : pBar.1 ∈ Metric.closedBall (xk k) (rk k) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [show 0 ≤ Real.sqrt (rk k) * ‖pBar.2 - yk k‖ by positivity]
    have hyBar_ne : pBar.2 ≠ zk k := fun heq ↦
      hzk_not k (SetValuedMap.mem_image_iff.2 ⟨pBar.1, hxBar_ball, heq ▸ hpBar_gph⟩)
    rw [subdiff_snd_norm_sub_of_ne hyBar_ne, mem_singleton_iff] at hw₁
    rw [mul_div_cancel_right₀ μ hrk_pos.ne'] at hw₂_fst hw₂_snd; rw [mul_one] at hw₂_fst
    have hw₁_fst : w₁.fst = 0 := by rw [hw₁]; rfl
    have hw₁_snd : w₁.snd = ‖pBar.2 - zk k‖⁻¹ • (pBar.2 - zk k) := by rw [hw₁]; rfl
    have he_norm : ‖‖pBar.2 - zk k‖⁻¹ • (pBar.2 - zk k)‖ = 1 := by
      simpa using norm_smul_inv_norm_smul (sub_ne_zero.2 hyBar_ne) zero_le_one
    refine ⟨pBar.1, pBar.2, -(w₁.fst + w₂.fst), w₁.snd + w₂.snd,
      by simpa using hdist, hcod, ?_, ?_, ?_⟩
    · rw [hw₁_fst, zero_add, norm_neg]; exact hw₂_fst
    · rw [hw₁_snd]
      have htri := norm_sub_norm_le (‖pBar.2 - zk k‖⁻¹ • (pBar.2 - zk k)) (-w₂.snd)
      rw [sub_neg_eq_add, norm_neg, he_norm] at htri; linarith
    · rw [hw₁_snd]; exact (norm_add_le _ _).trans (by rw [he_norm]; linarith)
  choose xBar yBar_pt uk vk hdist_le hcod_mem huk_le hvk_lb hvk_ub using hstep
  have hrk_lim : Tendsto rk atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hrk k).1.le) (fun k ↦ (hrk k).2.le) tendsto_inv_nat_add_one
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (rk k)) atTop (𝓝 0) := by simpa using hrk_lim.sqrt
  have hsqrt_le_one : ∀ k : ℕ, Real.sqrt (rk k) ≤ 1 := fun k ↦
    Real.sqrt_le_one.2 ((hrk k).2.le.trans (inv_le_one_of_one_le₀ (by linarith)))
  have hxBar_inf : Tendsto (fun k ↦ ‖xBar k‖) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
    have hr1 : rk k ≤ 1 := (hrk k).2.le.trans (inv_le_one_of_one_le₀ (by linarith))
    have hdiff : ‖xBar k - xk k‖ ≤ rk k := by
      linarith [hdist_le k, show 0 ≤ Real.sqrt (rk k) * ‖yBar_pt k - yk k‖ by positivity]
    have htri := norm_sub_norm_le (xk k) (xBar k)
    rw [norm_sub_rev (xk k) (xBar k)] at htri; linarith [hxk_norm k]
  have hyBar_lim : Tendsto yBar_pt atTop (𝓝 yBar) := by
    have hlim0 : Tendsto (fun k ↦ Real.sqrt (rk k) + (μ * rk k + ((k : ℝ) + 1)⁻¹))
        atTop (𝓝 0) := by
      simpa using hsqrt_lim.add ((hrk_lim.const_mul μ).add tendsto_inv_nat_add_one)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hlim0)
    have h1 : ‖yBar_pt k - yk k‖ ≤ Real.sqrt (rk k) := by
      have hpos : 0 ≤ ‖xBar k - xk k‖ := norm_nonneg _
      have hmul : Real.sqrt (rk k) * ‖yBar_pt k - yk k‖ ≤ Real.sqrt (rk k) * Real.sqrt (rk k) := by
        rw [Real.mul_self_sqrt (hrk k).1.le]; linarith [hdist_le k]
      exact le_of_mul_le_mul_left hmul (Real.sqrt_pos.2 (hrk k).1)
    have h2 : ‖yk k - zk k‖ ≤ μ * rk k := by rw [norm_sub_rev]; exact hzk_yk k
    have h3 : ‖zk k - yBar‖ ≤ ((k : ℝ) + 1)⁻¹ := by rw [← dist_eq_norm]; exact (hzk_yBar k).le
    have htri1 := norm_add_le (yBar_pt k - yk k) (yk k - yBar)
    have htri2 := norm_add_le (yk k - zk k) (zk k - yBar)
    rw [sub_add_sub_cancel] at htri1 htri2
    exact htri1.trans (add_le_add h1 (htri2.trans (add_le_add h2 h3)))
  obtain ⟨φ, u, v, hφ, hu_cod, hu_lim, hv_lim⟩ := exists_cluster_coderivativeAtInf
    hcod_mem hxBar_inf hyBar_lim (C₁ := μ) (C₂ := 1 + μ) huk_le
    fun k ↦ (hvk_ub k).trans (by nlinarith [hsqrt_le_one k])
  have hv_norm1 : ‖v‖ = 1 := by
    have hnorm_lim := (continuous_norm.tendsto v).comp hv_lim
    have hlb : 1 ≤ ‖v‖ := le_of_tendsto_of_tendsto'
      (by simpa using tendsto_const_nhds.sub ((hsqrt_lim.comp hφ.tendsto_atTop).const_mul μ))
      hnorm_lim fun i ↦ hvk_lb (φ i)
    have hub : ‖v‖ ≤ 1 := le_of_tendsto_of_tendsto' hnorm_lim
      (by simpa using tendsto_const_nhds.add ((hsqrt_lim.comp hφ.tendsto_atTop).const_mul μ))
      fun i ↦ hvk_ub (φ i)
    exact le_antisymm hub hlb
  have hu_norm : ‖u‖ ≤ μ :=
    le_of_tendsto ((continuous_norm.tendsto u).comp hu_lim) (.of_forall fun i ↦ huk_le (φ i))
  have hcontra := hμ_lb v hv_norm1 u hu_cod
  dsimp [μ] at hu_norm; linarith

omit [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂] in
private lemma ker_eq_zero_of_isInverseLipschitzLikeAtInf
    {F : H₁ → Set H₂} {yBar : H₂} (hy : yBar ∈ jelonekSet F)
    (hinv : IsInverseLipschitzLikeAtInf F yBar) : kerCoderivativeAtInf F yBar = {0} := by
  rcases isInverseLipschitzLikeAtInf_iff.1 hinv with ⟨R, ℓ, V, _, hℓ, hV, hsub⟩
  obtain ⟨ε, hε, hball_V⟩ := Metric.mem_nhds_iff.1 hV
  ext v; simp only [mem_kerCoderivativeAtInf_iff, mem_singleton_iff]
  constructor
  · intro hv
    rcases mem_normalConeAtInf_iff.1 (mem_coderivativeAtInf_iff.1 hv) with
      ⟨xk, yk, uk, wk, hmem, hx, hyk, huk, hwk⟩
    let vk : ℕ → H₂ := fun k ↦ -wk k
    have hvk_lim : Tendsto vk atTop (𝓝 v) := by simpa [vk] using hwk.neg
    by_cases hfreq : ∃ᶠ k in atTop, vk k = 0
    · by_contra hv0
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hvk_lim.eventually (Metric.ball_mem_nhds v (half_pos (norm_pos_iff.2 hv0))))
      obtain ⟨k, hkN, hvk0⟩ := (Filter.frequently_atTop.1 hfreq) N
      have hball := Metric.mem_ball.1 (hN k hkN); rw [hvk0, dist_zero_left] at hball
      linarith [norm_pos_iff.2 hv0]
    · rw [Filter.not_frequently] at hfreq
      obtain ⟨N, hN⟩ := eventually_atTop.1
        ((hx.eventually (eventually_gt_atTop R)).and
          ((hyk.eventually (Metric.ball_mem_nhds yBar (half_pos hε))).and hfreq))
      have hbound : ∀ m : ℕ, ‖vk (m + N)‖ ≤ ℓ * ‖uk (m + N)‖ +
          (((m + N : ℕ) : ℝ) + 1)⁻¹ * (ℓ + 1) := fun m ↦ by
        set k := m + N; have hk := hN k (Nat.le_add_left N m)
        have hfr := VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1
          (mem_prodFrechetNormalCone_iff_withLp.1 (hmem k))
        obtain ⟨δ, hδ, hδ_ineq⟩ := hfr.2 (((k : ℝ) + 1)⁻¹) (by positivity)
        let r : ℝ := (1 / 2) * min (δ / (1 + ℓ⁻¹)) (ℓ * ε / 2)
        have h1ℓ : 0 < 1 + ℓ⁻¹ := by positivity
        have hr_pos : 0 < r := mul_pos (by norm_num) (lt_min (div_pos hδ h1ℓ) (by positivity))
        have hr_eps : r < ℓ * ε / 2 := by
          have hr_le : r ≤ (1 / 2) * (ℓ * ε / 2) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
          linarith
        let y : H₂ := yk k - (r / ℓ) • (‖vk k‖⁻¹ • vk k)
        have hy_yk : ‖y - yk k‖ = r / ℓ := by
          dsimp [y]; rw [sub_sub_cancel_left, norm_neg]
          exact norm_smul_inv_norm_smul hk.2.2 (by positivity)
        have hy_V : y ∈ V := hball_V (Metric.mem_ball.2 (by
          rw [dist_eq_norm]
          have htri := norm_add_le (y - yk k) (yk k - yBar); rw [sub_add_sub_cancel] at htri
          have hyk_b : ‖yk k - yBar‖ < ε / 2 := by
            simpa [dist_eq_norm] using Metric.mem_ball.1 hk.2.1
          have hr_div : r / ℓ < ε / 2 := (div_lt_iff₀ hℓ).2 (by linarith); linarith))
        rcases Set.mem_add.1 (hsub (yk k) (hball_V (Metric.ball_subset_ball (half_lt_self hε).le
            hk.2.1)) y hy_V ⟨SetValuedMap.mem_inv_iff.2 hfr.1, hk.1⟩) with
          ⟨x, hx_inv, w, hw_ball, hsum⟩
        have hx_xk : ‖x - xk k‖ ≤ r := by
          rw [norm_sub_rev, sub_eq_of_eq_add' hsum.symm]
          have hw_le : ‖w‖ ≤ ℓ * ‖yk k - y‖ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
          rw [norm_sub_rev, hy_yk] at hw_le; linarith [mul_div_cancel₀ r hℓ.ne']
        have hlp_le : ‖WithLp.toLp 2 (x - xk k, y - yk k)‖ ≤ r * (1 + ℓ⁻¹) := by
          linarith [norm_withLp2_le_add (x - xk k) (y - yk k),
            show r + r / ℓ = r * (1 + ℓ⁻¹) by ring]
        have hp_norm : ‖WithLp.toLp 2 (x - xk k, y - yk k)‖ < δ := by
          have hr_le : r ≤ (1 / 2) * (δ / (1 + ℓ⁻¹)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
          have h3 : r * (1 + ℓ⁻¹) ≤ (1 / 2) * δ :=
            (mul_le_mul_of_nonneg_right hr_le h1ℓ.le).trans_eq
              (by rw [mul_assoc, div_mul_cancel₀ _ h1ℓ.ne'])
          linarith
        have hineq := hδ_ineq (WithLp.toLp 2 (x, y)) (SetValuedMap.mem_inv_iff.1 hx_inv) (by
          change ‖WithLp.toLp 2 (x - xk k, y - yk k)‖ < δ; exact hp_norm)
        change ⟪uk k, x - xk k⟫_ℝ + ⟪wk k, y - yk k⟫_ℝ ≤
          ((k : ℝ) + 1)⁻¹ * ‖WithLp.toLp 2 (x - xk k, y - yk k)‖ at hineq
        have hwk_in : ⟪wk k, y - yk k⟫_ℝ = (r / ℓ) * ‖vk k‖ := by
          rw [show wk k = -vk k from (neg_neg (wk k)).symm,
            show y - yk k = -((r / ℓ) • (‖vk k‖⁻¹ • vk k)) by dsimp [y]; abel, inner_neg_neg]
          exact inner_smul_inv_norm_smul hk.2.2 (r / ℓ)
        have huk_in : -(‖uk k‖ * r) ≤ ⟪uk k, x - xk k⟫_ℝ := by
          linarith [(abs_le.1 (abs_real_inner_le_norm (uk k) (x - xk k))).1,
            mul_le_mul_of_nonneg_left hx_xk (norm_nonneg (uk k))]
        have heq : (r / ℓ) * (ℓ * ‖uk k‖ + ((k : ℝ) + 1)⁻¹ * (ℓ + 1)) =
            r * ‖uk k‖ + ((k : ℝ) + 1)⁻¹ * (r * (1 + ℓ⁻¹)) := by field_simp [hℓ.ne']
        exact le_of_mul_le_mul_left (by
          linarith [mul_le_mul_of_nonneg_left hlp_le (by positivity : 0 ≤ ((k : ℝ) + 1)⁻¹)])
          (div_pos hr_pos hℓ)
      have hlim_zero : Tendsto (fun m : ℕ ↦ ℓ * ‖uk (m + N)‖ +
          (((m + N : ℕ) : ℝ) + 1)⁻¹ * (ℓ + 1)) atTop (𝓝 0) := by
        simpa using (((continuous_norm.tendsto 0).comp
          (huk.comp (tendsto_add_atTop_nat N))).const_mul ℓ).add
          ((tendsto_inv_nat_add_one.comp (tendsto_add_atTop_nat N)).mul_const (ℓ + 1))
      exact norm_le_zero_iff.1 (le_of_tendsto_of_tendsto'
        ((continuous_norm.tendsto v).comp (hvk_lim.comp (tendsto_add_atTop_nat N)))
        hlim_zero hbound)
  · rintro rfl
    rcases mem_jelonekSet_iff.1 hy with ⟨xk, yk, hyk, hx_inf, hyk_lim⟩
    rw [mem_coderivativeAtInf_iff, neg_zero, mem_normalConeAtInf_iff]
    exact ⟨xk, yk, fun _ ↦ 0, fun _ ↦ 0, fun k ↦ mem_prodFrechetNormalCone_iff_withLp.2
      (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 (hyk k)),
      hx_inf, hyk_lim, tendsto_const_nhds, tendsto_const_nhds⟩

end Theorem41Inner

/-- **Theorem 4.1 (`main.tex:790-905`)**: For a closed-graph set-valued mapping
`F : H₁ → Set H₂` between finite-dimensional real inner product spaces and `yBar ∈ J(F)`,
coderivative nonsingularity (`ker D*F(∞, yBar) = {0}`), linear openness around `(∞, yBar)`,
metric regularity around `(∞, yBar)`, and the inverse Lipschitz-like property around `(yBar, ∞)`
are equivalent. -/
theorem coderivative_nonsingular_tfae
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F))
    {yBar : H₂} (hy : yBar ∈ jelonekSet F) :
    List.TFAE
      [kerCoderivativeAtInf F yBar = {0},
       IsLinearlyOpenAtInf F yBar,
       IsMetricallyRegularAtInf F yBar,
       IsInverseLipschitzLikeAtInf F yBar] := by
  tfae_have 1 → 2 := isLinearlyOpenAtInf_of_ker_eq_zero hF
  tfae_have 2 → 3 := isMetricallyRegularAtInf_of_isLinearlyOpenAtInf hF
  tfae_have 3 → 4 := isInverseLipschitzLikeAtInf_of_isMetricallyRegularAtInf hF
  tfae_have 4 → 1 := ker_eq_zero_of_isInverseLipschitzLikeAtInf hy
  tfae_finish

end Theorem41

/-! ### 2. Proposition 4.3: Distance Characterization of Lipschitz-Like Property at Infinity -/

section Proposition43

/-- **Proposition 4.3 (`main.tex:921-976`)**: A closed-graph set-valued mapping
`F : H₁ → Set H₂` is Lipschitz-like around `(∞, yBar)` if and only if its distance function
`setDistFun F` is locally uniformly Lipschitz on `(F⁻¹(V) \ B_R) ×ˢ V`. -/
theorem isLipschitzLikeAtInf_iff_setDistFun_lipschitz
    {H₁ H₂ : Type*}
    [SeminormedAddCommGroup H₁] [NormedAddCommGroup H₂] [ProperSpace H₂]
    {F : H₁ → Set H₂} (hF : IsClosed (SetValuedMap.graph F)) (yBar : H₂) :
    IsLipschitzLikeAtInf F yBar ↔
      ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 yBar ∧
        ∀ x ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
        ∀ x' ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
        ∀ y ∈ V, ∀ y' ∈ V,
          |setDistFun F (x, y) - setDistFun F (x', y')| ≤ ℓ * (‖x - x'‖ + ‖y - y'‖) := by
  rw [isLipschitzLikeAtInf_iff]; constructor
  · rintro ⟨ℓ, hℓ_with⟩
    rcases isLipschitzLikeAtInfWith_iff.1 hℓ_with with ⟨R, V, hR, _, hV, hsub⟩
    obtain ⟨ε, hε, hball_V⟩ := Metric.mem_nhds_iff.1 hV
    let V' : Set H₂ := Metric.ball yBar (ε / 3)
    have hV'_sub : V' ⊆ V := (Metric.ball_subset_ball (by linarith)).trans hball_V
    refine ⟨R, max ℓ 1, V', hR, by positivity, Metric.ball_mem_nhds yBar (by positivity), ?_⟩
    have hone : ∀ x ∈ SetValuedMap.image (SetValuedMap.inv F) V' ∩ {x | R < ‖x‖},
        ∀ x' ∈ SetValuedMap.image (SetValuedMap.inv F) V' ∩ {x | R < ‖x‖},
        ∀ y ∈ V', ∀ y' ∈ V',
          setDistFun F (x', y') - setDistFun F (x, y) ≤ max ℓ 1 * (‖x - x'‖ + ‖y - y'‖) := by
      intro x hx x' hx' y hy y' hy'
      obtain ⟨y₀, hy₀_V', hy₀_inv⟩ := SetValuedMap.mem_image_iff.1 hx.1
      have hy₀_F : y₀ ∈ F x := SetValuedMap.mem_inv_iff.1 hy₀_inv
      have hy₀_ball : dist y₀ yBar < ε / 3 := Metric.mem_ball.1 hy₀_V'
      have hy_dist : dist y yBar < ε / 3 := Metric.mem_ball.1 hy
      have hinf_yBar : Metric.infDist yBar (F x) < ε / 3 :=
        (Metric.infDist_le_dist_of_mem hy₀_F).trans_lt (by rw [dist_comm]; exact hy₀_ball)
      have hinf_y : Metric.infDist y (F x) < 2 * ε / 3 := by
        linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := yBar) (s := F x)]
      obtain ⟨z, hz⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed ⟨y₀, hy₀_F⟩
        (isClosed_val_of_isClosed_graph hF x) y
      have hz_dist : dist y z < 2 * ε / 3 := by
        rwa [(VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hz).2]
      have hz_V : z ∈ V := hball_V (Metric.mem_ball.2 (by
        have htri := dist_triangle z y yBar; rw [dist_comm z y] at htri; linarith))
      rcases Set.mem_add.1 (hsub x ⟨SetValuedMap.image_mono hV'_sub hx.1, hx.2⟩
          x' ⟨SetValuedMap.image_mono hV'_sub hx'.1, hx'.2⟩ ⟨hz.1, hz_V⟩) with
        ⟨z', hz'F, w, hw_ball, hsum⟩
      have hzz' : ‖z - z'‖ ≤ ℓ * ‖x - x'‖ := by
        rw [sub_eq_of_eq_add' hsum.symm]
        simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
      have hinf_x' : setDistFun F (x', y') ≤ dist y' z' := by
        rw [setDistFun_apply]; exact Metric.infDist_le_dist_of_mem hz'F
      have htri : dist y' z' ≤ dist y' y + dist y z + dist z z' := by
        linarith [dist_triangle y' y z', dist_triangle y z z']
      have hinf_x : dist y z = setDistFun F (x, y) := by
        rw [setDistFun_apply, (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hz).2]
      rw [hinf_x, dist_eq_norm y' y, norm_sub_rev y' y, dist_eq_norm z z'] at htri
      have hle1 : ℓ ≤ max ℓ 1 := le_max_left _ _; have hle2 : (1 : ℝ) ≤ max ℓ 1 := le_max_right _ _
      nlinarith [norm_nonneg (x - x'), norm_nonneg (y - y')]
    exact fun x hx x' hx' y hy y' hy' ↦ abs_sub_le_iff.2
      ⟨by have h := hone x' hx' x hx y' hy' y hy; rwa [norm_sub_rev x' x, norm_sub_rev y' y] at h,
        hone x hx x' hx' y hy y' hy'⟩
  · rintro ⟨R, ℓ, V, hR, hℓ, hV, hLip⟩
    refine ⟨ℓ, isLipschitzLikeAtInfWith_iff.2 ⟨R, V, hR, hℓ, hV, fun x hx x' hx' y ⟨hyF, hyV⟩ ↦ ?_⟩⟩
    obtain ⟨y₀, _, hy₀_inv⟩ := SetValuedMap.mem_image_iff.1 hx'.1
    obtain ⟨y', hy'⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed
      ⟨y₀, SetValuedMap.mem_inv_iff.1 hy₀_inv⟩ (isClosed_val_of_isClosed_graph hF x') y
    have hyy' : ‖y - y'‖ ≤ ℓ * ‖x - x'‖ := by
      have h1 := hLip x' hx' x hx y hyV y hyV
      have h0 : setDistFun F (x, y) = 0 := by
        rw [setDistFun_apply]; exact Metric.infDist_zero_of_mem hyF
      rw [h0, sub_zero, setDistFun_apply, abs_of_nonneg Metric.infDist_nonneg,
        norm_sub_rev x' x, sub_self, norm_zero, add_zero] at h1
      rwa [← dist_eq_norm, (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hy').2]
    exact Set.mem_add.2 ⟨y', hy'.1, y - y',
      by simpa [Metric.mem_closedBall, dist_zero_right] using hyy', add_sub_cancel _ _⟩

end Proposition43

end Papers.arxiv_2311_18370
