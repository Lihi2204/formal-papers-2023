module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "An
   Inexact Projected Regularized Newton Method for Fused Zero-norms Regularization Problems",
   arXiv:2312.15718v1, https://arxiv.org/abs/2312.15718. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15718.AlgorithmHessian
public import Papers.arxiv_2312_15718.Stationarity

import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.GradientFlow.MoreauYosida.Existence
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# PGiPN Algorithm Analysis: Remark 4.1, Lemma 4.1, and Proposition 4.1

Formalizes Section 4 of Wu–Pan–Yang (`arXiv:2312.15718v1`) on the hybrid proximal-gradient and
inexact projected regularized Newton (`PGiPN`) algorithm, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15718.proxMap_regFun_nonempty`,
  `Papers.arxiv_2312_15718.pg_lineSearch_sufficient_decrease`.
- `Papers.arxiv_2312_15718.remark_hybrid_iii`, `remark_hybrid_ii_le`, `remark_hybrid_ii_ne`,
  `remark_hybrid_ii`, `pg_lineSearch_wellDefined`, `pg_lineSearch_muBar_sharp_bound`,
  `remark_hybrid_iv_counterexample` (Remark 4.1).
- `Papers.arxiv_2312_15718.well_defined_i`, `well_defined_ii`, `well_defined_iii` (Lemma 4.1).
- `Papers.arxiv_2312_15718.exists_PGiPN_execution`,
  `Papers.arxiv_2312_15718.exists_PGiPN_execution_eps_zero` (Algorithm 2 well-definedness).
- `Papers.arxiv_2312_15718.IsPGiPNSeq.mem_boxSet`, `IsPGiPNSeq.xBar_mem_boxSet`,
  `xk_prop_i`, `xk_prop_ii`, `xk_prop_iii`, `exists_hessApprox1_norm_bound_of_seq`,
  `exists_hessApprox2_norm_bound_of_seq`, `exists_hessApprox3_norm_bound_of_seq`,
  `exists_hessApprox_norm_bound` (Proposition 4.1).

## Source correspondence

Formalizes Remark `\ref{remark-hybrid}` (`(ii)–(iv)`), Lemma `\ref{well-defined}` (`(i)–(iii)`),
well-definedness of Algorithm `\ref{hybrid}` (`PGiPN`), and Proposition `\ref{xk-prop}`
(`(i)–(iii)`) from `main.tex` (L569–731).

## Formalization Notes

1. In Remark `\ref{remark-hybrid}`(iv) (`main.tex:621`), it is stated that `\overline{\mu}_k <
   \tau(L_1 + \alpha)` for every `k`; this fails when `m_k = 0` and `\mu_{\max} \ge
   \tau(L_1 + \alpha)`. We formalize `remark_hybrid_iv_counterexample` and the sharp repair
   `pg_lineSearch_muBar_sharp_bound`: either `m_k = 0` with `\overline{\mu}_k \le \mu_{\max}`, or
   `m_k \ge 1` with `\overline{\mu}_k < \tau(L_1 + \alpha)` (hence `\overline{\mu}_k \le
   \max\{\mu_{\max}, \tau(L_1 + \alpha)\}`).
2. In the proof of Lemma `\ref{well-defined}`(i) (`main.tex:651`), the inclusion into
   `\partial\Theta_k(y - \overline{\mu}_k^{-1} R_k(y))` writes a `+` sign on the first term of
   `\overline{\mu}_k^{-1} G_k R_k(y) + R_k(y)`; the exact element is
   `R_k(y) - \overline{\mu}_k^{-1} G_k R_k(y)`, giving the same `0`-limit as `y \to \widehat{y}^k`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_15718

/-! ### Internal Calculus and Variational Helpers -/

section AlgHelpers

private theorem continuous_toEuclideanLin {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ (Matrix.toEuclideanLin G) v) := by
  have heq : (fun v : EuclideanSpace ℝ (Fin n) ↦ (Matrix.toEuclideanLin G) v) =
      ⇑(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) G) :=
    funext fun v ↦ (Matrix.toEuclideanCLM_apply (𝕜 := ℝ) G v).symm
  rw [heq]; exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) G).continuous

private theorem norm_toEuclideanLin_le {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin G v‖ ≤ ‖G‖ * ‖v‖ := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) G v, ← Matrix.l2_opNorm_toEuclideanCLM G]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) G).le_opNorm v

private theorem l0Norm_le_of_supp_subset_alg {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    (h : suppFinset x ⊆ suppFinset y) :
    (EuclideanSpace.l0Norm x : ℝ) ≤ (EuclideanSpace.l0Norm y : ℝ) := by
  exact_mod_cast (by rw [← card_suppFinset, ← card_suppFinset]; exact Finset.card_le_card h)

private theorem regFun_le_of_mem_PiMap {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ PiMap B l u z) :
    regFun B lam1 lam2 l u w ≤ regFun B lam1 lam2 l u z := by
  by_cases hz : z ∈ boxSet l u
  · obtain ⟨hw_box, hw1, hw2⟩ := mem_PiMap_iff.mp hw
    rw [regFun_of_mem B lam1 lam2 hw_box, regFun_of_mem B lam1 lam2 hz, EReal.coe_le_coe_iff]
    have h1 := l0Norm_le_of_supp_subset_alg hw1; have h2 := l0Norm_le_of_supp_subset_alg hw2
    nlinarith
  · rw [regFun_of_notMem B lam1 lam2 hz]; exact le_top

private theorem prox_penalty_diff_alg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : ℝ} (hμ : 0 < μ) (xk g y : H) :
    ‖y - (xk - μ⁻¹ • g)‖ ^ 2 / (2 * μ⁻¹) - ‖μ⁻¹ • g‖ ^ 2 / (2 * μ⁻¹) =
      (μ / 2) * ‖y - xk‖ ^ 2 + ⟪g, y - xk⟫_ℝ := by
  rw [show y - (xk - μ⁻¹ • g) = (y - xk) + μ⁻¹ • g by abel, norm_add_sq_real,
    show ⟪y - xk, μ⁻¹ • g⟫_ℝ = μ⁻¹ * ⟪g, y - xk⟫_ℝ by rw [inner_smul_right, real_inner_comm]]
  field_simp [hμ.ne']; ring

private theorem mem_boxSet_of_mem_proxMap {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (lam1 lam2 : ℝ) {l u : EuclideanSpace ℝ (Fin n)} (hne : (boxSet l u).Nonempty)
    {μ : ℝ} (hμ : 0 < μ) {z x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ proxMap (regFun B lam1 lam2 l u) μ⁻¹ z) : x ∈ boxSet l u := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hmin := (mem_proxMap_iff (inv_pos.mpr hμ)).mp hx y₀
  by_contra hnot
  rw [regFun_of_notMem B lam1 lam2 hnot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
    top_le_iff, regFun_of_mem B lam1 lam2 hy₀, ← EReal.coe_add] at hmin
  exact EReal.coe_ne_top _ hmin

private theorem metricProj_PiMap_mem {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    {l u xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ boxSet l u)
    (w : EuclideanSpace ℝ (Fin n)) :
    Optimization.metricProj (PiMap B l u xk) w ∈ PiMap B l u xk :=
  Optimization.metricProj_mem ⟨xk, self_mem_PiMap hxk⟩ (isClosed_PiMap B l u xk)
    (convex_PiMap B l u xk) w

private theorem mem_innerLimitingSubdiff_thetaFun_iff {p n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    (l u xk : EuclideanSpace ℝ (Fin n)) {Gk : Matrix (Fin n) (Fin n) ℝ} (hGk : Gk.IsSymm)
    (z ζ : EuclideanSpace ℝ (Fin n)) :
    ζ ∈ VariationalAnalysis.innerLimitingSubdiff (ThetaFun f (PiMap B l u xk) xk Gk) z ↔
      ζ - (gradMap f xk + (Matrix.toEuclideanLin Gk) (z - xk)) ∈
        Optimization.normalCone (PiMap B l u xk) z := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    f xk + ⟪gradMap f xk, w - xk⟫_ℝ +
      (1 / 2 : ℝ) * ⟪w - xk, (Matrix.toEuclideanLin Gk) (w - xk)⟫_ℝ
  have hfd : ∀ w, HasFDerivAt q
      (innerSL ℝ (gradMap f xk + (Matrix.toEuclideanLin Gk) (w - xk))) w := fun w ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hGk)
    have hrem : ∀ h, q (w + h) - q w -
        (innerSL ℝ (gradMap f xk + (Matrix.toEuclideanLin Gk) (w - xk))) h =
        (1 / 2 : ℝ) * ⟪h, (Matrix.toEuclideanLin Gk) h⟫_ℝ := fun h ↦ by
      simp only [q, show (w + h) - xk = (w - xk) + h by abel, map_add, inner_add_left,
        inner_add_right, add_apply, innerSL_apply_apply ℝ]
      rw [real_inner_comm ((Matrix.toEuclideanLin Gk) (w - xk)) h, hsym (w - xk) h]; ring
    simp_rw [hrem]; rw [Asymptotics.isLittleO_iff]; intro c hc
    let C : ℝ := (1 / 2 : ℝ) * (‖Gk‖ + 1)
    refine Metric.eventually_nhds_iff_ball.mpr ⟨c / C, div_pos hc (by positivity), fun h hh ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hcs : |⟪h, (Matrix.toEuclideanLin Gk) h⟫_ℝ| ≤ ‖Gk‖ * ‖h‖ * ‖h‖ := by
      calc |⟪h, (Matrix.toEuclideanLin Gk) h⟫_ℝ|
          ≤ ‖h‖ * (‖Gk‖ * ‖h‖) := (abs_real_inner_le_norm h _).trans
              (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le Gk h) (norm_nonneg h))
        _ = ‖Gk‖ * ‖h‖ * ‖h‖ := by ring
    calc (1 / 2 : ℝ) * |⟪h, (Matrix.toEuclideanLin Gk) h⟫_ℝ|
        ≤ (1 / 2 : ℝ) * (‖Gk‖ * ‖h‖ * ‖h‖) := mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ C * (‖h‖ * ‖h‖) := by dsimp [C]; nlinarith [sq_nonneg ‖h‖]
      _ ≤ C * (c / C * ‖h‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)) (by positivity)
      _ = c * ‖h‖ := by field_simp [show C ≠ 0 by positivity]
  have hcont : ContinuousAt (fderiv ℝ q) z := by
    have hfd_eq : fderiv ℝ q = fun w ↦ (innerSL ℝ) (gradMap f xk +
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Gk (w - xk)) := by
      ext1 w; rw [(hfd w).fderiv, Matrix.toEuclideanCLM_apply (𝕜 := ℝ) Gk (w - xk)]
    rw [hfd_eq]
    exact ((innerSL ℝ).continuous.comp (continuous_const.add
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Gk).continuous.comp
        (continuous_id.sub continuous_const)))).continuousAt
  rw [show ThetaFun f (PiMap B l u xk) xk Gk =
      fun w ↦ VariationalAnalysis.charIndicator (PiMap B l u xk) w + (q w : EReal) from
      funext fun w ↦ by rw [thetaFun_def, add_comm],
    VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt (hfd z)
      (Filter.Eventually.of_forall fun w ↦ (hfd w).differentiableAt) hcont, ← map_sub,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone_of_isClosed
      (isClosed_PiMap B l u xk),
    ← VariationalAnalysis.mem_innerLimitingNormalCone_iff, mem_innerLimitingNormalCone_PiMap_iff]

private theorem mem_PiMap_of_isInexactNewtonCond {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Matrix (Fin p) (Fin n) ℝ) {l u : EuclideanSpace ℝ (Fin n)} {b₁ σ ς μBar : ℝ}
    {xk xBark yk : EuclideanSpace ℝ (Fin n)} {Gk : Matrix (Fin n) (Fin n) ℝ}
    (hnewt : IsInexactNewtonCond f B l u b₁ σ ς μBar xk xBark yk Gk) :
    yk ∈ PiMap B l u xk := by
  rw [isInexactNewtonCond_def] at hnewt
  rcases hnewt with ⟨_, _, ζ, hζ, _⟩
  by_contra hnot
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hζ
  exact hζ.2.1 (thetaFun_of_notMem f xk Gk hnot)

private theorem sub_inv_smul_kktResidual {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiSet : Set (EuclideanSpace ℝ (Fin n))) {μBar : ℝ} (hμBar : 0 < μBar)
    (x : EuclideanSpace ℝ (Fin n)) :
    x - μBar⁻¹ • KKTResidual f PiSet μBar x =
      Optimization.metricProj PiSet (x - μBar⁻¹ • gradMap f x) := by
  rw [KKTResidual_def, smul_sub, smul_sub, ← mul_smul, ← mul_smul, inv_mul_cancel₀ hμBar.ne',
    one_smul, one_smul]; abel

private theorem sub_inv_smul_subpKKTResidual {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiSet : Set (EuclideanSpace ℝ (Fin n))) {μBar : ℝ} (hμBar : 0 < μBar)
    (xk : EuclideanSpace ℝ (Fin n)) (Gk : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    y - μBar⁻¹ • SubpKKTResidual f PiSet μBar xk Gk y =
      Optimization.metricProj PiSet
        (y - μBar⁻¹ • ((Matrix.toEuclideanLin Gk) (y - xk) + gradMap f xk)) := by
  rw [SubpKKTResidual_def, smul_sub, smul_sub, ← mul_smul, ← mul_smul, inv_mul_cancel₀ hμBar.ne',
    one_smul, one_smul]; abel

private theorem Rk_mem_normalCone_subp {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) {l u xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ boxSet l u)
    {μBar : ℝ} (hμBar : 0 < μBar) (Gk : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    let R := SubpKKTResidual f (PiMap B l u xk) μBar xk Gk y
    R - ((Matrix.toEuclideanLin Gk) (y - xk) + gradMap f xk) ∈
      Optimization.normalCone (PiMap B l u xk) (y - μBar⁻¹ • R) := by
  intro R
  let PiSet := PiMap B l u xk
  let w := y - μBar⁻¹ • ((Matrix.toEuclideanLin Gk) (y - xk) + gradMap f xk)
  have hz_proj := sub_inv_smul_subpKKTResidual f PiSet hμBar xk Gk y
  rw [Optimization.mem_normalCone_iff, hz_proj]
  refine ⟨metricProj_PiMap_mem B hxk w, fun v hv ↦ ?_⟩
  have hvi := Optimization.inner_sub_metricProj_le_zero ⟨xk, self_mem_PiMap hxk⟩
    (isClosed_PiMap B l u xk) (convex_PiMap B l u xk) w hv
  have hdiff : w - Optimization.metricProj PiSet w =
      μBar⁻¹ • (R - ((Matrix.toEuclideanLin Gk) (y - xk) + gradMap f xk)) := by
    rw [← hz_proj]; dsimp [w]; rw [smul_sub]; abel
  rw [hdiff, real_inner_smul_left] at hvi
  exact nonpos_of_mul_nonpos_right hvi (inv_pos.mpr hμBar)

end AlgHelpers

/-! ### Proximal Line Search and Remark 4.1 -/

section Remark41

/-- Nonemptiness of the proximal set `proxMap (regFun B lam1 lam2 l u) μ⁻¹ z` for `0 < μ`,
`0 ≤ lam1, 0 ≤ lam2`. -/
theorem proxMap_regFun_nonempty {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (l u : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (_hμ : 0 < μ) (z : EuclideanSpace ℝ (Fin n)) :
    (proxMap (regFun B lam1 lam2 l u) μ⁻¹ z).Nonempty := by
  let τ : ℝ≥0 := μ⁻¹.toNNReal
  have hmy : TauCeti.moreauYosida (regFun B lam1 lam2 l u) (τ + 1) 0 ≠ ⊥ := by
    refine ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ?_)
    rw [TauCeti.le_moreauYosida_iff]
    exact fun y _ ↦ add_nonneg (regFun_nonneg B hlam1 hlam2 l u y) (EReal.coe_ennreal_nonneg _)
  rw [proxMap_def]
  exact TauCeti.moreauYosidaResolvent_nonempty_of_lowerSemicontinuous
    (regFun_lowerSemicontinuous B hlam1 hlam2 l u) (lt_add_one τ) hmy

/-- Sufficient-decrease property for any proximal step with step parameter `μ ≥ L₁ + α`:
every `z ∈ prox_{μ⁻¹ g}(x - μ⁻¹ ∇f(x))` satisfies `F(z) ≤ F(x) - (α / 2) ‖x - z‖²`. -/
theorem pg_lineSearch_sufficient_decrease {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (_hlam1 : 0 ≤ lam1) (_hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)}
    {L₁ : ℝ} (hLip : ∀ x ∈ boxSet l u, ∀ y ∈ boxSet l u, ‖gradMap f x - gradMap f y‖ ≤ L₁ * ‖x - y‖)
    {xk z : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ boxSet l u)
    {α μ : ℝ} (hμ : 0 < μ) (hμ_ge : L₁ + α ≤ μ)
    (hz : z ∈ proxMap (regFun B lam1 lam2 l u) μ⁻¹ (xk - μ⁻¹ • gradMap f xk)) :
    objFun f B lam1 lam2 l u z ≤
      objFun f B lam1 lam2 l u xk - (((α / 2) * ‖xk - z‖ ^ 2 : ℝ) : EReal) := by
  have hz_box := mem_boxSet_of_mem_proxMap B lam1 lam2 ⟨xk, hxk⟩ hμ hz
  have hprox := (mem_proxMap_iff (inv_pos.mpr hμ)).mp hz xk
  rw [regFun_of_mem B lam1 lam2 hz_box, regFun_of_mem B lam1 lam2 hxk,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox
  have hpen_z := prox_penalty_diff_alg hμ xk (gradMap f xk) z
  have hpen_x : ‖xk - (xk - μ⁻¹ • gradMap f xk)‖ ^ 2 / (2 * μ⁻¹) =
      ‖μ⁻¹ • gradMap f xk‖ ^ 2 / (2 * μ⁻¹) := by rw [sub_sub_cancel]
  have hdesc := descent_on_boxSet hf hLip hxk hz_box
  rw [objFun_of_mem f B lam1 lam2 hz_box, objFun_of_mem f B lam1 lam2 hxk,
    ← EReal.coe_sub, EReal.coe_le_coe_iff, objReal_def, objReal_def, norm_sub_rev xk z]
  nlinarith [sq_nonneg ‖z - xk‖]

/-- **Remark 4.1(iii)** (`\eqref{Eq-KKTprox}`, `main.tex:610-619`): when `SwitchCond B xk xBark`
holds, `xk ∈ boxSet l u`, `0 < μBar`, `0 ≤ lam1, 0 ≤ lam2`, and
`xBark ∈ prox_{μBar⁻¹ g}(xk - μBar⁻¹ ∇f(xk))`, then `xBark` equals the projection
`proj_{Π_k}(xk - μBar⁻¹ ∇f(xk))` and
`KKTResidual f (PiMap B l u xk) μBar xk = μBar • (xk - xBark)`. -/
theorem remark_hybrid_iii {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u xk xBark : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ boxSet l u)
    (hsw : SwitchCond B xk xBark) {μBar : ℝ} (hμBar : 0 < μBar)
    (hxBark : xBark ∈ proxMap (regFun B lam1 lam2 l u) μBar⁻¹ (xk - μBar⁻¹ • gradMap f xk)) :
    xBark = Optimization.metricProj (PiMap B l u xk) (xk - μBar⁻¹ • gradMap f xk) ∧
      KKTResidual f (PiMap B l u xk) μBar xk = μBar • (xk - xBark) := by
  let PiSet := PiMap B l u xk
  let w := xk - μBar⁻¹ • gradMap f xk
  have hxBark_box := mem_boxSet_of_mem_proxMap B lam1 lam2 ⟨xk, hxk⟩ hμBar hxBark
  have hxBark_Pi : xBark ∈ PiSet := mem_PiMap_iff.mpr
    ⟨hxBark_box, (switchCond_iff.mp hsw).1.symm.subset, (switchCond_iff.mp hsw).2.symm.subset⟩
  let zBar := Optimization.metricProj PiSet w
  have hproj : xBark = zBar := by
    by_contra hne
    have hvi : ⟪w - zBar, xBark - zBar⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero ⟨xk, self_mem_PiMap hxk⟩
        (isClosed_PiMap B l u xk) (convex_PiMap B l u xk) w hxBark_Pi
    have hz_norm_lt : ‖zBar - w‖ ^ 2 < ‖xBark - w‖ ^ 2 := by
      have hid : xBark - w = (xBark - zBar) - (w - zBar) := by abel
      have hpos : 0 < ‖xBark - zBar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
      rw [norm_sub_rev zBar w]
      conv_rhs => rw [hid, norm_sub_sq_real, real_inner_comm (w - zBar) (xBark - zBar)]
      linarith
    have hz_Pi := metricProj_PiMap_mem B hxk w
    have hg_le : regFun B lam1 lam2 l u zBar ≤ regFun B lam1 lam2 l u xBark := by
      apply regFun_le_of_mem_PiMap B hlam1 hlam2
      rw [mem_PiMap_iff] at hz_Pi ⊢; rw [switchCond_iff] at hsw
      exact ⟨hz_Pi.1, hsw.1 ▸ hz_Pi.2.1, hsw.2 ▸ hz_Pi.2.2⟩
    have hprox := (mem_proxMap_iff (inv_pos.mpr hμBar)).mp hxBark zBar
    rw [regFun_of_mem B lam1 lam2 hxBark_box, regFun_of_mem B lam1 lam2 (mem_PiMap_iff.mp hz_Pi).1,
      EReal.coe_le_coe_iff] at hg_le
    rw [regFun_of_mem B lam1 lam2 hxBark_box, regFun_of_mem B lam1 lam2 (mem_PiMap_iff.mp hz_Pi).1,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox
    have hdiv_lt := div_lt_div_of_pos_right hz_norm_lt (by positivity : 0 < 2 * μBar⁻¹)
    linarith
  exact ⟨hproj, by rw [KKTResidual_def]; congr 2; exact hproj.symm⟩

/-- First part of **Remark 4.1(ii)**: under `IsInexactNewtonCond` and `xk ∈ boxSet l u`,
`⟪∇f(x^k), y^k - x^k⟫ ≤ -(b₁ / 2) ‖μ̄_k (x^k - x̄^k)‖^σ ‖y^k - x^k‖²`. -/
theorem remark_hybrid_ii_le {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Matrix (Fin p) (Fin n) ℝ) {l u : EuclideanSpace ℝ (Fin n)} {b₁ σ ς μBar : ℝ}
    {xk xBark yk : EuclideanSpace ℝ (Fin n)} {Gk : Matrix (Fin n) (Fin n) ℝ}
    (hxk : xk ∈ boxSet l u)
    (hnewt : IsInexactNewtonCond f B l u b₁ σ ς μBar xk xBark yk Gk) :
    ⟪gradMap f xk, yk - xk⟫_ℝ ≤
      -(b₁ / 2) * ‖μBar • (xk - xBark)‖ ^ σ * ‖yk - xk‖ ^ 2 := by
  have hyk_Pi := mem_PiMap_of_isInexactNewtonCond B hnewt
  rw [isInexactNewtonCond_def] at hnewt
  rcases hnewt with ⟨hGk, hΘ, -⟩
  rw [thetaFun_of_mem f xk Gk hyk_Pi, thetaFun_of_mem f xk Gk (self_mem_PiMap hxk),
    ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hΘ
  simp only [sub_self, inner_zero_right, map_zero, mul_zero, add_zero] at hΘ
  have hquad := hGk.le_inner (yk - xk)
  linarith

/-- Nondegeneracy in **Remark 4.1(ii)**: if `SwitchCond B xk xBark` and
`xBark ∈ prox_{μBar⁻¹ g}(xk - μBar⁻¹ ∇f(xk))` with `xk ≠ xBark`, then every inexact Newton iterate
`yk` satisfying `\eqref{inexact-cond1}`–`\eqref{inexact-cond2}` satisfies `yk ≠ xk`. -/
theorem remark_hybrid_ii_ne {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u : EuclideanSpace ℝ (Fin n)} {b₁ σ ς μBar : ℝ}
    {xk xBark yk : EuclideanSpace ℝ (Fin n)} {Gk : Matrix (Fin n) (Fin n) ℝ}
    (hxk : xk ∈ boxSet l u) (hne : xk ≠ xBark) (hμBar : 0 < μBar)
    (hsw : SwitchCond B xk xBark)
    (hxBark : xBark ∈ proxMap (regFun B lam1 lam2 l u) μBar⁻¹ (xk - μBar⁻¹ • gradMap f xk))
    (hnewt : IsInexactNewtonCond f B l u b₁ σ ς μBar xk xBark yk Gk) :
    yk ≠ xk := by
  intro heq; subst heq
  rw [isInexactNewtonCond_def] at hnewt
  rcases hnewt with ⟨hGk, _, ζ, hζ_mem, hζ_norm⟩
  rw [mem_innerLimitingSubdiff_thetaFun_iff f B l u yk hGk.isSymm, Optimization.mem_normalCone_iff]
    at hζ_mem
  obtain ⟨hproj, _⟩ := remark_hybrid_iii B hlam1 hlam2 hxk hsw hμBar hxBark
  have hnorm_in := hζ_mem.2 xBark (mem_PiMap_iff.mpr
    ⟨mem_boxSet_of_mem_proxMap B lam1 lam2 ⟨yk, hxk⟩ hμBar hxBark,
      (switchCond_iff.mp hsw).1.symm.subset, (switchCond_iff.mp hsw).2.symm.subset⟩)
  rw [sub_self, map_zero, add_zero] at hnorm_in
  have hvi_x : ⟪(yk - μBar⁻¹ • gradMap f yk) - xBark, yk - xBark⟫_ℝ ≤ 0 := by
    rw [hproj]
    exact Optimization.inner_sub_metricProj_le_zero ⟨yk, self_mem_PiMap hxk⟩
      (isClosed_PiMap B l u yk) (convex_PiMap B l u yk) _ (self_mem_PiMap hxk)
  have hg_ge : μBar * ‖yk - xBark‖ ^ 2 ≤ ⟪gradMap f yk, yk - xBark⟫_ℝ := by
    rw [show (yk - μBar⁻¹ • gradMap f yk) - xBark = (yk - xBark) - μBar⁻¹ • gradMap f yk by abel,
      inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left] at hvi_x
    have hmul := mul_le_mul_of_nonneg_left hvi_x hμBar.le
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hμBar.ne', one_mul, mul_zero] at hmul; linarith
  have hg_le : ⟪gradMap f yk, yk - xBark⟫_ℝ ≤ ⟪ζ, yk - xBark⟫_ℝ := by
    rw [show xBark - yk = -(yk - xBark) by abel, inner_sub_left, inner_neg_right,
      inner_neg_right] at hnorm_in; linarith
  have hdx_pos : 0 < ‖yk - xBark‖ := norm_sub_pos_iff.mpr hne
  have hr_eq : ‖μBar • (yk - xBark)‖ = μBar * ‖yk - xBark‖ := by
    rw [norm_smul, Real.norm_of_nonneg hμBar.le]
  have hr_pos : 0 < ‖μBar • (yk - xBark)‖ := by rw [hr_eq]; positivity
  have hζ_ge : ‖μBar • (yk - xBark)‖ ≤ ‖ζ‖ := by
    rw [hr_eq]; nlinarith [real_inner_le_norm ζ (yk - xBark)]
  have hζ_lt : ‖ζ‖ < ‖μBar • (yk - xBark)‖ := calc
    ‖ζ‖ ≤ (min μBar⁻¹ 1 / 2) *
          min ‖μBar • (yk - xBark)‖ (‖μBar • (yk - xBark)‖ ^ (1 + ς)) := hζ_norm
    _ ≤ (1 / 2 : ℝ) * ‖μBar • (yk - xBark)‖ :=
        mul_le_mul (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
          (min_le_left _ _) (le_min (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
          (by norm_num)
    _ < ‖μBar • (yk - xBark)‖ := by linarith
  linarith

/-- Full **Remark 4.1(ii)** (`\eqref{convex_subgrad}`, `main.tex:602-607`):
when `xk` enters the Newton step with `xk ≠ xBark`, `0 < b₁`, `0 < μBar`, `0 ≤ lam1, 0 ≤ lam2`,
`SwitchCond B xk xBark`, and `xBark ∈ prox_{μBar⁻¹ g}(xk - μBar⁻¹ ∇f(xk))`:
1. `⟪∇f(x^k), y^k - x^k⟫ ≤ -(b₁ / 2) ‖μ̄_k (x^k - x̄^k)‖^σ ‖y^k - x^k‖² < 0`,
2. `∀ α ∈ [0, 1], x^k + α (y^k - x^k) ∈ Π_k`,
3. `∀ α ∈ [0, 1], g(x^k + α (y^k - x^k)) ≤ g(x^k)`. -/
theorem remark_hybrid_ii {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u : EuclideanSpace ℝ (Fin n)} {b₁ σ ς μBar : ℝ} (hb₁ : 0 < b₁) (hμBar : 0 < μBar)
    {xk xBark yk : EuclideanSpace ℝ (Fin n)} {Gk : Matrix (Fin n) (Fin n) ℝ}
    (hxk : xk ∈ boxSet l u) (hne : xk ≠ xBark) (hsw : SwitchCond B xk xBark)
    (hxBark : xBark ∈ proxMap (regFun B lam1 lam2 l u) μBar⁻¹ (xk - μBar⁻¹ • gradMap f xk))
    (hnewt : IsInexactNewtonCond f B l u b₁ σ ς μBar xk xBark yk Gk) :
    ⟪gradMap f xk, yk - xk⟫_ℝ ≤ -(b₁ / 2) * ‖μBar • (xk - xBark)‖ ^ σ * ‖yk - xk‖ ^ 2 ∧
      -(b₁ / 2) * ‖μBar • (xk - xBark)‖ ^ σ * ‖yk - xk‖ ^ 2 < 0 ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, xk + α • (yk - xk) ∈ PiMap B l u xk) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        regFun B lam1 lam2 l u (xk + α • (yk - xk)) ≤ regFun B lam1 lam2 l u xk) := by
  have hyk_Pi := mem_PiMap_of_isInexactNewtonCond B hnewt
  have hyk_ne := remark_hybrid_ii_ne B hlam1 hlam2 hxk hne hμBar hsw hxBark hnewt
  have hr_pos : 0 < ‖μBar • (xk - xBark)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hμBar.le]; exact mul_pos hμBar (norm_sub_pos_iff.mpr hne)
  have hdy_pos : 0 < ‖yk - xk‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hyk_ne)
  have hneg : -(b₁ / 2) * ‖μBar • (xk - xBark)‖ ^ σ * ‖yk - xk‖ ^ 2 < 0 := by
    nlinarith [mul_pos (half_pos hb₁) (Real.rpow_pos_of_pos hr_pos σ)]
  have hseg : ∀ α ∈ Set.Icc (0 : ℝ) 1, xk + α • (yk - xk) ∈ PiMap B l u xk := fun α hα ↦ by
    simpa only [add_sub_cancel] using
      (convex_PiMap B l u xk).add_smul_sub_mem (self_mem_PiMap hxk) hyk_Pi hα
  exact ⟨remark_hybrid_ii_le B hxk hnewt, hneg, hseg,
    fun α hα ↦ regFun_le_of_mem_PiMap B hlam1 hlam2 (hseg α hα)⟩

/-- **Remark 4.1(iv)** (well-definedness of PG line search): for `0 < μMin ≤ μk ≤ μMax`, `τ > 1`,
`α > 0`, `0 ≤ lam1, 0 ≤ lam2`, and `xk ∈ boxSet l u`, step (1a) terminates at a unique minimal
`mk : ℕ` with a proximal iterate `xBark`. -/
theorem pg_lineSearch_wellDefined {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)}
    {L₁ : ℝ} (hLip : ∀ x ∈ boxSet l u, ∀ y ∈ boxSet l u, ‖gradMap f x - gradMap f y‖ ≤ L₁ * ‖x - y‖)
    {μMin μMax τ α μk : ℝ} (hμMin : 0 < μMin) (hμk : μk ∈ Set.Icc μMin μMax)
    (hτ : 1 < τ) (_hα : 0 < α) {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ boxSet l u) :
    ∃ (mk : ℕ) (xBark : EuclideanSpace ℝ (Fin n)),
      IsPGLineSearchStep f B lam1 lam2 l u μMin μMax τ α μk mk xk xBark := by
  classical
  have hμk_pos : 0 < μk := lt_of_lt_of_le hμMin hμk.1
  let P : ℕ → Prop := fun m ↦
    ∃ z ∈ proxMap (regFun B lam1 lam2 l u) (μk * τ ^ m)⁻¹
        (xk - (μk * τ ^ m)⁻¹ • gradMap f xk),
      objFun f B lam1 lam2 l u z ≤
        objFun f B lam1 lam2 l u xk - (((α / 2) * ‖xk - z‖ ^ 2 : ℝ) : EReal)
  have hex : ∃ m : ℕ, P m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((L₁ + α) / μk) hτ
    have hμm_pos : 0 < μk * τ ^ m := mul_pos hμk_pos (pow_pos (by linarith) m)
    obtain ⟨z, hz⟩ := proxMap_regFun_nonempty B hlam1 hlam2 l u hμm_pos
      (xk - (μk * τ ^ m)⁻¹ • gradMap f xk)
    exact ⟨m, z, hz, pg_lineSearch_sufficient_decrease hf B hlam1 hlam2 hLip hxk hμm_pos
      ((div_lt_iff₀' hμk_pos).mp hm).le hz⟩
  obtain ⟨xBark, hxBark_prox, hxBark_dec⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, xBark, ?_⟩
  rw [isPGLineSearchStep_def]
  exact ⟨hμk, hxBark_prox, hxBark_dec, fun m' hm' ↦ Nat.find_min hex hm'⟩

/-- **Sharp repair of Remark 4.1(iv)** (`main.tex:621`): under `IsPGLineSearchStep` and
`μBar = μk * τ ^ mk`, either `mk = 0` and `μBar ≤ μMax`, or `1 ≤ mk` and `μBar < τ * (L₁ + α)`.
In particular, `μBar ≤ max μMax (τ * (L₁ + α))`. -/
theorem pg_lineSearch_muBar_sharp_bound {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)}
    {L₁ : ℝ} (hLip : ∀ x ∈ boxSet l u, ∀ y ∈ boxSet l u, ‖gradMap f x - gradMap f y‖ ≤ L₁ * ‖x - y‖)
    {μMin μMax τ α μk μBar : ℝ} (hμMin : 0 < μMin) (hτ : 1 < τ)
    {mk : ℕ} {xk xBark : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ boxSet l u)
    (hls : IsPGLineSearchStep f B lam1 lam2 l u μMin μMax τ α μk mk xk xBark)
    (hμBar_eq : μBar = μk * τ ^ mk) :
    ((mk = 0 ∧ μBar ≤ μMax) ∨ (1 ≤ mk ∧ μBar < τ * (L₁ + α))) ∧
      μBar ≤ max μMax (τ * (L₁ + α)) := by
  rw [isPGLineSearchStep_def] at hls
  rcases hls with ⟨hμk, _, _, hmin⟩
  have hμk_pos : 0 < μk := lt_of_lt_of_le hμMin hμk.1
  have hcase : (mk = 0 ∧ μBar ≤ μMax) ∨ (1 ≤ mk ∧ μBar < τ * (L₁ + α)) := by
    rcases mk with _ | m'
    · exact Or.inl ⟨rfl, by simpa [hμBar_eq] using hμk.2⟩
    · refine Or.inr ⟨Nat.succ_pos m', ?_⟩
      have hm'_not := hmin m' (Nat.lt_succ_self m')
      have hμm'_pos : 0 < μk * τ ^ m' := mul_pos hμk_pos (pow_pos (by linarith) m')
      have hlt : μk * τ ^ m' < L₁ + α := by
        by_contra hge; push Not at hge
        obtain ⟨z, hz⟩ := proxMap_regFun_nonempty B hlam1 hlam2 l u hμm'_pos
          (xk - (μk * τ ^ m')⁻¹ • gradMap f xk)
        exact hm'_not ⟨z, hz, pg_lineSearch_sufficient_decrease hf B hlam1 hlam2 hLip hxk
          hμm'_pos hge hz⟩
      calc μBar = μk * τ ^ (m' + 1) := hμBar_eq
        _ = τ * (μk * τ ^ m') := by rw [pow_succ]; ring
        _ < τ * (L₁ + α) := mul_lt_mul_of_pos_left hlt (by linarith)
  refine ⟨hcase, ?_⟩
  rcases hcase with ⟨_, hle⟩ | ⟨_, hlt⟩
  · exact hle.trans (le_max_left _ _)
  · exact hlt.le.trans (le_max_right _ _)

/-- **Case-1 counterexample for Remark 4.1(iv)** (`main.tex:621`): when `μMax ≥ τ * (L₁ + α)`,
choosing `μk = μMax` can terminate at `m_k = 0` with `μ̄_k = μMax ≥ τ * (L₁ + α)`, refuting the
unqualified bound `μ̄_k < τ * (L₁ + α)`. -/
theorem remark_hybrid_iv_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let l : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let xk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let xBark : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![4 / 5]
    PGiPNParam 0 1 5 2 1 1 1 (1 / 4) (1 / 4) (1 / 2) (1 / 2) ∧
      ContDiff ℝ 2 f ∧
      (∀ x ∈ boxSet l u, ∀ y ∈ boxSet l u, ‖gradMap f x - gradMap f y‖ ≤ (1 : ℝ) * ‖x - y‖) ∧
      xk ∈ boxSet l u ∧
      IsPGLineSearchStep f B 1 1 l u 1 5 2 1 5 0 xk xBark ∧
      (5 : ℝ) * (2 : ℝ) ^ (0 : ℕ) ≥ (2 : ℝ) * (1 + 1) := by
  intro f B l u xk xBark
  have hparam : PGiPNParam 0 1 5 2 1 1 1 (1 / 4) (1 / 4) (1 / 2) (1 / 2) := by
    rw [PGiPNParam_iff]; norm_num
  have hf_cd : ContDiff ℝ 2 f :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), gradMap f x = x := fun x ↦ by
    apply ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradMap]
    have hp := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
    have hp' : HasFDerivAt f (x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x := by
      refine hp.congr_fderiv ?_; ext w; simp [smul_eq_mul]; ring
    rw [hp'.fderiv]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring
  have hxk_box : xk ∈ boxSet l u := by
    rw [mem_boxSet_iff]; intro i; fin_cases i; norm_num [l, u, xk]
  have hxBark_box : xBark ∈ boxSet l u := by
    rw [mem_boxSet_iff]; intro i; fin_cases i; norm_num [l, u, xBark]
  have hsupp_xk : (EuclideanSpace.l0Norm xk : ℝ) = 1 := by
    rw [← card_suppFinset, show suppFinset xk = {0} by ext i; fin_cases i; simp [xk]]; simp
  have hsupp_xBark : (EuclideanSpace.l0Norm xBark : ℝ) = 1 := by
    rw [← card_suppFinset, show suppFinset xBark = {0} by ext i; fin_cases i; simp [xBark]]; simp
  have hBx : ∀ z, matMulLin B z = 0 := fun z ↦ by ext i; fin_cases i; simp [B]
  have hprox : xBark ∈ proxMap (regFun B 1 1 l u) ((5 : ℝ) * (2 : ℝ) ^ (0 : ℕ))⁻¹
      (xk - ((5 : ℝ) * (2 : ℝ) ^ (0 : ℕ))⁻¹ • gradMap f xk) := by
    rw [pow_zero, mul_one, mem_proxMap_iff (by norm_num : (0 : ℝ) < (5 : ℝ)⁻¹)]
    intro y
    by_cases hy_box : y ∈ boxSet l u
    · have htarget : xk - (5 : ℝ)⁻¹ • gradMap f xk = xBark := by
        rw [hgrad xk]; ext i; fin_cases i; simp [xk, xBark]; norm_num
      rw [htarget, regFun_of_mem B 1 1 hxBark_box, regFun_of_mem B 1 1 hy_box,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, sub_self, norm_zero,
        zero_pow two_ne_zero, zero_div, add_zero, hBx xBark, hBx y, hsupp_xBark]
      by_cases hy0 : y 0 = 0
      · have hy_eq0 : y = 0 := by ext i; fin_cases i; exact hy0
        rw [hy_eq0, zero_sub, norm_neg, show ‖xBark‖ = 4 / 5 by
          rw [EuclideanSpace.norm_eq]; simp [xBark, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]]
        simp; norm_num
      · have hsy : (1 : ℝ) ≤ (EuclideanSpace.l0Norm y : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt (by
            rw [← card_suppFinset]; exact Finset.card_pos.mpr ⟨0, mem_suppFinset_iff.mpr hy0⟩))
        have hsq : 0 ≤ ‖y - xBark‖ ^ 2 / (2 * (5 : ℝ)⁻¹) := by positivity
        simp at hsq ⊢; linarith
    · rw [regFun_of_notMem B 1 1 hy_box, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hdec : objFun f B 1 1 l u xBark ≤
      objFun f B 1 1 l u xk - (((1 / 2 : ℝ) * ‖xk - xBark‖ ^ 2 : ℝ) : EReal) := by
    rw [objFun_of_mem f B 1 1 hxBark_box, objFun_of_mem f B 1 1 hxk_box,
      ← EReal.coe_sub, EReal.coe_le_coe_iff, objReal_def, objReal_def, hBx xk, hBx xBark,
      hsupp_xk, hsupp_xBark]
    have hfxk : f xk = 1 / 2 := by simp [f, xk]
    have hfxB : f xBark = 8 / 25 := by simp [f, xBark]; norm_num
    have hdx : ‖xk - xBark‖ ^ 2 = 1 / 25 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [xk, xBark]; norm_num
    simp [hfxk, hfxB, hdx]; norm_num
  refine ⟨hparam, hf_cd, fun x _ y _ ↦ by rw [hgrad x, hgrad y, one_mul], hxk_box, ?_, by norm_num⟩
  rw [isPGLineSearchStep_def]
  exact ⟨⟨by norm_num, by norm_num⟩, hprox, hdec, fun m' hm' ↦ absurd hm' (Nat.not_lt_zero m')⟩

end Remark41

/-! ### Lemma 4.1: Well-Definedness of the Inexact Newton Step -/

section Lemma41

/-- **Lemma 4.1(i)** (`main.tex:635, 645-654`): under `SwitchCond B xk xBark`, `xk ∈ boxSet l u`,
`xk ≠ xBark`, `xBark ∈ prox_{μBar⁻¹ g}(xk - μBar⁻¹ ∇f(xk))`, `0 < μBar`, `0 < b₁`, and
`MatrixGeScalarId Gk (b₁ * ‖μBar • (xk - xBark)‖ ^ σ)`, the subproblem objective `ThetaFun`
has a unique global minimizer `yHat ∈ PiMap B l u xk` with `yHat ≠ xk`, and for all `y` in a
ball around `yHat`, `y - μBar⁻¹ • R_k(y)` satisfies `\eqref{inexact-cond1}`–`\eqref{inexact-cond2}`
(`IsInexactNewtonCond`). -/
theorem well_defined_i {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u : EuclideanSpace ℝ (Fin n)} {b₁ σ ς μBar : ℝ} (hb₁ : 0 < b₁) (hμBar : 0 < μBar)
    {xk xBark : EuclideanSpace ℝ (Fin n)} {Gk : Matrix (Fin n) (Fin n) ℝ}
    (hxk : xk ∈ boxSet l u) (hne : xk ≠ xBark) (hsw : SwitchCond B xk xBark)
    (hxBark : xBark ∈ proxMap (regFun B lam1 lam2 l u) μBar⁻¹ (xk - μBar⁻¹ • gradMap f xk))
    (hGk : MatrixGeScalarId Gk (b₁ * ‖μBar • (xk - xBark)‖ ^ σ)) :
    ∃ yHat ∈ PiMap B l u xk,
      yHat ≠ xk ∧
      (∀ y : EuclideanSpace ℝ (Fin n),
        ThetaFun f (PiMap B l u xk) xk Gk yHat ≤ ThetaFun f (PiMap B l u xk) xk Gk y) ∧
      (∀ y ≠ yHat,
        ThetaFun f (PiMap B l u xk) xk Gk yHat < ThetaFun f (PiMap B l u xk) xk Gk y) ∧
      ∃ δ > (0 : ℝ), ∀ y ∈ Metric.ball yHat δ,
        IsInexactNewtonCond f B l u b₁ σ ς μBar xk xBark
          (y - μBar⁻¹ • SubpKKTResidual f (PiMap B l u xk) μBar xk Gk y) Gk := by
  let PiSet := PiMap B l u xk
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    f xk + ⟪gradMap f xk, w - xk⟫_ℝ +
      (1 / 2 : ℝ) * ⟪w - xk, (Matrix.toEuclideanLin Gk) (w - xk)⟫_ℝ
  have hGk_symm : Gk.IsSymm := hGk.isSymm
  let c : ℝ := b₁ * ‖μBar • (xk - xBark)‖ ^ σ
  have hr_pos : 0 < ‖μBar • (xk - xBark)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hμBar.le]; exact mul_pos hμBar (norm_sub_pos_iff.mpr hne)
  have hc_pos : 0 < c := mul_pos hb₁ (Real.rpow_pos_of_pos hr_pos σ)
  let G_op : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (Matrix.toEuclideanLin Gk) (y - xk) + gradMap f xk
  have hG_sub : ∀ u v : EuclideanSpace ℝ (Fin n),
      G_op u - G_op v = (Matrix.toEuclideanLin Gk) (u - v) := fun u v ↦ by
    dsimp [G_op]; rw [add_sub_add_right_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
  obtain ⟨yHat, hyHat_vi, -⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      ⟨xk, self_mem_PiMap hxk⟩ (isClosed_PiMap B l u xk).isComplete (convex_PiMap B l u xk)
      hc_pos (le_max_right ‖Gk‖ c)
      (fun u _ v _ ↦ by rw [hG_sub, real_inner_comm]; exact hGk.le_inner (u - v))
      (fun u _ v _ ↦ by
        rw [hG_sub]
        exact (norm_toEuclideanLin_le Gk (u - v)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  have hyHat_Pi : yHat ∈ PiSet := hyHat_vi.mem
  have hyHat_ne : yHat ≠ xk := by
    intro heq; subst heq
    have hproj_x : yHat = Optimization.metricProj PiSet (yHat - μBar⁻¹ • gradMap f yHat) := by
      rw [Optimization.eq_metricProj_iff ⟨yHat, self_mem_PiMap hxk⟩
        (isClosed_PiMap B l u yHat) (convex_PiMap B l u yHat)]
      refine ⟨self_mem_PiMap hxk, fun y hy ↦ ?_⟩
      rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left]
      have h0 := hyHat_vi.inner_nonneg hy
      dsimp [G_op] at h0; rw [sub_self, map_zero, zero_add] at h0; nlinarith [inv_pos.mpr hμBar]
    exact hne (hproj_x.trans (remark_hybrid_iii B hlam1 hlam2 hxk hsw hμBar hxBark).1.symm)
  have hq_diff : ∀ y ∈ PiSet, q yHat + (c / 2) * ‖y - yHat‖ ^ 2 ≤ q y := fun y hy ↦ by
    dsimp only [q]
    have hsym_fn := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hGk_symm)
    have hsym1 : ⟪y - yHat, (Matrix.toEuclideanLin Gk) (yHat - xk)⟫_ℝ =
        ⟪yHat - xk, (Matrix.toEuclideanLin Gk) (y - yHat)⟫_ℝ := by rw [real_inner_comm, hsym_fn]
    have hvi := hyHat_vi.inner_nonneg hy
    dsimp [G_op] at hvi; rw [inner_add_left, hsym_fn (yHat - xk) (y - yHat)] at hvi
    have hid : y - xk = (yHat - xk) + (y - yHat) := by abel
    have hle_G := hGk.le_inner (y - yHat)
    rw [hid, inner_add_right, map_add, inner_add_left, inner_add_right, inner_add_right, hsym1]
    linarith
  have hmin_all : ∀ y, ThetaFun f PiSet xk Gk yHat ≤ ThetaFun f PiSet xk Gk y := fun y ↦ by
    by_cases hy : y ∈ PiSet
    · rw [thetaFun_of_mem f xk Gk hyHat_Pi, thetaFun_of_mem f xk Gk hy, EReal.coe_le_coe_iff]
      have hq := hq_diff y hy; dsimp only [q] at hq
      have hnonneg : 0 ≤ (c / 2) * ‖y - yHat‖ ^ 2 := by positivity
      linarith
    · rw [thetaFun_of_notMem f xk Gk hy]; exact le_top
  have hmin_strict : ∀ y ≠ yHat,
      ThetaFun f PiSet xk Gk yHat < ThetaFun f PiSet xk Gk y := fun y hy_ne ↦ by
    by_cases hy : y ∈ PiSet
    · rw [thetaFun_of_mem f xk Gk hyHat_Pi, thetaFun_of_mem f xk Gk hy, EReal.coe_lt_coe_iff]
      have hq := hq_diff y hy; dsimp only [q] at hq
      have hpos : 0 < (c / 2) * ‖y - yHat‖ ^ 2 :=
        mul_pos (half_pos hc_pos) (sq_pos_of_pos (norm_sub_pos_iff.mpr hy_ne))
      linarith
    · rw [thetaFun_of_mem f xk Gk hyHat_Pi, thetaFun_of_notMem f xk Gk hy]
      exact EReal.coe_lt_top _
  have hL := continuous_toEuclideanLin Gk
  have hq_cont : Continuous q := (continuous_const.add
    (continuous_const.inner (continuous_id.sub continuous_const))).add
    (continuous_const.mul ((continuous_id.sub continuous_const).inner
      (hL.comp (continuous_id.sub continuous_const))))
  have hq_gap : q yHat < q xk := by
    have hlt := hmin_strict xk hyHat_ne.symm
    rwa [thetaFun_of_mem f xk Gk hyHat_Pi, thetaFun_of_mem f xk Gk (self_mem_PiMap hxk),
      EReal.coe_lt_coe_iff] at hlt
  let R := SubpKKTResidual f PiSet μBar xk Gk
  have hR_yHat : R yHat = 0 := by
    dsimp [R]; rw [SubpKKTResidual_def]
    have hproj : Optimization.metricProj PiSet
        (yHat - μBar⁻¹ • ((Matrix.toEuclideanLin Gk) (yHat - xk) + gradMap f xk)) = yHat := by
      symm; rw [Optimization.eq_metricProj_iff ⟨xk, self_mem_PiMap hxk⟩
        (isClosed_PiMap B l u xk) (convex_PiMap B l u xk)]
      refine ⟨hyHat_Pi, fun y hy ↦ ?_⟩
      rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left]
      exact neg_nonpos.mpr (mul_nonneg (inv_pos.mpr hμBar).le (hyHat_vi.inner_nonneg hy))
    rw [hproj, sub_self, smul_zero]
  have hR_cont : Continuous R := by
    rw [show R = fun y ↦ μBar • (y - Optimization.metricProj PiSet
        (y - μBar⁻¹ • ((Matrix.toEuclideanLin Gk) (y - xk) + gradMap f xk))) from
      funext fun y ↦ SubpKKTResidual_def f PiSet μBar xk Gk y]
    exact (continuous_id.sub ((Optimization.continuous_metricProj PiSet).comp
      (continuous_id.sub (((hL.comp (continuous_id.sub continuous_const)).add
        continuous_const).const_smul μBar⁻¹)))).const_smul μBar
  let z_map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ y - μBar⁻¹ • R y
  have hz_cont : Continuous z_map := continuous_id.sub (hR_cont.const_smul μBar⁻¹)
  have hz_yHat : z_map yHat = yHat := by dsimp [z_map]; rw [hR_yHat, smul_zero, sub_zero]
  have hζ_cont : Continuous (fun y ↦ R y - μBar⁻¹ • (Matrix.toEuclideanLin Gk) (R y)) :=
    hR_cont.sub ((hL.comp hR_cont).const_smul μBar⁻¹)
  have htol : 0 < (min μBar⁻¹ 1 / 2) *
      min ‖μBar • (xk - xBark)‖ (‖μBar • (xk - xBark)‖ ^ (1 + ς)) :=
    mul_pos (by positivity) (lt_min hr_pos (Real.rpow_pos_of_pos hr_pos _))
  have hev1 : ∀ᶠ y in 𝓝 yHat, q (z_map y) ≤ q xk :=
    (show Tendsto (fun y ↦ q (z_map y)) (𝓝 yHat) (𝓝 (q yHat)) by
      simpa [hz_yHat, Function.comp_def] using (hq_cont.comp hz_cont).tendsto yHat).eventually
      (Iic_mem_nhds hq_gap)
  have hev2 : ∀ᶠ y in 𝓝 yHat,
      ‖R y - μBar⁻¹ • (Matrix.toEuclideanLin Gk) (R y)‖ ≤
        (min μBar⁻¹ 1 / 2) *
          min ‖μBar • (xk - xBark)‖ (‖μBar • (xk - xBark)‖ ^ (1 + ς)) := by
    have h0 : R yHat - μBar⁻¹ • (Matrix.toEuclideanLin Gk) (R yHat) = 0 := by
      rw [hR_yHat, map_zero, smul_zero, sub_zero]
    exact (show Tendsto (fun y ↦ ‖R y - μBar⁻¹ • (Matrix.toEuclideanLin Gk) (R y)‖)
      (𝓝 yHat) (𝓝 0) by simpa [h0] using hζ_cont.norm.tendsto yHat).eventually
      (Iic_mem_nhds htol)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and hev2)
  refine ⟨yHat, hyHat_Pi, hyHat_ne, hmin_all, hmin_strict, δ, hδ, fun y hy ↦ ?_⟩
  obtain ⟨hq_le, hζ_bd⟩ := hball y hy
  have hz_Pi : z_map y ∈ PiSet := by
    change y - μBar⁻¹ • R y ∈ PiSet
    rw [show R y = SubpKKTResidual f PiSet μBar xk Gk y from rfl,
      sub_inv_smul_subpKKTResidual f PiSet hμBar xk Gk y]
    exact metricProj_PiMap_mem B hxk _
  rw [isInexactNewtonCond_def]
  refine ⟨hGk, ?_, R y - μBar⁻¹ • (Matrix.toEuclideanLin Gk) (R y), ?_, hζ_bd⟩
  · rw [thetaFun_of_mem f xk Gk hz_Pi, thetaFun_of_mem f xk Gk (self_mem_PiMap hxk),
      ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact sub_nonpos.mpr hq_le
  · rw [mem_innerLimitingSubdiff_thetaFun_iff f B l u xk hGk_symm]
    have hnc := Rk_mem_normalCone_subp f B hxk hμBar Gk y
    rwa [show R y - μBar⁻¹ • (Matrix.toEuclideanLin Gk) (R y) -
        (gradMap f xk + (Matrix.toEuclideanLin Gk) (z_map y - xk)) =
        R y - ((Matrix.toEuclideanLin Gk) (y - xk) + gradMap f xk) by
      dsimp [z_map]
      rw [show (y - μBar⁻¹ • R y) - xk = (y - xk) - μBar⁻¹ • R y by abel, map_sub, map_smul]; abel]

/-- **Lemma 4.1(ii)** (`main.tex:637, 656-664`): under `IsInexactNewtonCond`, `SwitchCond`,
`xBark ∈ prox`, `xk ∈ boxSet`, `xk ≠ xBark`, `0 < μBar`, `PGiPNParam`, `ContDiff ℝ 2 f`, and
`L₁`-Lipschitz `gradMap f` on `boxSet l u`, the Newton Armijo line search `\eqref{ls-NT}`
(`main.tex:593-595`) terminates at a unique minimal `tk : ℕ` satisfying
`β ^ tk ≥ min 1 (((1 - ϱ) * b₁ * β / L₁) * ‖μBar • (xk - xBark)‖ ^ σ)`. -/
theorem well_defined_ii {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)}
    {L₁ : ℝ} (hLip : ∀ x ∈ boxSet l u, ∀ y ∈ boxSet l u, ‖gradMap f x - gradMap f y‖ ≤ L₁ * ‖x - y‖)
    (hL₁ : 0 < L₁) {ε μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    (hparam : PGiPNParam ε μMin μMax τ α b₁ b₂ ϱ σ ς β) {μBar : ℝ} (hμBar : 0 < μBar)
    {xk xBark yk : EuclideanSpace ℝ (Fin n)} {Gk : Matrix (Fin n) (Fin n) ℝ}
    (hxk : xk ∈ boxSet l u) (hne : xk ≠ xBark) (hsw : SwitchCond B xk xBark)
    (hxBark : xBark ∈ proxMap (regFun B lam1 lam2 l u) μBar⁻¹ (xk - μBar⁻¹ • gradMap f xk))
    (hnewt : IsInexactNewtonCond f B l u b₁ σ ς μBar xk xBark yk Gk) :
    let dk := yk - xk
    ∃ tk : ℕ, IsNewtonLineSearchStep f ϱ β tk xk yk dk ∧
      min 1 (((1 - ϱ) * b₁ * β / L₁) * ‖μBar • (xk - xBark)‖ ^ σ) ≤ β ^ tk := by
  intro dk; classical
  rcases PGiPNParam_iff.mp hparam with ⟨_, _, _, _, _, hb₁, _, _, hϱ1, _, _, _, _, hβ0, hβ1⟩
  obtain ⟨hgrad_le, _, hseg, _⟩ :=
    remark_hybrid_ii B hlam1 hlam2 hb₁ hμBar hxk hne hsw hxBark hnewt
  have hdk_pos : 0 < ‖dk‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr (remark_hybrid_ii_ne B hlam1 hlam2 hxk hne hμBar hsw
      hxBark hnewt))
  have hsufficient : ∀ αs ∈ Set.Icc (0 : ℝ) 1,
      αs ≤ (1 - ϱ) * b₁ / L₁ * ‖μBar • (xk - xBark)‖ ^ σ →
      f (xk + αs • dk) ≤ f xk + ϱ * αs * ⟪gradMap f xk, dk⟫_ℝ := fun αs hαs_Icc hαs_bd ↦ by
    have hdesc := descent_on_boxSet hf hLip hxk (mem_PiMap_iff.mp (hseg αs hαs_Icc)).1
    rw [show (xk + αs • dk) - xk = αs • dk by abel, inner_smul_right, norm_smul,
      Real.norm_of_nonneg hαs_Icc.1, mul_pow] at hdesc
    have hgrad' : (1 - ϱ) * αs * ⟪gradMap f xk, dk⟫_ℝ ≤
        -((1 - ϱ) * αs * (b₁ / 2) * ‖μBar • (xk - xBark)‖ ^ σ * ‖dk‖ ^ 2) := by
      have h1 : 0 ≤ (1 - ϱ) * αs := mul_nonneg (by linarith) hαs_Icc.1
      nlinarith [hgrad_le]
    have hL₁_quad : (L₁ * αs / 2 - (1 - ϱ) * b₁ / 2 * ‖μBar • (xk - xBark)‖ ^ σ) *
        (αs * ‖dk‖ ^ 2) ≤ 0 := by
      have hcoef : L₁ * αs / 2 ≤ (1 - ϱ) * b₁ / 2 * ‖μBar • (xk - xBark)‖ ^ σ := by
        have hmul := mul_le_mul_of_nonneg_left hαs_bd hL₁.le
        rw [show L₁ * ((1 - ϱ) * b₁ / L₁ * ‖μBar • (xk - xBark)‖ ^ σ) =
          (1 - ϱ) * b₁ * ‖μBar • (xk - xBark)‖ ^ σ by field_simp [hL₁.ne']] at hmul
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hαs_Icc.1 hdk_pos.le)
    linarith
  let c₀ : ℝ := (1 - ϱ) * b₁ / L₁ * ‖μBar • (xk - xBark)‖ ^ σ
  have hr_pos : 0 < ‖μBar • (xk - xBark)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hμBar.le]; exact mul_pos hμBar (norm_sub_pos_iff.mpr hne)
  have hc₀_pos : 0 < c₀ :=
    mul_pos (div_pos (mul_pos (by linarith) hb₁) hL₁) (Real.rpow_pos_of_pos hr_pos σ)
  let P : ℕ → Prop := fun t ↦ f (xk + (β ^ t) • dk) ≤ f xk + ϱ * (β ^ t) * ⟪gradMap f xk, dk⟫_ℝ
  have hex : ∃ t : ℕ, P t := by
    obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hc₀_pos hβ1
    exact ⟨t, hsufficient (β ^ t) ⟨(pow_pos hβ0 t).le, pow_le_one₀ hβ0.le hβ1.le⟩ ht.le⟩
  let tk : ℕ := Nat.find hex
  refine ⟨tk, ?_, ?_⟩
  · rw [isNewtonLineSearchStep_def]
    exact ⟨rfl, Nat.find_spec hex, fun t' ht' ↦ Nat.find_min hex ht'⟩
  · rcases htk : tk with _ | t'
    · rw [pow_zero]; exact min_le_left _ _
    · have hnot := Nat.find_min hex (show t' < tk by rw [htk]; exact Nat.lt_succ_self t')
      have hgt : c₀ < β ^ t' := by
        by_contra hle; push Not at hle
        exact hnot (hsufficient (β ^ t') ⟨(pow_pos hβ0 t').le, pow_le_one₀ hβ0.le hβ1.le⟩ hle)
      calc min 1 (((1 - ϱ) * b₁ * β / L₁) * ‖μBar • (xk - xBark)‖ ^ σ)
          ≤ ((1 - ϱ) * b₁ * β / L₁) * ‖μBar • (xk - xBark)‖ ^ σ := min_le_right _ _
        _ = β * c₀ := by dsimp [c₀]; ring
        _ ≤ β * (β ^ t') := mul_le_mul_of_nonneg_left hgt.le hβ0.le
        _ = β ^ (t' + 1) := (pow_succ' β t').symm

/-- **Lemma 4.1(iii)** (`main.tex:639, 667-674`): under `IsInexactNewtonCond`, `SwitchCond`,
`xBark ∈ prox`, `xk ∈ boxSet`, `0 < μBar`, and `0 ≤ lam1, 0 ≤ lam2`,
`‖R_k(y^k)‖ ≤ (1 / 2) * min ‖r_k(x^k)‖ (‖r_k(x^k)‖ ^ (1 + ς))`. -/
theorem well_defined_iii {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u : EuclideanSpace ℝ (Fin n)} {b₁ σ ς μBar : ℝ} (hμBar : 0 < μBar)
    {xk xBark yk : EuclideanSpace ℝ (Fin n)} {Gk : Matrix (Fin n) (Fin n) ℝ}
    (hxk : xk ∈ boxSet l u) (hsw : SwitchCond B xk xBark)
    (hxBark : xBark ∈ proxMap (regFun B lam1 lam2 l u) μBar⁻¹ (xk - μBar⁻¹ • gradMap f xk))
    (hnewt : IsInexactNewtonCond f B l u b₁ σ ς μBar xk xBark yk Gk) :
    ‖SubpKKTResidual f (PiMap B l u xk) μBar xk Gk yk‖ ≤
      (1 / 2 : ℝ) * min ‖KKTResidual f (PiMap B l u xk) μBar xk‖
        (‖KKTResidual f (PiMap B l u xk) μBar xk‖ ^ (1 + ς)) := by
  let PiSet := PiMap B l u xk
  rw [isInexactNewtonCond_def] at hnewt
  rcases hnewt with ⟨hGk, _, ζ, hζ_mem, hζ_bd⟩
  rw [mem_innerLimitingSubdiff_thetaFun_iff f B l u xk hGk.isSymm] at hζ_mem
  have hyk_Pi : yk ∈ PiSet := (Optimization.mem_normalCone_iff.mp hζ_mem).1
  let g_y : EuclideanSpace ℝ (Fin n) := (Matrix.toEuclideanLin Gk) (yk - xk) + gradMap f xk
  have hyk_proj : yk = Optimization.metricProj PiSet (yk + ζ - g_y) := by
    rw [Optimization.eq_metricProj_iff ⟨xk, self_mem_PiMap hxk⟩
      (isClosed_PiMap B l u xk) (convex_PiMap B l u xk)]
    refine ⟨hyk_Pi, fun z hz ↦ ?_⟩
    have hnc := (Optimization.mem_normalCone_iff.mp hζ_mem).2 z hz
    rwa [show (yk + ζ - g_y) - yk = ζ - (gradMap f xk + (Matrix.toEuclideanLin Gk) (yk - xk)) by
      dsimp [g_y]; abel]
  have hdist1 : ‖yk - Optimization.metricProj PiSet (yk - g_y)‖ ≤ ‖ζ‖ := by
    rw [show yk - Optimization.metricProj PiSet (yk - g_y) =
      Optimization.metricProj PiSet (yk + ζ - g_y) - Optimization.metricProj PiSet (yk - g_y) by
      rw [← hyk_proj]]
    have hnonexp := (Optimization.lipschitzWith_one_metricProj PiSet).dist_le_mul
      (yk + ζ - g_y) (yk - g_y)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hnonexp
    rwa [show (yk + ζ - g_y) - (yk - g_y) = ζ by abel] at hnonexp
  have hnonexp_sra : min μBar⁻¹ 1 * ‖SubpKKTResidual f PiSet μBar xk Gk yk‖ ≤
      ‖yk - Optimization.metricProj PiSet (yk - g_y)‖ := by
    rw [SubpKKTResidual_def, norm_smul, Real.norm_of_nonneg hμBar.le]
    by_cases hμ1 : μBar ≤ 1
    · rw [min_eq_right ((one_le_inv₀ hμBar).mpr hμ1), one_mul]
      have hanti := Optimization.norm_metricProj_sub_smul_div_antitone (isClosed_PiMap B l u xk)
        (convex_PiMap B l u xk) hyk_Pi g_y zero_lt_one ((one_le_inv₀ hμBar).mpr hμ1)
      rw [div_one, div_eq_mul_inv, inv_inv, mul_comm] at hanti
      simpa only [one_smul, norm_sub_rev] using hanti
    · push Not at hμ1
      rw [min_eq_left (inv_le_one_of_one_le₀ hμ1.le), ← mul_assoc, inv_mul_cancel₀ hμBar.ne',
        one_mul]
      have hmono := Optimization.norm_metricProj_sub_smul_mono (isClosed_PiMap B l u xk)
        (convex_PiMap B l u xk) hyk_Pi g_y (inv_pos.mpr hμBar) (inv_le_one_of_one_le₀ hμ1.le)
      simpa only [one_smul, norm_sub_rev] using hmono
  have hr_eq := (remark_hybrid_iii B hlam1 hlam2 hxk hsw hμBar hxBark).2
  have hmul_le : min μBar⁻¹ 1 * ‖SubpKKTResidual f PiSet μBar xk Gk yk‖ ≤
      min μBar⁻¹ 1 * ((1 / 2 : ℝ) * min ‖KKTResidual f PiSet μBar xk‖
        (‖KKTResidual f PiSet μBar xk‖ ^ (1 + ς))) := by
    rw [hr_eq]
    calc min μBar⁻¹ 1 * ‖SubpKKTResidual f PiSet μBar xk Gk yk‖
        ≤ ‖yk - Optimization.metricProj PiSet (yk - g_y)‖ := hnonexp_sra
      _ ≤ ‖ζ‖ := hdist1
      _ ≤ (min μBar⁻¹ 1 / 2) *
            min ‖μBar • (xk - xBark)‖ (‖μBar • (xk - xBark)‖ ^ (1 + ς)) := hζ_bd
      _ = min μBar⁻¹ 1 * ((1 / 2 : ℝ) *
            min ‖μBar • (xk - xBark)‖ (‖μBar • (xk - xBark)‖ ^ (1 + ς))) := by ring
  exact le_of_mul_le_mul_left hmul_le (lt_min (inv_pos.mpr hμBar) zero_lt_one)

end Lemma41

/-! ### Well-Definedness of Algorithm 2 (PGiPN) Execution -/

section AlgorithmExecution

private theorem pgipn_step_exists {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)} {L₁ : ℝ}
    (hLip : ∀ x ∈ boxSet l u, ∀ y ∈ boxSet l u, ‖gradMap f x - gradMap f y‖ ≤ L₁ * ‖x - y‖)
    (hL₁ : 0 < L₁) {ε μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    (hparam : PGiPNParam ε μMin μMax τ α b₁ b₂ ϱ σ ς β)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ boxSet l u)
    {μk : ℝ} (hμk : μk ∈ Set.Icc μMin μMax) :
    ∃ s : ℕ × ℕ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        {w : EuclideanSpace ℝ (Fin n) // w ∈ boxSet l u} × ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsPGLineSearchStep f B lam1 lam2 l u μMin μMax τ α μk s.1 z s.2.2.1 ∧
      s.2.2.2.2.2.1 = μk * τ ^ s.1 ∧
      MatrixGeScalarId s.2.2.2.2.2.2 (b₁ * ‖s.2.2.2.2.2.1 • (z - s.2.2.1)‖ ^ σ) ∧
      (z ≠ s.2.2.1 → SwitchCond B z s.2.2.1 →
        IsInexactNewtonCond f B l u b₁ σ ς s.2.2.2.2.2.1 z s.2.2.1 s.2.2.2.1 s.2.2.2.2.2.2 ∧
        IsNewtonLineSearchStep f ϱ β s.2.1 z s.2.2.2.1 (s.2.2.2.1 - z) ∧
        s.2.2.2.2.1.1 = z + (β ^ s.2.1) • (s.2.2.2.1 - z)) ∧
      (z ≠ s.2.2.1 → ¬ SwitchCond B z s.2.2.1 → s.2.2.2.2.1.1 = s.2.2.1) := by
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, _, hτ, hα, hb₁, hb₂, _, _, _, _, _, _, hβ0, hβ1⟩
  obtain ⟨mk, xBark, hls⟩ :=
    pg_lineSearch_wellDefined hf B hlam1 hlam2 hLip hμMin hμk hτ hα hz
  let μBark : ℝ := μk * τ ^ mk
  have hμBark_pos : 0 < μBark := mul_pos (lt_of_lt_of_le hμMin hμk.1) (pow_pos (by linarith) _)
  have hprox := ((isPGLineSearchStep_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hls).2.1
  have hxBark_mem := mem_boxSet_of_mem_proxMap B lam1 lam2 ⟨z, hz⟩ hμBark_pos hprox
  have ⟨Gk, hGk⟩ : ∃ Gk : Matrix (Fin n) (Fin n) ℝ,
      MatrixGeScalarId Gk (b₁ * ‖μBark • (z - xBark)‖ ^ σ) := by
    by_cases hn : n = 0
    · subst hn; refine ⟨0, ?_⟩
      rw [matrixGeScalarId_def, Matrix.posSemidef_iff_dotProduct_mulVec]
      exact ⟨by rw [Matrix.isHermitian_iff_isSymm]; ext i; exact Fin.elim0 i, fun _ ↦ by simp⟩
    · let _ : NeZero n := ⟨hn⟩
      exact ⟨_, (hessApprox3_cond hf hb₁.le hb₂ σ μBark z xBark).1⟩
  by_cases hgo : z ≠ xBark ∧ SwitchCond B z xBark
  · obtain ⟨yHat, _, _, _, _, δ, hδ, hball⟩ :=
      well_defined_i B hlam1 hlam2 hb₁ hμBark_pos hz hgo.1 hgo.2 hprox hGk
    let yk := yHat - μBark⁻¹ • SubpKKTResidual f (PiMap B l u z) μBark z Gk yHat
    have hyk_cond := hball yHat (Metric.mem_ball_self hδ)
    obtain ⟨tk, hnt, _⟩ := well_defined_ii hf B hlam1 hlam2 hLip hL₁ hparam hμBark_pos hz
      hgo.1 hgo.2 hprox hyk_cond
    have hseg := (remark_hybrid_ii B hlam1 hlam2 hb₁ hμBark_pos hz hgo.1 hgo.2 hprox
      hyk_cond).2.2.1
    have hzNext : z + (β ^ tk) • (yk - z) ∈ boxSet l u :=
      (mem_PiMap_iff.mp (hseg (β ^ tk) ⟨(pow_pos hβ0 _).le, pow_le_one₀ hβ0.le hβ1.le⟩)).1
    exact ⟨(mk, tk, xBark, yk, ⟨_, hzNext⟩, μBark, Gk), hls, rfl, hGk,
      fun _ _ ↦ ⟨hyk_cond, hnt, rfl⟩, fun _ hnsw ↦ absurd hgo.2 hnsw⟩
  · refine ⟨(mk, 0, xBark, z, ⟨xBark, hxBark_mem⟩, μBark, Gk), hls, rfl, hGk,
      fun hne hsw ↦ absurd ⟨hne, hsw⟩ hgo, fun _ _ ↦ rfl⟩

/-- Existence of a well-defined PGiPN execution from any `x₀ ∈ boxSet l u` and any bounded step
sequence `μ k ∈ [μMin, μMax]`: either the algorithm stops at a first index `K` with
`μBar K * ‖x K - xBar K‖ ≤ ε`, or it generates an infinite non-terminating trajectory satisfying
steps (1a)–(2c) at every `k : ℕ`. -/
theorem exists_PGiPN_execution {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)}
    {ε μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    (hparam : PGiPNParam ε μMin μMax τ α b₁ b₂ ϱ σ ς β)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ boxSet l u)
    {μ : ℕ → ℝ} (hμ : ∀ k : ℕ, μ k ∈ Set.Icc μMin μMax) :
    ∃ (x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)) (μBar αSeq : ℕ → ℝ)
      (m t : ℕ → ℕ) (G : ℕ → Matrix (Fin n) (Fin n) ℝ),
      x 0 = x₀ ∧
      (∀ k : ℕ, x k ∈ boxSet l u) ∧
      (∀ k : ℕ,
        IsPGLineSearchStep f B lam1 lam2 l u μMin μMax τ α (μ k) (m k) (x k) (xBar k) ∧
        μBar k = μ k * τ ^ m k ∧
        MatrixGeScalarId (G k) (b₁ * ‖μBar k • (x k - xBar k)‖ ^ σ)) ∧
      ((∃ K : ℕ,
          (∀ k < K, ε < μBar k * ‖x k - xBar k‖) ∧
          (∀ k < K,
            (SwitchCond B (x k) (xBar k) →
              IsInexactNewtonCond f B l u b₁ σ ς (μBar k) (x k) (xBar k) (y k) (G k) ∧
              IsNewtonLineSearchStep f ϱ β (t k) (x k) (y k) (d k) ∧
              αSeq k = β ^ t k ∧ x (k + 1) = x k + αSeq k • d k) ∧
            (¬ SwitchCond B (x k) (xBar k) → x (k + 1) = xBar k)) ∧
          μBar K * ‖x K - xBar K‖ ≤ ε) ∨
       (∀ k : ℕ,
          ε < μBar k * ‖x k - xBar k‖ ∧ x k ≠ xBar k ∧
          (SwitchCond B (x k) (xBar k) →
            IsInexactNewtonCond f B l u b₁ σ ς (μBar k) (x k) (xBar k) (y k) (G k) ∧
            IsNewtonLineSearchStep f ϱ β (t k) (x k) (y k) (d k) ∧
            αSeq k = β ^ t k ∧ x (k + 1) = x k + αSeq k • d k) ∧
          (¬ SwitchCond B (x k) (xBar k) → x (k + 1) = xBar k))) := by
  classical
  obtain ⟨L₁, hL₁, hLip⟩ := exists_lipschitzGrad_on_boxSet hf l u
  let Box := {z : EuclideanSpace ℝ (Fin n) // z ∈ boxSet l u}
  let hex (k : ℕ) (z : Box) := pgipn_step_exists hf B hlam1 hlam2 hLip hL₁ hparam z.2 (hμ k)
  let state : ℕ → Box := Nat.rec ⟨x₀, hx₀⟩ fun k z ↦ (Classical.choose (hex k z)).2.2.2.2.1
  let step (k : ℕ) := Classical.choose (hex k (state k))
  let hspec (k : ℕ) := Classical.choose_spec (hex k (state k))
  let x (k : ℕ) := (state k).1
  let xBar (k : ℕ) := (step k).2.2.1
  let y (k : ℕ) := (step k).2.2.2.1
  let d (k : ℕ) := y k - x k
  let μBar (k : ℕ) := (step k).2.2.2.2.2.1
  let m (k : ℕ) := (step k).1
  let t (k : ℕ) := (step k).2.1
  let αSeq (k : ℕ) := β ^ t k
  let G (k : ℕ) := (step k).2.2.2.2.2.2
  have hstep_ok : ∀ k, ε < μBar k * ‖x k - xBar k‖ → x k ≠ xBar k ∧
      (SwitchCond B (x k) (xBar k) →
        IsInexactNewtonCond f B l u b₁ σ ς (μBar k) (x k) (xBar k) (y k) (G k) ∧
        IsNewtonLineSearchStep f ϱ β (t k) (x k) (y k) (d k) ∧
        αSeq k = β ^ t k ∧ x (k + 1) = x k + αSeq k • d k) ∧
      (¬ SwitchCond B (x k) (xBar k) → x (k + 1) = xBar k) := fun k hk_gt ↦ by
    have hne : x k ≠ xBar k := fun heq ↦ by
      rw [heq, sub_self, norm_zero, mul_zero] at hk_gt
      linarith [(PGiPNParam_iff.mp hparam).1]
    have hx_next : x (k + 1) = (step k).2.2.2.2.1.1 := rfl
    refine ⟨hne, fun hsw ↦ ?_, fun hnsw ↦ hx_next.trans ((hspec k).2.2.2.2 hne hnsw)⟩
    obtain ⟨hnw, hlsn, hz_eq⟩ := (hspec k).2.2.2.1 hne hsw
    exact ⟨hnw, hlsn, rfl, hx_next.trans hz_eq⟩
  refine ⟨x, xBar, y, d, μBar, αSeq, m, t, G, rfl, fun k ↦ (state k).2,
    fun k ↦ ⟨(hspec k).1, (hspec k).2.1, (hspec k).2.2.1⟩, ?_⟩
  by_cases hstop : ∃ K : ℕ, μBar K * ‖x K - xBar K‖ ≤ ε
  · refine Or.inl ⟨Nat.find hstop, fun k hk ↦ ?_, fun k hk ↦ ?_, Nat.find_spec hstop⟩
    · have := Nat.find_min hstop hk; push Not at this; exact this
    · have := Nat.find_min hstop hk; push Not at this; exact (hstep_ok k this).2
  · push Not at hstop
    exact Or.inr fun k ↦ ⟨hstop k, hstep_ok k (hstop k)⟩

/-- **Algorithm 2 execution under `ε = 0`**: starting from any `x₀ ∈ boxSet l u`, Algorithm 2
either terminates at some `K` yielding an `L`-stationary point `x K ∈ boxSet l u`, or produces an
infinite non-terminating sequence satisfying `IsPGiPNSeq`. -/
theorem exists_PGiPN_execution_eps_zero {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)}
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    (hparam : PGiPNParam 0 μMin μMax τ α b₁ b₂ ϱ σ ς β)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ boxSet l u)
    {μ : ℕ → ℝ} (hμ : ∀ k : ℕ, μ k ∈ Set.Icc μMin μMax) :
    ∃ (x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)) (μBar αSeq : ℕ → ℝ)
      (m t : ℕ → ℕ) (G : ℕ → Matrix (Fin n) (Fin n) ℝ),
      x 0 = x₀ ∧
      ((∃ K : ℕ, x K ∈ boxSet l u ∧ IsLStationary f (regFun B lam1 lam2 l u) (x K)) ∨
        IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β x xBar y d μ μBar αSeq m t G) := by
  obtain ⟨x, xBar, y, d, μBar, αSeq, m, t, G, hx0, hbox, hpg, hcase⟩ :=
    exists_PGiPN_execution hf B hlam1 hlam2 hparam hx₀ hμ
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, _, hτ, _⟩
  refine ⟨x, xBar, y, d, μBar, αSeq, m, t, G, hx0, ?_⟩
  rcases hcase with ⟨K, _, _, hstop⟩ | hinf
  · refine Or.inl ⟨K, hbox K, ?_⟩
    obtain ⟨hls, hμBar_eq, _⟩ := hpg K; rw [isPGLineSearchStep_def] at hls
    have hμBar_pos : 0 < μBar K := by
      rw [hμBar_eq]; exact mul_pos (lt_of_lt_of_le hμMin hls.1.1) (pow_pos (by linarith) _)
    have heq : xBar K = x K := (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hstop hμBar_pos) (norm_nonneg _)))).symm
    rw [isLStationary_iff]
    exact ⟨μBar K, hμBar_pos, by simpa only [← hμBar_eq, heq] using hls.2.1⟩
  · refine Or.inr ?_; rw [isPGiPNSeq_def]
    exact ⟨hparam, hx0 ▸ hx₀, fun k ↦
      ⟨(hpg k).1, (hpg k).2.1, (hinf k).2.1, (hinf k).2.2.1, (hinf k).2.2.2⟩⟩

end AlgorithmExecution

/-! ### Proposition 4.1: Descent, Boundedness Below, and Newton Direction Bounds -/

section Proposition41

/-- Every iterate `x k` of an `IsPGiPNSeq` remains inside `boxSet l u`. -/
theorem IsPGiPNSeq.mem_boxSet {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Matrix (Fin p) (Fin n) ℝ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u : EuclideanSpace ℝ (Fin n)} {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G) :
    ∀ k : ℕ, x k ∈ boxSet l u := by
  rw [isPGiPNSeq_def] at hseq
  rcases hseq with ⟨hparam, hx0, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, _, hτ, _, hb₁, _, _, _, _, _, _, _, hβ0, hβ1⟩
  intro k
  induction k with
  | zero => exact hx0
  | succ k ih =>
    obtain ⟨hls, hμBar_eq, hne, hsw_imp, hnsw_imp⟩ := hstep k; rw [isPGLineSearchStep_def] at hls
    have hμBar_pos : 0 < μBar k := by
      rw [hμBar_eq]; exact mul_pos (lt_of_lt_of_le hμMin hls.1.1) (pow_pos (by linarith) _)
    have hxBar_box := mem_boxSet_of_mem_proxMap B lam1 lam2 ⟨x k, ih⟩ hμBar_pos (hμBar_eq ▸ hls.2.1)
    by_cases hsw : SwitchCond B (x k) (xBar k)
    · obtain ⟨hnewt, hnt, hα_eq, hx_next⟩ := hsw_imp hsw
      rw [isNewtonLineSearchStep_def] at hnt
      have hseg := (remark_hybrid_ii B hlam1 hlam2 hb₁ hμBar_pos ih hne hsw
        (hμBar_eq ▸ hls.2.1) hnewt).2.2.1
      rw [hx_next, hnt.1]
      exact (mem_PiMap_iff.mp (hseg (αSeq k) (hα_eq ▸
        ⟨(pow_pos hβ0 _).le, pow_le_one₀ hβ0.le hβ1.le⟩))).1
    · rw [hnsw_imp hsw]; exact hxBar_box

/-- Every proximal point `xBar k` of an `IsPGiPNSeq` lies in `boxSet l u`. -/
theorem IsPGiPNSeq.xBar_mem_boxSet {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Matrix (Fin p) (Fin n) ℝ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u : EuclideanSpace ℝ (Fin n)} {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G) :
    ∀ k : ℕ, xBar k ∈ boxSet l u := fun k ↦ by
  have hxk := hseq.mem_boxSet hlam1 hlam2 k
  rw [isPGiPNSeq_def] at hseq
  rcases hseq with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, _, hτ, _⟩
  obtain ⟨hls, hμBar_eq, _⟩ := hstep k; rw [isPGLineSearchStep_def] at hls
  have hμBar_pos : 0 < μBar k := by
    rw [hμBar_eq]; exact mul_pos (lt_of_lt_of_le hμMin hls.1.1) (pow_pos (by linarith) _)
  exact mem_boxSet_of_mem_proxMap B lam1 lam2 ⟨x k, hxk⟩ hμBar_pos (hμBar_eq ▸ hls.2.1)

/-- **Proposition 4.1(i)** (`\ref{xk-prop}(i)`, `main.tex:688, 696`): along any `IsPGiPNSeq` with
`ContDiff ℝ 2 f` and `0 ≤ lam1, 0 ≤ lam2`, `objFun` and `objReal` are strictly decreasing, and
`{objReal (x k)}` converges to a finite limit `FStar`. -/
theorem xk_prop_i {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)}
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G) :
    StrictAnti (fun k ↦ objFun f B lam1 lam2 l u (x k)) ∧
      StrictAnti (fun k ↦ objReal f B lam1 lam2 (x k)) ∧
      ∃ FStar : ℝ, Tendsto (fun k ↦ objReal f B lam1 lam2 (x k)) atTop (𝓝 FStar) := by
  have hbox := hseq.mem_boxSet hlam1 hlam2
  rw [isPGiPNSeq_def] at hseq
  rcases hseq with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, _, hτ, hα, hb₁, _, hϱ0, _, _, _, _, _, hβ0, hβ1⟩
  have hstep_lt : ∀ k : ℕ, objReal f B lam1 lam2 (x (k + 1)) < objReal f B lam1 lam2 (x k) :=
    fun k ↦ by
    obtain ⟨hls, hμBar_eq, hne, hsw_imp, hnsw_imp⟩ := hstep k; rw [isPGLineSearchStep_def] at hls
    have hμBar_pos : 0 < μBar k := by
      rw [hμBar_eq]; exact mul_pos (lt_of_lt_of_le hμMin hls.1.1) (pow_pos (by linarith) _)
    by_cases hsw : SwitchCond B (x k) (xBar k)
    · obtain ⟨hnewt, hnt, hα_eq, hx_next⟩ := hsw_imp hsw
      rw [isNewtonLineSearchStep_def] at hnt
      obtain ⟨_, hneg, _, hg_le⟩ := remark_hybrid_ii B hlam1 hlam2 hb₁ hμBar_pos (hbox k) hne hsw
        (hμBar_eq ▸ hls.2.1) hnewt
      have hα_pos : 0 < αSeq k := by rw [hα_eq]; exact pow_pos hβ0 (t k)
      have hIcc : αSeq k ∈ Set.Icc (0 : ℝ) 1 :=
        hα_eq ▸ ⟨(pow_pos hβ0 _).le, pow_le_one₀ hβ0.le hβ1.le⟩
      have hf_lt : f (x (k + 1)) < f (x k) := by
        have hArm := hnt.2.1
        rw [← hα_eq, ← hx_next] at hArm
        have hgrad_neg : ⟪gradMap f (x k), d k⟫_ℝ < 0 := by
          rw [hnt.1]; exact (remark_hybrid_ii_le B (hbox k) hnewt).trans_lt hneg
        have hdrop : ϱ * αSeq k * ⟪gradMap f (x k), d k⟫_ℝ < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hϱ0 hα_pos) hgrad_neg
        linarith
      have hreg := hg_le (αSeq k) hIcc
      rw [← hnt.1, ← hx_next, regFun_of_mem B lam1 lam2 (hbox (k + 1)),
        regFun_of_mem B lam1 lam2 (hbox k), EReal.coe_le_coe_iff] at hreg
      rw [objReal_def, objReal_def]; linarith
    · have hx_next := hnsw_imp hsw
      have hdec := hls.2.2.1
      rw [← hx_next, objFun_of_mem f B lam1 lam2 (hbox (k + 1)),
        objFun_of_mem f B lam1 lam2 (hbox k), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hdec
      have hpos : 0 < (α / 2) * ‖x k - xBar k‖ ^ 2 :=
        mul_pos (half_pos hα) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
      rw [← hx_next] at hpos; linarith
  have hstrict_real : StrictAnti (fun k ↦ objReal f B lam1 lam2 (x k)) :=
    strictAnti_nat_of_succ_lt hstep_lt
  have hstrict_fun : StrictAnti (fun k ↦ objFun f B lam1 lam2 l u (x k)) :=
    strictAnti_nat_of_succ_lt fun k ↦ by
      rw [objFun_of_mem f B lam1 lam2 (hbox (k + 1)), objFun_of_mem f B lam1 lam2 (hbox k),
        EReal.coe_lt_coe_iff]
      exact hstep_lt k
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_boxSet l u).exists_isMinOn ⟨x 0, hbox 0⟩
    hf.continuous.continuousOn
  have hbdd : BddBelow (Set.range (fun k ↦ objReal f B lam1 lam2 (x k))) := by
    refine ⟨f z₀, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only; rw [objReal_def]
    have hf_le : f z₀ ≤ f (x k) := hz₀ (hbox k)
    have hnonneg : 0 ≤ lam1 * (EuclideanSpace.l0Norm (matMulLin B (x k)) : ℝ) +
        lam2 * (EuclideanSpace.l0Norm (x k) : ℝ) := by positivity
    linarith
  exact ⟨hstrict_fun, hstrict_real, _, tendsto_atTop_ciInf hstrict_real.antitone hbdd⟩

private theorem isPGiPNSeq_muBar_mem_Icc {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)}
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G) :
    (∀ k : ℕ, x k ∈ boxSet l u) ∧ (∀ k : ℕ, xBar k ∈ boxSet l u) ∧ 0 ≤ σ ∧
    ∃ L₁ > (0 : ℝ),
      (∀ a ∈ boxSet l u, ∀ b ∈ boxSet l u, ‖gradMap f a - gradMap f b‖ ≤ L₁ * ‖a - b‖) ∧
      μMin < max μMax (τ * (L₁ + α)) ∧
      ∀ k : ℕ, μBar k ∈ Set.Icc μMin (max μMax (τ * (L₁ + α))) := by
  have hbox := hseq.mem_boxSet hlam1 hlam2
  have hxBar := hseq.xBar_mem_boxSet hlam1 hlam2
  rw [isPGiPNSeq_def] at hseq
  rcases hseq with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, hμ_lt, hτ, _, _, _, _, _, hσ0, _⟩
  obtain ⟨L₁, hL₁, hLip⟩ := exists_lipschitzGrad_on_boxSet hf l u
  refine ⟨hbox, hxBar, hσ0.le, L₁, hL₁, hLip, lt_of_lt_of_le hμ_lt (le_max_left _ _),
    fun k ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨hls, hμBar_eq, _⟩ := hstep k; rw [isPGLineSearchStep_def] at hls
    have hpow : (1 : ℝ) ≤ τ ^ m k := one_le_pow₀ (by linarith)
    calc μMin ≤ μ k * 1 := by linarith [hls.1.1]
      _ ≤ μ k * τ ^ m k := mul_le_mul_of_nonneg_left hpow (by linarith [hls.1.1])
      _ = μBar k := hμBar_eq.symm
  · obtain ⟨hls, hμBar_eq, _⟩ := hstep k
    exact (pg_lineSearch_muBar_sharp_bound hf B hlam1 hlam2 hLip hμMin hτ (hbox k) hls
      hμBar_eq).2

/-- **Proposition 4.1(ii)** (`\ref{xk-prop}(ii)`, `main.tex:690, 699-700`): under `IsPGiPNSeq`,
`ContDiff ℝ 2 f`, `0 < lam1, 0 < lam2`, and `l ≤ 0 ≤ u`, there exists `ν > 0` uniformly bounding
below every nonzero entry of `B x̄^k` and `x̄^k` for all `k : ℕ`. -/
theorem xk_prop_ii {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G) :
    ∃ ν > (0 : ℝ), ∀ k : ℕ,
      (ν : WithTop ℝ) ≤ minNzAbs (matMulLin B (xBar k)) ∧
      (ν : WithTop ℝ) ≤ minNzAbs (xBar k) ∧
      (∀ i, (matMulLin B (xBar k)) i ≠ 0 → ν ≤ |(matMulLin B (xBar k)) i|) ∧
      (∀ i, (xBar k) i ≠ 0 → ν ≤ |(xBar k) i|) := by
  obtain ⟨hbox, _, _, L₁, _, _, hμTil_gt, hμBar_mem⟩ :=
    isPGiPNSeq_muBar_mem_Icc hf B hlam1.le hlam2.le hseq
  rw [isPGiPNSeq_def] at hseq
  rcases hseq with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, _⟩
  obtain ⟨Rx_raw, hRx⟩ := (isCompact_boxSet l u).isBounded.exists_norm_le
  obtain ⟨zg, _, hzg⟩ := (isCompact_boxSet l u).exists_isMaxOn ⟨x 0, hbox 0⟩
    (continuous_gradMap (hf.of_le (by decide))).norm.continuousOn
  let R : ℝ := max Rx_raw 0 + μMin⁻¹ * max ‖gradMap f zg‖ 0
  obtain ⟨ν, hν, hbound⟩ := exists_lower_bound_proxMap_split B hlam1 hlam2 hl hu
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) hμMin hμTil_gt
  refine ⟨ν, hν, fun k ↦ ?_⟩
  obtain ⟨hls, hμBar_eq, _⟩ := hstep k; rw [isPGLineSearchStep_def] at hls
  have hz_mem : x k - (μBar k)⁻¹ • gradMap f (x k) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_le : ‖x k‖ ≤ max Rx_raw 0 := (hRx (x k) (hbox k)).trans (le_max_left _ _)
    have hg_le : ‖gradMap f (x k)‖ ≤ max ‖gradMap f zg‖ 0 := (hzg (hbox k)).trans (le_max_left _ _)
    have hμBar_pos : 0 < μBar k := lt_of_lt_of_le hμMin (hμBar_mem k).1
    calc ‖x k - (μBar k)⁻¹ • gradMap f (x k)‖
        ≤ ‖x k‖ + (μBar k)⁻¹ * ‖gradMap f (x k)‖ := by
            grw [norm_sub_le, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hμBar_pos).le]
      _ ≤ R := add_le_add hx_le (mul_le_mul (inv_anti₀ hμMin (hμBar_mem k).1) hg_le
          (norm_nonneg _) (inv_pos.mpr hμMin).le)
  have hsplit := hbound (xBar k) ⟨x k - (μBar k)⁻¹ • gradMap f (x k), hz_mem, μBar k,
    hμBar_mem k, hμBar_eq ▸ hls.2.1⟩
  exact ⟨hsplit.1, hsplit.2, coe_le_minNzAbs_iff.mp hsplit.1, coe_le_minNzAbs_iff.mp hsplit.2⟩

/-- Uniform spectral-norm bound along an `IsPGiPNSeq` for `G_k = hessApprox1`. -/
theorem exists_hessApprox1_norm_bound_of_seq {m p n : ℕ} [NeZero m]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (_hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u : EuclideanSpace ℝ (Fin n)} {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox1 h A b f b₁ b₂ σ (μBar k) (x k) (xBar k)) :
    ∃ cBar > (0 : ℝ), ∀ k : ℕ, ‖G k‖ ≤ cBar := by
  obtain ⟨hx, hxBar, hσ0, L₁, _, _, _, hμBar⟩ := isPGiPNSeq_muBar_mem_Icc hf B hlam1 hlam2 hseq
  obtain ⟨cBar, hcBar, hbd⟩ := exists_norm_bound_hessApprox1 A b hf hh b₁ b₂ hσ0 μMin
    (max μMax (τ * (L₁ + α))) l u
  exact ⟨cBar, hcBar, fun k ↦ (hG k) ▸ hbd (x k) (hx k) (xBar k) (hxBar k) (μBar k) (hμBar k)⟩

/-- Uniform spectral-norm bound along an `IsPGiPNSeq` for `G_k = hessApprox2`. -/
theorem exists_hessApprox2_norm_bound_of_seq {m p n : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (_hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u : EuclideanSpace ℝ (Fin n)} {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox2 h A b b₁ σ (μBar k) (x k) (xBar k)) :
    ∃ cBar > (0 : ℝ), ∀ k : ℕ, ‖G k‖ ≤ cBar := by
  obtain ⟨hx, hxBar, hσ0, L₁, _, _, _, hμBar⟩ := isPGiPNSeq_muBar_mem_Icc hf B hlam1 hlam2 hseq
  obtain ⟨cBar, hcBar, hbd⟩ := exists_norm_bound_hessApprox2 A b hh b₁ hσ0 μMin
    (max μMax (τ * (L₁ + α))) l u
  exact ⟨cBar, hcBar, fun k ↦ (hG k) ▸ hbd (x k) (hx k) (xBar k) (hxBar k) (μBar k) (hμBar k)⟩

/-- Uniform spectral-norm bound along an `IsPGiPNSeq` for `G_k = hessApprox3`. -/
theorem exists_hessApprox3_norm_bound_of_seq {p n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u : EuclideanSpace ℝ (Fin n)} {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox3 f b₁ b₂ σ (μBar k) (x k) (xBar k)) :
    ∃ cBar > (0 : ℝ), ∀ k : ℕ, ‖G k‖ ≤ cBar := by
  obtain ⟨hx, hxBar, hσ0, L₁, _, _, _, hμBar⟩ := isPGiPNSeq_muBar_mem_Icc hf B hlam1 hlam2 hseq
  obtain ⟨cBar, hcBar, hbd⟩ := exists_norm_bound_hessApprox3 hf b₁ b₂ hσ0 μMin
    (max μMax (τ * (L₁ + α))) l u
  exact ⟨cBar, hcBar, fun k ↦ (hG k) ▸ hbd (x k) (hx k) (xBar k) (hxBar k) (μBar k) (hμBar k)⟩

/-- Combined uniform spectral-norm bound `\eqref{Gk-bound}` (`main.tex:705`) along an `IsPGiPNSeq`
for all three Hessian approximations `G_k^1, G_k^2, G_k^3`. -/
theorem exists_hessApprox_norm_bound {m p n : ℕ} [NeZero m] [NeZero n]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (_hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u : EuclideanSpace ℝ (Fin n)} {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G) :
    ∃ cBar > (0 : ℝ), ∀ k : ℕ,
      ‖hessApprox1 h A b f b₁ b₂ σ (μBar k) (x k) (xBar k)‖ ≤ cBar ∧
      ‖hessApprox2 h A b b₁ σ (μBar k) (x k) (xBar k)‖ ≤ cBar ∧
      ‖hessApprox3 f b₁ b₂ σ (μBar k) (x k) (xBar k)‖ ≤ cBar := by
  obtain ⟨hx, hxBar, hσ0, L₁, _, _, _, hμBar⟩ := isPGiPNSeq_muBar_mem_Icc hf B hlam1 hlam2 hseq
  obtain ⟨cBar, hcBar, hbd⟩ := exists_norm_bound_hessApprox123 A b hf hh b₁ b₂ hσ0 μMin
    (max μMax (τ * (L₁ + α))) l u
  exact ⟨cBar, hcBar, fun k ↦ hbd (x k) (hx k) (xBar k) (hxBar k) (μBar k) (hμBar k)⟩

/-- **Proposition 4.1(iii)** (`\ref{xk-prop}(iii)`, `main.tex:692, 703-730`): along any
`IsPGiPNSeq` with `ContDiff ℝ 2 f`, `0 ≤ lam1, 0 ≤ lam2`, and uniform bound
`‖G k‖ ≤ cBar` on `SwitchCond` steps, there exist `c₁, c₂ > 0` such that
`c₁ ‖r_k(x^k)‖ ≤ ‖d^k‖ ≤ c₂ ‖r_k(x^k)‖^{1 - σ}` for all Newton steps `k ∈ K₂`. -/
theorem xk_prop_iii {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)}
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ k : ℕ, SwitchCond B (x k) (xBar k) →
      c₁ * ‖KKTResidual f (PiMap B l u (x k)) (μBar k) (x k)‖ ≤ ‖d k‖ ∧
      ‖d k‖ ≤ c₂ * ‖KKTResidual f (PiMap B l u (x k)) (μBar k) (x k)‖ ^ (1 - σ) := by
  obtain ⟨hbox, _, _, L₁, _, _, hμTil_gt, hμBar_mem⟩ :=
    isPGiPNSeq_muBar_mem_Icc hf B hlam1 hlam2 hseq
  rw [isPGiPNSeq_def] at hseq
  rcases hseq with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, _, _, _, hb₁, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨cBar, hcBar_pos, hG_bd⟩ := hcBar
  let μTil : ℝ := max μMax (τ * (L₁ + α))
  have hμTil_pos : 0 < μTil := lt_trans hμMin hμTil_gt
  let c₁ : ℝ := 1 / (4 * μTil + 2 * cBar)
  let c₂ : ℝ := (3 / 2 : ℝ) * (1 + μMin⁻¹ * cBar) * b₁⁻¹
  refine ⟨c₁, c₂, by positivity, by positivity, fun k hsw ↦ ?_⟩
  obtain ⟨hls, hμBar_eq, hne, hsw_imp, _⟩ := hstep k
  obtain ⟨hnewt, hnt, _, _⟩ := hsw_imp hsw
  have hxk := hbox k
  have hμBar_pos : 0 < μBar k := lt_of_lt_of_le hμMin (hμBar_mem k).1
  have hdk_eq : d k = y k - x k := ((isNewtonLineSearchStep_def _ _ _ _ _ _ _).mp hnt).1
  rw [isPGLineSearchStep_def] at hls
  have hxBark_prox := hμBar_eq ▸ hls.2.1
  let PiSet := PiMap B l u (x k)
  let rk := KKTResidual f PiSet (μBar k) (x k)
  let Rk := SubpKKTResidual f PiSet (μBar k) (x k) (G k) (y k)
  have hR_half : ‖Rk‖ ≤ (1 / 2 : ℝ) * ‖rk‖ :=
    (well_defined_iii B hlam1 hlam2 hμBar_pos hxk hsw hxBark_prox hnewt).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hrk_eq : rk = μBar k • (x k - xBar k) :=
    (remark_hybrid_iii B hlam1 hlam2 hxk hsw hμBar_pos hxBark_prox).2
  let px := Optimization.metricProj PiSet (x k - (μBar k)⁻¹ • gradMap f (x k))
  let py := Optimization.metricProj PiSet
    (y k - (μBar k)⁻¹ • ((Matrix.toEuclideanLin (G k)) (y k - x k) + gradMap f (x k)))
  have hlow : c₁ * ‖rk‖ ≤ ‖d k‖ := by
    have hdiff_res : rk - Rk = μBar k • ((x k - y k) - (px - py)) := by
      dsimp [rk, Rk, px, py]; rw [KKTResidual_def, SubpKKTResidual_def, ← smul_sub]; congr 1; abel
    have hproj_lip : ‖px - py‖ ≤ ‖d k‖ + (μBar k)⁻¹ * (‖G k‖ * ‖d k‖) := by
      have hne1 := (Optimization.lipschitzWith_one_metricProj PiSet).dist_le_mul
        (x k - (μBar k)⁻¹ • gradMap f (x k))
        (y k - (μBar k)⁻¹ • ((Matrix.toEuclideanLin (G k)) (y k - x k) + gradMap f (x k)))
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hne1
      rw [show (x k - (μBar k)⁻¹ • gradMap f (x k)) - (y k - (μBar k)⁻¹ •
          ((Matrix.toEuclideanLin (G k)) (y k - x k) + gradMap f (x k))) =
          (x k - y k) + (μBar k)⁻¹ • ((Matrix.toEuclideanLin (G k)) (y k - x k)) by
        rw [smul_add]; abel] at hne1
      calc ‖px - py‖
          ≤ ‖(x k - y k) + (μBar k)⁻¹ • ((Matrix.toEuclideanLin (G k)) (y k - x k))‖ := hne1
        _ ≤ ‖x k - y k‖ + ‖(μBar k)⁻¹ • ((Matrix.toEuclideanLin (G k)) (y k - x k))‖ :=
            norm_add_le _ _
        _ = ‖d k‖ + (μBar k)⁻¹ * ‖(Matrix.toEuclideanLin (G k)) (y k - x k)‖ := by
            rw [hdk_eq, norm_sub_rev, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hμBar_pos).le]
        _ ≤ ‖d k‖ + (μBar k)⁻¹ * (‖G k‖ * ‖d k‖) := by
            gcongr; rw [hdk_eq]; exact norm_toEuclideanLin_le (G k) (y k - x k)
    have hnorm_diff : ‖rk - Rk‖ ≤ (2 * μTil + cBar) * ‖d k‖ := by
      rw [show rk - Rk = μBar k • ((x k - y k) - (px - py)) by
            dsimp [rk, Rk, px, py]; rw [KKTResidual_def, SubpKKTResidual_def, ← smul_sub]
            congr 1; abel,
          norm_smul, Real.norm_of_nonneg hμBar_pos.le]
      calc μBar k * ‖(x k - y k) - (px - py)‖
          ≤ μBar k * (‖x k - y k‖ + ‖px - py‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) hμBar_pos.le
        _ ≤ μBar k * (‖d k‖ + (‖d k‖ + (μBar k)⁻¹ * (‖G k‖ * ‖d k‖))) := by
            gcongr; rw [hdk_eq, norm_sub_rev]
        _ = (2 * μBar k + ‖G k‖) * ‖d k‖ := by field_simp [hμBar_pos.ne']; ring
        _ ≤ (2 * μTil + cBar) * ‖d k‖ := mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_left (hμBar_mem k).2 (by norm_num)) (hG_bd k hsw))
            (norm_nonneg _)
    have hhalf_le : (1 / 2 : ℝ) * ‖rk‖ ≤ (2 * μTil + cBar) * ‖d k‖ :=
      le_trans (by linarith [hR_half]) ((norm_sub_norm_le rk Rk).trans hnorm_diff)
    calc c₁ * ‖rk‖ = ((1 / 2 : ℝ) * ‖rk‖) / (2 * μTil + cBar) := by dsimp [c₁]; field_simp; ring
      _ ≤ ((2 * μTil + cBar) * ‖d k‖) / (2 * μTil + cBar) :=
          div_le_div_of_nonneg_right hhalf_le (by positivity)
      _ = ‖d k‖ := by field_simp [show 2 * μTil + cBar ≠ 0 by positivity]
  have hup : ‖d k‖ ≤ c₂ * ‖rk‖ ^ (1 - σ) := by
    have hpx_eq := (sub_inv_smul_kktResidual f PiSet hμBar_pos (x k)).symm
    have hpy_eq := (sub_inv_smul_subpKKTResidual f PiSet hμBar_pos (x k) (G k) (y k)).symm
    have hpx_Pi := metricProj_PiMap_mem B hxk (x k - (μBar k)⁻¹ • gradMap f (x k))
    have hpy_Pi := metricProj_PiMap_mem B hxk
      (y k - (μBar k)⁻¹ • ((Matrix.toEuclideanLin (G k)) (y k - x k) + gradMap f (x k)))
    have hnc_x : rk - gradMap f (x k) ∈ Optimization.normalCone PiSet px := by
      rw [Optimization.mem_normalCone_iff]; refine ⟨hpx_Pi, fun v hv ↦ ?_⟩
      have hvi := Optimization.inner_sub_metricProj_le_zero ⟨x k, self_mem_PiMap hxk⟩
        (isClosed_PiMap B l u (x k)) (convex_PiMap B l u (x k))
        (x k - (μBar k)⁻¹ • gradMap f (x k)) hv
      change ⟪(x k - (μBar k)⁻¹ • gradMap f (x k)) - px, v - px⟫_ℝ ≤ 0 at hvi
      rw [show (x k - (μBar k)⁻¹ • gradMap f (x k)) - px = (μBar k)⁻¹ • (rk - gradMap f (x k)) by
        dsimp only [px]; rw [hpx_eq, smul_sub]; abel, real_inner_smul_left] at hvi
      exact nonpos_of_mul_nonpos_right hvi (inv_pos.mpr hμBar_pos)
    have hnc_y : Rk - ((Matrix.toEuclideanLin (G k)) (y k - x k) + gradMap f (x k)) ∈
        Optimization.normalCone PiSet py := by
      dsimp only [py]; rw [hpy_eq]; exact Rk_mem_normalCone_subp f B hxk hμBar_pos (G k) (y k)
    have h1 := (Optimization.mem_normalCone_iff.mp hnc_x).2 py hpy_Pi
    have h2 := (Optimization.mem_normalCone_iff.mp hnc_y).2 px hpx_Pi
    rw [show px - py = -(py - px) by abel, inner_neg_right, ← hdk_eq] at h2
    have hmono : ⟪(rk - Rk) + (Matrix.toEuclideanLin (G k)) (d k), py - px⟫_ℝ ≤ 0 := by
      rw [show (rk - Rk) + (Matrix.toEuclideanLin (G k)) (d k) = (rk - gradMap f (x k)) -
        (Rk - ((Matrix.toEuclideanLin (G k)) (d k) + gradMap f (x k))) by abel, inner_sub_left]
      linarith
    rw [show py - px = d k + (μBar k)⁻¹ • (rk - Rk) by
      dsimp only [py, px]; rw [hpy_eq, hpx_eq, hdk_eq, smul_sub]; abel,
      inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq] at hmono
    have hpen_nn : 0 ≤ (μBar k)⁻¹ * ‖rk - Rk‖ ^ 2 := by positivity
    have hquad_le : ⟪d k, (Matrix.toEuclideanLin (G k)) (d k)⟫_ℝ ≤
        ⟪Rk - rk, d k⟫_ℝ + (μBar k)⁻¹ * ⟪(Matrix.toEuclideanLin (G k)) (d k), Rk - rk⟫_ℝ := by
      rw [real_inner_comm ((Matrix.toEuclideanLin (G k)) (d k)) (d k),
        show Rk - rk = -(rk - Rk) by abel, inner_neg_left, inner_neg_right]; linarith
    have hRdiff_bd : ‖Rk - rk‖ ≤ (3 / 2 : ℝ) * ‖rk‖ := by
      linarith [norm_sub_le Rk rk, hR_half]
    have hterm1 : ⟪Rk - rk, d k⟫_ℝ ≤ (3 / 2 : ℝ) * ‖rk‖ * ‖d k‖ :=
      (real_inner_le_norm (Rk - rk) (d k)).trans
        (mul_le_mul_of_nonneg_right hRdiff_bd (norm_nonneg _))
    have hterm2 : (μBar k)⁻¹ * ⟪(Matrix.toEuclideanLin (G k)) (d k), Rk - rk⟫_ℝ ≤
        μMin⁻¹ * (cBar * ‖d k‖ * ((3 / 2 : ℝ) * ‖rk‖)) :=
      (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans (mul_le_mul
        ((norm_toEuclideanLin_le (G k) (d k)).trans
          (mul_le_mul_of_nonneg_right (hG_bd k hsw) (norm_nonneg _)))
        hRdiff_bd (norm_nonneg _) (by positivity))) (inv_pos.mpr hμBar_pos).le).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hμMin (hμBar_mem k).1) (by positivity))
    have hlhs : b₁ * ‖rk‖ ^ σ * ‖d k‖ ^ 2 ≤ ⟪d k, (Matrix.toEuclideanLin (G k)) (d k)⟫_ℝ := by
      rw [isInexactNewtonCond_def] at hnewt; simpa only [← hrk_eq] using hnewt.1.le_inner (d k)
    have hrk_pos : 0 < ‖rk‖ := by
      rw [hrk_eq, norm_smul, Real.norm_of_nonneg hμBar_pos.le]
      exact mul_pos hμBar_pos (norm_sub_pos_iff.mpr hne)
    have hdk_pos : 0 < ‖d k‖ := by
      rw [hdk_eq]; exact norm_sub_pos_iff.mpr
        (remark_hybrid_ii_ne B hlam1 hlam2 hxk hne hμBar_pos hsw hxBark_prox hnewt)
    have hpow_pos : 0 < ‖rk‖ ^ σ := Real.rpow_pos_of_pos hrk_pos σ
    calc ‖d k‖ = (b₁ * ‖rk‖ ^ σ * ‖d k‖ ^ 2) / (b₁ * ‖rk‖ ^ σ * ‖d k‖) := by
          field_simp [hb₁.ne', hpow_pos.ne', hdk_pos.ne']
      _ ≤ ((3 / 2 : ℝ) * (1 + μMin⁻¹ * cBar) * ‖rk‖ * ‖d k‖) / (b₁ * ‖rk‖ ^ σ * ‖d k‖) :=
          div_le_div_of_nonneg_right (hlhs.trans (by linarith)) (by positivity)
      _ = c₂ * (‖rk‖ / ‖rk‖ ^ σ) := by
          dsimp [c₂]; field_simp [hb₁.ne', hpow_pos.ne', hdk_pos.ne']
      _ = c₂ * ‖rk‖ ^ (1 - σ) := by rw [Real.rpow_sub hrk_pos 1 σ, Real.rpow_one]
  exact ⟨hlow, hup⟩

end Proposition41

end Papers.arxiv_2312_15718
