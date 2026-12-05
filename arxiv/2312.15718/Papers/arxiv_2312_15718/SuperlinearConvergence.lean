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

public import Papers.arxiv_2312_15718.SupportIdentification
public import PaperLib.Optimization.TrustRegion.ConvergenceRate

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Optimization.TrustRegion.ProjectedGradient
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Superlinear Convergence Rate of PGiPN under Hölderian Error Bounds

Formalizes the second part of Section 5 of Wu–Pan–Yang (`arXiv:2312.15718v1`), establishing:

- **Second-order stationary set** (`secondOrderStatSet`, `isClosed_secondOrderStatSet`), the
  polyhedral **natural residual** (`naturalResidual`, `naturalResidual_eq_zero_iff`), and
  **Assumption 5.4** (`IsHolderErrorBoundAt`), guarded with `(secondOrderStatSet f PiStar).Nonempty`
  against Mathlib's `Metric.infDist · ∅ = 0` convention.
- **Sra Lemma 4 comparison & `\eqref{eq-errorbound}`** (`kktResidual_le_of_muBar_mem`,
  `eventually_infDist_secondOrderStatSet_le_kktResidual`): two-sided equivalence of
  `KKTResidual f PiStar μBar x` and `naturalResidual f PiStar x` for `μBar ∈ [μMin, μTil]`.
- **Regularized Hessian perturbation bounds `\eqref{first-regterm}`** (`hessErrorTerm`,
  `hessApprox3_error_eq_O_dist`, and the sharp repaired `hessApprox1_error_eq_O_dist` and
  `hessApprox2_error_eq_O_dist`).
- **Theorem 5.2** (`slconverge_of_hessErrorBound`, `slconverge_hessApprox3`,
  `slconverge_hessApprox1`, `slconverge_hessApprox2`): Q-superlinear convergence of order
  `q * (1 + σ)` for `q ∈ (1 / (1 + σ), 1]`, yielding both the explicit power-rate contraction and
  `Optimization.ConvergesQSuperlinearlyTo x xStar`, under standard Lean axioms.

## Source correspondence

Formalizes Assumption `\ref{ass4}`, `\eqref{eq-errorbound}` (`main.tex:953`),
`\eqref{first-regterm}` (`main.tex:961`), and Theorem `\ref{slconverge}` from `main.tex`
(L941–968).

## Formalization Notes

In `main.tex:960-962`, equation `\eqref{first-regterm}` claims
`\max\{\lambda_{\min}(\Lambda_k^1), \lambda_{\min}(\Lambda_k^2), \lambda_{\min}(\Lambda_k^3)\} =
O(\mathrm{dist}(x^k, \mathcal{X}^*))` for all three Hessian approximations under Assumption 5.4
alone, and uses it in Theorem 5.2 (`\ref{slconverge}`) via Liu et al. Theorem 4.3 (which
requires spectral-norm `O(\mathrm{dist}(x^k, \mathcal{X}^*))` control of `\Lambda_k`). For
`G_k^3`, `\Lambda_k^3` is a scalar multiple of the identity, so
`\|\Lambda_k^3\| = \lambda_{\min}(\Lambda_k^3) = O(\mathrm{dist}(x^k, \mathcal{X}^*))` holds
unconditionally (`hessApprox3_error_eq_O_dist`, `slconverge_hessApprox3`). For `G_k^1` and
`G_k^2` (`f(x) = h(Ax - b)`), `\nabla^2 f(z) = A^\top \nabla^2 h(Az - b) A \succeq 0` does not
imply `\nabla^2 h(Az - b) \succeq 0` (see `exists_hessMat_posSemidef_hessApprox1_ne_hessApprox2`),
and `HessianLipAssm f x` does not control `\nabla^2 h` orthogonal to `\mathrm{ran}(A)`. We
formalize the sharp repaired bounds `hessApprox{1,2}_error_eq_O_dist` and
`slconverge_hessApprox{1,2}` assuming local Lipschitzness of `hessMat h` near `A x^* - b` and
`(hessMat h (matMulLin A z - b)).PosSemidef` on `secondOrderStatSet f PiStar ∩ closedBall x* δ₀`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_15718

/-! ### Second-Order Stationary Set, Natural Residual, and Assumption 5.4 -/

section ErrorBoundDefs

/-- Set of second-order stationary points
`𝒳* = {x | -∇f(x) ∈ N_{Π_*}(x) ∧ ∇²f(x) ⪰ 0}` (`main.tex:942`). -/
def secondOrderStatSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiStar : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | -gradMap f x ∈ Optimization.normalCone PiStar x ∧ (hessMat f x).PosSemidef}

/-- Definitional unfolding of `secondOrderStatSet`. -/
theorem secondOrderStatSet_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiStar : Set (EuclideanSpace ℝ (Fin n))) :
    secondOrderStatSet f PiStar =
      {x | -gradMap f x ∈ Optimization.normalCone PiStar x ∧ (hessMat f x).PosSemidef} := by
  rfl

/-- Membership characterization for `secondOrderStatSet`. -/
@[simp]
theorem mem_secondOrderStatSet_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {PiStar : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ secondOrderStatSet f PiStar ↔
      -gradMap f x ∈ Optimization.normalCone PiStar x ∧ (hessMat f x).PosSemidef := by
  rw [secondOrderStatSet_def]; rfl

/-- When `f` is `C²` and `PiStar` is closed, `secondOrderStatSet f PiStar` is closed. -/
theorem isClosed_secondOrderStatSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {PiStar : Set (EuclideanSpace ℝ (Fin n))} (hclosed : IsClosed PiStar) :
    IsClosed (secondOrderStatSet f PiStar) := by
  have hcont_grad : Continuous (gradMap f) := continuous_gradMap (hf.of_le (by decide))
  have hcont_hess : Continuous (hessMat f) := continuous_hessMat hf
  have heq : secondOrderStatSet f PiStar =
      (PiStar ∩ ⋂ y ∈ PiStar, {x : EuclideanSpace ℝ (Fin n) |
        ⟪-gradMap f x, y - x⟫_ℝ ≤ 0}) ∩
      (⋂ v : Fin n → ℝ, {x : EuclideanSpace ℝ (Fin n) |
        0 ≤ v ⬝ᵥ (hessMat f x) *ᵥ v}) := by
    ext x
    simp only [mem_secondOrderStatSet_iff, Optimization.mem_normalCone_iff, mem_inter_iff,
      mem_iInter, mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec, star_trivial]
    exact ⟨fun ⟨⟨hx, hnc⟩, hpsd⟩ ↦ ⟨⟨hx, hnc⟩, hpsd.2⟩,
      fun ⟨⟨hx, hnc⟩, hq⟩ ↦ ⟨⟨hx, hnc⟩,
        Matrix.isHermitian_iff_isSymm.mpr (hessMat_isSymm hf x), hq⟩⟩
  rw [heq]
  refine (hclosed.inter (isClosed_biInter fun y _ ↦ ?_)).inter (isClosed_iInter fun v ↦ ?_)
  · exact isClosed_le (hcont_grad.neg.inner (continuous_const.sub continuous_id)) continuous_const
  · have hsum_cont : ∀ (s : Finset (Fin n)) (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ i ∈ s, Continuous (g i)) → Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hquad_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        v ⬝ᵥ (hessMat f x) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec]
      refine hsum_cont Finset.univ (fun i x ↦ v i * ∑ j : Fin n, (hessMat f x) i j * v j)
        fun i _ ↦ continuous_const.mul (hsum_cont Finset.univ _ fun j _ ↦ ?_)
      have hij : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact (hij.comp hcont_hess).mul continuous_const
    exact isClosed_le continuous_const hquad_cont

/-- Polyhedral natural residual `r(x) = x - proj_{Π_*}(x - ∇f(x))` (`main.tex:945`). -/
noncomputable def naturalResidual {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiStar : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x - Optimization.metricProj PiStar (x - gradMap f x)

/-- Definitional unfolding of `naturalResidual`. -/
theorem naturalResidual_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiStar : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    naturalResidual f PiStar x = x - Optimization.metricProj PiStar (x - gradMap f x) := by
  rfl

/-- For nonempty closed convex `PiStar`, `naturalResidual f PiStar x = 0` iff
`-gradMap f x ∈ Optimization.normalCone PiStar x`. -/
theorem naturalResidual_eq_zero_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {PiStar : Set (EuclideanSpace ℝ (Fin n))} (hne : PiStar.Nonempty)
    (hclosed : IsClosed PiStar) (hconv : Convex ℝ PiStar) {x : EuclideanSpace ℝ (Fin n)} :
    naturalResidual f PiStar x = 0 ↔ -gradMap f x ∈ Optimization.normalCone PiStar x := by
  rw [naturalResidual_def, sub_eq_zero, Optimization.eq_metricProj_iff hne hclosed hconv,
    Optimization.mem_normalCone_iff]
  simp only [sub_sub_cancel_left]

/-- **Assumption 5.4** (`\ref{ass4}`, `main.tex:944-947`): local Hölderian error bound (`q`-metric
subregularity of `naturalResidual f PiStar` at `xStar` with respect to
`secondOrderStatSet f PiStar`, guarded with `(secondOrderStatSet f PiStar).Nonempty`). -/
def IsHolderErrorBoundAt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiStar : Set (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n)) (q : ℝ) : Prop :=
  (secondOrderStatSet f PiStar).Nonempty ∧
    ∃ ε > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ x ∈ Metric.closedBall xStar ε ∩ PiStar,
      Metric.infDist x (secondOrderStatSet f PiStar) ≤ κ * ‖naturalResidual f PiStar x‖ ^ q

/-- Definitional unfolding of `IsHolderErrorBoundAt`. -/
theorem isHolderErrorBoundAt_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiStar : Set (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n)) (q : ℝ) :
    IsHolderErrorBoundAt f PiStar xStar q =
      ((secondOrderStatSet f PiStar).Nonempty ∧
        ∃ ε > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ x ∈ Metric.closedBall xStar ε ∩ PiStar,
          Metric.infDist x (secondOrderStatSet f PiStar) ≤ κ * ‖naturalResidual f PiStar x‖ ^ q) :=
  by rfl

/-- Characterization of `IsHolderErrorBoundAt`. -/
@[simp]
theorem isHolderErrorBoundAt_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {PiStar : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)} {q : ℝ} :
    IsHolderErrorBoundAt f PiStar xStar q ↔
      (secondOrderStatSet f PiStar).Nonempty ∧
        ∃ ε > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ x ∈ Metric.closedBall xStar ε ∩ PiStar,
          Metric.infDist x (secondOrderStatSet f PiStar) ≤ κ * ‖naturalResidual f PiStar x‖ ^ q :=
  by rw [isHolderErrorBoundAt_def]

end ErrorBoundDefs

/-! ### Sra Lemma 4 Residual Comparison and `\eqref{eq-errorbound}` -/

section ResidualComparison

/-- **Sra Lemma 4** (`main.tex:952`): for `μBar ∈ [μMin, μTil]` (`0 < μMin`) and `x ∈ PiStar`
(closed convex), `KKTResidual f PiStar μBar x` and `naturalResidual f PiStar x` are mutually
comparable up to constants depending only on `μMin` and `μTil`. -/
theorem kktResidual_le_of_muBar_mem {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {PiStar : Set (EuclideanSpace ℝ (Fin n))} (hclosed : IsClosed PiStar)
    (hconv : Convex ℝ PiStar) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ PiStar)
    {μMin μTil μBar : ℝ} (hμMin : 0 < μMin) (hμBar : μBar ∈ Set.Icc μMin μTil) :
    ‖KKTResidual f PiStar μBar x‖ ≤ max 1 μTil * ‖naturalResidual f PiStar x‖ ∧
      ‖naturalResidual f PiStar x‖ ≤ max 1 μMin⁻¹ * ‖KKTResidual f PiStar μBar x‖ := by
  have hμBar_pos : 0 < μBar := lt_of_lt_of_le hμMin hμBar.1
  have hμ_inv_pos : 0 < μBar⁻¹ := inv_pos.mpr hμBar_pos
  have hKKT_norm : ‖KKTResidual f PiStar μBar x‖ =
      μBar * ‖Optimization.metricProj PiStar (x - μBar⁻¹ • gradMap f x) - x‖ := by
    rw [KKTResidual_def, norm_smul, Real.norm_of_nonneg hμBar_pos.le, norm_sub_rev]
  have hnat_norm : ‖naturalResidual f PiStar x‖ =
      ‖Optimization.metricProj PiStar (x - (1 : ℝ) • gradMap f x) - x‖ := by
    rw [naturalResidual_def, one_smul, norm_sub_rev]
  rw [hKKT_norm, hnat_norm]
  by_cases hμ1 : μBar ≤ 1
  · have hinv_ge1 : 1 ≤ μBar⁻¹ := (one_le_inv₀ hμBar_pos).mpr hμ1
    have hanti := Optimization.norm_metricProj_sub_smul_div_antitone hclosed hconv hx (gradMap f x)
      one_pos hinv_ge1
    rw [div_one, div_eq_mul_inv, inv_inv, mul_comm] at hanti
    have hmono := Optimization.norm_metricProj_sub_smul_mono hclosed hconv hx (gradMap f x)
      one_pos hinv_ge1
    refine ⟨hanti.trans ?_, ?_⟩
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) μTil)
        (norm_nonneg _)
    · calc ‖Optimization.metricProj PiStar (x - (1 : ℝ) • gradMap f x) - x‖
          ≤ ‖Optimization.metricProj PiStar (x - μBar⁻¹ • gradMap f x) - x‖ := hmono
        _ = μBar⁻¹ *
              (μBar * ‖Optimization.metricProj PiStar (x - μBar⁻¹ • gradMap f x) - x‖) := by
              field_simp [hμBar_pos.ne']
        _ ≤ max 1 μMin⁻¹ * (μBar *
              ‖Optimization.metricProj PiStar (x - μBar⁻¹ • gradMap f x) - x‖) :=
              mul_le_mul_of_nonneg_right ((inv_anti₀ hμMin hμBar.1).trans (le_max_right _ _))
                (by positivity)
  · push Not at hμ1
    have hinv_le1 : μBar⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ1.le
    have hmono := Optimization.norm_metricProj_sub_smul_mono hclosed hconv hx (gradMap f x)
      hμ_inv_pos hinv_le1
    have hanti := Optimization.norm_metricProj_sub_smul_div_antitone hclosed hconv hx (gradMap f x)
      hμ_inv_pos hinv_le1
    rw [div_one, div_eq_mul_inv, inv_inv, mul_comm] at hanti
    refine ⟨?_, hanti.trans ?_⟩
    · calc μBar * ‖Optimization.metricProj PiStar (x - μBar⁻¹ • gradMap f x) - x‖
          ≤ μBar * ‖Optimization.metricProj PiStar (x - (1 : ℝ) • gradMap f x) - x‖ :=
              mul_le_mul_of_nonneg_left hmono hμBar_pos.le
        _ ≤ max 1 μTil * ‖Optimization.metricProj PiStar (x - (1 : ℝ) • gradMap f x) - x‖ :=
              mul_le_mul_of_nonneg_right (hμBar.2.trans (le_max_right _ _)) (norm_nonneg _)
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) μMin⁻¹)
        (by positivity)

/-- **Inequality `\eqref{eq-errorbound}`** (`main.tex:953-955`): along an `IsPGiPNSeq` converging
to `xStar` satisfying `IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q` (`0 < q`), there exists
`κHat > 0` such that `Metric.infDist (x k) (secondOrderStatSet f (PiMap B l u xStar)) ≤
κHat * ‖KKTResidual f (PiMap B l u (x k)) (μBar k) (x k)‖ ^ q` eventually. -/
theorem eventually_infDist_secondOrderStatSet_le_kktResidual {p n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto x atTop (𝓝 xStar))
    {q : ℝ} (hq : 0 < q) (hEB : IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q) :
    ∃ κHat > (0 : ℝ), ∀ᶠ k in atTop,
      Metric.infDist (x k) (secondOrderStatSet f (PiMap B l u xStar)) ≤
        κHat * ‖KKTResidual f (PiMap B l u (x k)) (μBar k) (x k)‖ ^ q := by
  let PiStar := PiMap B l u xStar
  obtain ⟨T, S, kBar, hstab, hcl⟩ := prop_supp hf B hlam1 hlam2 hl hu hseq hcBar
  have hxStar_cl : xStar ∈ Optimization.clusterSet x :=
    Optimization.mem_clusterSet_iff.mpr hx_lim.mapClusterPt
  have hPiStar_eq : PiStar = stablePi B l u T S := (hcl xStar hxStar_cl).2.2.1
  have hclosed_Pi : IsClosed PiStar := isClosed_PiMap B l u xStar
  have hconv_Pi : Convex ℝ PiStar := convex_PiMap B l u xStar
  obtain ⟨_, ε, hε, κ, hκ, hEB_bd⟩ := isHolderErrorBoundAt_iff.mp hEB
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  have hμMin_pos : 0 < μMin := (PGiPNParam_iff.mp hseq'.1).2.1
  obtain ⟨L₁, _, _, _, hμBar_mem⟩ := isPGiPNSeq_bounds hf B hlam1.le hlam2.le hseq
  let c_sra : ℝ := max 1 μMin⁻¹
  have hc_sra_pos : 0 < c_sra := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let κHat : ℝ := κ * c_sra ^ q
  refine ⟨κHat, mul_pos hκ (Real.rpow_pos_of_pos hc_sra_pos q), ?_⟩
  have hev_ball : ∀ᶠ k in atTop, x k ∈ Metric.closedBall xStar ε :=
    hx_lim.eventually (Metric.closedBall_mem_nhds xStar hε)
  filter_upwards [eventually_gt_atTop kBar, hev_ball] with k hk_gt hk_ball
  have hPik : PiMap B l u (x k) = PiStar := by
    rw [hPiStar_eq]; exact (hstab k hk_gt).2.2.2.2.2
  have hxk_Pi : x k ∈ PiStar := by
    rw [← hPik]; exact self_mem_PiMap (hseq.mem_boxSet hlam1.le hlam2.le k)
  have hsra := (kktResidual_le_of_muBar_mem f hclosed_Pi hconv_Pi hxk_Pi hμMin_pos
    (hμBar_mem k)).2
  have hpow : ‖naturalResidual f PiStar (x k)‖ ^ q ≤
      (c_sra * ‖KKTResidual f PiStar (μBar k) (x k)‖) ^ q :=
    Real.rpow_le_rpow (norm_nonneg _) hsra hq.le
  rw [Real.mul_rpow hc_sra_pos.le (norm_nonneg _)] at hpow
  have hEB_k := hEB_bd (x k) ⟨hk_ball, hxk_Pi⟩
  rw [hPik]
  calc Metric.infDist (x k) (secondOrderStatSet f PiStar)
      ≤ κ * ‖naturalResidual f PiStar (x k)‖ ^ q := hEB_k
    _ ≤ κ * (c_sra ^ q * ‖KKTResidual f PiStar (μBar k) (x k)‖ ^ q) :=
          mul_le_mul_of_nonneg_left hpow hκ.le
    _ = κHat * ‖KKTResidual f PiStar (μBar k) (x k)‖ ^ q := by dsimp [κHat]; ring

end ResidualComparison

/-! ### Regularized Hessian Perturbation Bounds `\eqref{first-regterm}` -/

section HessianErrorBounds

/-- Regularized Hessian error term
`Λ_k = G_k - ∇²f(x^k) - b₁ ‖μ̄_k (x^k - x̄^k)‖^σ I` (`main.tex:960`). -/
noncomputable def hessErrorTerm {n : ℕ} (G : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (x xBar : ℕ → EuclideanSpace ℝ (Fin n)) (μBar : ℕ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (b₁ σ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  G k - hessMat f (x k) -
    (b₁ * ‖μBar k • (x k - xBar k)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `hessErrorTerm`. -/
theorem hessErrorTerm_def {n : ℕ} (G : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (x xBar : ℕ → EuclideanSpace ℝ (Fin n)) (μBar : ℕ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (b₁ σ : ℝ) :
    hessErrorTerm G k x xBar μBar f b₁ σ =
      G k - hessMat f (x k) -
        (b₁ * ‖μBar k • (x k - xBar k)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

private theorem exists_local_lipschitz_ball {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {O : Set E} (hO : IsOpen O) {z : E} (hz : z ∈ O) {g : E → F}
    (hg : LocallyLipschitzOn O g) :
    ∃ r > (0 : ℝ), ∃ L ≥ (0 : ℝ), Metric.ball z r ⊆ O ∧
      ∀ a ∈ Metric.ball z r, ∀ b ∈ Metric.ball z r, dist (g a) (g b) ≤ L * dist a b := by
  obtain ⟨K, t, ht_mem, hK⟩ := hg hz
  have ht_nhds : t ∈ 𝓝 z := by rwa [hO.nhdsWithin_eq hz] at ht_mem
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hO.mem_nhds hz) ht_nhds)
  exact ⟨r, hr, (K : ℝ), K.coe_nonneg, fun y hy ↦ (hr_ball hy).1,
    fun a ha b hb ↦ (hK.mono fun y hy ↦ (hr_ball hy).2).dist_le_mul a ha b hb⟩

private theorem l2_opNorm_le_of_posSemidef_le_hc {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (hM₂ : M₂.PosSemidef) (hdiff : (M₁ - M₂).PosSemidef) : ‖M₂‖ ≤ ‖M₁‖ := by
  by_cases hn : Nonempty (Fin n)
  · have hM₁ : M₁.PosSemidef := by simpa using hM₂.add hdiff
    obtain ⟨i₀, hi₀⟩ := hM₂.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : EuclideanSpace ℝ (Fin n) := hM₂.isHermitian.eigenvectorBasis i₀
    have hv : ‖v‖ = 1 := hM₂.isHermitian.eigenvectorBasis.norm_eq_one i₀
    have heig : hM₂.isHermitian.eigenvalues i₀ = ‖M₂‖ := by
      rw [hM₂.l2_opNorm_eq_maxEigenvalue]; exact hi₀
    have hM₂v : M₂.toEuclideanLin v = ‖M₂‖ • v := by
      apply WithLp.ofLp_injective 2
      change M₂ *ᵥ v.ofLp = (‖M₂‖ • v).ofLp
      simpa [heig] using hM₂.isHermitian.mulVec_eigenvectorBasis i₀
    have hinner2 : ⟪v, M₂.toEuclideanLin v⟫_ℝ = ‖M₂‖ := by
      rw [hM₂v, inner_smul_right, real_inner_self_eq_norm_sq, hv]; norm_num
    have hle_inner : ⟪v, M₂.toEuclideanLin v⟫_ℝ ≤ ⟪v, M₁.toEuclideanLin v⟫_ℝ := by
      have hq : 0 ≤ v.ofLp ⬝ᵥ (M₁ - M₂) *ᵥ v.ofLp := by
        simpa using hdiff.dotProduct_mulVec_nonneg v.ofLp
      rw [Matrix.sub_mulVec, dotProduct_sub] at hq
      have hi : ∀ M : Matrix (Fin n) (Fin n) ℝ,
          ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := fun M ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
        exact dotProduct_comm _ _
      rw [hi M₁, hi M₂]; linarith
    have hinner1 : ⟪v, M₁.toEuclideanLin v⟫_ℝ ≤ ‖M₁‖ := by
      simpa [hM₁.l2_opNorm_eq_maxEigenvalue, hv] using
        hM₁.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq v
    linarith
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have h0 : M₁ = 0 := Matrix.ext fun i _ ↦ (IsEmpty.false i).elim
    have h0' : M₂ = 0 := Matrix.ext fun i _ ↦ (IsEmpty.false i).elim
    rw [h0, h0']

private theorem l2_opNorm_posPartMat_sub_le {m : ℕ} [NeZero m]
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm) :
    ‖posPartMat M - M‖ ≤ max (-minEig M) 0 := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr hM
  have hsa : IsSelfAdjoint M := hH.isSelfAdjoint
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ M) :=
    fun g ↦ M.finite_real_spectrum.continuousOn g
  have hP_cfc : posPartMat M - M = cfc (fun t : ℝ ↦ max t 0 - t) M := by
    rw [posPartMat_def]
    conv_lhs => rhs; rw [← cfc_id' ℝ M hsa]
    rw [← cfc_sub (fun t : ℝ ↦ max t 0) (fun x : ℝ ↦ x) M (hcont _) (hcont _)]
  have hP_psd : (posPartMat M - M).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef, hP_cfc]
    exact cfc_nonneg (R := ℝ) (a := M) fun (t : ℝ) _ ↦ sub_nonneg.mpr (le_max_left t 0)
  let c : ℝ := max (-minEig M) 0
  have hc0 : 0 ≤ c := le_max_right _ _
  have hc1 : c • (1 : Matrix (Fin m) (Fin m) ℝ) = cfc (fun _ : ℝ ↦ c) M := by
    rw [cfc_const c M hsa, Algebra.algebraMap_eq_smul_one]
  have hdiff_psd : (c • (1 : Matrix (Fin m) (Fin m) ℝ) - (posPartMat M - M)).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef, hc1, hP_cfc,
      ← cfc_sub (fun _ : ℝ ↦ c) (fun t : ℝ ↦ max t 0 - t) M (hcont _) (hcont _)]
    refine cfc_nonneg (R := ℝ) (a := M) fun (t : ℝ) ht ↦ ?_
    rw [hH.spectrum_real_eq_range_eigenvalues] at ht
    rcases ht with ⟨i, rfl⟩
    have hmin : minEig M ≤ hH.eigenvalues i := by
      rw [minEig_of_isSymm hM]; exact hH.minEigenvalue_le_eigenvalues i
    have hle : max (hH.eigenvalues i) 0 - hH.eigenvalues i ≤ c := by
      rcases le_total (hH.eigenvalues i) 0 with hle0 | hge0
      · rw [max_eq_right hle0, zero_sub]
        exact (neg_le_neg hmin).trans (le_max_left _ _)
      · rw [max_eq_left hge0, sub_self]; exact hc0
    exact sub_nonneg.mpr hle
  have hnorm_le := l2_opNorm_le_of_posSemidef_le_hc hP_psd hdiff_psd
  refine hnorm_le.trans ?_
  rw [norm_smul, Real.norm_of_nonneg hc0]
  exact mul_le_of_le_one_right hc0 Matrix.l2_opNorm_one_le

private theorem eventually_max_neg_minEig_affine_le_of_infDist {m n : ℕ} [NeZero m]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (hh : ContDiff ℝ 2 h)
    {S : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ S) {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto x atTop (𝓝 xStar))
    {O_h : Set (EuclideanSpace ℝ (Fin m))} (hO_h : IsOpen O_h)
    (hxStar_Oh : matMulLin A xStar - b ∈ O_h) (hLip_h : LocallyLipschitzOn O_h (hessMat h))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpos_h : ∀ z ∈ S ∩ Metric.closedBall xStar δ₀,
      (hessMat h (matMulLin A z - b)).PosSemidef) :
    ∃ L : ℝ, ∀ᶠ k in atTop,
      max (-minEig (hessMat h (matMulLin A (x k) - b))) 0 ≤ L * Metric.infDist (x k) S := by
  obtain ⟨r_h, hr_h, L_h, hL_h, _, hLip_ball⟩ := exists_local_lipschitz_ball hO_h hxStar_Oh hLip_h
  let r_x : ℝ := min δ₀ (r_h / (‖matMulLin A‖ + 1))
  have hr_x : 0 < r_x := lt_min hδ₀ (div_pos hr_h (by positivity))
  have hr_x1 : r_x ≤ δ₀ := min_le_left _ _
  have hr_x2 : ‖matMulLin A‖ * r_x ≤ r_h := by
    have hle : r_x ≤ r_h / (‖matMulLin A‖ + 1) := min_le_right _ _
    calc ‖matMulLin A‖ * r_x ≤ ‖matMulLin A‖ * (r_h / (‖matMulLin A‖ + 1)) :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ ≤ (‖matMulLin A‖ + 1) * (r_h / (‖matMulLin A‖ + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = r_h := by field_simp [show ‖matMulLin A‖ + 1 ≠ 0 by positivity]
  have hAh_mem : ∀ v : EuclideanSpace ℝ (Fin n),
      dist v xStar < r_x → matMulLin A v - b ∈ Metric.ball (matMulLin A xStar - b) r_h := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm, show (matMulLin A v - b) - (matMulLin A xStar - b) =
        matMulLin A (v - xStar) by rw [map_sub]; abel]
    have hle := (matMulLin A).le_opNorm (v - xStar)
    rw [← dist_eq_norm v xStar] at hle
    rcases eq_or_lt_of_le (norm_nonneg (matMulLin A)) with hA0 | hApos
    · rw [← hA0, zero_mul] at hle; exact hle.trans_lt hr_h
    · exact hle.trans_lt ((mul_lt_mul_of_pos_left hv hApos).trans_le hr_x2)
  let M : ℝ := L_h * ‖matMulLin A‖
  refine ⟨M, ?_⟩
  filter_upwards [hx_lim.eventually (Metric.ball_mem_nhds xStar (half_pos hr_x))] with k hk_ball
  let u := x k
  let H_u := hessMat h (matMulLin A u - b)
  have hu_ball : dist u xStar < r_x / 2 := by simpa [Metric.mem_ball] using hk_ball
  have hM0 : 0 ≤ M := mul_nonneg hL_h (norm_nonneg _)
  have hinf_lt : Metric.infDist u S < r_x / 2 :=
    lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hxStar) hu_ball
  by_contra hgt
  push Not at hgt
  have hval_pos : 0 < max (-minEig H_u) 0 :=
    lt_of_le_of_lt (mul_nonneg hM0 Metric.infDist_nonneg) hgt
  have hmax_eq : max (-minEig H_u) 0 = -minEig H_u := by
    by_contra hne
    have h0 := max_eq_right (le_of_not_gt fun hlt ↦ hne (max_eq_left hlt.le))
    linarith [h0 ▸ hval_pos]
  rw [hmax_eq] at hgt
  let gap : ℝ := -minEig H_u - M * Metric.infDist u S
  have hgap : 0 < gap := sub_pos.mpr hgt
  let η : ℝ := min ((r_x / 2 - Metric.infDist u S) / 2) (gap / (2 * (M + 1)))
  have hη_pos : 0 < η := lt_min (half_pos (sub_pos.mpr hinf_lt)) (div_pos hgap (by positivity))
  obtain ⟨z, hzS, huz⟩ := (Metric.infDist_lt_iff ⟨xStar, hxStar⟩).mp (lt_add_of_pos_right _ hη_pos)
  have hz_dist : dist z xStar < r_x := by
    have h1 : η ≤ (r_x / 2 - Metric.infDist u S) / 2 := min_le_left _ _
    have h2 : dist z xStar ≤ dist z u + dist u xStar := dist_triangle z u xStar
    rw [dist_comm z u] at h2; linarith
  have hHz_psd := hpos_h z ⟨hzS, Metric.mem_closedBall.mpr (hz_dist.le.trans hr_x1)⟩
  have hHu_symm : H_u.IsSymm := hessMat_isSymm hh _
  have hHz_symm : (hessMat h (matMulLin A z - b)).IsSymm := hessMat_isSymm hh _
  have hHu_H := Matrix.isHermitian_iff_isSymm.mpr hHu_symm
  have hHz_H := Matrix.isHermitian_iff_isSymm.mpr hHz_symm
  have hz_nonneg : 0 ≤ hHz_H.minEigenvalue :=
    hHz_H.posSemidef_iff_minEigenvalue_nonneg.mp hHz_psd
  have hlip := hLip_ball _ (hAh_mem u (by linarith)) _ (hAh_mem z hz_dist)
  rw [dist_eq_norm] at hlip
  have hdist_A : dist (matMulLin A u - b) (matMulLin A z - b) ≤ ‖matMulLin A‖ * dist u z := by
    rw [dist_eq_norm, show (matMulLin A u - b) - (matMulLin A z - b) =
        matMulLin A (u - z) by rw [map_sub]; abel, dist_eq_norm u z]
    exact (matMulLin A).le_opNorm (u - z)
  have hneg_le : -minEig H_u ≤ M * dist u z := calc
    -minEig H_u = -hHu_H.minEigenvalue := by rw [minEig_of_isSymm hHu_symm]
    _ ≤ hHz_H.minEigenvalue - hHu_H.minEigenvalue := by linarith
    _ ≤ |hHu_H.minEigenvalue - hHz_H.minEigenvalue| := by rw [abs_sub_comm]; exact le_abs_self _
    _ ≤ ‖H_u - hessMat h (matMulLin A z - b)‖ := hHu_H.abs_minEigenvalue_sub_le_l2_opNorm hHz_H
    _ ≤ L_h * dist (matMulLin A u - b) (matMulLin A z - b) := hlip
    _ ≤ L_h * (‖matMulLin A‖ * dist u z) := mul_le_mul_of_nonneg_left hdist_A hL_h
    _ = M * dist u z := by dsimp [M]; ring
  have hM_bound : M * dist u z ≤ M * (Metric.infDist u S + η) :=
    mul_le_mul_of_nonneg_left huz.le hM0
  have hMη : M * η ≤ gap / 2 := by
    calc M * η ≤ M * (gap / (2 * (M + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM0
      _ ≤ (M + 1) * (gap / (2 * (M + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = gap / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
  linarith

/-- **Perturbation bound `\eqref{first-regterm}` for `G_k^3`** (`main.tex:960-962`):
unconditionally, since `Λ_k^3 = (b₂ [-λ_min(∇²f(x^k))]_+) I` is a scalar multiple of the identity,
`‖hessErrorTerm G k x xBar μBar f b₁ σ‖ ≤ C * Metric.infDist (x k) (secondOrderStatSet f PiStar)`
holds eventually under `HessianLipAssm f x`, `x → xStar`, and `xStar ∈ secondOrderStatSet f PiStar`.
-/
theorem hessApprox3_error_eq_O_dist {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {PiStar : Set (EuclideanSpace ℝ (Fin n))} {b₁ b₂ σ : ℝ}
    {x xBar : ℕ → EuclideanSpace ℝ (Fin n)} {μBar : ℕ → ℝ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ k, G k = hessApprox3 f b₁ b₂ σ (μBar k) (x k) (xBar k))
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hxStar : xStar ∈ secondOrderStatSet f PiStar) (hLipAssm : HessianLipAssm f x) :
    ∃ C > (0 : ℝ), ∀ᶠ k in atTop,
      ‖hessErrorTerm G k x xBar μBar f b₁ σ‖ ≤
        C * Metric.infDist (x k) (secondOrderStatSet f PiStar) := by
  rcases hessianLipAssm_iff.mp hLipAssm with ⟨O, hO, hsub, hLoc⟩
  have hxStar_O : xStar ∈ O := hsub (Optimization.mem_clusterSet_iff.mpr hx_lim.mapClusterPt)
  let A₁ : Matrix (Fin n) (Fin n) ℝ := 1
  have hA₁_mat : ∀ z : EuclideanSpace ℝ (Fin n), matMulLin A₁ z - 0 = z := fun z ↦ by
    ext i; simp [A₁, Matrix.one_mulVec]
  obtain ⟨L, hmin_ev⟩ := eventually_max_neg_minEig_affine_le_of_infDist A₁ 0 hf hxStar hx_lim hO
    (by rwa [hA₁_mat]) hLoc zero_lt_one
    (fun z hz ↦ by rw [hA₁_mat z]; exact (mem_secondOrderStatSet_iff.mp hz.1).2)
  let C : ℝ := max (|b₂| * L) 1
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hmin_ev] with k hmin_bd
  rw [hA₁_mat (x k)] at hmin_bd
  have hLam_eq : hessErrorTerm G k x xBar μBar f b₁ σ =
      (b₂ * max (-minEig (hessMat f (x k))) 0) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hessErrorTerm_def, hG k, hessApprox3_def, add_smul]; abel
  rw [hLam_eq, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (le_max_right (-minEig (hessMat f (x k))) 0)]
  calc |b₂| * max (-minEig (hessMat f (x k))) 0 * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖
      ≤ |b₂| * max (-minEig (hessMat f (x k))) 0 * 1 :=
          mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by positivity)
    _ ≤ |b₂| * (L * Metric.infDist (x k) (secondOrderStatSet f PiStar)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hmin_bd (abs_nonneg _)
    _ = |b₂| * L * Metric.infDist (x k) (secondOrderStatSet f PiStar) := by ring
    _ ≤ C * Metric.infDist (x k) (secondOrderStatSet f PiStar) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) Metric.infDist_nonneg

/-- **Sharp repaired `\eqref{first-regterm}` for `G_k^1`**: under `f(x) = h(Ax - b)`, local
Lipschitz continuity of `hessMat h` near `matMulLin A xStar - b`, and
`(hessMat h (matMulLin A z - b)).PosSemidef` on `secondOrderStatSet f PiStar ∩ closedBall xStar δ₀`,
`‖hessErrorTerm G k x xBar μBar f b₁ σ‖ ≤ C * Metric.infDist (x k) (secondOrderStatSet f PiStar)`
holds eventually. -/
theorem hessApprox1_error_eq_O_dist {m n : ℕ} [NeZero m]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 2 h)
    {PiStar : Set (EuclideanSpace ℝ (Fin n))} {b₁ b₂ σ : ℝ}
    {x xBar : ℕ → EuclideanSpace ℝ (Fin n)} {μBar : ℕ → ℝ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ k, G k = hessApprox1 h A b f b₁ b₂ σ (μBar k) (x k) (xBar k))
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hxStar : xStar ∈ secondOrderStatSet f PiStar)
    {O_h : Set (EuclideanSpace ℝ (Fin m))} (hO_h : IsOpen O_h)
    (hxStar_Oh : matMulLin A xStar - b ∈ O_h) (hLip_h : LocallyLipschitzOn O_h (hessMat h))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpos_h : ∀ z ∈ secondOrderStatSet f PiStar ∩ Metric.closedBall xStar δ₀,
      (hessMat h (matMulLin A z - b)).PosSemidef) :
    ∃ C > (0 : ℝ), ∀ᶠ k in atTop,
      ‖hessErrorTerm G k x xBar μBar f b₁ σ‖ ≤
        C * Metric.infDist (x k) (secondOrderStatSet f PiStar) := by
  obtain ⟨L, hmin_ev⟩ := eventually_max_neg_minEig_affine_le_of_infDist A b hh hxStar hx_lim hO_h
    hxStar_Oh hLip_h hδ₀ hpos_h
  let C : ℝ := max (|b₂| * L * ‖Aᵀ * A‖) 1
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hmin_ev] with k hmin_bd
  have hLam_eq : hessErrorTerm G k x xBar μBar f b₁ σ =
      (b₂ * max (-minEig (hessMat h (matMulLin A (x k) - b))) 0) • (Aᵀ * A) := by
    rw [hessErrorTerm_def, hG k, hessApprox1_def]; abel
  rw [hLam_eq, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (le_max_right (-minEig (hessMat h (matMulLin A (x k) - b))) 0)]
  calc |b₂| * max (-minEig (hessMat h (matMulLin A (x k) - b))) 0 * ‖Aᵀ * A‖
      ≤ |b₂| * (L * Metric.infDist (x k) (secondOrderStatSet f PiStar)) * ‖Aᵀ * A‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_bd (abs_nonneg _))
            (norm_nonneg _)
    _ = |b₂| * L * ‖Aᵀ * A‖ * Metric.infDist (x k) (secondOrderStatSet f PiStar) := by ring
    _ ≤ C * Metric.infDist (x k) (secondOrderStatSet f PiStar) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) Metric.infDist_nonneg

/-- **Sharp repaired `\eqref{first-regterm}` for `G_k^2`**: under `f(x) = h(Ax - b)`, local
Lipschitz continuity of `hessMat h` near `matMulLin A xStar - b`, and
`(hessMat h (matMulLin A z - b)).PosSemidef` on `secondOrderStatSet f PiStar ∩ closedBall xStar δ₀`,
`‖hessErrorTerm G k x xBar μBar f b₁ σ‖ ≤ C * Metric.infDist (x k) (secondOrderStatSet f PiStar)`
holds eventually. -/
theorem hessApprox2_error_eq_O_dist {m n : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun z ↦ h (matMulLin A z - b)) (hh : ContDiff ℝ 2 h)
    {PiStar : Set (EuclideanSpace ℝ (Fin n))} {b₁ σ : ℝ}
    {x xBar : ℕ → EuclideanSpace ℝ (Fin n)} {μBar : ℕ → ℝ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ k, G k = hessApprox2 h A b b₁ σ (μBar k) (x k) (xBar k))
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hxStar : xStar ∈ secondOrderStatSet f PiStar)
    {O_h : Set (EuclideanSpace ℝ (Fin m))} (hO_h : IsOpen O_h)
    (hxStar_Oh : matMulLin A xStar - b ∈ O_h) (hLip_h : LocallyLipschitzOn O_h (hessMat h))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpos_h : ∀ z ∈ secondOrderStatSet f PiStar ∩ Metric.closedBall xStar δ₀,
      (hessMat h (matMulLin A z - b)).PosSemidef) :
    ∃ C > (0 : ℝ), ∀ᶠ k in atTop,
      ‖hessErrorTerm G k x xBar μBar f b₁ σ‖ ≤
        C * Metric.infDist (x k) (secondOrderStatSet f PiStar) := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, zero_lt_one, Eventually.of_forall fun k ↦ ?_⟩
    have hLam0 : hessErrorTerm G k x xBar μBar f b₁ σ = 0 := by
      rw [hessErrorTerm_def, hG k, hessApprox2_def, hf_eq, hessMat_comp_affine A b hh (x k)]
      have hH0 : posPartMat (hessMat h (matMulLin A (x k) - b)) =
          hessMat h (matMulLin A (x k) - b) := Matrix.ext fun i _ ↦ Fin.elim0 i
      rw [hH0]; abel
    rw [hLam0, norm_zero, one_mul]; exact Metric.infDist_nonneg
  · have : NeZero m := ⟨hm⟩
    obtain ⟨L, hmin_ev⟩ := eventually_max_neg_minEig_affine_le_of_infDist A b hh hxStar hx_lim
      hO_h hxStar_Oh hLip_h hδ₀ hpos_h
    let C : ℝ := max (‖Aᵀ‖ * L * ‖A‖) 1
    refine ⟨C, by positivity, ?_⟩
    filter_upwards [hmin_ev] with k hmin_bd
    let Hk := hessMat h (matMulLin A (x k) - b)
    have hLam_eq : hessErrorTerm G k x xBar μBar f b₁ σ = Aᵀ * (posPartMat Hk - Hk) * A := by
      rw [hessErrorTerm_def, hG k, hessApprox2_def, hf_eq, hessMat_comp_affine A b hh (x k),
        Matrix.mul_sub, Matrix.sub_mul]
      dsimp only [Hk]; abel
    have hpos_le : ‖posPartMat Hk - Hk‖ ≤ max (-minEig Hk) 0 :=
      l2_opNorm_posPartMat_sub_le (hessMat_isSymm hh _)
    have hmul_le : ‖Aᵀ * (posPartMat Hk - Hk) * A‖ ≤ ‖Aᵀ‖ * ‖posPartMat Hk - Hk‖ * ‖A‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left le_rfl (norm_nonneg _)))
        (norm_nonneg _))
    rw [hLam_eq]
    calc ‖Aᵀ * (posPartMat Hk - Hk) * A‖
        ≤ ‖Aᵀ‖ * ‖posPartMat Hk - Hk‖ * ‖A‖ := hmul_le
      _ ≤ ‖Aᵀ‖ * (L * Metric.infDist (x k) (secondOrderStatSet f PiStar)) * ‖A‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpos_le.trans hmin_bd) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖Aᵀ‖ * L * ‖A‖ * Metric.infDist (x k) (secondOrderStatSet f PiStar) := by ring
      _ ≤ C * Metric.infDist (x k) (secondOrderStatSet f PiStar) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) Metric.infDist_nonneg

end HessianErrorBounds

/-! ### Theorem 5.2: Q-Superlinear Convergence Rate -/

section Theorem52

/-- Under Assumption 5.4 (`IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q` with `0 < q`), any
limit point `xStar` of an `IsPGiPNSeq` belongs to `secondOrderStatSet f (PiMap B l u xStar)`. -/
theorem xStar_mem_secondOrderStatSet {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto x atTop (𝓝 xStar))
    {q : ℝ} (hq : 0 < q) (hEB : IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q) :
    xStar ∈ secondOrderStatSet f (PiMap B l u xStar) := by
  let PiStar := PiMap B l u xStar
  obtain ⟨κHat, hκHat, hEB_ev⟩ := eventually_infDist_secondOrderStatSet_le_kktResidual hf B hlam1
    hlam2 hl hu hseq hcBar hx_lim hq hEB
  obtain ⟨T, S, kBar, hstab, _⟩ := prop_supp hf B hlam1 hlam2 hl hu hseq hcBar
  obtain ⟨hx_diff_lim, _⟩ := lemma_Fxk_ii hf B hlam1.le hlam2.le hseq hcBar
  obtain ⟨L₁, _, _, _, hμBar_mem⟩ := isPGiPNSeq_bounds hf B hlam1.le hlam2.le hseq
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  have hμMin_pos : 0 < μMin := (PGiPNParam_iff.mp hseq'.1).2.1
  let μTil : ℝ := max μMax (τ * (L₁ + α))
  have hrk_lim :
      Tendsto (fun k ↦ ‖KKTResidual f (PiMap B l u (x k)) (μBar k) (x k)‖) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ μTil * ‖x k - xBar k‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hx_diff_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop kBar] with k hk_gt
    have hsw : SwitchCond B (x k) (xBar k) := (hstab k hk_gt).2.2.2.2.1
    obtain ⟨hls, hμBar_eq, _, _, _⟩ := hseq'.2.2 k
    have hμBar_pos : 0 < μBar k := lt_of_lt_of_le hμMin_pos (hμBar_mem k).1
    have hxBar_prox := hμBar_eq ▸
      ((isPGLineSearchStep_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hls).2.1
    have hrk_eq := (remark_hybrid_iii B hlam1.le hlam2.le (hseq.mem_boxSet hlam1.le hlam2.le k)
      hsw hμBar_pos hxBar_prox).2
    rw [hrk_eq, norm_smul, Real.norm_of_nonneg hμBar_pos.le]
    exact mul_le_mul_of_nonneg_right (hμBar_mem k).2 (norm_nonneg _)
  have hrpow_lim :
      Tendsto (fun k ↦ κHat * ‖KKTResidual f (PiMap B l u (x k)) (μBar k) (x k)‖ ^ q)
        atTop (𝓝 0) := by
    have hpow := (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.comp hrk_lim
    rw [Real.zero_rpow hq.ne'] at hpow
    simpa using tendsto_const_nhds.mul hpow
  have hinf_zero : Tendsto (fun k ↦ Metric.infDist (x k) (secondOrderStatSet f PiStar))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_lim
      (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) hEB_ev
  have hinf_pt : Tendsto (fun k ↦ Metric.infDist (x k) (secondOrderStatSet f PiStar))
      atTop (𝓝 (Metric.infDist xStar (secondOrderStatSet f PiStar))) :=
    (Metric.continuous_infDist_pt (secondOrderStatSet f PiStar)).continuousAt.tendsto.comp hx_lim
  have hinf0 : Metric.infDist xStar (secondOrderStatSet f PiStar) = 0 :=
    tendsto_nhds_unique hinf_pt hinf_zero
  have hclosed_S : IsClosed (secondOrderStatSet f PiStar) :=
    isClosed_secondOrderStatSet hf (isClosed_PiMap B l u xStar)
  rw [← hclosed_S.closure_eq, Metric.mem_closure_iff_infDist_zero hEB.1]
  exact hinf0

private theorem exists_closest_mem_secondOrderStatSet {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsClosed S) (hne : S.Nonempty)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∃ z ∈ S, dist u z = Metric.infDist u S := by
  obtain ⟨z₀, hz₀⟩ := id hne
  let K : Set (EuclideanSpace ℝ (Fin n)) := S ∩ Metric.closedBall u (dist u z₀)
  have hK_comp : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (hS.inter Metric.isClosed_closedBall)
      (Metric.isBounded_closedBall.subset Set.inter_subset_right)
  have hz₀_K : z₀ ∈ K := ⟨hz₀, Metric.mem_closedBall.mpr (by rw [dist_comm])⟩
  obtain ⟨z, hzK, hz_min⟩ :=
    hK_comp.exists_isMinOn ⟨z₀, hz₀_K⟩ (continuous_const.dist continuous_id).continuousOn
  refine ⟨z, hzK.1, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hzK.1)⟩
  refine (Metric.le_infDist hne).mpr fun w hw ↦ ?_
  by_cases hdw : dist u w ≤ dist u z₀
  · exact hz_min ⟨hw, Metric.mem_closedBall.mpr (by simpa [dist_comm] using hdw)⟩
  · exact (hz_min hz₀_K).trans (le_of_not_ge hdw)

private theorem dist_le_geom_tail_of_step_le {n : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto x atTop (𝓝 xStar))
    {K₀ : ℕ} {C_d : ℝ} (hCd : 0 ≤ C_d) (hu_nn : ∀ k, 0 ≤ u k)
    (hstep : ∀ k ≥ K₀, ‖x (k + 1) - x k‖ ≤ C_d * u k)
    (hhalf : ∀ k ≥ K₀, u (k + 1) ≤ (1 / 2 : ℝ) * u k) :
    ∀ k ≥ K₀, ‖x k - xStar‖ ≤ 2 * C_d * u k := by
  have hu_pow : ∀ k ≥ K₀, ∀ j : ℕ, u (k + j) ≤ (1 / 2 : ℝ) ^ j * u k := by
    intro k hk j
    induction j with
    | zero => simp
    | succ j ih =>
      calc u (k + (j + 1)) = u ((k + j) + 1) := congrArg u (Nat.add_assoc k j 1).symm
        _ ≤ (1 / 2 : ℝ) * u (k + j) := hhalf (k + j) (by omega)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * u k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (j + 1) * u k := by rw [pow_succ']; ring
  have hgeom_eq : ∀ M : ℕ, ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  intro k hk
  have hfin : ∀ M : ℕ, ‖x k - x (k + M)‖ ≤ 2 * C_d * u k := by
    intro M
    have hsum : ‖x k - x (k + M)‖ ≤ C_d * u k * ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j := by
      induction M with
      | zero => simp
      | succ M ih =>
        have htri : ‖x k - x (k + (M + 1))‖ ≤
            ‖x k - x (k + M)‖ + ‖x (k + M + 1) - x (k + M)‖ := by
          have hdt := dist_triangle (x k) (x (k + M)) (x (k + M + 1))
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
            norm_sub_rev (x (k + M)) (x (k + M + 1))] at hdt
          rw [← Nat.add_assoc]
          exact hdt
        have hlast : ‖x (k + M + 1) - x (k + M)‖ ≤ C_d * ((1 / 2 : ℝ) ^ M * u k) :=
          (hstep (k + M) (by omega)).trans (mul_le_mul_of_nonneg_left (hu_pow k hk M) hCd)
        rw [Finset.sum_range_succ, mul_add]
        have hmul_eq : C_d * u k * (1 / 2 : ℝ) ^ M = C_d * ((1 / 2 : ℝ) ^ M * u k) := by ring
        rw [hmul_eq]
        exact htri.trans (add_le_add ih hlast)
    have hgeom : ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j ≤ 2 := by
      rw [hgeom_eq M]
      exact sub_le_self 2 (by positivity)
    calc ‖x k - x (k + M)‖ ≤ C_d * u k * ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j := hsum
      _ ≤ C_d * u k * 2 := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hCd (hu_nn k))
      _ = 2 * C_d * u k := by ring
  have hlim : Tendsto (fun M : ℕ ↦ ‖x k - x (k + M)‖) atTop (𝓝 ‖x k - xStar‖) := by
    have hcomp : Tendsto (fun M : ℕ ↦ x (k + M)) atTop (𝓝 xStar) := by
      simpa only [Function.comp_def, Nat.add_comm k] using hx_lim.comp (tendsto_add_atTop_nat k)
    exact (tendsto_const_nhds.sub hcomp).norm
  exact le_of_tendsto hlim (Eventually.of_forall hfin)

private theorem slconverge_step_bound {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {PiStar : Set (EuclideanSpace ℝ (Fin n))} (hne_Pi : PiStar.Nonempty)
    (hclosed_Pi : IsClosed PiStar) (hconv_Pi : Convex ℝ PiStar)
    {xk xnext zk : EuclideanSpace ℝ (Fin n)} {Gk : Matrix (Fin n) (Fin n) ℝ}
    {b₁ σ ς L_f C_Λ M_r c_r uk rk_norm q : ℝ}
    (hb₁ : 0 < b₁) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hσς : σ < ς)
    (hL_f : 0 ≤ L_f) (hC_Λ : 0 < C_Λ) (hMr_pos : 0 < M_r)
    (huk_pos : 0 < uk) (huk_le1 : uk ≤ 1) (huk_eq : uk = ‖xk - zk‖)
    (hrk_pos : 0 < rk_norm) (hrk_ub : rk_norm ≤ M_r * uk)
    (hrk_lb : c_r * uk ^ (σ / q) ≤ rk_norm ^ σ)
    (hζ_ev : (1 / 2 : ℝ) * M_r ^ (1 + ς - σ) * uk ^ (ς - σ) ≤ b₁ / 2)
    (hhess_ev : (L_f / 2 + C_Λ) * uk ^ (1 - σ / q) ≤ (b₁ * c_r) / 2)
    (hz_Pi : zk ∈ PiStar) (hz_nc : -gradMap f zk ∈ Optimization.normalCone PiStar zk)
    (hGk_sc : MatrixGeScalarId Gk (b₁ * rk_norm ^ σ))
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ_norm : ‖ζ‖ ≤ (1 / 2 : ℝ) * rk_norm ^ (1 + ς))
    (hv_nc : ζ - (gradMap f xk + (Matrix.toEuclideanLin Gk) (xnext - xk)) ∈
      Optimization.normalCone PiStar xnext)
    (hLam_bd : ‖Gk - hessMat f xk - (b₁ * rk_norm ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤
      C_Λ * uk)
    (htay_xz : ‖gradMap f zk - gradMap f xk -
      (Matrix.toEuclideanLin (hessMat f xk)) (zk - xk)‖ ≤ (L_f / 2) * ‖zk - xk‖ ^ 2)
    (htay_d : ‖gradMap f xnext - gradMap f xk -
      (Matrix.toEuclideanLin (hessMat f xk)) (xnext - xk)‖ ≤ (L_f / 2) * ‖xnext - xk‖ ^ 2) :
    ‖xnext - xk‖ ≤ 3 * uk ∧
      ‖naturalResidual f PiStar xnext‖ ≤
        ((9 * L_f / 2) + (1 / 2 : ℝ) * M_r ^ (1 + ς) + 3 * b₁ * M_r ^ σ + 3 * C_Λ) *
          uk ^ (1 + σ) := by
  let v_k : EuclideanSpace ℝ (Fin n) := ζ - (gradMap f xk + (Matrix.toEuclideanLin Gk) (xnext - xk))
  have hxnext_Pi : xnext ∈ PiStar := (Optimization.mem_normalCone_iff.mp hv_nc).1
  let w_k : EuclideanSpace ℝ (Fin n) := xnext - zk
  let u_vec : EuclideanSpace ℝ (Fin n) := xk - zk
  let Lam_k : Matrix (Fin n) (Fin n) ℝ :=
    Gk - hessMat f xk - (b₁ * rk_norm ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have h1u : (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)) u_vec = u_vec := by
    ext i; simp
  have hw_vi1 : 0 ≤ ⟪v_k, w_k⟫_ℝ := by
    have h0 := (Optimization.mem_normalCone_iff.mp hv_nc).2 zk hz_Pi
    rwa [show zk - xnext = -w_k by dsimp [w_k]; abel, inner_neg_right, neg_nonpos] at h0
  have hw_vi2 : 0 ≤ ⟪gradMap f zk, w_k⟫_ℝ := by
    have h0 := (Optimization.mem_normalCone_iff.mp hz_nc).2 xnext hxnext_Pi
    rwa [inner_neg_left, neg_nonpos] at h0
  have hsplit_v : v_k + gradMap f zk =
      ζ + (gradMap f zk - gradMap f xk - (Matrix.toEuclideanLin (hessMat f xk)) (zk - xk)) +
        (b₁ * rk_norm ^ σ) • u_vec + (Matrix.toEuclideanLin Lam_k) u_vec -
        (Matrix.toEuclideanLin Gk) w_k := by
    have hLam_G : Lam_k + hessMat f xk +
        (b₁ * rk_norm ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ) = Gk := by
      dsimp only [Lam_k]; abel
    have hlin_u : (Matrix.toEuclideanLin Gk) u_vec =
        (Matrix.toEuclideanLin Lam_k) u_vec + (Matrix.toEuclideanLin (hessMat f xk)) u_vec +
          (b₁ * rk_norm ^ σ) • u_vec := by
      rw [← hLam_G, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        map_smul, LinearMap.smul_apply, h1u]
    have hxz : zk - xk = -u_vec := by dsimp [u_vec]; abel
    have hdx : xnext - xk = w_k - u_vec := by dsimp [w_k, u_vec]; abel
    dsimp only [v_k]
    rw [hdx, hxz, map_neg, map_sub, hlin_u]
    abel
  have hquad_le : b₁ * rk_norm ^ σ * ‖w_k‖ ^ 2 ≤
      (‖ζ‖ + (L_f / 2) * uk ^ 2 + b₁ * rk_norm ^ σ * uk + C_Λ * uk ^ 2) * ‖w_k‖ := by
    have hadd : 0 ≤ ⟪v_k + gradMap f zk, w_k⟫_ℝ := by rw [inner_add_left]; linarith
    rw [hsplit_v, inner_sub_left] at hadd
    have hGw_le : ⟪w_k, (Matrix.toEuclideanLin Gk) w_k⟫_ℝ ≤
        ⟪ζ + (gradMap f zk - gradMap f xk - (Matrix.toEuclideanLin (hessMat f xk)) (zk - xk)) +
          (b₁ * rk_norm ^ σ) • u_vec + (Matrix.toEuclideanLin Lam_k) u_vec, w_k⟫_ℝ := by
      have hsym := real_inner_comm w_k ((Matrix.toEuclideanLin Gk) w_k)
      linarith
    have hsc_w : b₁ * rk_norm ^ σ * ‖w_k‖ ^ 2 ≤ ⟪w_k, (Matrix.toEuclideanLin Gk) w_k⟫_ℝ :=
      hGk_sc.le_inner w_k
    have htay_xz' : ‖gradMap f zk - gradMap f xk -
        (Matrix.toEuclideanLin (hessMat f xk)) (zk - xk)‖ ≤ (L_f / 2) * uk ^ 2 := by
      rwa [show ‖zk - xk‖ = uk by rw [norm_sub_rev, ← huk_eq]] at htay_xz
    have hLam_u : ‖(Matrix.toEuclideanLin Lam_k) u_vec‖ ≤ C_Λ * uk ^ 2 := by
      calc ‖(Matrix.toEuclideanLin Lam_k) u_vec‖ ≤ ‖Lam_k‖ * ‖u_vec‖ :=
            norm_toEuclideanLin_le_opNorm _ _
        _ ≤ (C_Λ * uk) * uk := by
            rw [← huk_eq]; exact mul_le_mul_of_nonneg_right hLam_bd huk_pos.le
        _ = C_Λ * uk ^ 2 := by ring
    have hsmul_u : ‖(b₁ * rk_norm ^ σ) • u_vec‖ = b₁ * rk_norm ^ σ * uk := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hb₁.le (Real.rpow_nonneg hrk_pos.le _)),
        ← huk_eq]
    have hrhs_cs := real_inner_le_norm
      (ζ + (gradMap f zk - gradMap f xk - (Matrix.toEuclideanLin (hessMat f xk)) (zk - xk)) +
        (b₁ * rk_norm ^ σ) • u_vec + (Matrix.toEuclideanLin Lam_k) u_vec) w_k
    have hnorm_sum : ‖ζ + (gradMap f zk - gradMap f xk -
          (Matrix.toEuclideanLin (hessMat f xk)) (zk - xk)) +
        (b₁ * rk_norm ^ σ) • u_vec + (Matrix.toEuclideanLin Lam_k) u_vec‖ ≤
        ‖ζ‖ + (L_f / 2) * uk ^ 2 + b₁ * rk_norm ^ σ * uk + C_Λ * uk ^ 2 := by
      have h1 := norm_add_le (ζ + (gradMap f zk - gradMap f xk -
          (Matrix.toEuclideanLin (hessMat f xk)) (zk - xk)) +
        (b₁ * rk_norm ^ σ) • u_vec) ((Matrix.toEuclideanLin Lam_k) u_vec)
      have h2 := norm_add_le (ζ + (gradMap f zk - gradMap f xk -
          (Matrix.toEuclideanLin (hessMat f xk)) (zk - xk))) ((b₁ * rk_norm ^ σ) • u_vec)
      have h3 := norm_add_le ζ (gradMap f zk - gradMap f xk -
          (Matrix.toEuclideanLin (hessMat f xk)) (zk - xk))
      linarith
    exact hsc_w.trans (hGw_le.trans (hrhs_cs.trans
      (mul_le_mul_of_nonneg_right hnorm_sum (norm_nonneg _))))
  have hζ_dom : ‖ζ‖ ≤ (b₁ / 2) * rk_norm ^ σ * uk := by
    have h1ςσ : 1 + ς - σ = 1 + (ς - σ) := by ring
    have hrpow_s : rk_norm ^ (1 + ς) = rk_norm ^ σ * rk_norm ^ (1 + (ς - σ)) := by
      rw [← Real.rpow_add hrk_pos]; congr 1; ring
    have hrpow_ub : rk_norm ^ (1 + (ς - σ)) ≤
        M_r ^ (1 + (ς - σ)) * (uk * uk ^ (ς - σ)) := by
      have h0 : rk_norm ^ (1 + (ς - σ)) ≤ (M_r * uk) ^ (1 + (ς - σ)) :=
        Real.rpow_le_rpow hrk_pos.le hrk_ub (by linarith)
      rwa [Real.mul_rpow hMr_pos.le huk_pos.le, Real.rpow_add huk_pos, Real.rpow_one] at h0
    have hmul_ζ : (1 / 2 : ℝ) * rk_norm ^ (1 + ς) ≤
        (1 / 2 : ℝ) * (rk_norm ^ σ * (M_r ^ (1 + (ς - σ)) * (uk * uk ^ (ς - σ)))) := by
      rw [hrpow_s]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrpow_ub (Real.rpow_nonneg hrk_pos.le _)) (by norm_num)
    calc ‖ζ‖ ≤ (1 / 2 : ℝ) * rk_norm ^ (1 + ς) := hζ_norm
      _ ≤ (1 / 2 : ℝ) * (rk_norm ^ σ * (M_r ^ (1 + (ς - σ)) * (uk * uk ^ (ς - σ)))) := hmul_ζ
      _ = ((1 / 2 : ℝ) * M_r ^ (1 + ς - σ) * uk ^ (ς - σ)) * (rk_norm ^ σ * uk) := by
          rw [← h1ςσ]; ring
      _ ≤ (b₁ / 2) * (rk_norm ^ σ * uk) :=
          mul_le_mul_of_nonneg_right hζ_ev (mul_nonneg (Real.rpow_nonneg hrk_pos.le _) huk_pos.le)
      _ = (b₁ / 2) * rk_norm ^ σ * uk := by ring
  have hhess_dom : (L_f / 2) * uk ^ 2 + C_Λ * uk ^ 2 ≤ (b₁ / 2) * rk_norm ^ σ * uk := by
    have hu2 : uk ^ 2 = uk ^ (1 - σ / q) * uk ^ (σ / q) * uk := by
      calc uk ^ 2 = uk ^ (1 : ℝ) * uk := by rw [Real.rpow_one]; ring
        _ = (uk ^ (1 - σ / q) * uk ^ (σ / q)) * uk := by
            rw [← Real.rpow_add huk_pos, sub_add_cancel]
    calc (L_f / 2) * uk ^ 2 + C_Λ * uk ^ 2
        = ((L_f / 2 + C_Λ) * uk ^ (1 - σ / q)) * (uk ^ (σ / q) * uk) := by rw [hu2]; ring
      _ ≤ ((b₁ * c_r) / 2) * (uk ^ (σ / q) * uk) :=
          mul_le_mul_of_nonneg_right hhess_ev
            (mul_nonneg (Real.rpow_nonneg huk_pos.le _) huk_pos.le)
      _ = (b₁ / 2) * (c_r * uk ^ (σ / q)) * uk := by ring
      _ ≤ (b₁ / 2) * rk_norm ^ σ * uk :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrk_lb (by positivity)) huk_pos.le
  have hw_ub : ‖w_k‖ ≤ 2 * uk := by
    have hquad2 : b₁ * rk_norm ^ σ * ‖w_k‖ ^ 2 ≤ (2 * b₁ * rk_norm ^ σ * uk) * ‖w_k‖ :=
      hquad_le.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    by_cases hw0 : ‖w_k‖ = 0
    · rw [hw0]; positivity
    · have hw_pos : 0 < ‖w_k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      have hmul_w : (b₁ * rk_norm ^ σ * ‖w_k‖) * ‖w_k‖ ≤ (2 * b₁ * rk_norm ^ σ * uk) * ‖w_k‖ := by
        calc (b₁ * rk_norm ^ σ * ‖w_k‖) * ‖w_k‖ = b₁ * rk_norm ^ σ * ‖w_k‖ ^ 2 := by ring
          _ ≤ (2 * b₁ * rk_norm ^ σ * uk) * ‖w_k‖ := hquad2
      have hw_c : b₁ * rk_norm ^ σ * ‖w_k‖ ≤ (b₁ * rk_norm ^ σ) * (2 * uk) :=
        (le_of_mul_le_mul_right hmul_w hw_pos).trans_eq (by ring)
      have hcoef : 0 < b₁ * rk_norm ^ σ := mul_pos hb₁ (Real.rpow_pos_of_pos hrk_pos σ)
      exact le_of_mul_le_mul_left hw_c hcoef
  have hstep_bd : ‖xnext - xk‖ ≤ 3 * uk := by
    calc ‖xnext - xk‖ = ‖w_k - u_vec‖ := by dsimp [w_k, u_vec]; congr 1; abel
      _ ≤ ‖w_k‖ + ‖u_vec‖ := norm_sub_le _ _
      _ ≤ 2 * uk + uk := by rw [← huk_eq]; exact add_le_add hw_ub le_rfl
      _ = 3 * uk := by ring
  refine ⟨hstep_bd, ?_⟩
  have hproj_succ : xnext = Optimization.metricProj PiStar (xnext + v_k) := by
    rw [Optimization.eq_metricProj_iff hne_Pi hclosed_Pi hconv_Pi]
    exact ⟨hxnext_Pi, fun z hz ↦ by
      have h0 := (Optimization.mem_normalCone_iff.mp hv_nc).2 z hz
      rwa [show (xnext + v_k) - xnext = v_k by abel]⟩
  have hnonexp := (Optimization.lipschitzWith_one_metricProj PiStar).dist_le_mul
    (xnext + v_k) (xnext - gradMap f xnext)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hnonexp
  rw [naturalResidual_def]
  conv_lhs => arg 1; lhs; rw [hproj_succ]
  rw [show (xnext + v_k) - (xnext - gradMap f xnext) = gradMap f xnext + v_k by abel] at hnonexp
  let d_k : EuclideanSpace ℝ (Fin n) := xnext - xk
  have h1d : (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)) d_k = d_k := by
    ext i; simp
  have hsplit_res : gradMap f xnext + v_k =
      (gradMap f xnext - gradMap f xk - (Matrix.toEuclideanLin (hessMat f xk)) d_k) +
        ζ - (b₁ * rk_norm ^ σ) • d_k - (Matrix.toEuclideanLin Lam_k) d_k := by
    have hG_split : Gk = hessMat f xk +
        (b₁ * rk_norm ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ) + Lam_k := by
      dsimp only [Lam_k]; abel
    have hlin_d : (Matrix.toEuclideanLin Gk) d_k =
        (Matrix.toEuclideanLin (hessMat f xk)) d_k + (b₁ * rk_norm ^ σ) • d_k +
          (Matrix.toEuclideanLin Lam_k) d_k := by
      rw [hG_split, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        map_smul, LinearMap.smul_apply, h1d]
    dsimp only [v_k]
    change gradMap f xnext + (ζ - (gradMap f xk + (Matrix.toEuclideanLin Gk) d_k)) = _
    rw [hlin_d]
    abel
  have hu_sq_le : uk ^ 2 ≤ uk ^ (1 + σ) := by
    rw [← Real.rpow_natCast uk 2]
    exact Real.rpow_le_rpow_of_exponent_ge huk_pos huk_le1 (by norm_num; linarith)
  have hu_1ς_le : uk ^ (1 + ς) ≤ uk ^ (1 + σ) :=
    Real.rpow_le_rpow_of_exponent_ge huk_pos huk_le1 (by linarith)
  have hterm1 : ‖gradMap f xnext - gradMap f xk - (Matrix.toEuclideanLin (hessMat f xk)) d_k‖ ≤
      (9 * L_f / 2) * uk ^ (1 + σ) := by
    have hd_sq : ‖d_k‖ ^ 2 ≤ (3 * uk) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hstep_bd 2
    calc _ ≤ (L_f / 2) * ‖d_k‖ ^ 2 := htay_d
      _ ≤ (L_f / 2) * (3 * uk) ^ 2 := mul_le_mul_of_nonneg_left hd_sq (by positivity)
      _ = (9 * L_f / 2) * uk ^ 2 := by ring
      _ ≤ (9 * L_f / 2) * uk ^ (1 + σ) := mul_le_mul_of_nonneg_left hu_sq_le (by positivity)
  have hterm2 : ‖ζ‖ ≤ ((1 / 2 : ℝ) * M_r ^ (1 + ς)) * uk ^ (1 + σ) := by
    have hrpow := Real.rpow_le_rpow hrk_pos.le hrk_ub (by linarith : 0 ≤ 1 + ς)
    rw [Real.mul_rpow hMr_pos.le huk_pos.le] at hrpow
    have h2 : rk_norm ^ (1 + ς) ≤ M_r ^ (1 + ς) * uk ^ (1 + σ) :=
      hrpow.trans (mul_le_mul_of_nonneg_left hu_1ς_le (by positivity))
    calc ‖ζ‖ ≤ (1 / 2 : ℝ) * rk_norm ^ (1 + ς) := hζ_norm
      _ ≤ (1 / 2 : ℝ) * (M_r ^ (1 + ς) * uk ^ (1 + σ)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = ((1 / 2 : ℝ) * M_r ^ (1 + ς)) * uk ^ (1 + σ) := by ring
  have hterm3 : ‖(b₁ * rk_norm ^ σ) • d_k‖ ≤ (3 * b₁ * M_r ^ σ) * uk ^ (1 + σ) := by
    have hrpow := Real.rpow_le_rpow hrk_pos.le hrk_ub hσ0.le
    rw [Real.mul_rpow hMr_pos.le huk_pos.le] at hrpow
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hb₁.le (Real.rpow_nonneg hrk_pos.le _))]
    calc b₁ * rk_norm ^ σ * ‖d_k‖
        ≤ b₁ * (M_r ^ σ * uk ^ σ) * (3 * uk) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow hb₁.le) hstep_bd (norm_nonneg _)
            (mul_nonneg hb₁.le (by positivity))
      _ = (3 * b₁ * M_r ^ σ) * (uk ^ σ * uk ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = (3 * b₁ * M_r ^ σ) * uk ^ (1 + σ) := by rw [← Real.rpow_add huk_pos, add_comm σ 1]
  have hterm4 : ‖(Matrix.toEuclideanLin Lam_k) d_k‖ ≤ (3 * C_Λ) * uk ^ (1 + σ) := by
    calc ‖(Matrix.toEuclideanLin Lam_k) d_k‖ ≤ ‖Lam_k‖ * ‖d_k‖ :=
          norm_toEuclideanLin_le_opNorm _ _
      _ ≤ (C_Λ * uk) * (3 * uk) :=
          mul_le_mul hLam_bd hstep_bd (norm_nonneg _) (mul_nonneg hC_Λ.le huk_pos.le)
      _ = (3 * C_Λ) * uk ^ 2 := by ring
      _ ≤ (3 * C_Λ) * uk ^ (1 + σ) := mul_le_mul_of_nonneg_left hu_sq_le (by positivity)
  have h4sum : ‖gradMap f xnext + v_k‖ ≤
      ((9 * L_f / 2) + (1 / 2 : ℝ) * M_r ^ (1 + ς) + 3 * b₁ * M_r ^ σ + 3 * C_Λ) *
        uk ^ (1 + σ) := by
    rw [hsplit_res]
    have ha1 := norm_sub_le ((gradMap f xnext - gradMap f xk -
        (Matrix.toEuclideanLin (hessMat f xk)) d_k) + ζ - (b₁ * rk_norm ^ σ) • d_k)
      ((Matrix.toEuclideanLin Lam_k) d_k)
    have ha2 := norm_sub_le ((gradMap f xnext - gradMap f xk -
        (Matrix.toEuclideanLin (hessMat f xk)) d_k) + ζ) ((b₁ * rk_norm ^ σ) • d_k)
    have ha3 := norm_add_le (gradMap f xnext - gradMap f xk -
        (Matrix.toEuclideanLin (hessMat f xk)) d_k) ζ
    linarith
  exact hnonexp.trans h4sum

/-- **Theorem 5.2** (`\ref{slconverge}`, `main.tex:966-968`): under `IsPGiPNSeq`, Assumption 5.1
(`HessianLipAssm f x`), Assumption 5.4 (`IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q` with
`q ∈ (1 / (1 + σ), 1]`), and the regularized Hessian perturbation bound `\eqref{first-regterm}`
`‖hessErrorTerm G k ...‖ = O(dist(x^k, 𝒳*))`, the sequence `x` converges Q-superlinearly to
`xStar` with order `q * (1 + σ) > 1`. -/
theorem slconverge_of_hessErrorBound {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar)
    (hG_hess : ∀ᶠ k in atTop, SwitchCond B (x k) (xBar k) → MatrixGe (G k) (hessMat f (x k)))
    (hLipAssm : HessianLipAssm f x)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto x atTop (𝓝 xStar))
    {q : ℝ} (hq_mem : q ∈ Set.Ioc (1 / (1 + σ)) 1)
    (hEB : IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q)
    (hLam_bd : ∃ C > (0 : ℝ), ∀ᶠ k in atTop,
      ‖hessErrorTerm G k x xBar μBar f b₁ σ‖ ≤
        C * Metric.infDist (x k) (secondOrderStatSet f (PiMap B l u xStar))) :
    (∃ C_rate > (0 : ℝ), ∀ᶠ k in atTop,
      ‖x (k + 1) - xStar‖ ≤ C_rate * ‖x k - xStar‖ ^ (q * (1 + σ))) ∧
    Optimization.ConvergesQSuperlinearlyTo x xStar := by
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  rcases PGiPNParam_iff.mp hseq'.1 with ⟨_, hμMin, _, _, _, hb₁, _, _, _, hσ0, hσ1, hσς, _, _, _⟩
  have hq_gt : 1 / (1 + σ) < q := hq_mem.1
  have hq_pos : 0 < q := lt_trans (div_pos one_pos (by linarith)) hq_gt
  have hp_gt1 : 1 < q * (1 + σ) := by
    calc (1 : ℝ) = (1 / (1 + σ)) * (1 + σ) := by field_simp [show 1 + σ ≠ 0 by linarith]
      _ < q * (1 + σ) := mul_lt_mul_of_pos_right hq_gt (by linarith)
  have hσ_lt_q : σ < q := by
    have h1 : σ * (1 + σ) < 1 := by nlinarith
    exact ((lt_div_iff₀ (by linarith)).mpr h1).trans hq_gt
  have hσ_div_q : σ / q < 1 := (div_lt_one hq_pos).mpr hσ_lt_q
  have hσ_div_q_pos : 0 < σ / q := div_pos hσ0 hq_pos
  let PiStar := PiMap B l u xStar
  let XStar := secondOrderStatSet f PiStar
  have hxStar_X : xStar ∈ XStar :=
    xStar_mem_secondOrderStatSet hf B hlam1 hlam2 hl hu hseq hcBar hx_lim hq_pos hEB
  have hX_closed : IsClosed XStar := isClosed_secondOrderStatSet hf (isClosed_PiMap B l u xStar)
  have hX_ne : XStar.Nonempty := ⟨xStar, hxStar_X⟩
  have hclosed_Pi : IsClosed PiStar := isClosed_PiMap B l u xStar
  have hconv_Pi : Convex ℝ PiStar := convex_PiMap B l u xStar
  have hne_Pi : PiStar.Nonempty :=
    ⟨xStar, (Optimization.mem_normalCone_iff.mp (mem_secondOrderStatSet_iff.mp hxStar_X).1).1⟩
  obtain ⟨T, S, kBar, hstab, hcl⟩ := prop_supp hf B hlam1 hlam2 hl hu hseq hcBar
  have hPiStar_eq : PiStar = stablePi B l u T S :=
    (hcl xStar (Optimization.mem_clusterSet_iff.mpr hx_lim.mapClusterPt)).2.2.1
  obtain ⟨L₁, hL₁, hLip_grad, _, hμBar_mem⟩ := isPGiPNSeq_bounds hf B hlam1.le hlam2.le hseq
  let μTil : ℝ := max μMax (τ * (L₁ + α))
  obtain ⟨_, ε_eb, hε_eb, κ_eb, hκ_eb, hEB_bd⟩ := isHolderErrorBoundAt_iff.mp hEB
  obtain ⟨κHat, hκHat, hEB_ev⟩ := eventually_infDist_secondOrderStatSet_le_kktResidual hf B hlam1
    hlam2 hl hu hseq hcBar hx_lim hq_pos hEB
  obtain ⟨C_Λ, hC_Λ, hLam_ev⟩ := hLam_bd
  have hunit := unit_step hf B hlam1 hlam2 hl hu hseq hcBar hG_hess hLipAssm
  rcases hessianLipAssm_iff.mp hLipAssm with ⟨O, hO, hsub, hLoc⟩
  have hxStar_O : xStar ∈ O := hsub (Optimization.mem_clusterSet_iff.mpr hx_lim.mapClusterPt)
  obtain ⟨r_f, hr_f, L_f, hL_f, _, hLip_f⟩ := exists_local_lipschitz_ball hO hxStar_O hLoc
  let u_seq : ℕ → ℝ := fun k ↦ Metric.infDist (x k) XStar
  have hu_lim : Tendsto u_seq atTop (𝓝 0) := by
    have hdist0 : Tendsto (fun k ↦ dist (x k) xStar) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hx_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist0
      (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ Metric.infDist_le_dist_of_mem hxStar_X)
  let M_r : ℝ := max 1 μTil * (2 + L₁)
  have hMr_pos : 0 < M_r := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (by linarith)
  let c_r : ℝ := (κHat⁻¹) ^ (σ / q)
  let C_res : ℝ := (9 * L_f / 2) + (1 / 2 : ℝ) * M_r ^ (1 + ς) + 3 * b₁ * M_r ^ σ + 3 * C_Λ
  have hCres_pos : 0 < C_res := by positivity
  let C_u : ℝ := κ_eb * C_res ^ q
  have hu_rpow_lim : ∀ (c p : ℝ), 0 < p →
      Tendsto (fun k ↦ c * u_seq k ^ p) atTop (𝓝 0) := fun c p hp0 ↦ by
    have hp := (Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)).tendsto.comp hu_lim
    rw [Real.zero_rpow hp0.ne'] at hp
    simpa using tendsto_const_nhds.mul hp
  have hev_ζ : ∀ᶠ k in atTop,
      (1 / 2 : ℝ) * M_r ^ (1 + ς - σ) * u_seq k ^ (ς - σ) ≤ b₁ / 2 :=
    (hu_rpow_lim _ (ς - σ) (by linarith)).eventually (Iic_mem_nhds (by positivity))
  have hev_hess : ∀ᶠ k in atTop,
      (L_f / 2 + C_Λ) * u_seq k ^ (1 - σ / q) ≤ (b₁ * c_r) / 2 :=
    (hu_rpow_lim _ (1 - σ / q) (by linarith)).eventually (Iic_mem_nhds (by positivity))
  have hev_half : ∀ᶠ k in atTop, C_u * u_seq k ^ (q * (1 + σ) - 1) ≤ (1 / 2 : ℝ) :=
    (hu_rpow_lim _ (q * (1 + σ) - 1) (by linarith)).eventually (Iic_mem_nhds (by norm_num))
  have hx_succ_lim : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xStar) :=
    hx_lim.comp (tendsto_add_atTop_nat 1)
  have hall : ∀ᶠ k in atTop,
      ‖x (k + 1) - x k‖ ≤ 3 * u_seq k ∧
      u_seq (k + 1) ≤ C_u * u_seq k ^ (q * (1 + σ)) ∧
      u_seq (k + 1) ≤ (1 / 2 : ℝ) * u_seq k := by
    filter_upwards [eventually_gt_atTop kBar, hunit, hEB_ev, hLam_ev,
      hx_lim.eventually (Metric.ball_mem_nhds xStar (by positivity : 0 < r_f / 4)),
      hx_succ_lim.eventually (Metric.ball_mem_nhds xStar (lt_min (half_pos hr_f) hε_eb)),
      hu_lim.eventually (Iic_mem_nhds one_pos), hev_ζ, hev_hess, hev_half] with
      k hk_gt hk_unit hk_EB hk_Lam hk_ball hk_succ_ball hu_le1 hζ_ev hhess_ev hhalf_ev
    have hsw : SwitchCond B (x k) (xBar k) := (hstab k hk_gt).2.2.2.2.1
    have hPik : PiMap B l u (x k) = PiStar := by
      rw [hPiStar_eq]; exact (hstab k hk_gt).2.2.2.2.2
    have hxk_box : x k ∈ boxSet l u := hseq.mem_boxSet hlam1.le hlam2.le k
    have hxk_Pi : x k ∈ PiStar := by rw [← hPik]; exact self_mem_PiMap hxk_box
    obtain ⟨hls, hμBar_eq, hne, hsw_imp, _⟩ := hseq'.2.2 k
    obtain ⟨hnewt, _, _, _⟩ := hsw_imp hsw
    have hμBar_pos : 0 < μBar k := lt_of_lt_of_le hμMin (hμBar_mem k).1
    have hxBar_prox := hμBar_eq ▸
      ((isPGLineSearchStep_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hls).2.1
    have hrk_eq : KKTResidual f PiStar (μBar k) (x k) = μBar k • (x k - xBar k) := by
      rw [← hPik]; exact (remark_hybrid_iii B hlam1.le hlam2.le hxk_box hsw hμBar_pos hxBar_prox).2
    let r_k := KKTResidual f PiStar (μBar k) (x k)
    have hrk_pos : 0 < ‖r_k‖ := by
      dsimp only [r_k]; rw [hrk_eq, norm_smul, Real.norm_of_nonneg hμBar_pos.le]
      exact mul_pos hμBar_pos (norm_sub_pos_iff.mpr hne)
    obtain ⟨z_k, hz_X, huz⟩ := exists_closest_mem_secondOrderStatSet hX_closed hX_ne (x k)
    have hz_Pi : z_k ∈ PiStar :=
      (Optimization.mem_normalCone_iff.mp (mem_secondOrderStatSet_iff.mp hz_X).1).1
    have hz_box : z_k ∈ boxSet l u := (mem_PiMap_iff.mp hz_Pi).1
    have hu_eq : u_seq k = ‖x k - z_k‖ := by rw [← dist_eq_norm, huz]
    have hnat_z : naturalResidual f PiStar z_k = 0 :=
      (naturalResidual_eq_zero_iff hne_Pi hclosed_Pi hconv_Pi).mpr
        (mem_secondOrderStatSet_iff.mp hz_X).1
    have hnat_x_ne : naturalResidual f PiStar (x k) ≠ 0 := fun h0 ↦ by
      have hle := (kktResidual_le_of_muBar_mem f hclosed_Pi hconv_Pi hxk_Pi hμMin
        (hμBar_mem k)).1
      rw [h0, norm_zero, mul_zero] at hle
      linarith [hrk_pos]
    have hu_pos : 0 < u_seq k := by
      rw [hu_eq, norm_sub_pos_iff]
      intro hxz; exact hnat_x_ne (hxz ▸ hnat_z)
    have hnat_bd : ‖naturalResidual f PiStar (x k)‖ ≤ (2 + L₁) * u_seq k := by
      have hnonexp := (Optimization.lipschitzWith_one_metricProj PiStar).dist_le_mul
        (x k - gradMap f (x k)) (z_k - gradMap f z_k)
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hnonexp
      have hsub_nat : naturalResidual f PiStar (x k) =
          (x k - z_k) - (Optimization.metricProj PiStar (x k - gradMap f (x k)) -
            Optimization.metricProj PiStar (z_k - gradMap f z_k)) := by
        have h0 := congrArg (naturalResidual f PiStar (x k) - ·) hnat_z
        rw [sub_zero] at h0
        rw [← h0, naturalResidual_def, naturalResidual_def]; abel
      have hgrad_xz := hLip_grad (x k) hxk_box z_k hz_box
      have hsum2 : ‖(x k - gradMap f (x k)) - (z_k - gradMap f z_k)‖ ≤
          ‖x k - z_k‖ + L₁ * ‖x k - z_k‖ := by
        rw [show (x k - gradMap f (x k)) - (z_k - gradMap f z_k) =
          (x k - z_k) - (gradMap f (x k) - gradMap f z_k) by abel]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl hgrad_xz)
      calc ‖naturalResidual f PiStar (x k)‖
          ≤ ‖x k - z_k‖ + ‖Optimization.metricProj PiStar (x k - gradMap f (x k)) -
              Optimization.metricProj PiStar (z_k - gradMap f z_k)‖ := by
              rw [hsub_nat]; exact norm_sub_le _ _
        _ ≤ ‖x k - z_k‖ + ‖(x k - gradMap f (x k)) - (z_k - gradMap f z_k)‖ :=
            add_le_add le_rfl hnonexp
        _ ≤ ‖x k - z_k‖ + (‖x k - z_k‖ + L₁ * ‖x k - z_k‖) := add_le_add le_rfl hsum2
        _ = (2 + L₁) * u_seq k := by rw [hu_eq]; ring
    have hrk_ub : ‖r_k‖ ≤ M_r * u_seq k :=
      (kktResidual_le_of_muBar_mem f hclosed_Pi hconv_Pi hxk_Pi hμMin (hμBar_mem k)).1.trans
        (by dsimp [M_r]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnat_bd (by positivity))
    have hrk_lb : c_r * u_seq k ^ (σ / q) ≤ ‖r_k‖ ^ σ := by
      rw [hPik] at hk_EB
      have hpow_le : (κHat⁻¹ * u_seq k) ^ (σ / q) ≤ (‖r_k‖ ^ q) ^ (σ / q) :=
        Real.rpow_le_rpow (by positivity) ((inv_mul_le_iff₀ hκHat).mpr hk_EB) hσ_div_q_pos.le
      rw [Real.mul_rpow (inv_pos.mpr hκHat).le hu_pos.le,
        ← Real.rpow_mul hrk_pos.le, mul_div_cancel₀ σ hq_pos.ne'] at hpow_le
      exact hpow_le
    have hxk_rf : x k ∈ Metric.ball xStar r_f :=
      Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hk_ball) (by linarith))
    have hz_rf : z_k ∈ Metric.ball xStar r_f := by
      rw [Metric.mem_ball]
      have hdist_zx : dist z_k (x k) ≤ dist (x k) xStar := by
        rw [dist_comm z_k (x k), huz]; exact Metric.infDist_le_dist_of_mem hxStar_X
      linarith [dist_triangle z_k (x k) xStar, Metric.mem_ball.mp hk_ball]
    have hxs_rf : x (k + 1) ∈ Metric.ball xStar r_f :=
      Metric.mem_ball.mpr (lt_trans (lt_of_lt_of_le (Metric.mem_ball.mp hk_succ_ball)
        (min_le_left _ _)) (by linarith))
    have hLip_rf : ∀ a ∈ Metric.ball xStar r_f, ∀ b' ∈ Metric.ball xStar r_f,
        ‖hessMat f a - hessMat f b'‖ ≤ L_f * ‖a - b'‖ := fun a ha b' hb' ↦ by
      simpa only [dist_eq_norm] using hLip_f a ha b' hb'
    rw [isInexactNewtonCond_def] at hnewt
    rcases hnewt with ⟨hGk_sc, _, ζ, hζ_mem, hζ_bd⟩
    have hζ_norm : ‖ζ‖ ≤ (1 / 2 : ℝ) * ‖r_k‖ ^ (1 + ς) := by
      refine hζ_bd.trans ?_
      dsimp only [r_k]; rw [hrk_eq]
      exact mul_le_mul (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
        (min_le_right _ _) (le_min (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
        (by norm_num)
    have hζ_mem' : ζ ∈ VariationalAnalysis.innerLimitingSubdiff
        (ThetaFun f (PiMap B l u (x k)) (x k) (G k)) (x (k + 1)) := by
      rwa [hk_unit.2.2]
    have hv_nc := mem_normalCone_of_mem_innerLimitingSubdiff_thetaFun f B l u (x k)
      hGk_sc.isSymm hζ_mem'
    rw [hPik] at hv_nc
    have hGk_sc' : MatrixGeScalarId (G k) (b₁ * ‖r_k‖ ^ σ) := by
      dsimp only [r_k]; rwa [hrk_eq]
    have hLam_bd' : ‖G k - hessMat f (x k) -
        (b₁ * ‖r_k‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ C_Λ * u_seq k := by
      dsimp only [r_k]; rw [hrk_eq, ← hessErrorTerm_def]; exact hk_Lam
    have htay_xz := norm_gradMap_sub_hessMat_le_on_convex hf (convex_ball xStar r_f) hL_f
      hLip_rf hxk_rf hz_rf
    have htay_d := norm_gradMap_sub_hessMat_le_on_convex hf (convex_ball xStar r_f) hL_f
      hLip_rf hxk_rf hxs_rf
    obtain ⟨hstep_bd, hnat_succ_bd⟩ := slconverge_step_bound hne_Pi hclosed_Pi hconv_Pi hb₁ hσ0
      hσ1 hσς hL_f hC_Λ hMr_pos hu_pos hu_le1 hu_eq hrk_pos hrk_ub hrk_lb hζ_ev hhess_ev hz_Pi
      (mem_secondOrderStatSet_iff.mp hz_X).1 hGk_sc' hζ_norm hv_nc hLam_bd' htay_xz htay_d
    have hx_succ_Pi : x (k + 1) ∈ PiStar := (Optimization.mem_normalCone_iff.mp hv_nc).1
    have hu_succ_bd : u_seq (k + 1) ≤ C_u * u_seq k ^ (q * (1 + σ)) := by
      have hEB_k := hEB_bd (x (k + 1)) ⟨Metric.mem_closedBall.mpr
        (le_trans (Metric.mem_ball.mp hk_succ_ball).le (min_le_right _ _)), hx_succ_Pi⟩
      have hpow := Real.rpow_le_rpow (norm_nonneg _) hnat_succ_bd hq_pos.le
      rw [Real.mul_rpow hCres_pos.le (Real.rpow_nonneg hu_pos.le _),
        ← Real.rpow_mul hu_pos.le, mul_comm (1 + σ) q] at hpow
      calc u_seq (k + 1) ≤ κ_eb * ‖naturalResidual f PiStar (x (k + 1))‖ ^ q := hEB_k
        _ ≤ κ_eb * (C_res ^ q * u_seq k ^ (q * (1 + σ))) :=
            mul_le_mul_of_nonneg_left hpow hκ_eb.le
        _ = C_u * u_seq k ^ (q * (1 + σ)) := by dsimp [C_u, C_res]; ring
    have hu_half_bd : u_seq (k + 1) ≤ (1 / 2 : ℝ) * u_seq k := by
      have hp_split : u_seq k ^ (q * (1 + σ)) = u_seq k ^ (q * (1 + σ) - 1) * u_seq k := by
        calc u_seq k ^ (q * (1 + σ)) = u_seq k ^ ((q * (1 + σ) - 1) + 1) := by ring_nf
          _ = u_seq k ^ (q * (1 + σ) - 1) * u_seq k ^ (1 : ℝ) := Real.rpow_add hu_pos _ _
          _ = u_seq k ^ (q * (1 + σ) - 1) * u_seq k := by rw [Real.rpow_one]
      calc u_seq (k + 1) ≤ C_u * u_seq k ^ (q * (1 + σ)) := hu_succ_bd
        _ = (C_u * u_seq k ^ (q * (1 + σ) - 1)) * u_seq k := by rw [hp_split]; ring
        _ ≤ (1 / 2 : ℝ) * u_seq k := mul_le_mul_of_nonneg_right hhalf_ev hu_pos.le
    exact ⟨hstep_bd, hu_succ_bd, hu_half_bd⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hall
  have htail := dist_le_geom_tail_of_step_le hx_lim (by norm_num : (0 : ℝ) ≤ 3)
    (fun _ ↦ Metric.infDist_nonneg) (fun k hk ↦ (hK₀ k hk).1) (fun k hk ↦ (hK₀ k hk).2.2)
  let C_rate : ℝ := 6 * C_u
  have hCrate_pos : 0 < C_rate := by positivity
  have hrate_ev : ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ C_rate * ‖x k - xStar‖ ^ (q * (1 + σ)) := by
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hu_x : u_seq k ≤ ‖x k - xStar‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hxStar_X
    have hpow : u_seq k ^ (q * (1 + σ)) ≤ ‖x k - xStar‖ ^ (q * (1 + σ)) :=
      Real.rpow_le_rpow Metric.infDist_nonneg hu_x (by linarith)
    have htail_k : ‖x (k + 1) - xStar‖ ≤ 6 * u_seq (k + 1) := by
      have h0 := htail (k + 1) (by omega)
      change ‖x (k + 1) - xStar‖ ≤ 2 * 3 * u_seq (k + 1) at h0
      linarith
    calc ‖x (k + 1) - xStar‖ ≤ 6 * u_seq (k + 1) := htail_k
      _ ≤ 6 * (C_u * u_seq k ^ (q * (1 + σ))) :=
          mul_le_mul_of_nonneg_left (hK₀ k hk).2.1 (by norm_num)
      _ = C_rate * u_seq k ^ (q * (1 + σ)) := by dsimp [C_rate]; ring
      _ ≤ C_rate * ‖x k - xStar‖ ^ (q * (1 + σ)) := mul_le_mul_of_nonneg_left hpow hCrate_pos.le
  refine ⟨⟨C_rate, hCrate_pos, hrate_ev⟩, ?_⟩
  let ε_sl : ℕ → ℝ := fun k ↦ C_rate * dist (x k) xStar ^ (q * (1 + σ) - 1)
  have hε_lim : Tendsto ε_sl atTop (𝓝 0) := by
    have hdist0 : Tendsto (fun k ↦ dist (x k) xStar) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hx_lim
    have hp := (Real.continuousAt_rpow_const 0 (q * (1 + σ) - 1)
      (Or.inr (by linarith))).tendsto.comp hdist0
    rw [Real.zero_rpow (by linarith : (q * (1 + σ) - 1 : ℝ) ≠ 0)] at hp
    simpa [ε_sl] using tendsto_const_nhds.mul hp
  refine Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul hε_lim ?_
  filter_upwards [hrate_ev] with k hk
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hx0 : ‖x k - xStar‖ = 0
  · rw [hx0, Real.zero_rpow (by linarith : q * (1 + σ) ≠ 0), mul_zero] at hk
    rw [hx0, mul_zero]; exact hk
  · have hx_pos : 0 < ‖x k - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    have hp : ‖x k - xStar‖ ^ (q * (1 + σ)) =
        ‖x k - xStar‖ ^ (q * (1 + σ) - 1) * ‖x k - xStar‖ := by
      calc ‖x k - xStar‖ ^ (q * (1 + σ)) = ‖x k - xStar‖ ^ ((q * (1 + σ) - 1) + 1) := by ring_nf
        _ = ‖x k - xStar‖ ^ (q * (1 + σ) - 1) * ‖x k - xStar‖ ^ (1 : ℝ) :=
            Real.rpow_add hx_pos _ _
        _ = ‖x k - xStar‖ ^ (q * (1 + σ) - 1) * ‖x k - xStar‖ := by rw [Real.rpow_one]
    calc ‖x (k + 1) - xStar‖ ≤ C_rate * ‖x k - xStar‖ ^ (q * (1 + σ)) := hk
      _ = ε_sl k * ‖x k - xStar‖ := by dsimp [ε_sl]; rw [dist_eq_norm, hp]; ring

private theorem hessianLipAssm_of_affine {m n : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun z ↦ h (matMulLin A z - b)) (hh : ContDiff ℝ 2 h)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    {O_h : Set (EuclideanSpace ℝ (Fin m))} (hO_h : IsOpen O_h)
    (hxStar_Oh : matMulLin A xStar - b ∈ O_h) (hLip_h : LocallyLipschitzOn O_h (hessMat h)) :
    HessianLipAssm f x := by
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun z ↦ matMulLin A z - b
  have hφ_cont : Continuous φ := (matMulLin A).continuous.sub continuous_const
  let O : Set (EuclideanSpace ℝ (Fin n)) := φ ⁻¹' O_h
  have hO : IsOpen O := hO_h.preimage hφ_cont
  have hsub : Optimization.clusterSet x ⊆ O := by
    rw [Optimization.clusterSet_eq_singleton_of_tendsto hx_lim]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; exact hxStar_Oh
  refine hessianLipAssm_iff.mpr ⟨O, hO, hsub, fun z hz ↦ ?_⟩
  obtain ⟨r_h, hr_h, L_h, hL_h, _, hLip_ball⟩ := exists_local_lipschitz_ball hO_h hz hLip_h
  let r : ℝ := r_h / (‖matMulLin A‖ + 1)
  have hr : 0 < r := div_pos hr_h (by positivity)
  let K : ℝ≥0 := ⟨‖Aᵀ‖ * L_h * ‖matMulLin A‖ * ‖A‖, by positivity⟩
  refine ⟨K, Metric.ball z r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha c hc
  have hφ_ball : ∀ w ∈ Metric.ball z r, φ w ∈ Metric.ball (φ z) r_h := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm, show φ w - φ z = matMulLin A (w - z) by
      dsimp [φ]; rw [map_sub]; abel]
    have hle : ‖matMulLin A (w - z)‖ ≤ ‖matMulLin A‖ * dist w z := by
      simpa only [dist_eq_norm] using (matMulLin A).le_opNorm (w - z)
    calc ‖matMulLin A (w - z)‖ ≤ ‖matMulLin A‖ * dist w z := hle
      _ ≤ ‖matMulLin A‖ * r := mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hw).le (norm_nonneg _)
      _ < (‖matMulLin A‖ + 1) * r := by
          nlinarith [norm_nonneg (matMulLin A)]
      _ = r_h := by dsimp [r]; field_simp [show ‖matMulLin A‖ + 1 ≠ 0 by positivity]
  have hhess_eq : ∀ w, hessMat f w = Aᵀ * hessMat h (φ w) * A := fun w ↦ by
    rw [hf_eq]; exact hessMat_comp_affine A b hh w
  have hdiff_mat : hessMat f a - hessMat f c = Aᵀ * (hessMat h (φ a) - hessMat h (φ c)) * A := by
    rw [hhess_eq a, hhess_eq c, Matrix.mul_sub, Matrix.sub_mul]
  have hmul : ‖Aᵀ * (hessMat h (φ a) - hessMat h (φ c)) * A‖ ≤
      ‖Aᵀ‖ * ‖hessMat h (φ a) - hessMat h (φ c)‖ * ‖A‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left le_rfl (norm_nonneg _)))
      (norm_nonneg _))
  have hdist_h := hLip_ball _ (hφ_ball a ha) _ (hφ_ball c hc)
  have hdist_φ : dist (φ a) (φ c) ≤ ‖matMulLin A‖ * dist a c := by
    rw [dist_eq_norm, show φ a - φ c = matMulLin A (a - c) by dsimp [φ]; rw [map_sub]; abel,
      dist_eq_norm a c]
    exact (matMulLin A).le_opNorm (a - c)
  rw [dist_eq_norm, hdiff_mat]
  calc ‖Aᵀ * (hessMat h (φ a) - hessMat h (φ c)) * A‖
      ≤ ‖Aᵀ‖ * dist (hessMat h (φ a)) (hessMat h (φ c)) * ‖A‖ := by
        simpa only [dist_eq_norm] using hmul
    _ ≤ ‖Aᵀ‖ * (L_h * (‖matMulLin A‖ * dist a c)) * ‖A‖ := by
        gcongr; exact hdist_h.trans (mul_le_mul_of_nonneg_left hdist_φ hL_h)
    _ = (K : ℝ) * dist a c := by
        change _ = (‖Aᵀ‖ * L_h * ‖matMulLin A‖ * ‖A‖) * dist a c; ring

/-- **Theorem 5.2 for `G_k^3`** (`\ref{slconverge}`, `main.tex:966-968`): unconditional
Q-superlinear convergence of order `q * (1 + σ)` for `G_k = hessApprox3` under Assumption 5.1
(`HessianLipAssm f x`) and Assumption 5.4 (`IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q`).
-/
theorem slconverge_hessApprox3 {p n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hG : ∀ k, G k = hessApprox3 f b₁ b₂ σ (μBar k) (x k) (xBar k))
    (hLipAssm : HessianLipAssm f x)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto x atTop (𝓝 xStar))
    {q : ℝ} (hq_mem : q ∈ Set.Ioc (1 / (1 + σ)) 1)
    (hEB : IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q) :
    (∃ C_rate > (0 : ℝ), ∀ᶠ k in atTop,
      ‖x (k + 1) - xStar‖ ≤ C_rate * ‖x k - xStar‖ ^ (q * (1 + σ))) ∧
    Optimization.ConvergesQSuperlinearlyTo x xStar := by
  have hcBar_raw := exists_hessApprox3_norm_bound_of_seq hf B hlam1.le hlam2.le hseq hG
  have hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar :=
    ⟨hcBar_raw.choose, hcBar_raw.choose_spec.1, fun k _ ↦ hcBar_raw.choose_spec.2 k⟩
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  rcases PGiPNParam_iff.mp hseq'.1 with ⟨_, _, _, _, _, hb₁, hb₂, _, _, _, _, _, _, _, _⟩
  have hG_hess : ∀ᶠ k in atTop, SwitchCond B (x k) (xBar k) → MatrixGe (G k) (hessMat f (x k)) :=
    Eventually.of_forall fun k _ ↦ by
      rw [hG k]; exact (hessApprox3_cond hf hb₁.le hb₂ σ (μBar k) (x k) (xBar k)).2
  have hq_pos : 0 < q := lt_trans (div_pos one_pos (by linarith)) hq_mem.1
  have hxStar := xStar_mem_secondOrderStatSet hf B hlam1 hlam2 hl hu hseq hcBar hx_lim hq_pos hEB
  have hLam_bd := hessApprox3_error_eq_O_dist hf hG hx_lim hxStar hLipAssm
  exact slconverge_of_hessErrorBound hf B hlam1 hlam2 hl hu hseq hcBar hG_hess hLipAssm hx_lim
    hq_mem hEB hLam_bd

/-- **Sharp repaired Theorem 5.2 for `G_k^1`**: under `f(x) = h(Ax - b)`, local Lipschitz
continuity of `hessMat h` near `matMulLin A xStar - b`, `(hessMat h (matMulLin A z - b)).PosSemidef`
for `z ∈ secondOrderStatSet f (PiMap B l u xStar) ∩ Metric.closedBall xStar δ₀`, and Assumption 5.4,
`x` converges Q-superlinearly to `xStar` with order `q * (1 + σ)`. -/
theorem slconverge_hessApprox1 {m p n : ℕ} [NeZero m]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun z ↦ h (matMulLin A z - b)) (hh : ContDiff ℝ 2 h)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox1 h A b f b₁ b₂ σ (μBar k) (x k) (xBar k))
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto x atTop (𝓝 xStar))
    {q : ℝ} (hq_mem : q ∈ Set.Ioc (1 / (1 + σ)) 1)
    (hEB : IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q)
    {O_h : Set (EuclideanSpace ℝ (Fin m))} (hO_h : IsOpen O_h)
    (hxStar_Oh : matMulLin A xStar - b ∈ O_h) (hLip_h : LocallyLipschitzOn O_h (hessMat h))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpos_h : ∀ z ∈ secondOrderStatSet f (PiMap B l u xStar) ∩ Metric.closedBall xStar δ₀,
      (hessMat h (matMulLin A z - b)).PosSemidef) :
    (∃ C_rate > (0 : ℝ), ∀ᶠ k in atTop,
      ‖x (k + 1) - xStar‖ ≤ C_rate * ‖x k - xStar‖ ^ (q * (1 + σ))) ∧
    Optimization.ConvergesQSuperlinearlyTo x xStar := by
  have hf : ContDiff ℝ 2 f := hf_eq ▸ hh.comp ((matMulLin A).contDiff.sub contDiff_const)
  have hLipAssm := hessianLipAssm_of_affine A b hf_eq hh hx_lim hO_h hxStar_Oh hLip_h
  have hcBar_raw := exists_hessApprox1_norm_bound_of_seq A b hf_eq hf hh B hlam1.le hlam2.le hseq hG
  have hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar :=
    ⟨hcBar_raw.choose, hcBar_raw.choose_spec.1, fun k _ ↦ hcBar_raw.choose_spec.2 k⟩
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  rcases PGiPNParam_iff.mp hseq'.1 with ⟨_, _, _, _, _, hb₁, hb₂, _, _, _, _, _, _, _, _⟩
  have hG_hess : ∀ᶠ k in atTop, SwitchCond B (x k) (xBar k) → MatrixGe (G k) (hessMat f (x k)) :=
    Eventually.of_forall fun k _ ↦ by
      rw [hG k]; exact (hessApprox1_cond A b hf_eq hh hb₁.le hb₂ σ (μBar k) (x k) (xBar k)).2
  have hq_pos : 0 < q := lt_trans (div_pos one_pos (by linarith)) hq_mem.1
  have hxStar := xStar_mem_secondOrderStatSet hf B hlam1 hlam2 hl hu hseq hcBar hx_lim hq_pos hEB
  have hLam_bd := hessApprox1_error_eq_O_dist A b hh hG hx_lim hxStar hO_h hxStar_Oh hLip_h
    hδ₀ hpos_h
  exact slconverge_of_hessErrorBound hf B hlam1 hlam2 hl hu hseq hcBar hG_hess hLipAssm hx_lim
    hq_mem hEB hLam_bd

/-- **Sharp repaired Theorem 5.2 for `G_k^2`**: under `f(x) = h(Ax - b)`, local Lipschitz
continuity of `hessMat h` near `matMulLin A xStar - b`, `(hessMat h (matMulLin A z - b)).PosSemidef`
for `z ∈ secondOrderStatSet f (PiMap B l u xStar) ∩ Metric.closedBall xStar δ₀`, and Assumption 5.4,
`x` converges Q-superlinearly to `xStar` with order `q * (1 + σ)`. -/
theorem slconverge_hessApprox2 {m p n : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun z ↦ h (matMulLin A z - b)) (hh : ContDiff ℝ 2 h)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox2 h A b b₁ σ (μBar k) (x k) (xBar k))
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto x atTop (𝓝 xStar))
    {q : ℝ} (hq_mem : q ∈ Set.Ioc (1 / (1 + σ)) 1)
    (hEB : IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q)
    {O_h : Set (EuclideanSpace ℝ (Fin m))} (hO_h : IsOpen O_h)
    (hxStar_Oh : matMulLin A xStar - b ∈ O_h) (hLip_h : LocallyLipschitzOn O_h (hessMat h))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpos_h : ∀ z ∈ secondOrderStatSet f (PiMap B l u xStar) ∩ Metric.closedBall xStar δ₀,
      (hessMat h (matMulLin A z - b)).PosSemidef) :
    (∃ C_rate > (0 : ℝ), ∀ᶠ k in atTop,
      ‖x (k + 1) - xStar‖ ≤ C_rate * ‖x k - xStar‖ ^ (q * (1 + σ))) ∧
    Optimization.ConvergesQSuperlinearlyTo x xStar := by
  have hf : ContDiff ℝ 2 f := hf_eq ▸ hh.comp ((matMulLin A).contDiff.sub contDiff_const)
  have hLipAssm := hessianLipAssm_of_affine A b hf_eq hh hx_lim hO_h hxStar_Oh hLip_h
  have hcBar_raw := exists_hessApprox2_norm_bound_of_seq A b hf_eq hf hh B hlam1.le hlam2.le hseq hG
  have hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar :=
    ⟨hcBar_raw.choose, hcBar_raw.choose_spec.1, fun k _ ↦ hcBar_raw.choose_spec.2 k⟩
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  rcases PGiPNParam_iff.mp hseq'.1 with ⟨_, _, _, _, _, hb₁, _, _, _, _, _, _, _, _, _⟩
  have hG_hess : ∀ᶠ k in atTop, SwitchCond B (x k) (xBar k) → MatrixGe (G k) (hessMat f (x k)) :=
    Eventually.of_forall fun k _ ↦ by
      rw [hG k]; exact (hessApprox2_cond A b hf_eq hh hb₁.le σ (μBar k) (x k) (xBar k)).2
  have hq_pos : 0 < q := lt_trans (div_pos one_pos (by linarith)) hq_mem.1
  have hxStar := xStar_mem_secondOrderStatSet hf B hlam1 hlam2 hl hu hseq hcBar hx_lim hq_pos hEB
  have hLam_bd := hessApprox2_error_eq_O_dist A b hf_eq hh hG hx_lim hxStar hO_h hxStar_Oh hLip_h
    hδ₀ hpos_h
  exact slconverge_of_hessErrorBound hf B hlam1 hlam2 hl hu hseq hcBar hG_hess hLipAssm hx_lim
    hq_mem hEB hLam_bd

end Theorem52

end Papers.arxiv_2312_15718
