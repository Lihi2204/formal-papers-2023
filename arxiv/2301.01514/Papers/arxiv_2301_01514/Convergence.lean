module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Zheng, Emilie Chouzenoux, Laurent
   Duval, "PENDANTSS: PEnalized Norm-ratios Disentangling Additive Noise, Trend and Sparse
   Spikes", arXiv:2301.01514 (v1), https://arxiv.org/abs/2301.01514v1, DOI:
   https://doi.org/10.1109/LSP.2023.3251891. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.Basic
public import Papers.arxiv_2301_01514.Algorithm

import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# PENDANTSS Global Convergence Theorem, Counterexample, and Box-Simplex Specialization

Formalization of Theorem 1 (global convergence of TR-BC-VMFB to a critical point via the
nonsmooth Kurdyka–Łojasiewicz property), a sharpness counterexample for unbounded trajectories,
and the Section IV-B specialization to box and unit-simplex constraints with closed-form updates
from Paul Zheng, Emilie Chouzenoux, and Laurent Duval, *PENDANTSS: PEnalized Norm-ratios
Disentangling Additive Noise, Trend and Sparse Spikes* (`arXiv:2301.01514v1`).

## Main declarations

* `Papers.arxiv_2301_01514.tr_bc_vmfb_converges_to_critical`,
  `Papers.arxiv_2301_01514.tr_bc_vmfb_converges_of_compact`,
  `Papers.arxiv_2301_01514.tr_bc_vmfb_trend_converges`,
  `Papers.arxiv_2301_01514.eventually_stopping_criterion_reached`: finite-length global
  convergence of TR-BC-VMFB iterates `(s_k, π_k)` to a critical point `(sHat, piHat)` of
  `totalObj`, convergence of `estimateTrend`, and eventual satisfaction of the Algorithm 1
  stopping criterion `‖s_k - s_{k+1}‖ ≤ ε`.
* `Papers.arxiv_2301_01514.isSignalSubproblemSol_of_isMinOn_majorant`,
  `Papers.arxiv_2301_01514.isKernelSubproblemSol_of_isMinOn_majorant`: exact minimizers over
  convex `(C₁, C₂)` of the quadratic majorants in Eqs. (14) and (18) satisfy the inexact
  subproblem conditions Eqs. (17) and (19) whenever `1 ≤ γ_s` / `1 ≤ γ_π`.
* `Papers.arxiv_2301_01514.counterexample_unguarded_eq14_totalObj`,
  `Papers.arxiv_2301_01514.counterexample_unbounded_theorem1`,
  `Papers.arxiv_2301_01514.counterexample_exact_majorant_minimizer_lt_one`: sharpness
  counterexamples for unguarded Eqs. (14)/(16) on `totalObj`, unbounded trajectories in
  Theorem 1, and exact majorant minimizers when `γ < 1`.
* `Papers.arxiv_2301_01514.boxSet`, `Papers.arxiv_2301_01514.unitSimplexSet`,
  `Papers.arxiv_2301_01514.mem_unitSimplexSet_iff_nonneg_sum_one`,
  `Papers.arxiv_2301_01514.boxClampProj`,
  `Papers.arxiv_2301_01514.isSignalSubproblemSol_boxClampProj`,
  `Papers.arxiv_2301_01514.isKernelSubproblemSol_unitSimplexProj`,
  `Papers.arxiv_2301_01514.exists_intended_domain_pendantss_convergence_witness`: Section IV-B
  box/simplex constraint sets, closed-form projections (Section IV-B unnumbered display,
  `main.tex:378–385`), and a non-degenerate intended-domain convergence witness.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.01514v1`) and
`supplementary_final.tex`:

* `main.tex`, Section III-B & Section III-C (`main.tex:297–361`), Algorithm 1, Eqs. (14), (17),
  (18), (19), and Theorem 1, and `supplementary_final.tex`, Section 1 (`lines 126–179`):
  `tr_bc_vmfb_converges_to_critical`, `tr_bc_vmfb_converges_of_compact`,
  `tr_bc_vmfb_trend_converges`, `eventually_stopping_criterion_reached`,
  `isSignalSubproblemSol_of_isMinOn_majorant`, `isKernelSubproblemSol_of_isMinOn_majorant`,
  `counterexample_unguarded_eq14_totalObj`, `counterexample_unbounded_theorem1`,
  `counterexample_exact_majorant_minimizer_lt_one`.
* `main.tex`, Section IV-B (`main.tex:376–390`):
  `boxSet`, `unitSimplexSet`, `mem_unitSimplexSet_iff_nonneg_sum_one`, `boxClampProj`,
  `isSignalSubproblemSol_boxClampProj`, `isKernelSubproblemSol_unitSimplexProj`,
  `exists_intended_domain_pendantss_convergence_witness`.

## Formalization Notes

* **Missing trajectory boundedness hypothesis and positive lower safeguard in Lemma 1 and
  Theorem 1**:
  `main.tex` Theorem 1 (`main.tex:358–361`) states convergence of `(s_k, π_k)` to a critical
  point assuming only semialgebraicity of `(C₁, C₂)` and Lipschitz continuity of `∇f` on
  `dom(Ω)`, omitting boundedness of `(s_k, π_k)_{k ∈ ℕ}` (used implicitly in
  `supplementary_final.tex` Lemma 1 and [16, Theorem 3.1]). `counterexample_unbounded_theorem1`
  exhibits an instance on `ℝ¹ × ℝ¹` where all stated hypotheses hold (`∇f` is globally Lipschitz,
  `C₁ = [2, ∞)` and `C₂ = {1}` are closed, nonempty, convex, and semialgebraic, and Condition (9)
  holds) yet `totalObj` has no critical point. Adding
  `Bornology.IsBounded (Set.range fun k ↦ (s k, π k))` (automatic when `C₁, C₂` are compact, as
  in Section IV-B) restores Theorem 1 (`tr_bc_vmfb_converges_to_critical`). Moreover,
  `counterexample_unguarded_lipConst2_zero` verifies that taking the unguarded norm-squared
  Lipschitz constant `‖H ∘ convKernelOp s‖²` (`Λ_min = 0`) vanishes at `s = 0 ∈ [0, 100]¹`,
  violating `0 < lam_lo ≤ Λ₂(s_k)` in `supplementary_final.tex` Lemma 1 (`line 136`), whereas
  safeguarding with any `Λ_min > 0` yields valid Lipschitz constants satisfying Lemma 1.
* **Step-size condition `1 ≤ γ_s` / `1 ≤ γ_π` for exact majorant minimizers (`main.tex:332,349`)**:
  `main.tex` Algorithm 1 (`line 264`) allows step sizes `γ_{s,k}, γ_{π,k} ∈ [γ_min, 2 - γ_bar]`,
  yet `main.tex:332` and `main.tex:349` assert that any exact minimizer over `C₁` (resp. `C₂`) of
  the quadratic majorant in Eq. (14) (resp. Eq. (18)) satisfies the inexact subproblem
  condition Eq. (17) (resp. Eq. (19)). This holds for `1 ≤ γ_s` and `1 ≤ γ_π` (including the
  paper's choice `γ = 1.9` in Section IV-B) and fails when `γ < 1`
  (`counterexample_exact_majorant_minimizer_lt_one`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_01514

/-! ### Section 1: Global Convergence of TR-BC-VMFB (Theorem 1) -/

section GlobalConvergence

private lemma tendsto_convZeroPad {N L : ℕ}
    {s : ℕ → EuclideanSpace ℝ (Fin N)} {π : ℕ → EuclideanSpace ℝ (Fin L)}
    {sHat : EuclideanSpace ℝ (Fin N)} {piHat : EuclideanSpace ℝ (Fin L)}
    (hs : Tendsto s atTop (𝓝 sHat)) (hπ : Tendsto π atTop (𝓝 piHat)) :
    Tendsto (fun k ↦ convZeroPad (π k) (s k)) atTop (𝓝 (convZeroPad piHat sHat)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs_zero : Tendsto (fun k ↦ ‖s k - sHat‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hs
  have hπ_zero : Tendsto (fun k ↦ ‖π k - piHat‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hπ
  have hπ_ev : ∀ᶠ k in atTop, ‖π k‖ ≤ ‖piHat‖ + 1 := by
    filter_upwards [hπ_zero.eventually (Iic_mem_nhds zero_lt_one)] with k hk
    calc ‖π k‖ = ‖(π k - piHat) + piHat‖ := by rw [sub_add_cancel]
      _ ≤ ‖π k - piHat‖ + ‖piHat‖ := norm_add_le _ _
      _ ≤ 1 + ‖piHat‖ := add_le_add hk le_rfl
      _ = ‖piHat‖ + 1 := add_comm _ _
  have hlim_ub : Tendsto
      (fun k ↦ Real.sqrt L * (‖piHat‖ + 1) * ‖s k - sHat‖ +
        Real.sqrt L * ‖π k - piHat‖ * ‖sHat‖)
      atTop (𝓝 0) := by
    simpa using ((hs_zero.const_mul (Real.sqrt L * (‖piHat‖ + 1))).add
      ((hπ_zero.const_mul (Real.sqrt L)).mul_const ‖sHat‖))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hπ_ev] with k hk
  have hsplit : convZeroPad (π k) (s k) - convZeroPad piHat sHat =
      convZeroPad (π k) (s k - sHat) + convZeroPad (π k - piHat) sHat := by
    rw [convZeroPad_sub_right, convZeroPad_sub_left]; abel
  rw [hsplit]
  calc ‖convZeroPad (π k) (s k - sHat) + convZeroPad (π k - piHat) sHat‖
      ≤ ‖convZeroPad (π k) (s k - sHat)‖ + ‖convZeroPad (π k - piHat) sHat‖ := norm_add_le _ _
    _ ≤ Real.sqrt L * ‖π k‖ * ‖s k - sHat‖ + Real.sqrt L * ‖π k - piHat‖ * ‖sHat‖ :=
        add_le_add (norm_convZeroPad_le _ _) (norm_convZeroPad_le _ _)
    _ ≤ Real.sqrt L * (‖piHat‖ + 1) * ‖s k - sHat‖ + Real.sqrt L * ‖π k - piHat‖ * ‖sHat‖ :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg L)) (norm_nonneg _)) le_rfl

/-- Finite-length global convergence of a bounded trust-region block-coordinate variable-metric
forward-backward (`IsTRBCVMFBSeq`) sequence `(s_k, π_k)_{k ∈ ℕ}` with step sizes in
`[γ_min, 2 - γ_bar]` (`0 < γ_min`, `0 < γ_bar`), `θ ∈ [0, 1]`, and closed semialgebraic
constraint sets `(C₁, C₂)` to a critical point `(sHat, piHat)` of `totalObj`. -/
theorem tr_bc_vmfb_converges_to_critical {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N))
    {lam p q α β η Λ_min θ γ_min γ_bar κ₁ κ₂ : ℝ} {I_max : ℕ}
    (hlam : 0 ≤ lam) (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hΛ_min : 0 < Λ_min)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hγ_pos : 0 < γ_min) (hγ_bar : 0 < γ_bar)
    {γ_s γ_π : ℕ → ℝ} (hγs : ∀ k, γ_s k ∈ Set.Icc γ_min (2 - γ_bar))
    (hγπ : ∀ k, γ_π k ∈ Set.Icc γ_min (2 - γ_bar))
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    (hC₁_closed : IsClosed C₁) (hC₂_closed : IsClosed C₂)
    (hC₁_sa : TauCeti.IsSemialgebraic ((WithLp.equiv 2 (Fin N → ℝ)) '' C₁))
    (hC₂_sa : TauCeti.IsSemialgebraic ((WithLp.equiv 2 (Fin L → ℝ)) '' C₂))
    {s : ℕ → EuclideanSpace ℝ (Fin N)} {π : ℕ → EuclideanSpace ℝ (Fin L)}
    (hseq : IsTRBCVMFBSeq H y lam p q α β η Λ_min θ κ₁ κ₂ I_max γ_s γ_π C₁ C₂ s π)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ (s k, π k))) :
    ∃ (sHat : EuclideanSpace ℝ (Fin N)) (piHat : EuclideanSpace ℝ (Fin L)),
      Summable (fun k ↦ ‖(s (k + 1), π (k + 1)) - (s k, π k)‖) ∧
      Tendsto (fun k ↦ (s k, π k)) atTop (𝓝 (sHat, piHat)) ∧
      sHat ∈ C₁ ∧ piHat ∈ C₂ ∧
      (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (totalObj H y lam p q α β η C₁ C₂) (sHat, piHat) := by
  let φ := totalObj H y lam p q α β η C₁ C₂
  let z : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) := fun k ↦ (s k, π k)
  have h2_sub : 0 < 2 - γ_bar := by linarith [(hγs 0).1, (hγs 0).2]
  have hH1 : ∃ a > (0 : ℝ), ∀ k,
      φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k) :=
    ⟨(Λ_min * γ_bar / (2 - γ_bar)) / 2, by positivity, fun k ↦
      sufficient_decrease_step H y hlam hp hp2 hq hα hβ hη hΛ_min hθ hθ1
        hγ_pos hγ_bar hγs hγπ hseq k⟩
  obtain ⟨lam_lo, lam_hi, hlam_lo, hlam_le, hmetric_bds⟩ :=
    loewner_and_lipConst2_bounds_of_bdd H I_max hlam hp hp2 hq hα hβ hη hΛ_min hθ hbdd
  have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlam_lo hlam_le
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L))
  have hR_nn : 0 ≤ R := by
    have hk := hR ⟨0, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hk
    exact (norm_nonneg (z 0)).trans hk
  have hz_ball : ∀ k : ℕ,
      z k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)) R :=
    fun k ↦ hR ⟨k, rfl⟩
  have hmid_ball : ∀ k : ℕ,
      (s (k + 1), π k) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)) R := by
    intro k
    have hk : ‖z k‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball k
    have hk1 : ‖z (k + 1)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball (k + 1)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact max_le ((norm_fst_le (z (k + 1))).trans hk1) ((norm_snd_le (z k)).trans hk)
  obtain ⟨M, hM_nn, hM_lip⟩ := exists_grad_lipschitzOn_of_bdd H y
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)) R)
    Metric.isBounded_closedBall
  obtain ⟨K_spoq, hK_spoq⟩ := exists_lipschitzWith_gradSpoqPenalty hp hp2 hq hα hβ hη
  have hH2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)), ‖w‖ ≤ b * ‖z (k + 1) - z k‖ := by
    refine ⟨|κ₁| * Real.sqrt lam_hi + M + |lam| * (K_spoq : ℝ) +
      |κ₂| * Real.sqrt lam_hi + M + 1, by positivity, fun k ↦ ?_⟩
    rcases ((isTRBCVMFBSeq_iff.mp hseq).2.2 k).1 with ⟨i, _, _, _, hs_sol⟩
    have hπ_sol := ((isTRBCVMFBSeq_iff.mp hseq).2.2 k).2
    rcases isSignalSubproblemSol_iff.mp hs_sol with ⟨hs1_mem, _, r₁, hr₁_cone, hr₁_norm⟩
    rcases isKernelSubproblemSol_iff.mp hπ_sol with ⟨hπ1_mem, _, r₂, hr₂_cone, hr₂_norm⟩
    let w : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) →L[ℝ] ℝ :=
      (innerSL ℝ (grad1SmoothObj H y lam p q α β η (s (k + 1)) (π (k + 1)) + r₁)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L))) +
        (innerSL ℝ (grad2DataFidelity H y (s (k + 1)) (π (k + 1)) + r₂)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L)))
    refine ⟨w, mem_limitingSubdiff_totalObj_of_normalCone H y lam hp hp2 hq hα hβ hη
      hs1_mem hπ1_mem hr₁_cone hr₂_cone, ?_⟩
    set d : ℝ := ‖z (k + 1) - z k‖
    have hd_nn : 0 ≤ d := norm_nonneg _
    have hs_diff : ‖s (k + 1) - s k‖ ≤ d := norm_fst_le (z (k + 1) - z k)
    have hπ_diff : ‖π (k + 1) - π k‖ ≤ d := norm_snd_le (z (k + 1) - z k)
    have hmid_diff : ‖(s (k + 1), π (k + 1)) - (s (k + 1), π k)‖ ≤ d := by
      have heq : ‖(s (k + 1), π (k + 1)) - (s (k + 1), π k)‖ = ‖π (k + 1) - π k‖ := by
        change max ‖s (k + 1) - s (k + 1)‖ ‖π (k + 1) - π k‖ = ‖π (k + 1) - π k‖
        rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)]
      rwa [heq]
    have hρ_nn : 0 ≤ trRadius I_max θ q (s k) i := trRadius_nonneg I_max hθ q (s k) i
    have hmm_le : mmNorm (lipConst1 Λ_min H (π k)) lam p q α β η
        (trRadius I_max θ q (s k) i) (s k) (s (k + 1) - s k) ≤ Real.sqrt lam_hi * d := by
      have hsq : mmNormSq (lipConst1 Λ_min H (π k)) lam p q α β η
          (trRadius I_max θ q (s k) i) (s k) (s (k + 1) - s k) ≤
            lam_hi * ‖s (k + 1) - s k‖ ^ 2 := by
        rw [← inner_mmMetricOp_eq_mmNormSq]
        exact (hmetric_bds k i (s (k + 1) - s k)).2.1
      calc mmNorm (lipConst1 Λ_min H (π k)) lam p q α β η
            (trRadius I_max θ q (s k) i) (s k) (s (k + 1) - s k)
          = Real.sqrt (mmNormSq (lipConst1 Λ_min H (π k)) lam p q α β η
              (trRadius I_max θ q (s k) i) (s k) (s (k + 1) - s k)) := by
            rw [← mmNorm_sq (lipConst1_pos hΛ_min H _) hlam hp hq hα hβ hη hρ_nn,
              Real.sqrt_sq (mmNorm_nonneg _ _ _ _ _ _ _ _ _ _)]
        _ ≤ Real.sqrt (lam_hi * ‖s (k + 1) - s k‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt lam_hi * ‖s (k + 1) - s k‖ := by
            rw [Real.sqrt_mul hlam_hi_pos.le, Real.sqrt_sq (norm_nonneg _)]
        _ ≤ Real.sqrt lam_hi * d := mul_le_mul_of_nonneg_left hs_diff (Real.sqrt_nonneg _)
    have hr₁_le : ‖grad1SmoothObj H y lam p q α β η (s k) (π k) + r₁‖ ≤
        |κ₁| * Real.sqrt lam_hi * d := by
      calc ‖grad1SmoothObj H y lam p q α β η (s k) (π k) + r₁‖
          ≤ κ₁ * mmNorm (lipConst1 Λ_min H (π k)) lam p q α β η
              (trRadius I_max θ q (s k) i) (s k) (s (k + 1) - s k) := hr₁_norm
        _ ≤ |κ₁| * mmNorm (lipConst1 Λ_min H (π k)) lam p q α β η
              (trRadius I_max θ q (s k) i) (s k) (s (k + 1) - s k) :=
            mul_le_mul_of_nonneg_right (le_abs_self κ₁)
              (mmNorm_nonneg _ _ _ _ _ _ _ _ _ _)
        _ ≤ |κ₁| * (Real.sqrt lam_hi * d) := mul_le_mul_of_nonneg_left hmm_le (abs_nonneg κ₁)
        _ = |κ₁| * Real.sqrt lam_hi * d := by ring
    have hg1_fid_le : ‖grad1DataFidelity H y (s (k + 1)) (π (k + 1)) -
        grad1DataFidelity H y (s k) (π k)‖ ≤ M * d :=
      (hM_lip (z (k + 1)) (hz_ball (k + 1)) (z k) (hz_ball k)).1
    have hg1_spoq_le : ‖lam • (gradSpoqPenalty p q α β η (s (k + 1)) -
        gradSpoqPenalty p q α β η (s k))‖ ≤ |lam| * (K_spoq : ℝ) * d := by
      rw [norm_smul, Real.norm_eq_abs]
      have hlip_s : ‖gradSpoqPenalty p q α β η (s (k + 1)) - gradSpoqPenalty p q α β η (s k)‖ ≤
          (K_spoq : ℝ) * ‖s (k + 1) - s k‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact hK_spoq.dist_le_mul (s (k + 1)) (s k)
      calc |lam| * ‖gradSpoqPenalty p q α β η (s (k + 1)) - gradSpoqPenalty p q α β η (s k)‖
          ≤ |lam| * ((K_spoq : ℝ) * ‖s (k + 1) - s k‖) :=
            mul_le_mul_of_nonneg_left hlip_s (abs_nonneg lam)
        _ ≤ |lam| * ((K_spoq : ℝ) * d) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_diff K_spoq.coe_nonneg)
              (abs_nonneg lam)
        _ = |lam| * (K_spoq : ℝ) * d := by ring
    have hterm1 : ‖grad1SmoothObj H y lam p q α β η (s (k + 1)) (π (k + 1)) + r₁‖ ≤
        (|κ₁| * Real.sqrt lam_hi + M + |lam| * (K_spoq : ℝ)) * d := by
      have hsplit : grad1SmoothObj H y lam p q α β η (s (k + 1)) (π (k + 1)) + r₁ =
          (grad1SmoothObj H y lam p q α β η (s k) (π k) + r₁) +
            (grad1DataFidelity H y (s (k + 1)) (π (k + 1)) -
              grad1DataFidelity H y (s k) (π k)) +
            lam • (gradSpoqPenalty p q α β η (s (k + 1)) - gradSpoqPenalty p q α β η (s k)) := by
        simp only [grad1SmoothObj_def, smul_sub]; abel
      rw [hsplit]
      calc ‖(grad1SmoothObj H y lam p q α β η (s k) (π k) + r₁) +
              (grad1DataFidelity H y (s (k + 1)) (π (k + 1)) -
                grad1DataFidelity H y (s k) (π k)) +
              lam • (gradSpoqPenalty p q α β η (s (k + 1)) - gradSpoqPenalty p q α β η (s k))‖
          ≤ ‖(grad1SmoothObj H y lam p q α β η (s k) (π k) + r₁) +
              (grad1DataFidelity H y (s (k + 1)) (π (k + 1)) -
                grad1DataFidelity H y (s k) (π k))‖ +
            ‖lam • (gradSpoqPenalty p q α β η (s (k + 1)) - gradSpoqPenalty p q α β η (s k))‖ :=
            norm_add_le _ _
        _ ≤ ‖grad1SmoothObj H y lam p q α β η (s k) (π k) + r₁‖ +
            ‖grad1DataFidelity H y (s (k + 1)) (π (k + 1)) -
              grad1DataFidelity H y (s k) (π k)‖ +
            ‖lam • (gradSpoqPenalty p q α β η (s (k + 1)) - gradSpoqPenalty p q α β η (s k))‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ |κ₁| * Real.sqrt lam_hi * d + M * d + |lam| * (K_spoq : ℝ) * d :=
            add_le_add (add_le_add hr₁_le hg1_fid_le) hg1_spoq_le
        _ = (|κ₁| * Real.sqrt lam_hi + M + |lam| * (K_spoq : ℝ)) * d := by ring
    have hr₂_le : ‖grad2DataFidelity H y (s (k + 1)) (π k) + r₂‖ ≤
        |κ₂| * Real.sqrt lam_hi * d := by
      have hΛ₂_le : lipConst2 L Λ_min H (s (k + 1)) ≤ lam_hi :=
        (hmetric_bds (k + 1) 0 0).2.2.2
      calc ‖grad2DataFidelity H y (s (k + 1)) (π k) + r₂‖
          ≤ κ₂ * Real.sqrt (lipConst2 L Λ_min H (s (k + 1))) * ‖π (k + 1) - π k‖ := hr₂_norm
        _ ≤ |κ₂| * Real.sqrt (lipConst2 L Λ_min H (s (k + 1))) * ‖π (k + 1) - π k‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self κ₂) (Real.sqrt_nonneg _))
              (norm_nonneg _)
        _ ≤ |κ₂| * Real.sqrt lam_hi * d :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΛ₂_le) (abs_nonneg κ₂))
              hπ_diff (norm_nonneg _) (mul_nonneg (abs_nonneg κ₂) (Real.sqrt_nonneg _))
    have hg2_fid_le : ‖grad2DataFidelity H y (s (k + 1)) (π (k + 1)) -
        grad2DataFidelity H y (s (k + 1)) (π k)‖ ≤ M * d :=
      (hM_lip (z (k + 1)) (hz_ball (k + 1)) (s (k + 1), π k) (hmid_ball k)).2.trans
        (mul_le_mul_of_nonneg_left hmid_diff hM_nn)
    have hterm2 : ‖grad2DataFidelity H y (s (k + 1)) (π (k + 1)) + r₂‖ ≤
        (|κ₂| * Real.sqrt lam_hi + M) * d := by
      have hsplit : grad2DataFidelity H y (s (k + 1)) (π (k + 1)) + r₂ =
          (grad2DataFidelity H y (s (k + 1)) (π k) + r₂) +
            (grad2DataFidelity H y (s (k + 1)) (π (k + 1)) -
              grad2DataFidelity H y (s (k + 1)) (π k)) := by abel
      rw [hsplit]
      calc ‖(grad2DataFidelity H y (s (k + 1)) (π k) + r₂) +
              (grad2DataFidelity H y (s (k + 1)) (π (k + 1)) -
                grad2DataFidelity H y (s (k + 1)) (π k))‖
          ≤ ‖grad2DataFidelity H y (s (k + 1)) (π k) + r₂‖ +
            ‖grad2DataFidelity H y (s (k + 1)) (π (k + 1)) -
              grad2DataFidelity H y (s (k + 1)) (π k)‖ := norm_add_le _ _
        _ ≤ |κ₂| * Real.sqrt lam_hi * d + M * d := add_le_add hr₂_le hg2_fid_le
        _ = (|κ₂| * Real.sqrt lam_hi + M) * d := by ring
    calc ‖w‖
        ≤ ‖grad1SmoothObj H y lam p q α β η (s (k + 1)) (π (k + 1)) + r₁‖ +
            ‖grad2DataFidelity H y (s (k + 1)) (π (k + 1)) + r₂‖ :=
          opNorm_dualPair_le _ _
      _ ≤ (|κ₁| * Real.sqrt lam_hi + M + |lam| * (K_spoq : ℝ)) * d +
            (|κ₂| * Real.sqrt lam_hi + M) * d := add_le_add hterm1 hterm2
      _ ≤ (|κ₁| * Real.sqrt lam_hi + M + |lam| * (K_spoq : ℝ) +
            |κ₂| * Real.sqrt lam_hi + M + 1) * d := by nlinarith
  have hH3 : ∀ (x : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)) (σ : ℕ → ℕ),
      StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
        φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal) := by
    intro x σ _ hlim
    have hx_mem : x ∈ C₁ ×ˢ C₂ := (hC₁_closed.prod hC₂_closed).mem_of_tendsto hlim
      (Eventually.of_forall fun j ↦ hseq.mem_feasible (σ j))
    refine ⟨(totalObj_ne_top_iff H y lam p q α β η C₁ C₂ x).2 hx_mem, ?_⟩
    have hx_val : (φ x).toReal = smoothObj H y lam p q α β η x.1 x.2 := by
      dsimp only [φ]
      rw [totalObj_of_mem H y lam p q α β η hx_mem.1 hx_mem.2, EReal.toReal_coe]
    have hj_val : (fun j ↦ (φ (z (σ j))).toReal) =
        fun j ↦ smoothObj H y lam p q α β η (s (σ j)) (π (σ j)) := by
      ext j
      dsimp only [φ, z]
      rw [totalObj_of_mem H y lam p q α β η (hseq.mem_feasible (σ j)).1
        (hseq.mem_feasible (σ j)).2, EReal.toReal_coe]
    rw [hx_val, hj_val]
    have hs_lim : Tendsto (fun j ↦ s (σ j)) atTop (𝓝 x.1) :=
      (continuous_fst.tendsto x).comp hlim
    have hπ_lim : Tendsto (fun j ↦ π (σ j)) atTop (𝓝 x.2) :=
      (continuous_snd.tendsto x).comp hlim
    have hfid_lim : Tendsto (fun j ↦ dataFidelity H y (s (σ j)) (π (σ j))) atTop
        (𝓝 (dataFidelity H y x.1 x.2)) := by
      simp only [dataFidelity_def]
      have hsub_lim : Tendsto (fun j ↦ y - convZeroPad (π (σ j)) (s (σ j))) atTop
          (𝓝 (y - convZeroPad x.2 x.1)) :=
        tendsto_const_nhds.sub (tendsto_convZeroPad hs_lim hπ_lim)
      have hH_lim := (H.continuous.tendsto _).comp hsub_lim
      have hnorm_lim := (continuous_norm.tendsto _).comp hH_lim
      have hsq_lim := ((continuous_pow 2).tendsto _).comp hnorm_lim
      exact tendsto_const_nhds.mul hsq_lim
    have hspoq_lim : Tendsto (fun j ↦ lam * spoqPenalty p q α β η (s (σ j))) atTop
        (𝓝 (lam * spoqPenalty p q α β η x.1)) :=
      tendsto_const_nhds.mul
        (((contDiff_spoqPenalty hp hp2 hq hα hβ hη).continuous.tendsto x.1).comp hs_lim)
    simp only [smoothObj_def]
    exact hfid_lim.add hspoq_lim
  obtain ⟨_, _, hsum, z_star, hz_lim, hz_crit⟩ :=
    PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent
      (totalObj_ne_bot H y lam p q α β η C₁ C₂)
      (isSubdiffKLFun_totalObj H y lam hp hα hβ hη hC₁_sa hC₂_sa)
      hbdd
      (fun k ↦ (totalObj_ne_top_iff H y lam p q α β η C₁ C₂ (z k)).2 (hseq.mem_feasible k))
      hH1 hH2 hH3
  have hz_mem : z_star ∈ C₁ ×ˢ C₂ := (hC₁_closed.prod hC₂_closed).mem_of_tendsto hz_lim
    (Eventually.of_forall fun k ↦ hseq.mem_feasible k)
  exact ⟨z_star.1, z_star.2, hsum, hz_lim, hz_mem.1, hz_mem.2, hz_crit⟩

/-- For compact semialgebraic constraint sets `(C₁, C₂)`, every generated
`IsTRBCVMFBSeq` trajectory is automatically bounded and converges to a critical point of
`totalObj`. -/
theorem tr_bc_vmfb_converges_of_compact {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N))
    {lam p q α β η Λ_min θ γ_min γ_bar κ₁ κ₂ : ℝ} {I_max : ℕ}
    (hlam : 0 ≤ lam) (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hΛ_min : 0 < Λ_min)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hγ_pos : 0 < γ_min) (hγ_bar : 0 < γ_bar)
    {γ_s γ_π : ℕ → ℝ} (hγs : ∀ k, γ_s k ∈ Set.Icc γ_min (2 - γ_bar))
    (hγπ : ∀ k, γ_π k ∈ Set.Icc γ_min (2 - γ_bar))
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    (hC₁_comp : IsCompact C₁) (hC₂_comp : IsCompact C₂)
    (hC₁_sa : TauCeti.IsSemialgebraic ((WithLp.equiv 2 (Fin N → ℝ)) '' C₁))
    (hC₂_sa : TauCeti.IsSemialgebraic ((WithLp.equiv 2 (Fin L → ℝ)) '' C₂))
    {s : ℕ → EuclideanSpace ℝ (Fin N)} {π : ℕ → EuclideanSpace ℝ (Fin L)}
    (hseq : IsTRBCVMFBSeq H y lam p q α β η Λ_min θ κ₁ κ₂ I_max γ_s γ_π C₁ C₂ s π) :
    ∃ (sHat : EuclideanSpace ℝ (Fin N)) (piHat : EuclideanSpace ℝ (Fin L)),
      Summable (fun k ↦ ‖(s (k + 1), π (k + 1)) - (s k, π k)‖) ∧
      Tendsto (fun k ↦ (s k, π k)) atTop (𝓝 (sHat, piHat)) ∧
      sHat ∈ C₁ ∧ piHat ∈ C₂ ∧
      (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (totalObj H y lam p q α β η C₁ C₂) (sHat, piHat) :=
  tr_bc_vmfb_converges_to_critical H y hlam hp hp2 hq hα hβ hη hΛ_min hθ hθ1
    hγ_pos hγ_bar hγs hγπ hC₁_comp.isClosed hC₂_comp.isClosed
    hC₁_sa hC₂_sa hseq
    ((hC₁_comp.isBounded.prod hC₂_comp.isBounded).subset (by
      rintro _ ⟨k, rfl⟩; exact hseq.mem_feasible k))

/-- Convergence of the low-pass trend estimate `estimateTrend L_op y (π k) (s k)` whenever
`(s k, π k)` converges to `(sHat, piHat)`. -/
theorem tr_bc_vmfb_trend_converges {N L : ℕ}
    (L_op : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N))
    {s : ℕ → EuclideanSpace ℝ (Fin N)} {π : ℕ → EuclideanSpace ℝ (Fin L)}
    {sHat : EuclideanSpace ℝ (Fin N)} {piHat : EuclideanSpace ℝ (Fin L)}
    (hlim : Tendsto (fun k ↦ (s k, π k)) atTop (𝓝 (sHat, piHat))) :
    Tendsto (fun k ↦ estimateTrend L_op y (π k) (s k)) atTop
      (𝓝 (estimateTrend L_op y piHat sHat)) := by
  have hs_lim : Tendsto s atTop (𝓝 sHat) := (continuous_fst.tendsto (sHat, piHat)).comp hlim
  have hπ_lim : Tendsto π atTop (𝓝 piHat) := (continuous_snd.tendsto (sHat, piHat)).comp hlim
  simp only [estimateTrend_def]
  exact (L_op.continuous.tendsto _).comp
    (tendsto_const_nhds.sub (tendsto_convZeroPad hs_lim hπ_lim))

/-- Algorithm 1 stopping criterion (`main.tex` line 281): whenever `(s k, π k)` converges, the
consecutive signal step norm `‖s k - s (k + 1)‖` eventually falls below every `ε > 0`. -/
theorem eventually_stopping_criterion_reached {N L : ℕ}
    {s : ℕ → EuclideanSpace ℝ (Fin N)} {π : ℕ → EuclideanSpace ℝ (Fin L)}
    {sHat : EuclideanSpace ℝ (Fin N)} {piHat : EuclideanSpace ℝ (Fin L)}
    (hlim : Tendsto (fun k ↦ (s k, π k)) atTop (𝓝 (sHat, piHat)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ‖s k - s (k + 1)‖ ≤ ε := by
  have hs_lim : Tendsto s atTop (𝓝 sHat) := (continuous_fst.tendsto (sHat, piHat)).comp hlim
  have hs_shift : Tendsto (fun k ↦ s (k + 1)) atTop (𝓝 sHat) :=
    hs_lim.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun k ↦ ‖s k - s (k + 1)‖) atTop (𝓝 0) := by
    simpa [sub_self, norm_zero] using (hs_lim.sub hs_shift).norm
  exact (hdiff.eventually (Iio_mem_nhds hε)).mono fun _ h ↦ le_of_lt h

end GlobalConvergence

/-! ### Section 1b: Exact Majorant Minimizers and `totalObj` Counterexample to Eq. (14)/(16) -/

section MajorantMinimizers

/-- A minimizer `s' ∈ C₁` over a convex set `C₁` of the right-hand side of Eq. (14) (`main.tex`
line 332) satisfies the inexact signal subproblem optimality condition Eq. (17)
(`IsSignalSubproblemSol`) for every `γ_s ≥ 1` and `κ₁ ≥ √w_max`. -/
theorem isSignalSubproblemSol_of_isMinOn_majorant {N L : ℕ}
    {H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} {lam p q α β η Λ₁ ρ γ_s κ₁ w_max : ℝ}
    (hΛ₁ : 0 < Λ₁) (hlam : 0 ≤ lam) (hp : 0 < p) (hq : 2 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (hγ : 1 ≤ γ_s) (hw_pos : 0 < w_max)
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} (hC₁ : Convex ℝ C₁)
    {sk : EuclideanSpace ℝ (Fin N)} (hsk : sk ∈ C₁)
    (hw_le : ∀ n : Fin N, mmDiagWeight Λ₁ lam p q α β η ρ sk n ≤ w_max)
    (hκ : Real.sqrt w_max ≤ κ₁)
    {πk : EuclideanSpace ℝ (Fin L)} {s' : EuclideanSpace ℝ (Fin N)}
    (hs' : s' ∈ C₁)
    (hmin : IsMinOn
      (fun s ↦ smoothObj H y lam p q α β η sk πk +
        inner ℝ (grad1SmoothObj H y lam p q α β η sk πk) (s - sk) +
        (1 / 2) * mmNormSq Λ₁ lam p q α β η ρ sk (s - sk)) C₁ s') :
    IsSignalSubproblemSol H y lam p q α β η Λ₁ ρ γ_s κ₁ C₁ sk πk s' := by
  set g := grad1SmoothObj H y lam p q α β η sk πk
  set A := mmMetricOp Λ₁ lam p q α β η ρ sk
  have hvi : ∀ z ∈ C₁,
      inner ℝ (sk - s') (A (z - s')) - 1 * inner ℝ g (z - s') ≤ 0 := by
    intro z hz
    by_contra hlt
    push Not at hlt
    set c : ℝ := inner ℝ g (z - s') + inner ℝ (A (s' - sk)) (z - s')
    have hc_neg : c < 0 := by
      have hsym : inner ℝ (sk - s') (A (z - s')) = -inner ℝ (A (s' - sk)) (z - s') := by
        rw [← neg_sub s' sk, inner_neg_left, inner_mmMetricOp_symm]
      linarith
    set qv : ℝ := mmNormSq Λ₁ lam p q α β η ρ sk (z - s')
    have hqv_nn : 0 ≤ qv := mmNormSq_nonneg hΛ₁ hlam hp hq hα hβ hη hρ sk (z - s')
    set t : ℝ := min (1 / 2) ((-c) / (qv + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let u : EuclideanSpace ℝ (Fin N) := (1 - t) • s' + t • z
    have hu_mem : u ∈ C₁ := hC₁ hs' hz (by linarith) ht_pos.le (by ring)
    have hge : 0 ≤ (smoothObj H y lam p q α β η sk πk + inner ℝ g (u - sk) +
        (1 / 2) * mmNormSq Λ₁ lam p q α β η ρ sk (u - sk)) -
        (smoothObj H y lam p q α β η sk πk + inner ℝ g (s' - sk) +
        (1 / 2) * mmNormSq Λ₁ lam p q α β η ρ sk (s' - sk)) :=
      sub_nonneg.2 (hmin hu_mem)
    have hu_diff : u - sk = (s' - sk) + t • (z - s') := by
      ext n; simp only [u, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hexpand : (smoothObj H y lam p q α β η sk πk + inner ℝ g (u - sk) +
        (1 / 2) * mmNormSq Λ₁ lam p q α β η ρ sk (u - sk)) -
        (smoothObj H y lam p q α β η sk πk + inner ℝ g (s' - sk) +
        (1 / 2) * mmNormSq Λ₁ lam p q α β η ρ sk (s' - sk)) =
        t * c + (1 / 2) * t ^ 2 * qv := by
      rw [hu_diff, inner_add_right, inner_smul_right,
        ← inner_mmMetricOp_eq_mmNormSq, map_add, map_smul, inner_add_left, inner_add_right,
        inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_mmMetricOp_eq_mmNormSq, inner_mmMetricOp_eq_mmNormSq]
      simp only [conj_trivial, c, qv, A]
      have hsym1 : inner ℝ (s' - sk) (mmMetricOp Λ₁ lam p q α β η ρ sk (z - s')) =
          inner ℝ (mmMetricOp Λ₁ lam p q α β η ρ sk (s' - sk)) (z - s') :=
        inner_mmMetricOp_symm _ _ _ _ _ _ _ _ _ _ _
      rw [hsym1, real_inner_comm (z - s') (mmMetricOp Λ₁ lam p q α β η ρ sk (s' - sk))]
      ring
    rw [hexpand] at hge
    have ht_qv : t * qv ≤ -c := by
      calc t * qv ≤ ((-c) / (qv + 1)) * qv :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hqv_nn
        _ = (-c) * (qv / (qv + 1)) := by ring
        _ ≤ (-c) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).2 (by linarith)) (by linarith)
        _ = -c := mul_one _
    have hneg_quad : t * c + (1 / 2) * t ^ 2 * qv < 0 := by nlinarith
    linarith
  have hsol1 := isSignalSubproblemSol_of_weighted_vi hΛ₁ hlam hp hq hα hβ hη hρ
    zero_lt_one hw_pos hC₁ hsk hw_le (by simpa using hκ) hs' hvi
  have hsol1' := isSignalSubproblemSol_iff.mp hsol1
  refine isSignalSubproblemSol_iff.mpr ⟨hsol1'.1, ?_, hsol1'.2.2⟩
  have hinv_le : γ_s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ
  have hsq_nn : 0 ≤ mmNormSq Λ₁ lam p q α β η ρ sk (s' - sk) :=
    mmNormSq_nonneg hΛ₁ hlam hp hq hα hβ hη hρ sk (s' - sk)
  have h1 := hsol1'.2.1
  rw [inv_one, one_mul] at h1
  nlinarith

/-- A minimizer `π' ∈ C₂` over a convex set `C₂` of the right-hand side of Eq. (18) (`main.tex`
line 349) satisfies the inexact kernel subproblem optimality condition Eq. (19)
(`IsKernelSubproblemSol`) for every `γ_π ≥ 1` and `κ₂ ≥ √Λ₂`. -/
theorem isKernelSubproblemSol_of_isMinOn_majorant {N L : ℕ}
    {H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} {Λ₂ γ_π κ₂ : ℝ}
    (hΛ₂ : 0 < Λ₂) (hγ : 1 ≤ γ_π) (hκ : Real.sqrt Λ₂ ≤ κ₂)
    {C₂ : Set (EuclideanSpace ℝ (Fin L))} (hC₂ : Convex ℝ C₂)
    {s_next : EuclideanSpace ℝ (Fin N)}
    {πk : EuclideanSpace ℝ (Fin L)} (hπk : πk ∈ C₂)
    {π' : EuclideanSpace ℝ (Fin L)} (hπ' : π' ∈ C₂)
    (hmin : IsMinOn
      (fun π ↦ dataFidelity H y s_next πk +
        inner ℝ (grad2DataFidelity H y s_next πk) (π - πk) +
        (Λ₂ / 2) * ‖π - πk‖ ^ 2) C₂ π') :
    IsKernelSubproblemSol H y Λ₂ γ_π κ₂ C₂ s_next πk π' := by
  set g := grad2DataFidelity H y s_next πk
  have hvi : ∀ z ∈ C₂,
      inner ℝ ((πk - (1 * Λ₂⁻¹) • g) - π') (z - π') ≤ 0 := by
    intro z hz
    by_contra hlt
    push Not at hlt
    set c : ℝ := inner ℝ g (z - π') + Λ₂ * inner ℝ (π' - πk) (z - π')
    have hc_neg : c < 0 := by
      have hrew : (πk - (1 * Λ₂⁻¹) • g) - π' = -(π' - πk) - Λ₂⁻¹ • g := by
        rw [one_mul]; abel
      rw [hrew, inner_sub_left, inner_neg_left, inner_smul_left] at hlt
      simp only [conj_trivial] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt hΛ₂
      rw [mul_zero, mul_sub, ← mul_assoc, mul_neg, mul_inv_cancel₀ hΛ₂.ne', one_mul] at hmul
      linarith
    set qv : ℝ := Λ₂ * ‖z - π'‖ ^ 2
    have hqv_nn : 0 ≤ qv := mul_nonneg hΛ₂.le (sq_nonneg _)
    set t : ℝ := min (1 / 2) ((-c) / (qv + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let u : EuclideanSpace ℝ (Fin L) := (1 - t) • π' + t • z
    have hu_mem : u ∈ C₂ := hC₂ hπ' hz (by linarith) ht_pos.le (by ring)
    have hge : 0 ≤ (dataFidelity H y s_next πk + inner ℝ g (u - πk) +
        (Λ₂ / 2) * ‖u - πk‖ ^ 2) -
        (dataFidelity H y s_next πk + inner ℝ g (π' - πk) + (Λ₂ / 2) * ‖π' - πk‖ ^ 2) :=
      sub_nonneg.2 (hmin hu_mem)
    have hu_diff : u - πk = (π' - πk) + t • (z - π') := by
      ext l; simp only [u, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hnorm_exp : ‖u - πk‖ ^ 2 =
        ‖π' - πk‖ ^ 2 + 2 * t * inner ℝ (π' - πk) (z - π') + t ^ 2 * ‖z - π'‖ ^ 2 := by
      rw [hu_diff, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
        mul_pow]
      ring
    have hexpand : (dataFidelity H y s_next πk + inner ℝ g (u - πk) +
        (Λ₂ / 2) * ‖u - πk‖ ^ 2) -
        (dataFidelity H y s_next πk + inner ℝ g (π' - πk) + (Λ₂ / 2) * ‖π' - πk‖ ^ 2) =
        t * c + (1 / 2) * t ^ 2 * qv := by
      rw [hu_diff, inner_add_right, inner_smul_right]
      rw [← hu_diff, hnorm_exp]
      simp only [c, qv]
      ring
    rw [hexpand] at hge
    have ht_qv : t * qv ≤ -c := by
      calc t * qv ≤ ((-c) / (qv + 1)) * qv :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hqv_nn
        _ = (-c) * (qv / (qv + 1)) := by ring
        _ ≤ (-c) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).2 (by linarith)) (by linarith)
        _ = -c := mul_one _
    have hneg_quad : t * c + (1 / 2) * t ^ 2 * qv < 0 := by nlinarith
    linarith
  have hsol1 := isKernelSubproblemSol_of_vi hΛ₂ zero_lt_one (by simpa using hκ) hC₂ hπk hπ' hvi
  have hsol1' := isKernelSubproblemSol_iff.mp hsol1
  refine isKernelSubproblemSol_iff.mpr ⟨hsol1'.1, ?_, hsol1'.2.2⟩
  have hinv_le : γ_π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ
  have hsq_nn : 0 ≤ Λ₂ * ‖π' - πk‖ ^ 2 := mul_nonneg hΛ₂.le (sq_nonneg _)
  have h1 := hsol1'.2.1
  rw [inv_one, one_mul] at h1
  nlinarith

end MajorantMinimizers

/-! ### Section 2: Sharpness Counterexample for Unbounded Sequences in Theorem 1 -/

section CounterexampleTheorem1

/-- Sharpness counterexample for unbounded trajectories: on `ℝ¹ × ℝ¹` with `H = 0`, `y = 0`,
`(p, q) = (1, 3)` (satisfying `SpoqCondition`), `(α, β, η, λ) = (1, 1, 1, 1)`,
`C₁ = [2, ∞)` (closed, nonempty, convex, semialgebraic), and `C₂ = {1}` (compact, nonempty,
convex, semialgebraic):
1. The smooth gradient `(grad1SmoothObj, grad2DataFidelity)` is globally Lipschitz on
   `ℝ¹ × ℝ¹`.
2. There exists a genuine `IsTRBCVMFBSeq` trajectory `(s_k, π_k)_{k ∈ ℕ}` in `C₁ × C₂`.
3. `totalObj` has no critical point anywhere in `ℝ¹ × ℝ¹`, so `(s_k, π_k)_{k ∈ ℕ}` cannot
   converge to any critical point. -/
theorem counterexample_unbounded_theorem1 :
    let H : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let lam : ℝ := 1
    let p : ℝ := 1
    let q : ℝ := 3
    let α : ℝ := 1
    let β : ℝ := 1
    let η : ℝ := 1
    let C₁ : Set (EuclideanSpace ℝ (Fin 1)) := {s | 2 ≤ s 0}
    let C₂ : Set (EuclideanSpace ℝ (Fin 1)) := {π | π 0 = 1}
    SpoqCondition p q α β η ∧
      IsClosed C₁ ∧ Convex ℝ C₁ ∧ C₁.Nonempty ∧
      TauCeti.IsSemialgebraic ((WithLp.equiv 2 (Fin 1 → ℝ)) '' C₁) ∧
      IsClosed C₂ ∧ Convex ℝ C₂ ∧ C₂.Nonempty ∧
      TauCeti.IsSemialgebraic ((WithLp.equiv 2 (Fin 1 → ℝ)) '' C₂) ∧
      (∃ K : ℝ≥0, LipschitzWith K
        (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (grad1SmoothObj H y lam p q α β η z.1 z.2, grad2DataFidelity H y z.1 z.2))) ∧
      (∀ zHat : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∉
          VariationalAnalysis.limitingSubdiff (totalObj H y lam p q α β η C₁ C₂) zHat) ∧
      (∃ (κ₁ κ₂ : ℝ) (s : ℕ → EuclideanSpace ℝ (Fin 1)) (π : ℕ → EuclideanSpace ℝ (Fin 1)),
        0 < κ₁ ∧ 0 < κ₂ ∧
        IsTRBCVMFBSeq H y lam p q α β η 1 (1 / 2) κ₁ κ₂ 1 (fun _ ↦ 1) (fun _ ↦ 1) C₁ C₂ s π ∧
        ¬ ∃ zHat : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
          Tendsto (fun k ↦ (s k, π k)) atTop (𝓝 zHat) ∧
          (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∈
            VariationalAnalysis.limitingSubdiff (totalObj H y lam p q α β η C₁ C₂) zHat) := by
  dsimp only
  have hp : (0 : ℝ) < 1 := zero_lt_one
  have hp2 : (1 : ℝ) < 2 := one_lt_two
  have hq : (2 : ℝ) ≤ 3 := by norm_num
  have hα : (0 : ℝ) < 1 := zero_lt_one
  have hβ : (0 : ℝ) < 1 := zero_lt_one
  have hη : (0 : ℝ) < 1 := zero_lt_one
  have hC₁_closed : IsClosed ({s : EuclideanSpace ℝ (Fin 1) | 2 ≤ s 0}) :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
  have hC₁_conv : Convex ℝ ({s : EuclideanSpace ℝ (Fin 1) | 2 ≤ s 0}) := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    have h2 : a * 2 + b * 2 = 2 := by rw [← add_mul, hab, one_mul]
    nlinarith
  have hC₁_ne : ({s : EuclideanSpace ℝ (Fin 1) | 2 ≤ s 0}).Nonempty :=
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 2), by simp⟩
  have hC₁_sa : TauCeti.IsSemialgebraic
      ((WithLp.equiv 2 (Fin 1 → ℝ)) '' {s : EuclideanSpace ℝ (Fin 1) | 2 ≤ s 0}) := by
    have heq : (WithLp.equiv 2 (Fin 1 → ℝ)) '' {s : EuclideanSpace ℝ (Fin 1) | 2 ≤ s 0} =
        {x : Fin 1 → ℝ | MvPolynomial.eval x (MvPolynomial.C 2) ≤
          MvPolynomial.eval x (MvPolynomial.X 0)} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact ⟨fun ⟨s, hs, hseq⟩ ↦ hseq ▸ hs,
        fun hx ↦ ⟨WithLp.toLp 2 x, hx, rfl⟩⟩
    rw [heq]
    exact TauCeti.isSemialgebraic_eval_le _ _
  have hC₂_closed : IsClosed ({π : EuclideanSpace ℝ (Fin 1) | π 0 = 1}) :=
    isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const
  have hC₂_conv : Convex ℝ ({π : EuclideanSpace ℝ (Fin 1) | π 0 = 1}) := by
    intro u hu v hv a b _ _ hab
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    rw [hu, hv, mul_one, mul_one, hab]
  have hC₂_ne : ({π : EuclideanSpace ℝ (Fin 1) | π 0 = 1}).Nonempty :=
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 1), by simp⟩
  have hC₂_sa : TauCeti.IsSemialgebraic
      ((WithLp.equiv 2 (Fin 1 → ℝ)) '' {π : EuclideanSpace ℝ (Fin 1) | π 0 = 1}) := by
    have heq : (WithLp.equiv 2 (Fin 1 → ℝ)) '' {π : EuclideanSpace ℝ (Fin 1) | π 0 = 1} =
        {x : Fin 1 → ℝ | MvPolynomial.eval x (MvPolynomial.X 0) =
          MvPolynomial.eval x 1} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, MvPolynomial.eval_X, map_one]
      exact ⟨fun ⟨π, hπ, hπeq⟩ ↦ hπeq ▸ hπ,
        fun hx ↦ ⟨WithLp.toLp 2 x, hx, rfl⟩⟩
    rw [heq]
    exact TauCeti.isSemialgebraic_eval_eq _ _
  have hgrad1_eq : ∀ (s : EuclideanSpace ℝ (Fin 1)) (π : EuclideanSpace ℝ (Fin 1)),
      grad1SmoothObj (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
        0 1 1 3 1 1 1 s π = gradSpoqPenalty 1 3 1 1 1 s := by
    intro s π
    simp [grad1SmoothObj_def, grad1DataFidelity_def]
  have hgrad2_eq : ∀ (s : EuclideanSpace ℝ (Fin 1)) (π : EuclideanSpace ℝ (Fin 1)),
      grad2DataFidelity (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
        0 s π = 0 := by
    intro s π
    simp [grad2DataFidelity_def]
  have hlip : ∃ K : ℝ≥0, LipschitzWith K
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (grad1SmoothObj (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
          0 1 1 3 1 1 1 z.1 z.2,
         grad2DataFidelity (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
          0 z.1 z.2)) := by
    obtain ⟨K, hK⟩ := exists_lipschitzWith_gradSpoqPenalty hp hp2 hq hα hβ hη
    refine ⟨K, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    simp only [hgrad1_eq, hgrad2_eq]
    have hdist_prod : dist (gradSpoqPenalty 1 3 1 1 1 z₁.1, (0 : EuclideanSpace ℝ (Fin 1)))
        (gradSpoqPenalty 1 3 1 1 1 z₂.1, (0 : EuclideanSpace ℝ (Fin 1))) =
        dist (gradSpoqPenalty 1 3 1 1 1 z₁.1) (gradSpoqPenalty 1 3 1 1 1 z₂.1) := by
      simp [Prod.dist_eq]
    rw [hdist_prod]
    exact (hK.dist_le_mul z₁.1 z₂.1).trans
      (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_left _ _) K.coe_nonneg)
  have hno_crit : ∀ zHat : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∉
        VariationalAnalysis.limitingSubdiff
          (totalObj (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
            0 1 1 3 1 1 1 {s | 2 ≤ s 0} {π | π 0 = 1}) zHat := by
    rintro ⟨sHat, piHat⟩ hcrit
    rw [zero_mem_limitingSubdiff_totalObj_iff _ _ _ hp hp2 hq hα hβ hη hC₁_conv hC₂_conv] at hcrit
    rcases hcrit with ⟨hsHat, _, hvi, _⟩
    have hx2 : (2 : ℝ) ≤ sHat 0 := hsHat
    have hx_pos : (0 : ℝ) < sHat 0 := by linarith
    let s' : EuclideanSpace ℝ (Fin 1) := sHat + WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    have hs'_mem : s' ∈ ({s : EuclideanSpace ℝ (Fin 1) | 2 ≤ s 0}) := by
      change 2 ≤ sHat 0 + 1; linarith
    have hinner_nonneg := hvi s' hs'_mem
    rw [hgrad1_eq] at hinner_nonneg
    have hsub_eq : s' - sHat = WithLp.toLp 2 (fun _ : Fin 1 ↦ 1) := by
      ext i; simp [s']
    rw [hsub_eq, PiLp.inner_apply, Fin.sum_univ_one] at hinner_nonneg
    simp only [RCLike.inner_apply, conj_trivial, one_mul] at hinner_nonneg
    have hneg_grad : gradSpoqPenalty 1 3 1 1 1 sHat 0 < 0 := by
      rw [gradSpoqPenalty_apply]
      set x : ℝ := sHat 0
      have hDp : ellPAlphaPow 1 1 sHat + (1 : ℝ) ^ (1 : ℝ) = Real.sqrt (x ^ 2 + 1) := by
        rw [ellPAlphaPow_def, Fin.sum_univ_one]
        simp only [one_pow, Real.rpow_one]
        rw [Real.sqrt_eq_rpow]
        ring
      have hDq : ellQEtaPow 3 1 sHat = 1 + x ^ 3 := by
        have hx_pos' : 0 < sHat.ofLp 0 := hx_pos
        rw [ellQEtaPow_def, Fin.sum_univ_one]
        rw [Real.one_rpow, abs_of_pos hx_pos', show (3 : ℝ) = (3 : ℕ) by norm_num,
          Real.rpow_natCast]
      have hterm1 : x * (x ^ 2 + (1 : ℝ) ^ 2) ^ ((1 : ℝ) / 2 - 1) /
          (ellPAlphaPow 1 1 sHat + (1 : ℝ) ^ (1 : ℝ)) = x / (x ^ 2 + 1) := by
        rw [hDp, show ((1 : ℝ) / 2 - 1) = -((1 : ℝ) / 2) by norm_num,
          Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_pow, div_eq_mul_inv,
          mul_assoc, ← mul_inv, Real.mul_self_sqrt (by positivity), ← div_eq_mul_inv]
      have hterm2 : x * |x| ^ ((3 : ℝ) - 2) / ellQEtaPow 3 1 sHat = x ^ 2 / (1 + x ^ 3) := by
        rw [hDq, abs_of_pos hx_pos, show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
        ring
      rw [hterm1, hterm2]
      have halg : x / (x ^ 2 + 1) - x ^ 2 / (1 + x ^ 3) =
          x * (1 - x) / ((x ^ 2 + 1) * (1 + x ^ 3)) := by
        have h1 : (0 : ℝ) < x ^ 2 + 1 := by positivity
        have h2 : (0 : ℝ) < 1 + x ^ 3 := by positivity
        field_simp [h1.ne', h2.ne']
        ring
      rw [halg]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx_pos (by linarith)) (by positivity)
    linarith
  have hex_seq : ∃ (κ₁ κ₂ : ℝ) (s : ℕ → EuclideanSpace ℝ (Fin 1))
      (π : ℕ → EuclideanSpace ℝ (Fin 1)),
      0 < κ₁ ∧ 0 < κ₂ ∧
      IsTRBCVMFBSeq (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
        0 1 1 3 1 1 1 1 (1 / 2) κ₁ κ₂ 1 (fun _ ↦ 1) (fun _ ↦ 1)
        {u | 2 ≤ u 0} {π | π 0 = 1} s π ∧
      ¬ ∃ zHat : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        Tendsto (fun k ↦ (s k, π k)) atTop (𝓝 zHat) ∧
        (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff
            (totalObj (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
              0 1 1 3 1 1 1 {u | 2 ≤ u 0} {π | π 0 = 1}) zHat := by
    classical
    let κ₁ : ℝ := 1⁻¹ * Real.sqrt
      (1 + 1 * ((3 - 1) / (1 : ℝ) ^ 2 + (1 : ℝ) ^ (1 - 2 : ℝ) / 1 ^ (1 : ℝ)))
    let κ₂ : ℝ := 1⁻¹ * Real.sqrt 1
    have hκ₁ : 0 < κ₁ := by
      dsimp only [κ₁]
      rw [inv_one, one_mul, Real.sqrt_pos]
      positivity
    have hκ₂ : 0 < κ₂ := by
      dsimp only [κ₂]; norm_num
    have hlip1_eq : ∀ ω : EuclideanSpace ℝ (Fin 1),
        lipConst1 1 (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ω = 1 := by
      intro ω
      rw [lipConst1_def]
      simp
    have hlip2_eq : ∀ u : EuclideanSpace ℝ (Fin 1),
        lipConst2 1 1 (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) u = 1 := by
      intro u
      rw [lipConst2_def]
      simp
    have hex_step : ∀ sk : EuclideanSpace ℝ (Fin 1),
        sk ∈ ({u : EuclideanSpace ℝ (Fin 1) | 2 ≤ u 0}) →
        ∃ s' : EuclideanSpace ℝ (Fin 1),
          s' ∈ closedBallComplement 3 (trRadius 1 (1 / 2) 3 sk 1) ∧
          IsSignalSubproblemSol (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
            0 1 1 3 1 1 1
            (lipConst1 1 (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
              (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)))
            (trRadius 1 (1 / 2) 3 sk 1) 1 κ₁ {u | 2 ≤ u 0} sk
            (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)) s' := by
      intro sk hsk
      have hρ_nn : 0 ≤ trRadius 1 (1 / 2) 3 sk 1 :=
        trRadius_nonneg 1 (by norm_num) 3 sk 1
      obtain ⟨s', hs'_sol⟩ := exists_isSignalSubproblemSol_of_closed_convex
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0
        (Λ₁ := 1) zero_lt_one zero_le_one hp hp2 hq hα hβ hη hρ_nn zero_lt_one
        hC₁_closed hC₁_conv hsk (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1))
      refine ⟨s', mem_closedBallComplement_trRadius_max 1 (by norm_num : (0 : ℝ) < 3) sk s', ?_⟩
      rw [hlip1_eq]
      exact hs'_sol
    let s : ℕ → EuclideanSpace ℝ (Fin 1) :=
      Nat.rec (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2)) fun _ prev ↦
        if h : ∃ s', s' ∈ ({u : EuclideanSpace ℝ (Fin 1) | 2 ≤ u 0}) ∧
            s' ∈ closedBallComplement 3 (trRadius 1 (1 / 2) 3 prev 1) ∧
            IsSignalSubproblemSol (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
              0 1 1 3 1 1 1
              (lipConst1 1 (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
                (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)))
              (trRadius 1 (1 / 2) 3 prev 1) 1 κ₁ {u | 2 ≤ u 0} prev
              (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)) s'
        then Classical.choose h else prev
    let π : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    have hs_mem : ∀ k : ℕ, s k ∈ ({u : EuclideanSpace ℝ (Fin 1) | 2 ≤ u 0}) := by
      intro k
      induction k with
      | zero => simp [s]
      | succ k ih =>
        obtain ⟨s', hs'_tr, hs'_sol⟩ := hex_step (s k) ih
        have hex : ∃ s', s' ∈ ({u : EuclideanSpace ℝ (Fin 1) | 2 ≤ u 0}) ∧
            s' ∈ closedBallComplement 3 (trRadius 1 (1 / 2) 3 (s k) 1) ∧
            IsSignalSubproblemSol (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
              0 1 1 3 1 1 1
              (lipConst1 1 (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
                (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)))
              (trRadius 1 (1 / 2) 3 (s k) 1) 1 κ₁ {u | 2 ≤ u 0} (s k)
              (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)) s' :=
          ⟨s', (isSignalSubproblemSol_iff.mp hs'_sol).1, hs'_tr, hs'_sol⟩
        change (if h : _ then Classical.choose h else s k) ∈ _
        split_ifs with h
        · exact (Classical.choose_spec h).1
        · exact absurd hex h
    have hπ_sol : ∀ k : ℕ, IsKernelSubproblemSol
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0
        (lipConst2 1 1 (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (s (k + 1)))
        1 κ₂ {π | π 0 = 1} (s (k + 1)) (π k) (π (k + 1)) := by
      intro k
      rw [hlip2_eq]
      refine isKernelSubproblemSol_of_vi zero_lt_one zero_lt_one (le_refl κ₂)
        hC₂_conv (by simp [π]) (by simp [π]) fun z hz ↦ ?_
      have hz0 : z 0 = 1 := hz
      have hπ0 : π k 0 = 1 := by simp [π]
      have hπ1 : π (k + 1) 0 = 1 := by simp [π]
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, hπ0, hπ1, hz0, sub_self, inner_zero_right, le_refl]
    refine ⟨κ₁, κ₂, s, π, hκ₁, hκ₂, isTRBCVMFBSeq_iff.mpr ⟨by simp [s], by simp [π], fun k ↦ ?_⟩,
      fun ⟨zHat, _, hcrit⟩ ↦ hno_crit zHat hcrit⟩
    refine ⟨⟨1, le_rfl, le_rfl, ?_⟩, hπ_sol k⟩
    obtain ⟨s', hs'_tr, hs'_sol⟩ := hex_step (s k) (hs_mem k)
    have hex : ∃ s', s' ∈ ({u : EuclideanSpace ℝ (Fin 1) | 2 ≤ u 0}) ∧
        s' ∈ closedBallComplement 3 (trRadius 1 (1 / 2) 3 (s k) 1) ∧
        IsSignalSubproblemSol (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
          0 1 1 3 1 1 1
          (lipConst1 1 (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (π k))
          (trRadius 1 (1 / 2) 3 (s k) 1) 1 κ₁ {u | 2 ≤ u 0} (s k) (π k) s' :=
      ⟨s', (isSignalSubproblemSol_iff.mp hs'_sol).1, hs'_tr, hs'_sol⟩
    change (if h : _ then Classical.choose h else s k) ∈ _ ∧
      IsSignalSubproblemSol _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (if h : _ then Classical.choose h else s k)
    split_ifs with h
    · exact (Classical.choose_spec h).2
    · exact absurd hex h
  exact ⟨spoqCondition_iff.mpr (Or.inl (by norm_num)), hC₁_closed, hC₁_conv, hC₁_ne, hC₁_sa,
    hC₂_closed, hC₂_conv, hC₂_ne, hC₂_sa, hlip, hno_crit, hex_seq⟩

end CounterexampleTheorem1

/-! ### Section 3: Section IV-B Box and Unit-Simplex Specialization -/

section BoxAndSimplex

/-- Hypercube box constraint set `[a, b]^N` in `EuclideanSpace ℝ (Fin N)`. -/
def boxSet (N : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {s | ∀ n : Fin N, a ≤ s n ∧ s n ≤ b}

/-- Definitional unfolding of `boxSet`. -/
theorem boxSet_def (N : ℕ) (a b : ℝ) :
    boxSet N a b = {s : EuclideanSpace ℝ (Fin N) | ∀ n : Fin N, a ≤ s n ∧ s n ≤ b} := by rfl

/-- Membership characterization for `boxSet`. -/
@[simp, grind =]
theorem mem_boxSet_iff {N : ℕ} {a b : ℝ} {s : EuclideanSpace ℝ (Fin N)} :
    s ∈ boxSet N a b ↔ ∀ n : Fin N, a ≤ s n ∧ s n ≤ b := by exact Iff.rfl

/-- Closedness of `boxSet N a b`. -/
theorem isClosed_boxSet (N : ℕ) (a b : ℝ) : IsClosed (boxSet N a b) := by
  have heq : boxSet N a b =
      ⋂ n : Fin N, ({s : EuclideanSpace ℝ (Fin N) | a ≤ s n} ∩
        {s : EuclideanSpace ℝ (Fin N) | s n ≤ b}) := by
    ext s; simp
  rw [heq]
  exact isClosed_iInter fun n ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ n)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ n) continuous_const)

/-- Convexity of `boxSet N a b`. -/
theorem convex_boxSet (N : ℕ) (a b : ℝ) : Convex ℝ (boxSet N a b) := by
  intro u hu v hv c d hc hd hcd n
  simp only [mem_boxSet_iff] at hu hv
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have ha : c * a + d * a = a := by rw [← add_mul, hcd, one_mul]
  have hb : c * b + d * b = b := by rw [← add_mul, hcd, one_mul]
  exact ⟨by nlinarith [(hu n).1, (hv n).1], by nlinarith [(hu n).2, (hv n).2]⟩

/-- Boundedness of `boxSet N a b`. -/
theorem isBounded_boxSet (N : ℕ) (a b : ℝ) : Bornology.IsBounded (boxSet N a b) := by
  let R : ℝ := Real.sqrt (∑ _n : Fin N, (max |a| |b|) ^ 2)
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin N))) (r := R)).subset
    fun s hs ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hsn : |s n| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [(hs n).1, neg_abs_le a, le_max_left |a| |b|],
     (hs n).2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsn 2

/-- Compactness of `boxSet N a b`. -/
theorem isCompact_boxSet (N : ℕ) (a b : ℝ) : IsCompact (boxSet N a b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_boxSet N a b) (isBounded_boxSet N a b)

/-- Nonemptiness of `boxSet N a b` whenever `a ≤ b`. -/
theorem nonempty_boxSet {N : ℕ} {a b : ℝ} (hab : a ≤ b) : (boxSet N a b).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin N ↦ a), fun _ ↦ ⟨le_rfl, hab⟩⟩

/-- Semialgebraicity of `boxSet N a b` in `Fin N → ℝ`. -/
theorem isSemialgebraic_image_boxSet (N : ℕ) (a b : ℝ) :
    TauCeti.IsSemialgebraic ((WithLp.equiv 2 (Fin N → ℝ)) '' boxSet N a b) := by
  have heq : (WithLp.equiv 2 (Fin N → ℝ)) '' boxSet N a b =
      ⋂ n : Fin N, ({x : Fin N → ℝ | MvPolynomial.eval x (MvPolynomial.C a) ≤
        MvPolynomial.eval x (MvPolynomial.X n)} ∩
        {x : Fin N → ℝ | MvPolynomial.eval x (MvPolynomial.X n) ≤
          MvPolynomial.eval x (MvPolynomial.C b)}) := by
    ext x
    simp only [Set.mem_image, mem_boxSet_iff, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_ofPred_eq, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact ⟨fun ⟨s, hs, hseq⟩ n ↦ hseq ▸ hs n,
      fun hx ↦ ⟨WithLp.toLp 2 x, hx, rfl⟩⟩
  rw [heq]
  exact TauCeti.IsSemialgebraic.iInter fun n ↦
    (TauCeti.isSemialgebraic_eval_le _ _).inter (TauCeti.isSemialgebraic_eval_le _ _)

/-- Coordinatewise box projection `x ↦ (max a (min b (x n)))_n` onto `[a, b]^N`. -/
def boxClampProj {N : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦ max a (min b (x n))

/-- Definitional unfolding of `boxClampProj`. -/
theorem boxClampProj_def {N : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    boxClampProj a b x = WithLp.toLp 2 fun n : Fin N ↦ max a (min b (x n)) := by rfl

/-- Coordinate evaluation of `boxClampProj`. -/
@[simp, grind =]
theorem boxClampProj_apply {N : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    boxClampProj a b x n = max a (min b (x n)) := by rfl

/-- Feasibility of `boxClampProj a b x` in `boxSet N a b` whenever `a ≤ b`. -/
theorem boxClampProj_mem {N : ℕ} {a b : ℝ} (hab : a ≤ b) (x : EuclideanSpace ℝ (Fin N)) :
    boxClampProj a b x ∈ boxSet N a b := fun _ ↦
  ⟨le_max_left a _, max_le hab (min_le_left b _)⟩

/-- Closed-form diagonal-weighted box projection solves `IsSignalSubproblemSol` on
`C₁ = boxSet N a b`. -/
theorem isSignalSubproblemSol_boxClampProj {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) {lam p q α β η Λ₁ ρ γ_s a b : ℝ}
    (hΛ₁ : 0 < Λ₁) (hlam : 0 ≤ lam) (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hρ : 0 ≤ ρ) (hγ : 0 < γ_s) (hab : a ≤ b)
    {sk : EuclideanSpace ℝ (Fin N)} (hsk : sk ∈ boxSet N a b)
    (πk : EuclideanSpace ℝ (Fin L)) :
    let s' := boxClampProj a b (WithLp.toLp 2 fun n : Fin N ↦
      sk n - γ_s * (mmDiagWeight Λ₁ lam p q α β η ρ sk n)⁻¹ *
        grad1SmoothObj H y lam p q α β η sk πk n)
    IsSignalSubproblemSol H y lam p q α β η Λ₁ ρ γ_s
      (γ_s⁻¹ * Real.sqrt (Λ₁ + lam * ((q - 1) / η ^ 2 + α ^ (p - 2) / β ^ p)))
      (boxSet N a b) sk πk s' := by
  dsimp only
  set x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun n : Fin N ↦
    sk n - γ_s * (mmDiagWeight Λ₁ lam p q α β η ρ sk n)⁻¹ *
      grad1SmoothObj H y lam p q α β η sk πk n
  have hw_max_pos : 0 < Λ₁ + lam * ((q - 1) / η ^ 2 + α ^ (p - 2) / β ^ p) := by
    have : 0 ≤ lam * ((q - 1) / η ^ 2 + α ^ (p - 2) / β ^ p) :=
      mul_nonneg hlam (add_nonneg (div_nonneg (by linarith) (sq_nonneg η))
        (div_nonneg (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hβ.le p)))
    linarith
  refine isSignalSubproblemSol_of_weighted_vi hΛ₁ hlam hp hq hα hβ hη hρ hγ hw_max_pos
    (convex_boxSet N a b) hsk
    (fun n ↦ mmDiagWeight_le_upper hlam hp hp2 hq hα hβ hη hρ sk n) le_rfl
    (boxClampProj_mem hab x) fun z hz ↦ ?_
  simp only [PiLp.inner_apply, PiLp.sub_apply, mmMetricOp_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun n _ ↦ ?_
  have hw_pos : 0 < mmDiagWeight Λ₁ lam p q α β η ρ sk n :=
    mmDiagWeight_pos hΛ₁ hlam hp hq hα hβ hη hρ sk n
  have hcoord_eq :
      mmDiagWeight Λ₁ lam p q α β η ρ sk n * (z n - boxClampProj a b x n) *
          (sk n - boxClampProj a b x n) -
        γ_s * ((z n - boxClampProj a b x n) * grad1SmoothObj H y lam p q α β η sk πk n) =
      mmDiagWeight Λ₁ lam p q α β η ρ sk n *
        ((x n - boxClampProj a b x n) * (z n - boxClampProj a b x n)) := by
    have hx_def : x n = sk n - γ_s * (mmDiagWeight Λ₁ lam p q α β η ρ sk n)⁻¹ *
        grad1SmoothObj H y lam p q α β η sk πk n := rfl
    rw [hx_def]
    have hmul_inv : mmDiagWeight Λ₁ lam p q α β η ρ sk n *
        (mmDiagWeight Λ₁ lam p q α β η ρ sk n)⁻¹ = 1 := mul_inv_cancel₀ hw_pos.ne'
    calc mmDiagWeight Λ₁ lam p q α β η ρ sk n * (z n - boxClampProj a b x n) *
            (sk n - boxClampProj a b x n) -
          γ_s * ((z n - boxClampProj a b x n) * grad1SmoothObj H y lam p q α β η sk πk n)
        = mmDiagWeight Λ₁ lam p q α β η ρ sk n *
            ((sk n - boxClampProj a b x n) * (z n - boxClampProj a b x n)) -
          (mmDiagWeight Λ₁ lam p q α β η ρ sk n *
            (mmDiagWeight Λ₁ lam p q α β η ρ sk n)⁻¹) *
            (γ_s * grad1SmoothObj H y lam p q α β η sk πk n * (z n - boxClampProj a b x n)) := by
          rw [hmul_inv, one_mul]; ring
      _ = mmDiagWeight Λ₁ lam p q α β η ρ sk n *
            ((sk n - γ_s * (mmDiagWeight Λ₁ lam p q α β η ρ sk n)⁻¹ *
              grad1SmoothObj H y lam p q α β η sk πk n - boxClampProj a b x n) *
              (z n - boxClampProj a b x n)) := by ring
  rw [hcoord_eq]
  refine mul_nonpos_of_nonneg_of_nonpos hw_pos.le ?_
  simp only [boxClampProj_apply]
  rcases le_total (x n) a with hxa | hxa
  · rw [max_eq_left ((min_le_right b (x n)).trans hxa)]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hxa) (sub_nonneg.2 (hz n).1)
  · rcases le_total (x n) b with hxb | hxb
    · rw [min_eq_right hxb, max_eq_right hxa, sub_self, zero_mul]
    · rw [min_eq_left hxb, max_eq_right hab]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hxb) (sub_nonpos.2 (hz n).2)

/-- Unit simplex constraint set `{π ∈ [0, ∞)^L | ∑_ℓ π_ℓ = 1}` in
`EuclideanSpace ℝ (Fin L)`. -/
def unitSimplexSet (L : ℕ) : Set (EuclideanSpace ℝ (Fin L)) :=
  BoxProjection.uniformBoxSimplexSet 0 1 1

/-- Definitional unfolding of `unitSimplexSet`. -/
theorem unitSimplexSet_def (L : ℕ) :
    unitSimplexSet L = BoxProjection.uniformBoxSimplexSet 0 1 1 := by rfl

/-- Membership characterization for `unitSimplexSet`. -/
@[grind =]
theorem mem_unitSimplexSet_iff {L : ℕ} {π : EuclideanSpace ℝ (Fin L)} :
    π ∈ unitSimplexSet L ↔ (∀ l : Fin L, 0 ≤ π l ∧ π l ≤ 1) ∧ ∑ l : Fin L, π l = 1 := by
  exact Iff.rfl

/-- Equivalent `main.tex` Section IV-B characterization of the unit simplex
`C₂ = {π ∈ [0, +∞)^L | ∑_ℓ π_ℓ = 1}` (the upper bound `π_ℓ ≤ 1` is redundant). -/
theorem mem_unitSimplexSet_iff_nonneg_sum_one {L : ℕ} {π : EuclideanSpace ℝ (Fin L)} :
    π ∈ unitSimplexSet L ↔ (∀ l : Fin L, 0 ≤ π l) ∧ ∑ l : Fin L, π l = 1 := by
  rw [mem_unitSimplexSet_iff]
  refine ⟨fun ⟨hb, hs⟩ ↦ ⟨fun l ↦ (hb l).1, hs⟩, fun ⟨hnn, hs⟩ ↦ ⟨fun l ↦ ⟨hnn l, ?_⟩, hs⟩⟩
  rw [← hs]
  exact Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ l)

/-- Closedness of `unitSimplexSet L`. -/
theorem isClosed_unitSimplexSet (L : ℕ) : IsClosed (unitSimplexSet L) :=
  BoxProjection.isClosed_boxSimplexSet _ _ _

/-- Convexity of `unitSimplexSet L`. -/
theorem convex_unitSimplexSet (L : ℕ) : Convex ℝ (unitSimplexSet L) :=
  BoxProjection.convex_boxSimplexSet _ _ _

/-- Boundedness of `unitSimplexSet L`. -/
theorem isBounded_unitSimplexSet (L : ℕ) : Bornology.IsBounded (unitSimplexSet L) :=
  BoxProjection.isBounded_boxSimplexSet _ _ _

/-- Compactness of `unitSimplexSet L`. -/
theorem isCompact_unitSimplexSet (L : ℕ) : IsCompact (unitSimplexSet L) :=
  BoxProjection.isCompact_boxSimplexSet _ _ _

/-- Nonemptiness of `unitSimplexSet L` whenever `0 < L`. -/
theorem nonempty_unitSimplexSet {L : ℕ} (hL : 0 < L) : (unitSimplexSet L).Nonempty := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  rw [unitSimplexSet_def, BoxProjection.uniformBoxSimplexSet_nonempty_iff]
  simp only [Fintype.card_fin, mul_zero, mul_one]
  exact ⟨zero_le_one, zero_le_one, Nat.one_le_cast.2 hL⟩

/-- Semialgebraicity of `unitSimplexSet L` in `Fin L → ℝ`. -/
theorem isSemialgebraic_image_unitSimplexSet (L : ℕ) :
    TauCeti.IsSemialgebraic ((WithLp.equiv 2 (Fin L → ℝ)) '' unitSimplexSet L) := by
  have heq : (WithLp.equiv 2 (Fin L → ℝ)) '' unitSimplexSet L =
      ((WithLp.equiv 2 (Fin L → ℝ)) '' boxSet L 0 1) ∩
        {x : Fin L → ℝ | MvPolynomial.eval x (∑ l : Fin L, MvPolynomial.X l) =
          MvPolynomial.eval x 1} := by
    ext x
    simp only [Set.mem_image, mem_unitSimplexSet_iff, Set.mem_inter_iff, mem_boxSet_iff,
      Set.mem_ofPred_eq, map_sum, MvPolynomial.eval_X, map_one]
    constructor
    · rintro ⟨π, ⟨hbounds, hsum⟩, rfl⟩
      exact ⟨⟨π, hbounds, rfl⟩, hsum⟩
    · rintro ⟨⟨π, hbounds, hπeq⟩, hsum⟩
      refine ⟨π, ⟨hbounds, ?_⟩, hπeq⟩
      have hcoord : ∀ l : Fin L, π l = x l := fun l ↦ congrFun hπeq l
      simpa only [hcoord] using hsum
  rw [heq]
  exact (isSemialgebraic_image_boxSet L 0 1).inter (TauCeti.isSemialgebraic_eval_eq _ _)

/-- Closed-form unit-simplex projection via `BoxProjection.boxSimplexProj 0 1 1` solves
`IsKernelSubproblemSol` on `C₂ = unitSimplexSet L`. -/
theorem isKernelSubproblemSol_unitSimplexProj {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) {Λ₂ γ_π : ℝ}
    (hΛ₂ : 0 < Λ₂) (hγ : 0 < γ_π)
    (s_next : EuclideanSpace ℝ (Fin N))
    {πk : EuclideanSpace ℝ (Fin L)} (hπk : πk ∈ unitSimplexSet L) :
    let π' := BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) 1
      (πk - (γ_π * Λ₂⁻¹) • grad2DataFidelity H y s_next πk)
    IsKernelSubproblemSol H y Λ₂ γ_π (γ_π⁻¹ * Real.sqrt Λ₂)
      (unitSimplexSet L) s_next πk π' := by
  dsimp only
  have hne : (BoxProjection.boxSimplexSet (fun _ : Fin L ↦ (0 : ℝ)) (fun _ ↦ 1) 1).Nonempty :=
    ⟨πk, hπk⟩
  set gHat := πk - (γ_π * Λ₂⁻¹) • grad2DataFidelity H y s_next πk
  refine isKernelSubproblemSol_of_vi hΛ₂ hγ le_rfl (convex_unitSimplexSet L) hπk
    (BoxProjection.boxSimplexProj_mem hne gHat) fun z hz ↦ ?_
  have hvi := (BoxProjection.isVariationalInequalitySol_boxSimplexProj hne gHat).2 z hz
  dsimp only at hvi
  change inner ℝ (gHat - BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) 1 gHat)
    (z - BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) 1 gHat) ≤ 0
  rw [← neg_sub (BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) 1 gHat) gHat,
    inner_neg_left, neg_nonpos]
  exact hvi

/-- Concrete `totalObj` realization of `counterexample_unguarded_eq14_and_eq16`: on `ℝ¹ × ℝ¹`
with `H = √(1/1000) • id`, `y = 0`, `πk = (1) ∈ unitSimplexSet 1`, `C₁ = Set.univ`,
`C₂ = unitSimplexSet 1`, `(p, q, α, β, η) = (1, 2, 10⁻⁴, 10, 1/5)` (satisfying
`SpoqCondition`), `sk = (2)`, literal `main.tex` Eq. (16) radius `ρ_raw = |sk 0|^2 = 4`, and
`s = (4) ∈ closedBallComplement 2 ρ_raw`, we have `lipConst1 (1 / 1000) H πk = 1 / 1000`,
`sk ∉ closedBallComplement 2 ρ_raw`, and strict failure of the Eq. (14) majorization inequality
for `totalObj`. -/
theorem counterexample_unguarded_eq14_totalObj :
    let H : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      Real.sqrt (1 / 1000 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let πk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let sk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let s : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![4]
    let ρ_raw : ℝ := ∑ n : Fin 1, |sk n| ^ (2 : ℝ)
    SpoqCondition 1 2 (1 / 10000) 10 (1 / 5) ∧
      πk ∈ unitSimplexSet 1 ∧
      lipConst1 (1 / 1000) H πk = 1 / 1000 ∧
      s ∈ closedBallComplement 2 ρ_raw ∧
      sk ∉ closedBallComplement 2 ρ_raw ∧
      ((smoothObj H y 1 1 2 (1 / 10000) 10 (1 / 5) sk πk +
          inner ℝ (grad1SmoothObj H y 1 1 2 (1 / 10000) 10 (1 / 5) sk πk) (s - sk) +
          (1 / 2) * inner ℝ (s - sk)
            (mmMetricOp (lipConst1 (1 / 1000) H πk) 1 1 2 (1 / 10000) 10 (1 / 5) ρ_raw sk
              (s - sk)) : ℝ) : EReal) <
        totalObj H y 1 1 2 (1 / 10000) 10 (1 / 5) Set.univ (unitSimplexSet 1) (s, πk) := by
  dsimp only
  set H : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    Real.sqrt (1 / 1000 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  set πk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set sk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  set s : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![4]
  set ρ_raw : ℝ := ∑ n : Fin 1, |sk n| ^ (2 : ℝ)
  have hπk : πk ∈ unitSimplexSet 1 := by
    refine ⟨fun l ↦ ?_, ?_⟩
    · fin_cases l; simp [πk]
    · simp [πk]
  have hconv_id : convSignalOp πk = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext x i; fin_cases i; simp [convSignalOp_apply, convZeroPad_apply, πk]
  have hlip1 : lipConst1 (1 / 1000) H πk = 1 / 1000 := by
    rw [lipConst1_def, hconv_id, ContinuousLinearMap.comp_id]
    have hHnorm : ‖H‖ = Real.sqrt (1 / 1000 : ℝ) := by
      simp [H, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [hHnorm, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 1000), max_self]
  have hdata_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      dataFidelity H 0 x πk = (1 / 2) * (1 / 1000 : ℝ) * ‖x‖ ^ 2 := by
    intro x
    have hcx : convZeroPad πk x = x := by
      ext i; fin_cases i; simp [convZeroPad_apply, πk]
    rw [dataFidelity_def, hcx, zero_sub, map_neg, norm_neg]
    simp only [H, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
    ring
  have hgrad1_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      grad1DataFidelity H 0 x πk = (1 / 1000 : ℝ) • x := by
    intro x
    have hg1 := hasGradientAt_dataFidelity_fst H 0 x πk
    have hg2 : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2) * (1 / 1000 : ℝ) * ‖z‖ ^ 2) ((1 / 1000 : ℝ) • x) x := by
      have hhalf := (TauCeti.hasLipschitzGrad_half_norm_sq
        (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt x
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hhalf.const_mul (1 / 1000 : ℝ) using 1
      · ext z; ring
      · ext h; simp
    have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ dataFidelity H 0 z πk) =
        (fun z ↦ (1 / 2) * (1 / 1000 : ℝ) * ‖z‖ ^ 2) := funext hdata_eq
    rw [hfun] at hg1
    exact hg1.unique hg2
  obtain ⟨_, _, _, _, _, _, _, _, _, hcond, _, hs_mem, hsk_not_mem, _, hcomp⟩ :=
    counterexample_unguarded_eq14_and_eq16
  refine ⟨hcond, hπk, hlip1, hs_mem, hsk_not_mem, ?_⟩
  rw [totalObj_def, indicatorObj_def, VariationalAnalysis.charIndicator_of_mem (Set.mem_univ s),
    VariationalAnalysis.charIndicator_of_mem hπk, add_zero, add_zero, EReal.coe_lt_coe_iff, hlip1,
    smoothObj_def, smoothObj_def, grad1SmoothObj_def, hdata_eq sk, hdata_eq s, hgrad1_eq sk]
  exact hcomp

/-- Intended-domain non-vacuity and convergence witness: on `N = 2, L = 2` with a nonzero
low-pass filter `L_op = (1/2) I`, nonzero high-pass operator `H = beadsHighPass L_op`, nonzero
observation `y = observedSignal sBar tBar nVec piBar`, SOOT parameters
`(p, q, α, β, η) = (1, 2, 7 / 10000000, 1, 1)`, box constraint `C₁ = [0, 100]²`, unit-simplex
constraint `C₂ = Δ₂`, step sizes `γ_s = γ_π = 1.9`, `θ = 0.5`, and `I_max = 50`, all convergence
hypotheses and `SpoqCondition` hold jointly and the generated `IsTRBCVMFBSeq` trajectory converges
to a critical point `(sHat, piHat) ∈ C₁ ×ˢ C₂` with convergent trend estimate `estimateTrend`. -/
theorem exists_intended_domain_pendantss_convergence_witness :
    let L_op : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := beadsHighPass L_op
    let sBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let tBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let nVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, -(1 / 10)]
    let piBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 4]
    let y : EuclideanSpace ℝ (Fin 2) := observedSignal sBar tBar nVec piBar
    let α : ℝ := 7 / 10000000
    let C₁ : Set (EuclideanSpace ℝ (Fin 2)) := boxSet 2 0 100
    let C₂ : Set (EuclideanSpace ℝ (Fin 2)) := unitSimplexSet 2
    H ≠ 0 ∧ y ≠ 0 ∧ sBar ≠ 0 ∧ SpoqCondition 1 2 α 1 1 ∧
      ∃ (κ₁ κ₂ : ℝ) (s : ℕ → EuclideanSpace ℝ (Fin 2)) (π : ℕ → EuclideanSpace ℝ (Fin 2))
        (sHat : EuclideanSpace ℝ (Fin 2)) (piHat : EuclideanSpace ℝ (Fin 2)),
        0 < κ₁ ∧ 0 < κ₂ ∧
        IsTRBCVMFBSeq H y 1 1 2 α 1 1 1 (1 / 2) κ₁ κ₂ 50
          (fun _ ↦ 19 / 10) (fun _ ↦ 19 / 10) C₁ C₂ s π ∧
        Summable (fun k ↦ ‖(s (k + 1), π (k + 1)) - (s k, π k)‖) ∧
        Tendsto (fun k ↦ (s k, π k)) atTop (𝓝 (sHat, piHat)) ∧
        Tendsto (fun k ↦ estimateTrend L_op y (π k) (s k)) atTop
          (𝓝 (estimateTrend L_op y piHat sHat)) ∧
        sHat ∈ C₁ ∧ piHat ∈ C₂ ∧
        (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (totalObj H y 1 1 2 α 1 1 C₁ C₂)
            (sHat, piHat) := by
  dsimp only
  have hH_ne : beadsHighPass ((1 / 2 : ℝ) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
    intro h0
    have hv := congrFun (congrArg DFunLike.coe h0) (WithLp.toLp 2 ![1, 0])
    have hv0 := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)) hv) 0
    simp [beadsHighPass_apply] at hv0
    norm_num at hv0
  have hsBar_ne : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have hv0 := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)) h0) 0
    simp at hv0
  have hy_ne : observedSignal (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![2, 2])
      (WithLp.toLp 2 ![1 / 10, -(1 / 10)]) (WithLp.toLp 2 ![3 / 4, 1 / 4]) ≠ 0 := by
    intro h0
    have hv0 := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)) h0) 0
    simp [observedSignal_def, Fin.sum_univ_two] at hv0
    norm_num at hv0
  let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let π₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hs₀ : s₀ ∈ boxSet 2 0 100 := by
    intro n; fin_cases n <;> simp [s₀]
  have hπ₀ : π₀ ∈ unitSimplexSet 2 := by
    refine ⟨fun n ↦ ?_, ?_⟩
    · fin_cases n <;> simp [π₀] <;> norm_num
    · simp only [Fin.sum_univ_two, π₀]; norm_num
  let H := beadsHighPass ((1 / 2 : ℝ) •
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
  let y := observedSignal (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![2, 2])
    (WithLp.toLp 2 ![1 / 10, -(1 / 10)]) (WithLp.toLp 2 ![3 / 4, 1 / 4])
  have hγs : ∀ _ : ℕ, (19 / 10 : ℝ) ∈ Set.Icc (1 / 10) (2 - 1 / 10) :=
    fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hα_pos : (0 : ℝ) < 7 / 10000000 := by norm_num
  obtain ⟨κ₁, κ₂, s, π, hκ₁, hκ₂, _, _, hseq⟩ :=
    exists_tr_bc_vmfb_seq H y (lam := 1) (p := 1) (q := 2)
      (α := 7 / 10000000) (β := 1) (η := 1)
      (Λ_min := 1) (θ := 1 / 2) (I_max := 50) (γ_min := 1 / 10) (γ_max := 2 - 1 / 10)
      (γ_s := fun _ ↦ 19 / 10) (γ_π := fun _ ↦ 19 / 10)
      (by omega) zero_le_one zero_lt_one one_lt_two le_rfl
      hα_pos zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) hγs hγs
      (isClosed_boxSet 2 0 100) (convex_boxSet 2 0 100) (isBounded_boxSet 2 0 100)
      (isClosed_unitSimplexSet 2) (convex_unitSimplexSet 2) (isBounded_unitSimplexSet 2)
      hs₀ hπ₀
  obtain ⟨sHat, piHat, hsum, hlim, hsHat, hpiHat, hcrit⟩ :=
    tr_bc_vmfb_converges_of_compact H y
      (γ_min := 1 / 10) (γ_bar := 1 / 10)
      zero_le_one zero_lt_one one_lt_two le_rfl
      hα_pos zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγs hγs
      (isCompact_boxSet 2 0 100) (isCompact_unitSimplexSet 2)
      (isSemialgebraic_image_boxSet 2 0 100) (isSemialgebraic_image_unitSimplexSet 2) hseq
  exact ⟨hH_ne, hy_ne, hsBar_ne, spoqCondition_soot,
    κ₁, κ₂, s, π, sHat, piHat, hκ₁, hκ₂, hseq, hsum, hlim,
    tr_bc_vmfb_trend_converges _ y hlim, hsHat, hpiHat, hcrit⟩

end BoxAndSimplex

/-! ### Section 4: Sharpness Counterexample for `1 ≤ γ_s` / `1 ≤ γ_π` -/

section SafeguardCounterexamples

/-- Sharpness counterexample for `1 ≤ γ_s` / `1 ≤ γ_π` in
`isSignalSubproblemSol_of_isMinOn_majorant` and `isKernelSubproblemSol_of_isMinOn_majorant`
(`main.tex:332,349`, Eqs. (14), (17), (18), (19)): on `C₁ = [0, 100]¹` and `C₂ = Δ₂`, with
`H = Id₁`, `y = (1)`, SOOT parameters `(1, 2, 1/2, 1, 1)` satisfying `SpoqCondition`, and
`γ_s = γ_π = 1/2 ∈ (0, 2)`:
1. `s' = (1/4)` minimizes the Eq. (14) majorant over `C₁` at `s_k = (0)` with `Λ₁ = 1`, yet fails
   Eq. (17) (`IsSignalSubproblemSol`) for every `κ₁ : ℝ`.
2. `π' = (1/2, 1/2)` minimizes the Eq. (18) majorant over `C₂` at `s_next = (1)`, `π_k = (0, 1)`
   with `Λ₂ = 1`, yet fails Eq. (19) (`IsKernelSubproblemSol`) for every `κ₂ : ℝ`. -/
theorem counterexample_exact_majorant_minimizer_lt_one :
    let H := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let C₁ : Set (EuclideanSpace ℝ (Fin 1)) := boxSet 1 0 100
    let sk : EuclideanSpace ℝ (Fin 1) := 0
    let πk₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let s' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 4]
    let Λ₁ : ℝ := lipConst1 1 H πk₁
    let C₂ : Set (EuclideanSpace ℝ (Fin 2)) := unitSimplexSet 2
    let s_next : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let πk₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let π' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let Λ₂ : ℝ := lipConst2 2 1 H s_next
    SpoqCondition 1 2 (1 / 2) 1 1 ∧
      sk ∈ C₁ ∧ s' ∈ C₁ ∧ πk₁ ∈ unitSimplexSet 1 ∧ Λ₁ = 1 ∧
      IsMinOn (fun s ↦ smoothObj H y 1 1 2 (1 / 2) 1 1 sk πk₁ +
        inner ℝ (grad1SmoothObj H y 1 1 2 (1 / 2) 1 1 sk πk₁) (s - sk) +
        (1 / 2) * mmNormSq Λ₁ 1 1 2 (1 / 2) 1 1 0 sk (s - sk)) C₁ s' ∧
      (∀ κ₁ : ℝ, ¬ IsSignalSubproblemSol H y 1 1 2 (1 / 2) 1 1 Λ₁ 0 (1 / 2) κ₁ C₁ sk πk₁ s') ∧
      πk₂ ∈ C₂ ∧ π' ∈ C₂ ∧ Λ₂ = 1 ∧
      IsMinOn (fun π ↦ dataFidelity H y s_next πk₂ +
        inner ℝ (grad2DataFidelity H y s_next πk₂) (π - πk₂) +
        (Λ₂ / 2) * ‖π - πk₂‖ ^ 2) C₂ π' ∧
      (∀ κ₂ : ℝ, ¬ IsKernelSubproblemSol H y Λ₂ (1 / 2) κ₂ C₂ s_next πk₂ π') := by
  dsimp only
  set H := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  set y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set sk : EuclideanSpace ℝ (Fin 1) := 0
  set πk₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set s' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 4]
  set s_next : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set πk₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  set π' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hcond : SpoqCondition 1 2 (1 / 2) 1 1 := spoqCondition_iff.mpr (Or.inr ⟨rfl, by
    rw [Real.rpow_one, show (1 - 2 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
    norm_num⟩)
  have hsk_mem : sk ∈ boxSet 1 0 100 := fun _ ↦ ⟨le_rfl, by simp [sk]⟩
  have hs'_mem : s' ∈ boxSet 1 0 100 := fun n ↦ by
    fin_cases n; simp only [s']; constructor <;> norm_num
  have hπk₁_mem : πk₁ ∈ unitSimplexSet 1 := ⟨fun l ↦ by fin_cases l; simp [πk₁], by simp [πk₁]⟩
  have hconv_id : convSignalOp πk₁ = H := by
    ext x i; fin_cases i; simp [convSignalOp_apply, convZeroPad_apply, πk₁, H]
  have hΛ₁_eq : lipConst1 1 H πk₁ = 1 := by
    rw [lipConst1_def, hconv_id, ContinuousLinearMap.comp_id, ContinuousLinearMap.norm_id]; norm_num
  have hgrad1_eq : grad1SmoothObj H y 1 1 2 (1 / 2) 1 1 sk πk₁ = WithLp.toLp 2 ![-1] := by
    rw [grad1SmoothObj_def, gradSpoqPenalty_zero, smul_zero, add_zero, grad1DataFidelity_def,
      hconv_id, ContinuousLinearMap.comp_id, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, convZeroPad_zero_right, zero_sub, map_neg,
      ContinuousLinearMap.id_apply]
    ext i; fin_cases i; simp [y]
  have hchi : chiQ 2 1 0 = 1 := by rw [chiQ_def]; norm_num
  have hw0 : mmDiagWeight 1 1 1 2 (1 / 2) 1 1 0 sk 0 = 4 := by
    rw [mmDiagWeight_def, hchi, show sk = (0 : EuclideanSpace ℝ (Fin 1)) from rfl,
      ellPAlphaPow_zero 1 (1 / 2) (by norm_num)]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, Real.rpow_one, one_mul, div_one]
    rw [show ((1 / 2 : ℝ) ^ 2) ^ ((1 : ℝ) / 2 - 1) = 2 by
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]; norm_num]
    norm_num
  have hsig_val : ∀ s : EuclideanSpace ℝ (Fin 1),
      inner ℝ (grad1SmoothObj H y 1 1 2 (1 / 2) 1 1 sk πk₁) (s - sk) +
        (1 / 2) * mmNormSq (lipConst1 1 H πk₁) 1 1 2 (1 / 2) 1 1 0 sk (s - sk) =
      2 * (s 0) ^ 2 - s 0 := fun s ↦ by
    rw [hΛ₁_eq, hgrad1_eq, mmNormSq_def, PiLp.inner_apply, Fin.sum_univ_one, Fin.sum_univ_one, hw0]
    simp only [RCLike.inner_apply, conj_trivial, sk, sub_zero, Matrix.cons_val_zero]
    ring
  have hs'_min : IsMinOn (fun s ↦ smoothObj H y 1 1 2 (1 / 2) 1 1 sk πk₁ +
      inner ℝ (grad1SmoothObj H y 1 1 2 (1 / 2) 1 1 sk πk₁) (s - sk) +
      (1 / 2) * mmNormSq (lipConst1 1 H πk₁) 1 1 2 (1 / 2) 1 1 0 sk (s - sk))
      (boxSet 1 0 100) s' := fun s _ ↦ by
    rw [Set.mem_ofPred_eq]; dsimp only
    rw [add_assoc, add_assoc, hsig_val s', hsig_val s]
    have hsq : 0 ≤ 2 * (s 0 - 1 / 4) ^ 2 := by positivity
    have hs'0 : s' 0 = 1 / 4 := rfl
    rw [hs'0]; linarith
  have hs'_not_sol : ∀ κ₁ : ℝ, ¬ IsSignalSubproblemSol H y 1 1 2 (1 / 2) 1 1
      (lipConst1 1 H πk₁) 0 (1 / 2) κ₁ (boxSet 1 0 100) sk πk₁ s' := by
    intro κ₁ hsol; have hdesc := (isSignalSubproblemSol_iff.mp hsol).2.1
    rw [hΛ₁_eq, hgrad1_eq, mmNormSq_def, PiLp.inner_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      hw0] at hdesc
    simp only [RCLike.inner_apply, conj_trivial, sk, sub_zero, Matrix.cons_val_zero] at hdesc
    have hs'0 : s' 0 = 1 / 4 := rfl
    rw [hs'0] at hdesc; norm_num at hdesc
  have hπk₂_mem : πk₂ ∈ unitSimplexSet 2 :=
    ⟨fun l ↦ by fin_cases l <;> simp [πk₂], by simp [Fin.sum_univ_two, πk₂]⟩
  have hπ'_mem : π' ∈ unitSimplexSet 2 :=
    ⟨fun l ↦ by fin_cases l <;> simp [π'] <;> norm_num, by simp [Fin.sum_univ_two, π']; norm_num⟩
  have hconv_s_next : ∀ π : EuclideanSpace ℝ (Fin 2), convZeroPad π s_next = WithLp.toLp 2 ![π 0] :=
    fun π ↦ by ext i; fin_cases i; simp [convZeroPad_apply, Fin.sum_univ_two, s_next]
  have hΛ₂_eq : lipConst2 2 1 H s_next = 1 := by
    have hop_le : ‖H.comp (convKernelOp (L := 2) s_next)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun π ↦ by
        rw [one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          convKernelOp_apply, hconv_s_next]
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_one, Fin.sum_univ_two]
        simp [sq_nonneg]
    have hop_ge : 1 ≤ ‖H.comp (convKernelOp (L := 2) s_next)‖ := by
      let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have he0 : ‖e0‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [e0]
      have himg : ‖(H.comp (convKernelOp (L := 2) s_next)) e0‖ = 1 := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, convKernelOp_apply,
          hconv_s_next, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
        simp [e0]
      have hle := (H.comp (convKernelOp (L := 2) s_next)).le_opNorm e0
      rwa [he0, himg, mul_one] at hle
    rw [lipConst2_def, le_antisymm hop_le hop_ge]; norm_num
  have hgrad2_eq : grad2DataFidelity H y s_next πk₂ = WithLp.toLp 2 ![-1, 0] := by
    ext i
    let ei : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
    have hi : grad2DataFidelity H y s_next πk₂ i =
        inner ℝ (grad2DataFidelity H y s_next πk₂) ei := by
      simp [ei, PiLp.inner_apply]
    rw [hi, grad2DataFidelity_def, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, convKernelOp_apply,
      hconv_s_next πk₂, hconv_s_next ei,
      ContinuousLinearMap.id_apply, show πk₂ 0 = 0 from rfl]
    fin_cases i <;> rw [PiLp.inner_apply, Fin.sum_univ_one] <;>
      simp [ei, y]
  have hker_val : ∀ π ∈ unitSimplexSet 2,
      inner ℝ (grad2DataFidelity H y s_next πk₂) (π - πk₂) +
        (lipConst2 2 1 H s_next / 2) * ‖π - πk₂‖ ^ 2 = (π 0) ^ 2 - π 0 := by
    intro π hπ
    have hsum1 : π 0 + π 1 = 1 := by have hs := hπ.2; rwa [Fin.sum_univ_two] at hs
    rw [hΛ₂_eq, hgrad2_eq, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, πk₂,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : π 1 - 1 = -π 0 := by linarith
    rw [h1]; ring
  have hπ'_min : IsMinOn (fun π ↦ dataFidelity H y s_next πk₂ +
      inner ℝ (grad2DataFidelity H y s_next πk₂) (π - πk₂) +
      (lipConst2 2 1 H s_next / 2) * ‖π - πk₂‖ ^ 2) (unitSimplexSet 2) π' := fun π hπ ↦ by
    rw [Set.mem_ofPred_eq]; dsimp only
    rw [add_assoc, add_assoc, hker_val π' hπ'_mem, hker_val π hπ]
    have hsq : 0 ≤ (π 0 - 1 / 2) ^ 2 := sq_nonneg _
    have hπ'0 : π' 0 = 1 / 2 := rfl
    rw [hπ'0]; linarith
  have hπ'_not_sol : ∀ κ₂ : ℝ, ¬ IsKernelSubproblemSol H y (lipConst2 2 1 H s_next)
      (1 / 2) κ₂ (unitSimplexSet 2) s_next πk₂ π' := by
    intro κ₂ hsol; have hdesc := (isKernelSubproblemSol_iff.mp hsol).2.1
    rw [hΛ₂_eq, hgrad2_eq, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two] at hdesc
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, πk₂, π',
      Matrix.cons_val_zero, Matrix.cons_val_one] at hdesc
    norm_num at hdesc
  exact ⟨hcond, hsk_mem, hs'_mem, hπk₁_mem, hΛ₁_eq, hs'_min, hs'_not_sol,
    hπk₂_mem, hπ'_mem, hΛ₂_eq, hπ'_min, hπ'_not_sol⟩

end SafeguardCounterexamples

end Papers.arxiv_2301_01514
