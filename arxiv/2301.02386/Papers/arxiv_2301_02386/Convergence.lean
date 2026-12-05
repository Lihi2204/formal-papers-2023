/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Zichao Di, "A Stochastic ADMM
   Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic
   Total Variation", arXiv:2301.02386 (v1), https://arxiv.org/abs/2301.02386, DOI:
   https://doi.org/10.1088/1361-6420/ad2cfa. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02386.SimultaneousSubseq

/-!
# Almost-Sure KKT Subsequential Convergence of Stochastic ADMM for AITV Ptychography

Main subsequential KKT convergence theorem for the blind stochastic ADMM algorithm
(`arXiv:2301.02386v1`, `main.tex`, Section 3 and Appendix B):

1. **Cluster-point KKT verification (`isKKTPoint_of_subseq`)**:
   along any convergent subsequence `(u^{φ l}, ω^{φ l}, v^{φ l}, z^{φ l}, Λ^{φ l}, y^{φ l}) →
   ptStar` where successive primal-dual differences vanish, primal-dual feasibility residuals
   vanish, every scan index `j` is visited infinitely often with vanishing last-visit lag, and
   both `∇_ω ℒ` and `∇_z ℒ` tend to `0`, the accumulation point `ptStar` satisfies all six KKT
   conditions (`IsKKTPoint`).
2. **Main subsequential KKT convergence theorem (`Theorem \ref{thm:kkt}`,
   `kkt_subsequential_convergence`)**: under `0 < b ≤ N`, i.i.d. uniform mini-batch sampling,
   `StochasticGradAssumption`, uniform `(ω^t, z^t)` boundedness, dual-difference square-summability,
   and step-size bounds `0 ≤ δ < 2 / L`, `∑ δ = ∞`, `∑ δ² < ∞`, almost every trajectory admits a
   subsequence converging to a KKT point `ptStar : ADMMPoint m n N` satisfying `IsKKTPoint`.

## Main declarations

- `kkt_subsequential_convergence`

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- `Theorem \ref{thm:kkt}` (`lines 577–579`, proof `lines 1182–1334`):
  `kkt_subsequential_convergence`.
-/

public section

open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology

namespace Papers.arxiv_2301_02386

section ConvergenceTheorem

private lemma norm_uUpdateScalar_eq {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    {β₁ d : ℝ} (hβ₁ : 0 < β₁) (hd : 0 ≤ d) (w : ℂ) :
    ‖uUpdateScalar c₀ metric β₁ d w‖ = uUpdateRadius metric β₁ d ‖w‖ := by
  rw [uUpdateScalar_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (uUpdateRadius_nonneg metric hβ₁ hd (norm_nonneg w))]
  by_cases hw : w = 0
  · simp [hw, hc₀]
  · rw [sgnWith_of_ne_zero c₀ hw, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw), mul_one]

private lemma tendsto_comp_succ_of_sub {E : Type*} [NormedAddCommGroup E]
    {φ : ℕ → ℕ} (f : ℕ → E) {a : E} (hφ : Tendsto φ atTop atTop)
    (h1 : Tendsto (fun l ↦ f (φ l)) atTop (𝓝 a))
    (h2 : Tendsto (fun t ↦ f (t + 1) - f t) atTop (𝓝 0)) :
    Tendsto (fun l ↦ f (φ l + 1)) atTop (𝓝 a) := by
  have hadd : Tendsto (fun l ↦ f (φ l) + (f (φ l + 1) - f (φ l))) atTop (𝓝 (a + 0)) :=
    h1.add (h2.comp hφ)
  simpa only [add_sub_cancel, add_zero] using hadd

private lemma tendsto_lastVisit_primal_and_lambda {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N) (ω₀ : Ω₀)
    (j : Fin N) (φ : ℕ → ℕ) (L₀ : ℕ)
    (hφ : StrictMono φ)
    (hvisit : Tendsto (lastVisitSucc j (fun k ↦ batch k ω₀)) atTop atTop)
    (hω_step : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).ω -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω)
      atTop (𝓝 0))
    (hz_step : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).z -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z)
      atTop (𝓝 0))
    (hΛ_step : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ)
      atTop (𝓝 0))
    (hω_lv : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω) atTop (𝓝 0))
    (hz_lv : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z) atTop (𝓝 0))
    (hs_pos : ∀ r, 0 < lastVisitSucc j (fun k ↦ batch k ω₀) (φ (r + L₀) + 1)) :
    let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
    let τ := fun r ↦ lastVisitSucc j (fun k ↦ batch k ω₀) (φ (r + L₀) + 1) - 1
    Tendsto (fun r ↦ (run (φ (r + L₀)) ω₀).ω - (run (τ r) ω₀).ω) atTop (𝓝 0) ∧
    Tendsto (fun r ↦ (run (φ (r + L₀)) ω₀).z - (run (τ r) ω₀).z) atTop (𝓝 0) ∧
    Tendsto (fun r ↦ (run (φ (r + L₀)) ω₀).Λ j - (run (τ r) ω₀).Λ j) atTop (𝓝 0) := by
  let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  let s : ℕ → ℕ := fun t ↦ lastVisitSucc j (fun k ↦ batch k ω₀) (t + 1)
  let τ : ℕ → ℕ := fun r ↦ s (φ (r + L₀)) - 1
  have hs_top : Tendsto s atTop atTop := hvisit.comp (tendsto_add_atTop_nat 1)
  have hφ_shift : Tendsto (fun r ↦ φ (r + L₀)) atTop atTop :=
    hφ.tendsto_atTop.comp (tendsto_add_atTop_nat L₀)
  have hτ_top : Tendsto τ atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun K ↦ ?_
    obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp (hs_top.comp hφ_shift) (K + 1)
    exact ⟨T, fun r hr ↦ by have := hT r hr; dsimp only [τ, Function.comp_def] at *; omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ r, ‖(run (φ (r + L₀)) ω₀).ω - (run (τ r) ω₀).ω‖ ≤
        ‖(run (τ r + 1) ω₀).ω - (run (τ r) ω₀).ω‖ +
          ‖(run (φ (r + L₀)) ω₀).ω -
            (run (lastVisitSucc j (fun k ↦ batch k ω₀) (φ (r + L₀))) ω₀).ω‖ := fun r ↦ by
      by_cases hj : j ∈ batch (φ (r + L₀)) ω₀
      · have hτ_eq : τ r = φ (r + L₀) := by simp [τ, s, lastVisitSucc_succ, hj]
        rw [hτ_eq, sub_self, norm_zero]
        exact add_nonneg (norm_nonneg _) (norm_nonneg _)
      · have hs_eq : s (φ (r + L₀)) = lastVisitSucc j (fun k ↦ batch k ω₀) (φ (r + L₀)) := by
          simp [s, lastVisitSucc_succ, hj]
        have htri : ‖(run (φ (r + L₀)) ω₀).ω - (run (τ r) ω₀).ω‖ ≤
            ‖(run (φ (r + L₀)) ω₀).ω - (run (s (φ (r + L₀))) ω₀).ω‖ +
              ‖(run (s (φ (r + L₀))) ω₀).ω - (run (τ r) ω₀).ω‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h1 : ‖(run (s (φ (r + L₀))) ω₀).ω - (run (τ r) ω₀).ω‖ =
            ‖(run (τ r + 1) ω₀).ω - (run (τ r) ω₀).ω‖ := by
          dsimp only [τ]; rw [Nat.sub_add_cancel (hs_pos r)]
        rw [h1, hs_eq] at htri
        linarith
    have hlim : Tendsto (fun r ↦ ‖(run (τ r + 1) ω₀).ω - (run (τ r) ω₀).ω‖ +
        ‖(run (φ (r + L₀)) ω₀).ω -
          (run (lastVisitSucc j (fun k ↦ batch k ω₀) (φ (r + L₀))) ω₀).ω‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero, add_zero] using
        (hω_step.comp hτ_top).norm.add (hω_lv.comp hφ_shift).norm
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hlim
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ r, ‖(run (φ (r + L₀)) ω₀).z - (run (τ r) ω₀).z‖ ≤
        ‖(run (τ r + 1) ω₀).z - (run (τ r) ω₀).z‖ +
          ‖(run (φ (r + L₀)) ω₀).z -
            (run (lastVisitSucc j (fun k ↦ batch k ω₀) (φ (r + L₀))) ω₀).z‖ := fun r ↦ by
      by_cases hj : j ∈ batch (φ (r + L₀)) ω₀
      · have hτ_eq : τ r = φ (r + L₀) := by simp [τ, s, lastVisitSucc_succ, hj]
        rw [hτ_eq, sub_self, norm_zero]
        exact add_nonneg (norm_nonneg _) (norm_nonneg _)
      · have hs_eq : s (φ (r + L₀)) = lastVisitSucc j (fun k ↦ batch k ω₀) (φ (r + L₀)) := by
          simp [s, lastVisitSucc_succ, hj]
        have htri : ‖(run (φ (r + L₀)) ω₀).z - (run (τ r) ω₀).z‖ ≤
            ‖(run (φ (r + L₀)) ω₀).z - (run (s (φ (r + L₀))) ω₀).z‖ +
              ‖(run (s (φ (r + L₀))) ω₀).z - (run (τ r) ω₀).z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h1 : ‖(run (s (φ (r + L₀))) ω₀).z - (run (τ r) ω₀).z‖ =
            ‖(run (τ r + 1) ω₀).z - (run (τ r) ω₀).z‖ := by
          dsimp only [τ]; rw [Nat.sub_add_cancel (hs_pos r)]
        rw [h1, hs_eq] at htri
        linarith
    have hlim : Tendsto (fun r ↦ ‖(run (τ r + 1) ω₀).z - (run (τ r) ω₀).z‖ +
        ‖(run (φ (r + L₀)) ω₀).z -
          (run (lastVisitSucc j (fun k ↦ batch k ω₀) (φ (r + L₀))) ω₀).z‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero, add_zero] using
        (hz_step.comp hτ_top).norm.add (hz_lv.comp hφ_shift).norm
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hlim
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hΛ_step_j : Tendsto (fun k ↦ (run (k + 1) ω₀).Λ j - (run k ω₀).Λ j) atTop (𝓝 0) := by
      have h1 := ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
        j).tendsto 0).comp hΛ_step
      simpa only [Function.comp_def, PiLp.sub_apply, PiLp.zero_apply] using h1
    have hbd : ∀ r, ‖(run (φ (r + L₀)) ω₀).Λ j - (run (τ r) ω₀).Λ j‖ ≤
        ‖(run (τ r + 1) ω₀).Λ j - (run (τ r) ω₀).Λ j‖ := fun r ↦ by
      by_cases hj : j ∈ batch (φ (r + L₀)) ω₀
      · have hτ_eq : τ r = φ (r + L₀) := by simp [τ, s, lastVisitSucc_succ, hj]
        rw [hτ_eq, sub_self, norm_zero]
        exact norm_nonneg _
      · have hs_eq : s (φ (r + L₀)) = lastVisitSucc j (fun k ↦ batch k ω₀) (φ (r + L₀)) := by
          simp [s, lastVisitSucc_succ, hj]
        have hΛ_eq := admmRun_lambda_eq_at_lastVisitSucc m n N true c₀ metric S d lam α β₁ β₂
          δω δz gOmega gZ batch pt₀ ω₀ j (φ (r + L₀))
        have hsub : τ r + 1 = s (φ (r + L₀)) := by
          dsimp only [τ]; exact Nat.sub_add_cancel (hs_pos r)
        rw [hΛ_eq, ← hs_eq, ← hsub]
    have hlim : Tendsto (fun r ↦ ‖(run (τ r + 1) ω₀).Λ j - (run (τ r) ω₀).Λ j‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using (hΛ_step_j.comp hτ_top).norm
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hlim

private lemma cont_dft_probeMaskMul (m n : ℕ) [NeZero m]
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) ↦
      dftEquiv m (probeMaskMul S p.1 p.2)) := by
  have hpm : Continuous
      (fun p : EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) ↦
        probeMaskMul S p.1 p.2) := by
    have hfn : (fun p : EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) ↦
        probeMaskMul S p.1 p.2) =
        fun p ↦ WithLp.toLp 2 (fun k ↦ p.1 k * maskMul S p.2 k) := by ext p k; rfl
    rw [hfn]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
      ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).comp
          ((maskMul S).continuous.comp continuous_snd)))
  exact (dftEquiv m).continuous.comp hpm

private lemma kkt4_of_subseq {n : ℕ} [NeZero n]
    {lam α β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ₂ : 0 < β₂)
    {v1Seq : ℕ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {zSeq : ℕ → EuclideanSpace ℂ (Fin (n * n))}
    {ySeq : ℕ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {vStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {zStar : EuclideanSpace ℂ (Fin (n * n))}
    {yStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    (hv1_eq : ∀ l, v1Seq l = vUpdate lam α β₂ (zSeq l) (ySeq l))
    (hv1_lim : Tendsto v1Seq atTop (𝓝 vStar))
    (hz_lim : Tendsto zSeq atTop (𝓝 zStar))
    (hy_lim : Tendsto ySeq atTop (𝓝 yStar))
    (hkkt2 : vStar = grad2D n zStar) :
    -(lam⁻¹ • yStar) ∈
      VariationalAnalysis.innerLimitingSubdiff
        (fun v ↦ ((aitvReg α v : ℝ) : EReal)) vStar := by
  let gSeq : ℕ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) := fun l ↦
    -(lam⁻¹ • (ySeq l + β₂ • (v1Seq l - grad2D n (zSeq l))))
  have hmem : ∀ l, gSeq l ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun v ↦ ((aitvReg α v : ℝ) : EReal)) (v1Seq l) := fun l ↦ by
    dsimp only [gSeq]
    rw [hv1_eq l]
    exact neg_smul_sub_mem_innerLimitingSubdiff_vUpdate hlam hα0 hα1 hβ₂ (zSeq l) (ySeq l)
  have hg_lim : Tendsto gSeq atTop (𝓝 (-(lam⁻¹ • yStar))) := by
    have hgrad_lim : Tendsto (fun l ↦ grad2D n (zSeq l)) atTop (𝓝 (grad2D n zStar)) :=
      ((grad2D n).continuous.tendsto zStar).comp hz_lim
    have hres_lim : Tendsto (fun l ↦ v1Seq l - grad2D n (zSeq l)) atTop (𝓝 0) := by
      simpa only [hkkt2, sub_self] using hv1_lim.sub hgrad_lim
    have hsum_lim := (hy_lim.add (hres_lim.const_smul β₂)).const_smul lam⁻¹ |>.neg
    simpa only [smul_zero, add_zero] using hsum_lim
  exact mem_innerLimitingSubdiff_aitvReg_of_tendsto α hmem hv1_lim hg_lim

private lemma u_kkt_of_seq {m : ℕ} (metric : FidelityMetric) (d : Fin (m * m) → ℝ)
    (uSeq ΛSeq : ℕ → EuclideanSpace ℂ (Fin (m * m)))
    (uStar ΛStar : EuclideanSpace ℂ (Fin (m * m)))
    (hmem_agm : metric = .agm → ∀ r, ∃ s : EuclideanSpace ℂ (Fin (m * m)),
      (∀ k, s k ∈ signSet (uSeq r k)) ∧
        ∀ k, s k * ((‖uSeq r k‖ - Real.sqrt (d k) : ℝ) : ℂ) + ΛSeq r k = 0)
    (hmem_ipm : metric = .ipm → ∀ r, (∀ k, 0 < d k → uSeq r k ≠ 0) ∧
      ∃ s : EuclideanSpace ℂ (Fin (m * m)),
        (∀ k, s k ∈ signSet (uSeq r k)) ∧
          ∀ k, s k * ((if d k = 0 then ‖uSeq r k‖
              else ‖uSeq r k‖ - d k / ‖uSeq r k‖ : ℝ) : ℂ) + ΛSeq r k = 0)
    (hu : Tendsto uSeq atTop (𝓝 uStar))
    (hΛ : Tendsto ΛSeq atTop (𝓝 ΛStar))
    (hpos : metric = .ipm → ∀ k, 0 < d k → uStar k ≠ 0) :
    (metric = .agm → ∃ s : EuclideanSpace ℂ (Fin (m * m)),
        (∀ k, s k ∈ signSet (uStar k)) ∧
          ∀ k, s k * ((‖uStar k‖ - Real.sqrt (d k) : ℝ) : ℂ) + ΛStar k = 0) ∧
    (metric = .ipm → (∀ k, 0 < d k → uStar k ≠ 0) ∧
        ∃ s : EuclideanSpace ℂ (Fin (m * m)),
          (∀ k, s k ∈ signSet (uStar k)) ∧
            ∀ k, s k * ((if d k = 0 then ‖uStar k‖
                else ‖uStar k‖ - d k / ‖uStar k‖ : ℝ) : ℂ) + ΛStar k = 0) := by
  cases metric with
  | agm =>
    refine ⟨fun _ ↦ u_kkt_of_tendsto .agm d (hmem_agm rfl) hu hΛ (fun h ↦ by contradiction),
      fun h ↦ by contradiction⟩
  | ipm =>
    refine ⟨fun h ↦ by contradiction, fun _ ↦ u_kkt_of_tendsto .ipm d (hmem_ipm rfl) hu hΛ hpos⟩

private lemma kkt3_j_of_subseq {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    (lam α : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ : ℝ)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N) (ω₀ : Ω₀)
    (φ : ℕ → ℕ) (ptStar : ADMMPoint m n N) (hφ : StrictMono φ)
    (hu1_lim : Tendsto (fun l ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l + 1) ω₀).u)
      atTop (𝓝 ptStar.u))
    (hω_lim : Tendsto (fun l ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀).ω)
      atTop (𝓝 ptStar.ω))
    (hz_lim : Tendsto (fun l ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀).z)
      atTop (𝓝 ptStar.z))
    (hΛ_lim : Tendsto (fun l ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀).Λ)
      atTop (𝓝 ptStar.Λ))
    (hω_step : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).ω -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω)
      atTop (𝓝 0))
    (hz_step : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).z -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z)
      atTop (𝓝 0))
    (hΛ_step : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ)
      atTop (𝓝 0))
    (j : Fin N)
    (hvisit : Tendsto (lastVisitSucc j (fun k ↦ batch k ω₀)) atTop atTop)
    (hω_lv : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω) atTop (𝓝 0))
    (hz_lv : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z) atTop (𝓝 0))
    (hkkt1_j : ptStar.u j = dftEquiv m (probeMaskMul (S j) ptStar.ω ptStar.z)) :
    (metric = .agm → ∃ s : EuclideanSpace ℂ (Fin (m * m)),
        (∀ k, s k ∈ signSet (ptStar.u j k)) ∧
          ∀ k, s k * ((‖ptStar.u j k‖ - Real.sqrt (d j k) : ℝ) : ℂ) + ptStar.Λ j k = 0) ∧
    (metric = .ipm → (∀ k, 0 < d j k → ptStar.u j k ≠ 0) ∧
        ∃ s : EuclideanSpace ℂ (Fin (m * m)),
          (∀ k, s k ∈ signSet (ptStar.u j k)) ∧
            ∀ k, s k * ((if d j k = 0 then ‖ptStar.u j k‖
                else ‖ptStar.u j k‖ - d j k / ‖ptStar.u j k‖ : ℝ) : ℂ) +
              ptStar.Λ j k = 0) := by
  let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  let s : ℕ → ℕ := fun l ↦ lastVisitSucc j (fun k ↦ batch k ω₀) (φ l + 1)
  have hs_top : Tendsto s atTop atTop :=
    hvisit.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hs_top.eventually (eventually_gt_atTop 0))
  have hs_pos : ∀ r, 0 < s (r + L₀) := fun r ↦ hL₀ (r + L₀) (Nat.le_add_left L₀ r)
  let τ : ℕ → ℕ := fun r ↦ s (r + L₀) - 1
  have hτ_succ : ∀ r, τ r + 1 = s (r + L₀) := fun r ↦ Nat.sub_add_cancel (hs_pos r)
  have hj_mem : ∀ r, j ∈ batch (τ r) ω₀ := fun r ↦ mem_pred_of_lastVisitSucc_pos (hs_pos r)
  let uSeq : ℕ → EuclideanSpace ℂ (Fin (m * m)) := fun r ↦ (run (φ (r + L₀) + 1) ω₀).u j
  let wSeq : ℕ → EuclideanSpace ℂ (Fin (m * m)) :=
    fun r ↦ dftEquiv m (probeMaskMul (S j) (run (τ r) ω₀).ω (run (τ r) ω₀).z)
  let ΛSeq : ℕ → EuclideanSpace ℂ (Fin (m * m)) := fun r ↦ (run (τ r) ω₀).Λ j
  let Λtilde : ℕ → EuclideanSpace ℂ (Fin (m * m)) :=
    fun r ↦ ΛSeq r + β₁ • (uSeq r - wSeq r)
  have hu_eq : ∀ r, uSeq r = uUpdateVec c₀ metric β₁ (d j) (wSeq r - β₁⁻¹ • ΛSeq r) := fun r ↦ by
    have h1 := admmRun_u_eq_at_lastVisitSucc m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ ω₀ j (φ (r + L₀) + 1)
    change uSeq r = (run (s (r + L₀)) ω₀).u j at h1
    rw [h1, ← hτ_succ r]
    dsimp only [run]
    rw [admmRun_succ, admmStep_u_apply]
    simp only [hj_mem r, ↓reduceIte]
    rfl
  have hmem_agm : metric = .agm → ∀ r, ∃ sc : EuclideanSpace ℂ (Fin (m * m)),
      (∀ k, sc k ∈ signSet (uSeq r k)) ∧
        ∀ k, sc k * ((‖uSeq r k‖ - Real.sqrt (d j k) : ℝ) : ℂ) + Λtilde r k = 0 :=
    fun hm r ↦ by
      dsimp only [Λtilde]
      rw [hu_eq r, hm]
      exact uUpdateVec_kkt_eq hc₀ .agm hβ₁ (hd j) (wSeq r) (ΛSeq r)
  have hmem_ipm : metric = .ipm → ∀ r, (∀ k, 0 < d j k → uSeq r k ≠ 0) ∧
      ∃ sc : EuclideanSpace ℂ (Fin (m * m)),
        (∀ k, sc k ∈ signSet (uSeq r k)) ∧
          ∀ k, sc k * ((if d j k = 0 then ‖uSeq r k‖
              else ‖uSeq r k‖ - d j k / ‖uSeq r k‖ : ℝ) : ℂ) + Λtilde r k = 0 :=
    fun hm r ↦ by
      dsimp only [Λtilde]
      rw [hu_eq r, hm]
      exact uUpdateVec_kkt_eq hc₀ .ipm hβ₁ (hd j) (wSeq r) (ΛSeq r)
  have huSeq_lim : Tendsto uSeq atTop (𝓝 (ptStar.u j)) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
      j).tendsto ptStar.u).comp hu1_lim).comp (tendsto_add_atTop_nat L₀)
  obtain ⟨hω_diff, hz_diff, hΛ_diff⟩ :=
    tendsto_lastVisit_primal_and_lambda m n N c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ ω₀ j φ L₀ hφ hvisit hω_step hz_step hΛ_step hω_lv hz_lv hs_pos
  have hωτ_lim : Tendsto (fun r ↦ (run (τ r) ω₀).ω) atTop (𝓝 ptStar.ω) := by
    have h1 := (hω_lim.comp (tendsto_add_atTop_nat L₀)).sub hω_diff
    change Tendsto (fun r ↦ (run (φ (r + L₀)) ω₀).ω -
      ((run (φ (r + L₀)) ω₀).ω - (run (τ r) ω₀).ω)) atTop (𝓝 (ptStar.ω - 0)) at h1
    simpa only [sub_sub_cancel, sub_zero] using h1
  have hzτ_lim : Tendsto (fun r ↦ (run (τ r) ω₀).z) atTop (𝓝 ptStar.z) := by
    have h1 := (hz_lim.comp (tendsto_add_atTop_nat L₀)).sub hz_diff
    change Tendsto (fun r ↦ (run (φ (r + L₀)) ω₀).z -
      ((run (φ (r + L₀)) ω₀).z - (run (τ r) ω₀).z)) atTop (𝓝 (ptStar.z - 0)) at h1
    simpa only [sub_sub_cancel, sub_zero] using h1
  have hwSeq_lim : Tendsto wSeq atTop (𝓝 (ptStar.u j)) := by
    rw [hkkt1_j]
    have hcomp : Tendsto (fun r ↦ ((run (τ r) ω₀).ω, (run (τ r) ω₀).z)) atTop
        (𝓝 (ptStar.ω, ptStar.z)) := hωτ_lim.prodMk_nhds hzτ_lim
    have hcont := (cont_dft_probeMaskMul m n (S j)).tendsto (ptStar.ω, ptStar.z)
    have hres := hcont.comp hcomp
    change Tendsto wSeq atTop (𝓝 (dftEquiv m (probeMaskMul (S j) ptStar.ω ptStar.z))) at hres
    exact hres
  have hΛτ_lim : Tendsto ΛSeq atTop (𝓝 (ptStar.Λ j)) := by
    have hΛj := (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
      j).tendsto ptStar.Λ).comp hΛ_lim).comp (tendsto_add_atTop_nat L₀)
    have h1 := hΛj.sub hΛ_diff
    change Tendsto (fun r ↦ (run (φ (r + L₀)) ω₀).Λ j -
      ((run (φ (r + L₀)) ω₀).Λ j - (run (τ r) ω₀).Λ j)) atTop (𝓝 (ptStar.Λ j - 0)) at h1
    simpa only [sub_sub_cancel, sub_zero] using h1
  have hΛtilde_lim : Tendsto Λtilde atTop (𝓝 (ptStar.Λ j)) := by
    have h1 := hΛτ_lim.add ((huSeq_lim.sub hwSeq_lim).const_smul β₁)
    simpa only [sub_self, smul_zero, add_zero] using h1
  have hne0 : metric = .ipm → ∀ k, 0 < d j k → ptStar.u j k ≠ 0 := fun hm k hk ↦ by
    refine ipm_ne_zero_of_tendsto_of_bound hβ₁ (fun r k' hk' ↦ ?_) huSeq_lim k hk
    rw [hu_eq r, uUpdateVec_apply, norm_uUpdateScalar_eq hc₀ metric hβ₁ (hd j k')]
    rw [hm]
    exact uUpdateRadius_ipm_ge_sqrt_div hβ₁ (hd j k') (norm_nonneg _)
  exact u_kkt_of_seq metric (d j) uSeq Λtilde (ptStar.u j) (ptStar.Λ j)
    hmem_agm hmem_ipm huSeq_lim hΛtilde_lim hne0

private lemma kkt5_of_subseq {m n N : ℕ} [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ) (ptStar : ADMMPoint m n N)
    {u1Seq : ℕ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {ωSeq : ℕ → EuclideanSpace ℂ (Fin (m * m))}
    {zSeq : ℕ → EuclideanSpace ℂ (Fin (n * n))}
    {ΛSeq : ℕ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    (hu1_lim : Tendsto u1Seq atTop (𝓝 ptStar.u))
    (hω_lim : Tendsto ωSeq atTop (𝓝 ptStar.ω))
    (hz_lim : Tendsto zSeq atTop (𝓝 ptStar.z))
    (hΛ_lim : Tendsto ΛSeq atTop (𝓝 ptStar.Λ))
    (hgrad_ω : Tendsto (fun l ↦
      gradOmegaAugLagrangian m n N S β₁ (u1Seq l) (ωSeq l) (zSeq l) (ΛSeq l))
      atTop (𝓝 0)) :
    gradOmegaAugLagrangian m n N S β₁ ptStar.u ptStar.ω ptStar.z ptStar.Λ = 0 := by
  let ptSeq : ℕ → ADMMPoint m n N := fun l ↦
    ADMMPoint.mk (u1Seq l) (ωSeq l) ptStar.v (zSeq l) (ΛSeq l) ptStar.y
  have hpt_lim : Tendsto ptSeq atTop (𝓝 ptStar) := by
    have hprod : Tendsto (fun l ↦
        (u1Seq l, ωSeq l, ptStar.v, zSeq l, ΛSeq l, ptStar.y))
        atTop (𝓝 (admmPointHomeomorphProd m n N ptStar)) :=
      hu1_lim.prodMk_nhds (hω_lim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        (hz_lim.prodMk_nhds (hΛ_lim.prodMk_nhds tendsto_const_nhds))))
    have hsymm := ((admmPointHomeomorphProd m n N).symm.continuous.tendsto
      (admmPointHomeomorphProd m n N ptStar)).comp hprod
    rw [Homeomorph.symm_apply_apply] at hsymm
    change Tendsto ptSeq atTop (𝓝 ptStar) at hsymm
    exact hsymm
  have hg_lim : Tendsto (fun l ↦ gradOmegaAugLagrangian m n N S β₁ (ptSeq l).u
      (ptSeq l).ω (ptSeq l).z (ptSeq l).Λ) atTop
      (𝓝 (gradOmegaAugLagrangian m n N S β₁ ptStar.u ptStar.ω ptStar.z ptStar.Λ)) :=
    ((continuous_gradOmegaAugLagrangian_admmPoint m n N S β₁).tendsto ptStar).comp hpt_lim
  exact tendsto_nhds_unique hg_lim hgrad_ω

private lemma kkt6_of_subseq {m n N : ℕ} [NeZero m] [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ β₂ : ℝ) (ptStar : ADMMPoint m n N)
    {u1Seq : ℕ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {ω1Seq : ℕ → EuclideanSpace ℂ (Fin (m * m))}
    {v1Seq : ℕ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {zSeq : ℕ → EuclideanSpace ℂ (Fin (n * n))}
    {ΛSeq : ℕ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {ySeq : ℕ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    (hu1_lim : Tendsto u1Seq atTop (𝓝 ptStar.u))
    (hω1_lim : Tendsto ω1Seq atTop (𝓝 ptStar.ω))
    (hv1_lim : Tendsto v1Seq atTop (𝓝 ptStar.v))
    (hz_lim : Tendsto zSeq atTop (𝓝 ptStar.z))
    (hΛ_lim : Tendsto ΛSeq atTop (𝓝 ptStar.Λ))
    (hy_lim : Tendsto ySeq atTop (𝓝 ptStar.y))
    (hgrad_z : Tendsto (fun l ↦
      gradZAugLagrangian m n N S β₁ β₂ (u1Seq l) (ω1Seq l) (v1Seq l)
        (zSeq l) (ΛSeq l) (ySeq l)) atTop (𝓝 0)) :
    gradZAugLagrangian m n N S β₁ β₂ ptStar.u ptStar.ω ptStar.v ptStar.z ptStar.Λ ptStar.y = 0 := by
  let ptSeq : ℕ → ADMMPoint m n N := fun l ↦
    ADMMPoint.mk (u1Seq l) (ω1Seq l) (v1Seq l) (zSeq l) (ΛSeq l) (ySeq l)
  have hpt_lim : Tendsto ptSeq atTop (𝓝 ptStar) := by
    have hprod : Tendsto (fun l ↦
        (u1Seq l, ω1Seq l, v1Seq l, zSeq l, ΛSeq l, ySeq l))
        atTop (𝓝 (admmPointHomeomorphProd m n N ptStar)) :=
      hu1_lim.prodMk_nhds (hω1_lim.prodMk_nhds (hv1_lim.prodMk_nhds
        (hz_lim.prodMk_nhds (hΛ_lim.prodMk_nhds hy_lim))))
    have hsymm := ((admmPointHomeomorphProd m n N).symm.continuous.tendsto
      (admmPointHomeomorphProd m n N ptStar)).comp hprod
    rw [Homeomorph.symm_apply_apply] at hsymm
    change Tendsto ptSeq atTop (𝓝 ptStar) at hsymm
    exact hsymm
  have hg_lim : Tendsto (fun l ↦ gradZAugLagrangian m n N S β₁ β₂ (ptSeq l).u
      (ptSeq l).ω (ptSeq l).v (ptSeq l).z (ptSeq l).Λ (ptSeq l).y) atTop
      (𝓝 (gradZAugLagrangian m n N S β₁ β₂
        ptStar.u ptStar.ω ptStar.v ptStar.z ptStar.Λ ptStar.y)) :=
    ((continuous_gradZAugLagrangian_admmPoint m n N S β₁ β₂).tendsto ptStar).comp hpt_lim
  exact tendsto_nhds_unique hg_lim hgrad_z

private lemma isKKTPoint_of_components {m n N : ℕ} [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (ptStar : ADMMPoint m n N)
    (hkkt1 : ∀ j : Fin N, ptStar.u j = dftEquiv m (probeMaskMul (S j) ptStar.ω ptStar.z))
    (hkkt2 : ptStar.v = grad2D n ptStar.z)
    (hkkt3_agm : metric = .agm → ∀ j : Fin N, ∃ s : EuclideanSpace ℂ (Fin (m * m)),
        (∀ k, s k ∈ signSet (ptStar.u j k)) ∧
          ∀ k, s k * ((‖ptStar.u j k‖ - Real.sqrt (d j k) : ℝ) : ℂ) + ptStar.Λ j k = 0)
    (hkkt3_ipm : metric = .ipm → ∀ j : Fin N, (∀ k, 0 < d j k → ptStar.u j k ≠ 0) ∧
        ∃ s : EuclideanSpace ℂ (Fin (m * m)),
          (∀ k, s k ∈ signSet (ptStar.u j k)) ∧
            ∀ k, s k * ((if d j k = 0 then ‖ptStar.u j k‖
                else ‖ptStar.u j k‖ - d j k / ‖ptStar.u j k‖ : ℝ) : ℂ) +
              ptStar.Λ j k = 0)
    (hkkt4 : -(lam⁻¹ • ptStar.y) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun v ↦ ((aitvReg α v : ℝ) : EReal)) ptStar.v)
    (hkkt5 : gradOmegaAugLagrangian m n N S β₁ ptStar.u ptStar.ω ptStar.z ptStar.Λ = 0)
    (hkkt6 : gradZAugLagrangian m n N S β₁ β₂
        ptStar.u ptStar.ω ptStar.v ptStar.z ptStar.Λ ptStar.y = 0) :
    IsKKTPoint m n N metric S d lam α β₁ β₂
      ptStar.u ptStar.ω ptStar.v ptStar.z ptStar.Λ ptStar.y := by
  rw [isKKTPoint_def]
  cases metric with
  | agm => exact ⟨hkkt1, hkkt2, hkkt3_agm rfl, hkkt4, hkkt5, hkkt6⟩
  | ipm => exact ⟨hkkt1, hkkt2, hkkt3_ipm rfl, hkkt4, hkkt5, hkkt6⟩

private lemma isKKTPoint_of_subseq {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N) (ω₀ : Ω₀)
    (φ : ℕ → ℕ) (ptStar : ADMMPoint m n N) (hφ : StrictMono φ)
    (hlim : Tendsto (fun l ↦
      admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀)
      atTop (𝓝 ptStar))
    (hω_step : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).ω -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω)
      atTop (𝓝 0))
    (hz_step : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).z -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z)
      atTop (𝓝 0))
    (hvisit : ∀ j : Fin N, Tendsto (lastVisitSucc j (fun k ↦ batch k ω₀)) atTop atTop)
    (hω_lv : ∀ j : Fin N, Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω) atTop (𝓝 0))
    (hz_lv : ∀ j : Fin N, Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z) atTop (𝓝 0))
    (hΛ_step : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ)
      atTop (𝓝 0))
    (hvg : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).v -
      grad2D n (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z)
      atTop (𝓝 0))
    (hv_step : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).v -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).v)
      atTop (𝓝 0))
    (hu_dft : ∀ j : Fin N, Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).u j -
      dftEquiv m (probeMaskMul (S j)
        (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω
        (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z))
      atTop (𝓝 0))
    (hu_step : Tendsto (fun t ↦
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).u -
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).u)
      atTop (𝓝 0))
    (hgrad_ω : Tendsto (fun l ↦
      let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀
      let pt1 :=
        admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l + 1) ω₀
      gradOmegaAugLagrangian m n N S β₁ pt1.u pt.ω pt.z pt.Λ) atTop (𝓝 0))
    (hgrad_z : Tendsto (fun l ↦
      let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀
      let pt1 :=
        admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l + 1) ω₀
      gradZAugLagrangian m n N S β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y) atTop (𝓝 0)) :
    IsKKTPoint m n N metric S d lam α β₁ β₂
      ptStar.u ptStar.ω ptStar.v ptStar.z ptStar.Λ ptStar.y := by
  have hφ_top : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hu_lim : Tendsto (fun l ↦ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ (φ l) ω₀).u) atTop (𝓝 ptStar.u) :=
    (continuous_admmPoint_u.tendsto ptStar).comp hlim
  have hω_lim : Tendsto (fun l ↦ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ (φ l) ω₀).ω) atTop (𝓝 ptStar.ω) :=
    (continuous_admmPoint_ω.tendsto ptStar).comp hlim
  have hv_lim : Tendsto (fun l ↦ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ (φ l) ω₀).v) atTop (𝓝 ptStar.v) :=
    (continuous_admmPoint_v.tendsto ptStar).comp hlim
  have hz_lim : Tendsto (fun l ↦ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ (φ l) ω₀).z) atTop (𝓝 ptStar.z) :=
    (continuous_admmPoint_z.tendsto ptStar).comp hlim
  have hΛ_lim : Tendsto (fun l ↦ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ (φ l) ω₀).Λ) atTop (𝓝 ptStar.Λ) :=
    (continuous_admmPoint_Λ.tendsto ptStar).comp hlim
  have hy_lim : Tendsto (fun l ↦ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ (φ l) ω₀).y) atTop (𝓝 ptStar.y) :=
    (continuous_admmPoint_y.tendsto ptStar).comp hlim
  have hu1_lim : Tendsto (fun l ↦ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ (φ l + 1) ω₀).u) atTop (𝓝 ptStar.u) :=
    tendsto_comp_succ_of_sub (fun t ↦ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ t ω₀).u) hφ_top hu_lim hu_step
  have hω1_lim : Tendsto (fun l ↦ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ (φ l + 1) ω₀).ω) atTop (𝓝 ptStar.ω) :=
    tendsto_comp_succ_of_sub (fun t ↦ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ t ω₀).ω) hφ_top hω_lim hω_step
  have hv1_lim : Tendsto (fun l ↦ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ (φ l + 1) ω₀).v) atTop (𝓝 ptStar.v) :=
    tendsto_comp_succ_of_sub (fun t ↦ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ t ω₀).v) hφ_top hv_lim hv_step
  have hkkt1 : ∀ j : Fin N, ptStar.u j = dftEquiv m (probeMaskMul (S j) ptStar.ω ptStar.z) :=
    fun j ↦ by
      have h1 : Tendsto (fun l ↦ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
          gOmega gZ batch pt₀ (φ l) ω₀).u j) atTop (𝓝 (ptStar.u j)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
          j).tendsto ptStar.u).comp hu_lim
      have hcomp : Tendsto (fun l ↦
          ((admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀).ω,
           (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀).z))
          atTop (𝓝 (ptStar.ω, ptStar.z)) := hω_lim.prodMk_nhds hz_lim
      have h2 := ((cont_dft_probeMaskMul m n (S j)).tendsto (ptStar.ω, ptStar.z)).comp hcomp
      change Tendsto (fun l ↦ dftEquiv m (probeMaskMul (S j)
          (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀).ω
          (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀).z))
          atTop (𝓝 (dftEquiv m (probeMaskMul (S j) ptStar.ω ptStar.z))) at h2
      have hdiff0 := (hu_dft j).comp hφ_top
      exact sub_eq_zero.mp (tendsto_nhds_unique (h1.sub h2) hdiff0)
  have hkkt2 : ptStar.v = grad2D n ptStar.z := by
    have h2 : Tendsto (fun l ↦ grad2D n (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
        gOmega gZ batch pt₀ (φ l) ω₀).z) atTop (𝓝 (grad2D n ptStar.z)) :=
      ((grad2D n).continuous.tendsto ptStar.z).comp hz_lim
    exact sub_eq_zero.mp (tendsto_nhds_unique (hv_lim.sub h2) (hvg.comp hφ_top))
  have hv1_eq : ∀ l, (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ (φ l + 1) ω₀).v =
      vUpdate lam α β₂ (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
        gOmega gZ batch pt₀ (φ l) ω₀).z
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz
        gOmega gZ batch pt₀ (φ l) ω₀).y := fun l ↦ by
    rw [admmRun_succ, admmStep_v]
  have hkkt4 := kkt4_of_subseq hlam hα0 hα1 hβ₂ hv1_eq hv1_lim hz_lim hy_lim hkkt2
  have hgrad_ω' : Tendsto (fun l ↦ gradOmegaAugLagrangian m n N S β₁
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l + 1) ω₀).u
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀).ω
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀).z
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀).Λ)
      atTop (𝓝 0) := hgrad_ω
  have hkkt5 := kkt5_of_subseq S β₁ ptStar hu1_lim hω_lim hz_lim hΛ_lim hgrad_ω'
  have hgrad_z' : Tendsto (fun l ↦ gradZAugLagrangian m n N S β₁ β₂
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l + 1) ω₀).u
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l + 1) ω₀).ω
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l + 1) ω₀).v
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀).z
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀).Λ
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀).y)
      atTop (𝓝 0) := hgrad_z
  have hkkt6 := kkt6_of_subseq S β₁ β₂ ptStar hu1_lim hω1_lim hv1_lim hz_lim hΛ_lim hy_lim hgrad_z'
  have hkkt3 : ∀ j : Fin N, _ := fun j ↦
    kkt3_j_of_subseq m n N hc₀ metric S hd lam α hβ₁ β₂ δω δz gOmega gZ batch pt₀ ω₀ φ
      ptStar hφ hu1_lim hω_lim hz_lim hΛ_lim hω_step hz_step hΛ_step j (hvisit j)
      (hω_lv j) (hz_lv j) (hkkt1 j)
  exact isKKTPoint_of_components metric S d lam α β₁ β₂ ptStar hkkt1 hkkt2
    (fun hm j ↦ (hkkt3 j).1 hm) (fun hm j ↦ (hkkt3 j).2 hm) hkkt4 hkkt5 hkkt6

/-- Almost-sure subsequential KKT convergence (`Theorem \ref{thm:kkt}`, `main.tex:577–579`):
under the standing hypotheses of `finite_length_liminf` together with i.i.d. uniform mini-batch
sampling of size `0 < b ≤ N`, almost every sample trajectory `(Z^t, Ω^t)` of `admmRun` admits a
convergent subsequence `(Z^{φ k}, Ω^{φ k}) → ptStar` whose limit `ptStar` satisfies
`IsKKTPoint`. -/
theorem kkt_subsequential_convergence {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    (m n N b : ℕ) [NeZero m] [NeZero n] [NeZero N] (hb0 : 0 < b) (hbN : b ≤ N)
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (h_iid : IsIIDSample batch (uniformBatchMeasure N b) μ)
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ}
    (hassume : StochasticGradAssumption μ m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch h_iid.measurable pt₀ A₁ A₂ A₃)
    {C R_dual : ℝ} (hC : 0 < C) (hRd : 0 ≤ R_dual)
    (hbdd_primal : ∀ t ω₀,
      ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω‖ ≤ C ∧
        ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤ C)
    (hsum_dual : ∀ ω₀,
      Summable (fun t ↦
        ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2) ∧
      (∑' t,
        (‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2))
        ≤ R_dual)
    (hδω_nn : ∀ t, 0 ≤ δω t) (hδω_lt : ∀ t, δω t < 2 / (β₁ * (N : ℝ) * C ^ 2))
    (hδω_nsum : ¬ Summable δω) (hδω_sq : Summable (fun t ↦ δω t ^ 2))
    (hδz_nn : ∀ t, 0 ≤ δz t)
    (hδz_lt : ∀ t, δz t < 2 / (β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖))
    (hδz_nsum : ¬ Summable δz) (hδz_sq : Summable (fun t ↦ δz t ^ 2)) :
    ∀ᵐ ω₀ ∂μ, ∃ (φ : ℕ → ℕ) (ptStar : ADMMPoint m n N),
      StrictMono φ ∧
      Tendsto (fun k ↦
        admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ k) ω₀)
        atTop (𝓝 ptStar) ∧
      IsKKTPoint m n N metric S d lam α β₁ β₂
        ptStar.u ptStar.ω ptStar.v ptStar.z ptStar.Λ ptStar.y := by
  have : IsProbabilityMeasure μ := h_iid.isProbabilityMeasure_left
  obtain ⟨M, _, _, _, _, _, _, _, hpt_bdd, _, _, _⟩ :=
    bounded_iterates_and_variance m n N true hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
      δω δz gOmega gZ batch h_iid.measurable pt₀ hinit_ipm hassume hC.le hRd hbdd_primal hsum_dual
  have hgrad_sq := ae_summable_step_mul_grad_sq m n N hc₀ metric S hS hd hlam hα0 hα1 hβ₁ hβ₂
    δω δz gOmega gZ batch h_iid.measurable pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
    hδω_nn hδω_lt hδω_sq hδz_nn hδz_lt hδz_sq
  have hprimal := ae_tendsto_primal_and_lastVisit m n N b hb0 hbN hc₀ metric S hS hd hlam hα0 hβ₁
    hβ₂ δω δz gOmega gZ batch h_iid pt₀ hinit_ipm hassume hC.le hRd hbdd_primal hsum_dual
    hδω_sq hδz_sq
  have hres := ae_tendsto_u_v_dual_residues m n N b hb0 hbN hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
    δω δz gOmega gZ batch h_iid pt₀ hinit_ipm hassume hC.le hRd hbdd_primal hsum_dual
    hδω_sq hδz_sq
  have hmart := ae_exists_tendsto_sum_martingale m n N hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
    δω δz gOmega gZ batch h_iid.measurable pt₀ hinit_ipm hassume hC.le hRd hbdd_primal hsum_dual
    hδω_sq hδz_sq
  have hprimal_grad := ae_tendsto_gradOmega_sub_primal m n N b hb0 hbN hc₀ metric S hS hd hlam
    hα0 hβ₁ hβ₂ δω δz gOmega gZ batch h_iid pt₀ hinit_ipm hassume hC.le hRd hbdd_primal hsum_dual
    hδω_sq hδz_sq
  have huc := uniformContinuousOn_gradOmegaOfPrimal_closedBall m n N metric S hd hβ₁ C
  let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  let K : Set (ADMMProdType m n N) :=
    Metric.closedBall 0 M ×ˢ Metric.closedBall 0 M ×ˢ Metric.closedBall 0 M ×ˢ
      Metric.closedBall 0 M ×ˢ Metric.closedBall 0 M ×ˢ Metric.closedBall 0 M
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall _ M).prod ((isCompact_closedBall _ M).prod
      ((isCompact_closedBall _ M).prod ((isCompact_closedBall _ M).prod
        ((isCompact_closedBall _ M).prod (isCompact_closedBall _ M)))))
  filter_upwards [hgrad_sq, hprimal, hres, hmart, hprimal_grad] with
    ω₀ ⟨hω_sq, hz_sq⟩ ⟨hω_step, hz_step, hvisit, hω_lv, hz_lv⟩
    ⟨hΛ_step, _, hvg, hv_step, hu_dft, hu_step⟩ ⟨hMω, hMz⟩ hdiff
  have hω_eq : ∀ t, (run (t + 1) ω₀).ω - (run t ω₀).ω =
      -(δω t • gOmega t (batch t ω₀) (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).v
        (run t ω₀).z (run t ω₀).Λ (run t ω₀).y) := fun t ↦ by
    dsimp only [run]; rw [admmRun_succ, admmStep_ω]; simp only [↓reduceIte]; abel
  have hz_eq : ∀ t, (run (t + 1) ω₀).z - (run t ω₀).z =
      -(δz t • gZ t (batch t ω₀) (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
        (run t ω₀).z (run t ω₀).Λ (run t ω₀).y) := fun t ↦ by
    dsimp only [run]; rw [admmRun_succ, admmStep_z]; dsimp only; abel
  obtain ⟨ψ, hψ, hXω_ψ, hXz_ψ⟩ := exists_simultaneous_grad_subseq
    (fun t ↦ (hbdd_primal t ω₀).1) (fun t ↦ (hbdd_primal t ω₀).2)
    huc hdiff hω_eq hz_eq hω_step hz_step hδω_nn hδω_nsum hω_sq
    hδz_nn hδz_nsum hz_sq hMω hMz
  have hmem_K : ∀ k, admmPointHomeomorphProd m n N (run (ψ k) ω₀) ∈ K := fun k ↦ by
    obtain ⟨hu, hω, hv, hz, hΛ, hy⟩ := hpt_bdd (ψ k) ω₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (run (ψ k) ω₀).u ∈ Metric.closedBall 0 M
      rw [Metric.mem_closedBall, dist_zero_right]; exact hu
    · change (run (ψ k) ω₀).ω ∈ Metric.closedBall 0 M
      rw [Metric.mem_closedBall, dist_zero_right]; exact hω
    · change (run (ψ k) ω₀).v ∈ Metric.closedBall 0 M
      rw [Metric.mem_closedBall, dist_zero_right]; exact hv
    · change (run (ψ k) ω₀).z ∈ Metric.closedBall 0 M
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz
    · change (run (ψ k) ω₀).Λ ∈ Metric.closedBall 0 M
      rw [Metric.mem_closedBall, dist_zero_right]; exact hΛ
    · change (run (ψ k) ω₀).y ∈ Metric.closedBall 0 M
      rw [Metric.mem_closedBall, dist_zero_right]; exact hy
  obtain ⟨qStar, _, χ, hχ, hq_lim⟩ := hK_cpt.tendsto_subseq hmem_K
  let φ := ψ ∘ χ
  let ptStar := (admmPointHomeomorphProd m n N).symm qStar
  have hφ_strict : StrictMono φ := hψ.comp hχ
  have hlim : Tendsto (fun l ↦ run (φ l) ω₀) atTop (𝓝 ptStar) := by
    have h1 := ((admmPointHomeomorphProd m n N).symm.continuous.tendsto qStar).comp hq_lim
    dsimp only [Function.comp_def] at h1
    dsimp only [φ, ptStar, Function.comp_def]
    simpa only [Homeomorph.symm_apply_apply] using h1
  refine ⟨φ, ptStar, hφ_strict, hlim, ?_⟩
  exact isKKTPoint_of_subseq m n N hc₀ metric S hd hlam hα0 hα1 hβ₁ hβ₂ δω δz
    gOmega gZ batch pt₀ ω₀ φ ptStar hφ_strict hlim hω_step hz_step hvisit hω_lv hz_lv
    hΛ_step hvg hv_step hu_dft hu_step
    (hXω_ψ.comp hχ.tendsto_atTop) (hXz_ψ.comp hχ.tendsto_atTop)

end ConvergenceTheorem

end Papers.arxiv_2301_02386
