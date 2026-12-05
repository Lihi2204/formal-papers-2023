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

public import Papers.arxiv_2301_02386.FiniteLength

/-!
# Almost-Sure Iterate Residues, Delayed-Visit Differences, and Martingale Tails

Almost-sure asymptotic residue estimates supporting `Theorem \ref{thm:kkt}`
(`arXiv:2301.02386v1`, `main.tex`, Section 3 and Appendix B):

1. **Pathwise weighted gradient square summability**: `ae_summable_step_mul_grad_sq`.
2. **Primal step differences & last-visit delayed differences**: `ae_tendsto_primal_and_lastVisit`.
3. **Auxiliary `(u, v, Λ, y)` asymptotic residues & feasibility limits**:
   `ae_tendsto_u_v_dual_residues`, proving `u^{t+1} - u^t → 0`, `v^{t+1} - v^t → 0`,
   `v^t - ∇z^t → 0`, and `u_j^t - ℱ(ω^t ∘ S_j z^t) → 0` almost surely.
4. **Square-summable martingale difference convergence**: `ae_exists_tendsto_sum_martingale`
   for `d_ω^t = δ_ω^t (∇_ω ℒ(ω^t) - g_ω^t)` and `d_z^t = δ_z^t (∇_z ℒ(z^t) - g_z^t)`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- `Theorem \ref{thm:kkt}` (`lines 577–579`, proof `lines 1182–1273`): pathwise residue and
  martingale-difference preparation for KKT subsequential convergence.
-/

public section

open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology ENNReal NNReal

namespace Papers.arxiv_2301_02386

section MartingaleResidues

private lemma secondCountable_complex : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

private lemma norm_probeMaskMul_sub_le {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : IsBinarySubwindowMask S)
    {M : ℝ}
    {ω₁ ω₂ : EuclideanSpace ℂ (Fin (m * m))}
    {z₁ z₂ : EuclideanSpace ℂ (Fin (n * n))}
    (hω₂ : ‖ω₂‖ ≤ M) (hz₁ : ‖z₁‖ ≤ M) :
    ‖probeMaskMul S ω₁ z₁ - probeMaskMul S ω₂ z₂‖ ≤ M * ‖ω₁ - ω₂‖ + M * ‖z₁ - z₂‖ := by
  have hsplit : probeMaskMul S ω₁ z₁ - probeMaskMul S ω₂ z₂ =
      vecMul (ω₁ - ω₂) (maskMul S z₁) + vecMul ω₂ (maskMul S (z₁ - z₂)) := by
    simp only [probeMaskMul_def, map_sub, sub_vecMul, vecMul_sub]
    abel
  rw [hsplit]
  have h1 : ‖vecMul (ω₁ - ω₂) (maskMul S z₁)‖ ≤ M * ‖ω₁ - ω₂‖ := by
    calc ‖vecMul (ω₁ - ω₂) (maskMul S z₁)‖
        ≤ linfNorm (ω₁ - ω₂) * ‖maskMul S z₁‖ := norm_vecMul_le_linfNorm_mul _ _
      _ ≤ ‖ω₁ - ω₂‖ * ‖z₁‖ :=
          mul_le_mul (linfNorm_le_norm _) (hS.norm_maskMul_le z₁) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖ω₁ - ω₂‖ * M := mul_le_mul_of_nonneg_left hz₁ (norm_nonneg _)
      _ = M * ‖ω₁ - ω₂‖ := mul_comm _ _
  have h2 : ‖vecMul ω₂ (maskMul S (z₁ - z₂))‖ ≤ M * ‖z₁ - z₂‖ := by
    calc ‖vecMul ω₂ (maskMul S (z₁ - z₂))‖
        ≤ linfNorm ω₂ * ‖maskMul S (z₁ - z₂)‖ := norm_vecMul_le_linfNorm_mul _ _
      _ ≤ ‖ω₂‖ * ‖z₁ - z₂‖ :=
          mul_le_mul (linfNorm_le_norm _) (hS.norm_maskMul_le _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ M * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hω₂ (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma norm_sub_lastVisit_le_sum_Ico {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) {a b : ℕ} (hab : a ≤ b) :
    ‖f b - f a‖ ≤ ∑ k ∈ Finset.Ico a b, ‖f (k + 1) - f k‖ := by
  have htel : f b - f a = ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) := by
    rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
    abel
  rw [htel]
  exact norm_sum_le _ _

private lemma measurable_mk_from_m1 {Ω₀ : Type*} (m1 : MeasurableSpace Ω₀) {m n N : ℕ}
    {fu : Ω₀ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {fω : Ω₀ → EuclideanSpace ℂ (Fin (m * m))}
    {fv : Ω₀ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {fz : Ω₀ → EuclideanSpace ℂ (Fin (n * n))}
    {fΛ : Ω₀ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {fy : Ω₀ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    (hu : @Measurable Ω₀ _ m1 _ fu) (hω : @Measurable Ω₀ _ m1 _ fω)
    (hv : @Measurable Ω₀ _ m1 _ fv) (hz : @Measurable Ω₀ _ m1 _ fz)
    (hΛ : @Measurable Ω₀ _ m1 _ fΛ) (hy : @Measurable Ω₀ _ m1 _ fy) :
    @Measurable Ω₀ (ADMMPoint m n N) m1 _
      (fun a ↦ ADMMPoint.mk (fu a) (fω a) (fv a) (fz a) (fΛ a) (fy a)) :=
  @measurable_admmPoint_mk Ω₀ m1 m n N fu fω fv fz fΛ fy hu hω hv hz hΛ hy

private lemma measurable_admmPoint_u_sigma {Ω₀ : Type*} [m1 : MeasurableSpace Ω₀]
    {m n N : ℕ} {f : Ω₀ → ADMMPoint m n N} (hf : Measurable[m1] f) :
    Measurable[m1] (fun ω₀ ↦ (f ω₀).u) :=
  measurable_admmPoint_u.comp hf

private lemma measurable_admmPoint_components_sigma {Ω₀ : Type*} [m1 : MeasurableSpace Ω₀]
    {m n N : ℕ} {f : Ω₀ → ADMMPoint m n N} (hf : Measurable[m1] f) :
    Measurable[m1] (fun ω₀ ↦ (f ω₀).ω) ∧ Measurable[m1] (fun ω₀ ↦ (f ω₀).v) ∧
      Measurable[m1] (fun ω₀ ↦ (f ω₀).z) ∧ Measurable[m1] (fun ω₀ ↦ (f ω₀).Λ) ∧
      Measurable[m1] (fun ω₀ ↦ (f ω₀).y) :=
  ⟨measurable_admmPoint_ω.comp hf, measurable_admmPoint_v.comp hf,
   measurable_admmPoint_z.comp hf, measurable_admmPoint_Λ.comp hf,
   measurable_admmPoint_y.comp hf⟩

private lemma measurable_comp_prodMk_sigma {Ω₀ α β γ : Type*} [m1 : MeasurableSpace Ω₀]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {h : α × β → γ} {f : Ω₀ → α} {g : Ω₀ → β}
    (hh : Measurable h) (hf : Measurable[m1] f) (hg : Measurable[m1] g) :
    Measurable[m1] (fun ω₀ ↦ h (f ω₀, g ω₀)) :=
  hh.comp (hf.prodMk hg)

private lemma measurable_gOmega_filtration_succ {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (hgOmega : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (hgZ : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    Measurable[batchFiltration batch hbatch (t + 1)] (fun ω₀ ↦
      let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (t + 1) ω₀
      gOmega t (batch t ω₀) pt1.u pt.ω pt.v pt.z pt.Λ pt.y) := by
  have hprod : Measurable (fun p : Finset (Fin N) × ADMMPoint m n N ↦
      gOmega t p.1 p.2.u p.2.ω p.2.v p.2.z p.2.Λ p.2.y) :=
    measurable_from_prod_countable_right (hgOmega t)
  have hrun_t : Measurable[batchFiltration batch hbatch (t + 1)]
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t) :=
    (measurable_admmRun_batchFiltration m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hgOmega hgZ batch hbatch pt₀ t).mono
      ((batchFiltration batch hbatch).mono (Nat.le_succ t)) le_rfl
  have hrun_t1 : Measurable[batchFiltration batch hbatch (t + 1)]
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1)) :=
    measurable_admmRun_batchFiltration m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hgOmega hgZ batch hbatch pt₀ (t + 1)
  have hc := measurable_admmPoint_components_sigma
    (m1 := batchFiltration batch hbatch (t + 1)) hrun_t
  have hu1 := measurable_admmPoint_u_sigma
    (m1 := batchFiltration batch hbatch (t + 1)) hrun_t1
  have hpt : Measurable[batchFiltration batch hbatch (t + 1)] (fun ω₀ ↦
      let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (t + 1) ω₀
      ADMMPoint.mk pt1.u pt.ω pt.v pt.z pt.Λ pt.y) :=
    measurable_mk_from_m1 (batchFiltration batch hbatch (t + 1))
      hu1 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
  exact measurable_comp_prodMk_sigma (m1 := batchFiltration batch hbatch (t + 1))
    hprod (measurable_batch_batchFiltration_succ batch hbatch t) hpt

private lemma measurable_gZ_filtration_succ {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (hgOmega : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (hgZ : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    Measurable[batchFiltration batch hbatch (t + 1)] (fun ω₀ ↦
      let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (t + 1) ω₀
      gZ t (batch t ω₀) pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y) := by
  have hprod : Measurable (fun p : Finset (Fin N) × ADMMPoint m n N ↦
      gZ t p.1 p.2.u p.2.ω p.2.v p.2.z p.2.Λ p.2.y) :=
    measurable_from_prod_countable_right (hgZ t)
  have hrun_t : Measurable[batchFiltration batch hbatch (t + 1)]
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t) :=
    (measurable_admmRun_batchFiltration m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hgOmega hgZ batch hbatch pt₀ t).mono
      ((batchFiltration batch hbatch).mono (Nat.le_succ t)) le_rfl
  have hrun_t1 : Measurable[batchFiltration batch hbatch (t + 1)]
      (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1)) :=
    measurable_admmRun_batchFiltration m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hgOmega hgZ batch hbatch pt₀ (t + 1)
  have hct := measurable_admmPoint_components_sigma
    (m1 := batchFiltration batch hbatch (t + 1)) hrun_t
  have hct1 := measurable_admmPoint_components_sigma
    (m1 := batchFiltration batch hbatch (t + 1)) hrun_t1
  have hu1 := measurable_admmPoint_u_sigma
    (m1 := batchFiltration batch hbatch (t + 1)) hrun_t1
  have hpt : Measurable[batchFiltration batch hbatch (t + 1)] (fun ω₀ ↦
      let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (t + 1) ω₀
      ADMMPoint.mk pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y) :=
    measurable_mk_from_m1 (batchFiltration batch hbatch (t + 1))
      hu1 hct1.1 hct1.2.1 hct.2.2.1 hct.2.2.2.1 hct.2.2.2.2
  exact measurable_comp_prodMk_sigma (m1 := batchFiltration batch hbatch (t + 1))
    hprod (measurable_batch_batchFiltration_succ batch hbatch t) hpt

private lemma integral_sq_estimators_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] (m n N : ℕ) [NeZero m] [NeZero n]
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ}
    (hassume : StochasticGradAssumption μ m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ A₁ A₂ A₃)
    {C R_dual : ℝ} (hC : 0 ≤ C) (hRd : 0 ≤ R_dual)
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
        ≤ R_dual) :
    ∃ G σ : ℝ, 0 < G ∧ 0 < σ ∧
      (∀ t ω₀,
        let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
        let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
          (t + 1) ω₀
        ‖gradOmegaAugLagrangian m n N S β₁ pt1.u pt.ω pt.z pt.Λ‖ ^ 2 ≤ G ∧
          ‖gradZAugLagrangian m n N S β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 ≤ G) ∧
      (∀ t,
        (∫ ω₀,
          let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
          let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
            (t + 1) ω₀
          ‖gOmega t (batch t ω₀) pt1.u pt.ω pt.v pt.z pt.Λ pt.y‖ ^ 2 ∂μ) ≤
            (G + σ ^ 2) * μ.real Set.univ ∧
        (∫ ω₀,
          let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
          let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
            (t + 1) ω₀
          ‖gZ t (batch t ω₀) pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 ∂μ) ≤
            (G + σ ^ 2) * μ.real Set.univ) := by
  let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  obtain ⟨_, _, G, σ, _, _, hG_pos, hσ_pos, _, _, hBG, hvar⟩ :=
    bounded_iterates_and_variance m n N true hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
      δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
  refine ⟨G, σ, hG_pos, hσ_pos, fun t ω₀ ↦ ⟨(hBG t ω₀).2.2.2.1, (hBG t ω₀).2.2.2.2⟩,
    fun t ↦ ?_⟩
  constructor
  · have hce := (hvar t).1
    have hbd : μ[fun ω₀ ↦ ‖gOmega t (batch t ω₀) (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).v
        (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2 |
        omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ
          batch hbatch pt₀ t] ≤ᵐ[μ]
        fun _ ↦ G + σ ^ 2 := by
      filter_upwards [hce] with ω₀ hω₀
      exact hω₀.trans (add_le_add (hBG t ω₀).2.2.2.1 le_rfl)
    have hint := integral_mono_ae integrable_condExp (integrable_const (G + σ ^ 2)) hbd
    rw [integral_condExp (omegaStepSigma_le m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ
      batch hbatch pt₀ t), integral_const, smul_eq_mul, mul_comm (μ.real Set.univ)] at hint
    exact hint
  · have hce := (hvar t).2
    have hbd : μ[fun ω₀ ↦ ‖gZ t (batch t ω₀) (run (t + 1) ω₀).u (run (t + 1) ω₀).ω
        (run (t + 1) ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2 |
        zStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t] ≤ᵐ[μ]
        fun _ ↦ G + σ ^ 2 := by
      filter_upwards [hce] with ω₀ hω₀
      exact hω₀.trans (add_le_add (hBG t ω₀).2.2.2.2 le_rfl)
    have hint := integral_mono_ae integrable_condExp (integrable_const (G + σ ^ 2)) hbd
    rw [integral_condExp (zStepSigma_le m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ
      batch hbatch pt₀ t), integral_const, smul_eq_mul, mul_comm (μ.real Set.univ)] at hint
    exact hint

/-- Almost-sure pathwise summability of `δω t * ‖∇_ω ℒ(ω^t)‖²` and `δz t * ‖∇_z ℒ(z^t)‖²`. -/
theorem ae_summable_step_mul_grad_sq {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] (m n N : ℕ) [NeZero m] [NeZero n] [NeZero N]
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ}
    (hassume : StochasticGradAssumption μ m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ A₁ A₂ A₃)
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
    (hδω_sq : Summable (fun t ↦ δω t ^ 2))
    (hδz_nn : ∀ t, 0 ≤ δz t)
    (hδz_lt : ∀ t, δz t < 2 / (β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖))
    (hδz_sq : Summable (fun t ↦ δz t ^ 2)) :
    ∀ᵐ ω₀ ∂μ,
      let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
      Summable (fun t ↦
        δω t * ‖gradOmegaAugLagrangian m n N S β₁
          (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ‖ ^ 2) ∧
      Summable (fun t ↦
        δz t * ‖gradZAugLagrangian m n N S β₁ β₂
          (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
          (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2) := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  obtain ⟨_, hsum_ω, hsum_z⟩ := summable_step_mul_grad_sq m n N hc₀ metric S hS hd hlam hα0 hα1
    hβ₁ hβ₂ δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
    hδω_nn hδω_lt hδω_sq hδz_nn hδz_lt hδz_sq
  obtain ⟨_, _, G, _, _, _, _, _, _, _, hBG, _⟩ :=
    bounded_iterates_and_variance m n N true hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
      δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC.le hRd hbdd_primal hsum_dual
  let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  have hrun_m : ∀ k, Measurable (run k) := fun k ↦
    (measurable_admmRun_batchFiltration m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ k).mono
      ((batchFiltration batch hbatch).le k) le_rfl
  have hω_int : ∀ t, Integrable (fun ω₀ ↦
      δω t * ‖gradOmegaAugLagrangian m n N S β₁
        (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ‖ ^ 2) μ := fun t ↦ by
    have hm := measurable_gradOmegaAugLagrangian_of_components m n N S β₁
      (measurable_admmPoint_u.comp (hrun_m (t + 1)))
      (measurable_admmPoint_ω.comp (hrun_m t))
      (measurable_admmPoint_z.comp (hrun_m t))
      (measurable_admmPoint_Λ.comp (hrun_m t))
    exact Integrable.of_bound ((hm.norm.pow_const 2).const_mul (δω t)).aestronglyMeasurable
      (δω t * G) (ae_of_all _ fun ω₀ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hδω_nn t) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hBG t ω₀).2.2.2.1 (hδω_nn t))
  have hz_int : ∀ t, Integrable (fun ω₀ ↦
      δz t * ‖gradZAugLagrangian m n N S β₁ β₂
        (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
        (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2) μ := fun t ↦ by
    have hm := measurable_gradZAugLagrangian_of_components m n N S β₁ β₂
      (measurable_admmPoint_u.comp (hrun_m (t + 1)))
      (measurable_admmPoint_ω.comp (hrun_m (t + 1)))
      (measurable_admmPoint_v.comp (hrun_m (t + 1)))
      (measurable_admmPoint_z.comp (hrun_m t))
      (measurable_admmPoint_Λ.comp (hrun_m t))
      (measurable_admmPoint_y.comp (hrun_m t))
    exact Integrable.of_bound ((hm.norm.pow_const 2).const_mul (δz t)).aestronglyMeasurable
      (δz t * G) (ae_of_all _ fun ω₀ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hδz_nn t) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hBG t ω₀).2.2.2.2 (hδz_nn t))
  have hω_norm_eq : ∀ t : ℕ,
      (∫ ω₀, ‖δω t * ‖gradOmegaAugLagrangian m n N S β₁
          (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ‖ ^ 2‖ ∂μ) =
        δω t * ∫ ω₀, ‖gradOmegaAugLagrangian m n N S β₁
          (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ‖ ^ 2 ∂μ := fun t ↦ by
    simp_rw [Real.norm_of_nonneg (mul_nonneg (hδω_nn t) (sq_nonneg _)), integral_const_mul]
  have hae_ω : ∀ᵐ ω₀ ∂μ, Summable (fun t ↦ δω t * ‖gradOmegaAugLagrangian m n N S β₁
      (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ‖ ^ 2) := by
    refine ae_summable_of_summable_integral_norm hω_int ?_
    rwa [show (fun t ↦ ∫ ω₀, ‖δω t * ‖gradOmegaAugLagrangian m n N S β₁
        (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ‖ ^ 2‖ ∂μ) = _ from
      funext hω_norm_eq]
  have hz_norm_eq : ∀ t : ℕ,
      (∫ ω₀, ‖δz t * ‖gradZAugLagrangian m n N S β₁ β₂
          (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
          (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2‖ ∂μ) =
        δz t * ∫ ω₀, ‖gradZAugLagrangian m n N S β₁ β₂
          (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
          (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2 ∂μ := fun t ↦ by
    simp_rw [Real.norm_of_nonneg (mul_nonneg (hδz_nn t) (sq_nonneg _)), integral_const_mul]
  have hae_z : ∀ᵐ ω₀ ∂μ, Summable (fun t ↦ δz t * ‖gradZAugLagrangian m n N S β₁ β₂
      (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
      (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2) := by
    refine ae_summable_of_summable_integral_norm hz_int ?_
    rwa [show (fun t ↦ ∫ ω₀, ‖δz t * ‖gradZAugLagrangian m n N S β₁ β₂
        (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
        (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2‖ ∂μ) = _ from
      funext hz_norm_eq]
  exact hae_ω.and hae_z

private lemma stronglyMeasurable_norm_sub_sigma {Ω₀ E : Type*} [m1 : MeasurableSpace Ω₀]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f g : Ω₀ → E} (hf : Measurable[m1] f) (hg : Measurable[m1] g) :
    StronglyMeasurable[m1] (fun ω₀ ↦ ‖f ω₀ - g ω₀‖) :=
  (hf.sub hg).norm.stronglyMeasurable

/-- Almost-sure vanishing of single-step and last-visit delayed primal iterate differences
`ω^{t+1} - ω^t`, `z^{t+1} - z^t`, `ω^t - ω^{lastVisitSucc j t}`, and
`z^t - z^{lastVisitSucc j t}` when `0 < b ≤ N` and `∑ δω² < ∞`, `∑ δz² < ∞`. -/
theorem ae_tendsto_primal_and_lastVisit {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    (m n N b : ℕ) [NeZero m] [NeZero n] (hb0 : 0 < b) (hbN : b ≤ N)
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (h_iid : IsIIDSample batch (uniformBatchMeasure N b) μ)
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ}
    (hassume : StochasticGradAssumption μ m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch h_iid.measurable pt₀ A₁ A₂ A₃)
    {C R_dual : ℝ} (hC : 0 ≤ C) (hRd : 0 ≤ R_dual)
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
    (hδω_sq : Summable (fun t ↦ δω t ^ 2)) (hδz_sq : Summable (fun t ↦ δz t ^ 2)) :
    ∀ᵐ ω₀ ∂μ,
      let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
      Tendsto (fun t ↦ (run (t + 1) ω₀).ω - (run t ω₀).ω) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (run (t + 1) ω₀).z - (run t ω₀).z) atTop (𝓝 0) ∧
      (∀ j : Fin N, Tendsto (lastVisitSucc j (fun k ↦ batch k ω₀)) atTop atTop) ∧
      (∀ j : Fin N, Tendsto (fun t ↦
        (run t ω₀).ω - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω) atTop (𝓝 0)) ∧
      (∀ j : Fin N, Tendsto (fun t ↦
        (run t ω₀).z - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z) atTop (𝓝 0)) := by
  have : IsProbabilityMeasure μ := h_iid.isProbabilityMeasure_left
  have : SecondCountableTopology ℂ := secondCountable_complex
  have : SecondCountableTopology (EuclideanSpace ℂ (Fin (m * m))) := inferInstance
  have : SecondCountableTopology (EuclideanSpace ℂ (Fin (n * n))) := inferInstance
  have : BorelSpace (EuclideanSpace ℂ (Fin (m * m))) := inferInstance
  have : BorelSpace (EuclideanSpace ℂ (Fin (n * n))) := inferInstance
  obtain ⟨G, σ, hG_pos, hσ_pos, _, hg_int_le⟩ :=
    integral_sq_estimators_le m n N hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂ δω δz gOmega gZ batch
      h_iid.measurable pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
  let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  have hω_step_eq : ∀ t ω₀, (run (t + 1) ω₀).ω - (run t ω₀).ω =
      -(δω t • gOmega t (batch t ω₀) (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).v
        (run t ω₀).z (run t ω₀).Λ (run t ω₀).y) := fun t ω₀ ↦ by
    dsimp only [run]; rw [admmRun_succ, admmStep_ω]; simp only [↓reduceIte]; abel
  have hz_step_eq : ∀ t ω₀, (run (t + 1) ω₀).z - (run t ω₀).z =
      -(δz t • gZ t (batch t ω₀) (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
        (run t ω₀).z (run t ω₀).Λ (run t ω₀).y) := fun t ω₀ ↦ by
    dsimp only [run]; rw [admmRun_succ, admmStep_z]; dsimp only; abel
  have hω_sq_eq : ∀ t ω₀, ‖(run (t + 1) ω₀).ω - (run t ω₀).ω‖ ^ 2 =
      δω t ^ 2 * ‖gOmega t (batch t ω₀) (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).v
        (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2 := fun t ω₀ ↦ by
    rw [hω_step_eq, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hz_sq_eq : ∀ t ω₀, ‖(run (t + 1) ω₀).z - (run t ω₀).z‖ ^ 2 =
      δz t ^ 2 * ‖gZ t (batch t ω₀) (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
        (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2 := fun t ω₀ ↦ by
    rw [hz_step_eq, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hω_sq_int : ∀ t, Integrable (fun ω₀ ↦ ‖(run (t + 1) ω₀).ω - (run t ω₀).ω‖ ^ 2) μ :=
    fun t ↦ by
      simp_rw [hω_sq_eq]
      exact (hassume.integrable_sq_gOmega t).const_mul _
  have hz_sq_int : ∀ t, Integrable (fun ω₀ ↦ ‖(run (t + 1) ω₀).z - (run t ω₀).z‖ ^ 2) μ :=
    fun t ↦ by
      simp_rw [hz_sq_eq]
      exact (hassume.integrable_sq_gZ t).const_mul _
  have hω_sum_int : Summable (fun t ↦ ∫ ω₀, ‖(run (t + 1) ω₀).ω - (run t ω₀).ω‖ ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
      (hδω_sq.mul_right ((G + σ ^ 2) * μ.real Set.univ))
    simp_rw [hω_sq_eq]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hg_int_le t).1 (sq_nonneg _)
  have hz_sum_int : Summable (fun t ↦ ∫ ω₀, ‖(run (t + 1) ω₀).z - (run t ω₀).z‖ ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
      (hδz_sq.mul_right ((G + σ ^ 2) * μ.real Set.univ))
    simp_rw [hz_sq_eq]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hg_int_le t).2 (sq_nonneg _)
  have hω_step0 := ae_tendsto_norm_zero_of_summable_integral_sq hω_sq_int hω_sum_int
  have hz_step0 := ae_tendsto_norm_zero_of_summable_integral_sq hz_sq_int hz_sum_int
  have hvisit := ae_tendsto_lastVisitSucc_atTop hb0 hbN h_iid
  have hω_meas : ∀ t, StronglyMeasurable[batchFiltration batch h_iid.measurable (t + 1)]
      (fun ω₀ ↦ ‖(run (t + 1) ω₀).ω - (run t ω₀).ω‖) := fun t ↦ by
    have ht1 := measurable_admmPoint_ω.comp (measurable_admmRun_batchFiltration m n N true c₀
      metric S d lam α β₁ β₂ δω δz hassume.measurable_gOmega hassume.measurable_gZ batch
      h_iid.measurable pt₀ (t + 1))
    have ht := measurable_admmPoint_ω.comp ((measurable_admmRun_batchFiltration m n N true c₀
      metric S d lam α β₁ β₂ δω δz hassume.measurable_gOmega hassume.measurable_gZ batch
      h_iid.measurable pt₀ t).mono ((batchFiltration batch h_iid.measurable).mono (Nat.le_succ t))
      le_rfl)
    exact stronglyMeasurable_norm_sub_sigma (m1 := batchFiltration batch h_iid.measurable (t + 1))
      ht1 ht
  have hz_meas : ∀ t, StronglyMeasurable[batchFiltration batch h_iid.measurable (t + 1)]
      (fun ω₀ ↦ ‖(run (t + 1) ω₀).z - (run t ω₀).z‖) := fun t ↦ by
    have ht1 := measurable_admmPoint_z.comp (measurable_admmRun_batchFiltration m n N true c₀
      metric S d lam α β₁ β₂ δω δz hassume.measurable_gOmega hassume.measurable_gZ batch
      h_iid.measurable pt₀ (t + 1))
    have ht := measurable_admmPoint_z.comp ((measurable_admmRun_batchFiltration m n N true c₀
      metric S d lam α β₁ β₂ δω δz hassume.measurable_gOmega hassume.measurable_gZ batch
      h_iid.measurable pt₀ t).mono ((batchFiltration batch h_iid.measurable).mono (Nat.le_succ t))
      le_rfl)
    exact stronglyMeasurable_norm_sub_sigma (m1 := batchFiltration batch h_iid.measurable (t + 1))
      ht1 ht
  have hω_ico := ae_tendsto_sum_Ico_lastVisit_zero hb0 hbN h_iid
    (fun t ω₀ ↦ ‖(run (t + 1) ω₀).ω - (run t ω₀).ω‖) (fun _ _ ↦ norm_nonneg _)
    hω_meas hω_sq_int hω_sum_int
  have hz_ico := ae_tendsto_sum_Ico_lastVisit_zero hb0 hbN h_iid
    (fun t ω₀ ↦ ‖(run (t + 1) ω₀).z - (run t ω₀).z‖) (fun _ _ ↦ norm_nonneg _)
    hz_meas hz_sq_int hz_sum_int
  filter_upwards [hω_step0, hz_step0, hvisit, hω_ico, hz_ico] with
    ω₀ h1 h2 h3 h4 h5
  refine ⟨h1, h2, h3, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_sub_lastVisit_le_sum_Ico (fun k ↦ (run k ω₀).ω) (lastVisitSucc_le _ _ t))
      (h4 j)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_sub_lastVisit_le_sum_Ico (fun k ↦ (run k ω₀).z) (lastVisitSucc_le _ _ t))
      (h5 j)

/-- Almost-sure convergence to `0` of `(Λ^{t+1} - Λ^t)`, `(y^{t+1} - y^t)`, `v^t - ∇z^t`,
`v^{t+1} - v^t`, `u_j^t - ℱ(ω^t ∘ S_j z^t)`, and `u^{t+1} - u^t`. -/
theorem ae_tendsto_u_v_dual_residues {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    (m n N b : ℕ) [NeZero m] [NeZero n] (hb0 : 0 < b) (hbN : b ≤ N)
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (h_iid : IsIIDSample batch (uniformBatchMeasure N b) μ)
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ}
    (hassume : StochasticGradAssumption μ m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch h_iid.measurable pt₀ A₁ A₂ A₃)
    {C R_dual : ℝ} (hC : 0 ≤ C) (hRd : 0 ≤ R_dual)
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
    (hδω_sq : Summable (fun t ↦ δω t ^ 2)) (hδz_sq : Summable (fun t ↦ δz t ^ 2)) :
    ∀ᵐ ω₀ ∂μ,
      let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
      Tendsto (fun t ↦ (run (t + 1) ω₀).Λ - (run t ω₀).Λ) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (run (t + 1) ω₀).y - (run t ω₀).y) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (run t ω₀).v - grad2D n (run t ω₀).z) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (run (t + 1) ω₀).v - (run t ω₀).v) atTop (𝓝 0) ∧
      (∀ j : Fin N, Tendsto (fun t ↦
        (run t ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z))
        atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ (run (t + 1) ω₀).u - (run t ω₀).u) atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := h_iid.isProbabilityMeasure_left
  obtain ⟨_, _, _, _, _, _, _, _, _, hv_grad, _, _⟩ :=
    bounded_iterates_and_variance m n N true hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
      δω δz gOmega gZ batch h_iid.measurable pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
  have hprimal := ae_tendsto_primal_and_lastVisit m n N b hb0 hbN hc₀ metric S hS hd hlam hα0
    hβ₁ hβ₂ δω δz gOmega gZ batch h_iid pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
    hδω_sq hδz_sq
  let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  filter_upwards [hprimal] with ω₀ ⟨hω_step, hz_step, hvisit, hω_lv, hz_lv⟩
  have h0 := (hsum_dual ω₀).1.tendsto_atTop_zero
  have hΛ_step : Tendsto (fun t ↦ (run (t + 1) ω₀).Λ - (run t ω₀).Λ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun t ↦ ‖(run (t + 1) ω₀).Λ - (run t ω₀).Λ‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun t ↦ by linarith [sq_nonneg ‖(run (t + 1) ω₀).y - (run t ω₀).y‖]) h0
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖(run (t + 1) ω₀).Λ - (run t ω₀).Λ‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hy_step : Tendsto (fun t ↦ (run (t + 1) ω₀).y - (run t ω₀).y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun t ↦ ‖(run (t + 1) ω₀).y - (run t ω₀).y‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun t ↦ by linarith [sq_nonneg ‖(run (t + 1) ω₀).Λ - (run t ω₀).Λ‖]) h0
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖(run (t + 1) ω₀).y - (run t ω₀).y‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hvg : Tendsto (fun t ↦ (run t ω₀).v - grad2D n (run t ω₀).z) atTop (𝓝 0) := hv_grad ω₀
  have hv_step : Tendsto (fun t ↦ (run (t + 1) ω₀).v - (run t ω₀).v) atTop (𝓝 0) := by
    have hvg1 : Tendsto (fun t ↦ (run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z)
        atTop (𝓝 0) := hvg.comp (tendsto_add_atTop_nat 1)
    have hgz : Tendsto (fun t ↦ grad2D n ((run (t + 1) ω₀).z - (run t ω₀).z)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        (grad2D n).continuous.continuousAt.tendsto.comp hz_step
    have hid : (fun t ↦ (run (t + 1) ω₀).v - (run t ω₀).v) = fun t ↦
        ((run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z) -
          ((run t ω₀).v - grad2D n (run t ω₀).z) +
          grad2D n ((run (t + 1) ω₀).z - (run t ω₀).z) := funext fun t ↦ by
      rw [map_sub]; abel
    rw [hid]
    simpa only [sub_self, add_zero] using (hvg1.sub hvg).add hgz
  have hu_dft : ∀ j : Fin N, Tendsto (fun t ↦
      (run t ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z))
      atTop (𝓝 0) := fun j ↦ by
    have hpos_ev : ∀ᶠ t in atTop, 0 < lastVisitSucc j (fun k ↦ batch k ω₀) t :=
      (hvisit j).eventually (eventually_gt_atTop 0)
    have h_s : Tendsto (fun t ↦
        let s := lastVisitSucc j (fun k ↦ batch k ω₀) t
        (run s ω₀).u j - dftEquiv m (probeMaskMul (S j) (run s ω₀).ω (run s ω₀).z))
        atTop (𝓝 0) := by
      have hΛ_s : Tendsto (fun t ↦
          let s := lastVisitSucc j (fun k ↦ batch k ω₀) t
          β₁⁻¹ • ((run s ω₀).Λ j - (run (s - 1) ω₀).Λ j)) atTop (𝓝 0) := by
        have hΛj : Tendsto (fun τ ↦ β₁⁻¹ • ((run (τ + 1) ω₀).Λ j - (run τ ω₀).Λ j))
            atTop (𝓝 0) := by
          have h1 := ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
            j).tendsto 0 |>.comp hΛ_step).const_smul β₁⁻¹
          simpa only [Function.comp_def, PiLp.sub_apply, PiLp.zero_apply, smul_zero] using h1
        have hsub_tendsto :
            Tendsto (fun t ↦ lastVisitSucc j (fun k ↦ batch k ω₀) t - 1) atTop atTop := by
          refine tendsto_atTop_atTop.mpr fun B ↦ ?_
          obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp (hvisit j) (B + 1)
          exact ⟨T, fun t ht ↦ by have := hT t ht; omega⟩
        have hcomp := hΛj.comp hsub_tendsto
        refine hcomp.congr' ?_
        filter_upwards [hpos_ev] with t ht
        dsimp only [Function.comp_def]
        have hsub : lastVisitSucc j (fun k ↦ batch k ω₀) t - 1 + 1 =
            lastVisitSucc j (fun k ↦ batch k ω₀) t := Nat.sub_add_cancel ht
        rw [hsub]
      refine hΛ_s.congr' ?_
      filter_upwards [hpos_ev] with t ht
      dsimp only
      set s := lastVisitSucc j (fun k ↦ batch k ω₀) t
      have hmem : j ∈ batch (s - 1) ω₀ := mem_pred_of_lastVisitSucc_pos ht
      have hsub1 : s - 1 + 1 = s := Nat.sub_add_cancel ht
      have hstepΛ : (run s ω₀).Λ j - (run (s - 1) ω₀).Λ j =
          β₁ • ((run s ω₀).u j -
            dftEquiv m (probeMaskMul (S j) (run s ω₀).ω (run s ω₀).z)) := by
        conv_lhs => rw [← hsub1]
        dsimp only [run]
        rw [admmRun_succ, admmStep_Λ_apply]
        dsimp only
        simp only [hmem, ↓reduceIte]
        rw [← admmRun_succ, hsub1]
        abel
      rw [hstepΛ, smul_smul, inv_mul_cancel₀ hβ₁.ne', one_smul]
    have hpm_diff : Tendsto (fun t ↦
        dftEquiv m (probeMaskMul (S j) (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω
          (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z) -
        dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : ∀ t, ‖dftEquiv m (probeMaskMul (S j)
            (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω
            (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z) -
          dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)‖ ≤
          C * ‖(run t ω₀).ω - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω‖ +
            C * ‖(run t ω₀).z - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z‖ :=
        fun t ↦ by
          rw [← map_sub, (dftEquiv m).norm_map, norm_sub_rev]
          exact norm_probeMaskMul_sub_le (S j) (hS j) (hbdd_primal _ _).1
            (hbdd_primal _ _).2
      have hlim : Tendsto (fun t ↦
          C * ‖(run t ω₀).ω - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω‖ +
          C * ‖(run t ω₀).z - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z‖)
          atTop (𝓝 0) := by
        simpa only [norm_zero, mul_zero, add_zero] using
          ((hω_lv j).norm.const_mul C).add ((hz_lv j).norm.const_mul C)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hlim
    have hid : (fun t ↦ (run t ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω
        (run t ω₀).z)) = fun t ↦
        ((run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).u j -
          dftEquiv m (probeMaskMul (S j) (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω
            (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z)) +
        (dftEquiv m (probeMaskMul (S j) (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω
          (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z) -
          dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) := funext fun t ↦ by
      have hu_eq := admmRun_u_eq_at_lastVisitSucc m n N true c₀ metric S d lam α β₁ β₂ δω δz
        gOmega gZ batch pt₀ ω₀ j t
      rw [← hu_eq]
      abel
    rw [hid]
    simpa only [add_zero] using h_s.add hpm_diff
  have hu_step : Tendsto (fun t ↦ (run (t + 1) ω₀).u - (run t ω₀).u) atTop (𝓝 0) := by
    have hcoord : ∀ j : Fin N,
        Tendsto (fun t ↦ (run (t + 1) ω₀).u j - (run t ω₀).u j) atTop (𝓝 0) := fun j ↦ by
      have hid : (fun t ↦ (run (t + 1) ω₀).u j - (run t ω₀).u j) = fun t ↦
          ((run (t + 1) ω₀).u j -
            dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z)) -
          ((run t ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) +
          (dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z) -
            dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) := funext fun t ↦ by
        abel
      rw [hid]
      have hdft1 := (hu_dft j).comp (tendsto_add_atTop_nat 1)
      have hpm : Tendsto (fun t ↦
          dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z) -
            dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbd : ∀ t, ‖dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z) -
            dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)‖ ≤
            C * ‖(run (t + 1) ω₀).ω - (run t ω₀).ω‖ +
              C * ‖(run (t + 1) ω₀).z - (run t ω₀).z‖ := fun t ↦ by
          rw [← map_sub, (dftEquiv m).norm_map]
          exact norm_probeMaskMul_sub_le (S j) (hS j) (hbdd_primal _ _).1
            (hbdd_primal _ _).2
        have hlim : Tendsto (fun t ↦
            C * ‖(run (t + 1) ω₀).ω - (run t ω₀).ω‖ +
              C * ‖(run (t + 1) ω₀).z - (run t ω₀).z‖) atTop (𝓝 0) := by
          simpa only [norm_zero, mul_zero, add_zero] using
            (hω_step.norm.const_mul C).add (hz_step.norm.const_mul C)
        exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hlim
      simpa only [Function.comp_def, sub_self, add_zero] using (hdft1.sub (hu_dft j)).add hpm
    have hpi : Tendsto (fun t ↦ WithLp.toLp 2 fun j ↦ (run (t + 1) ω₀).u j - (run t ω₀).u j)
        atTop (𝓝 (WithLp.toLp 2 (0 : Fin N → EuclideanSpace ℂ (Fin (m * m))))) :=
      (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hcoord)
    exact hpi
  exact ⟨hΛ_step, hy_step, hvg, hv_step, hu_dft, hu_step⟩

private lemma stronglyMeasurable_of_measurable_sigma {Ω₀ E : Type*} [m1 : MeasurableSpace Ω₀]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : Ω₀ → E} (hf : Measurable[m1] f) :
    StronglyMeasurable[m1] f :=
  hf.stronglyMeasurable

private lemma ae_tendsto_sum_step_martingale {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) {dim : ℕ}
    (σs : ℕ → MeasurableSpace Ω₀)
    (hσ_le : ∀ t, σs t ≤ mΩ)
    (hℱ_le_σ : ∀ t, ℱ t ≤ σs t)
    (hσ_le_succ : ∀ t, σs t ≤ ℱ (t + 1))
    (δ : ℕ → ℝ) (X g : ℕ → Ω₀ → EuclideanSpace ℂ (Fin dim))
    (hX_m : ∀ t, Measurable[σs t] (X t))
    (hg_m : ∀ t, Measurable[ℱ (t + 1)] (g t))
    {G σ : ℝ} (hG : 0 < G)
    (hX_bdd : ∀ t ω₀, ‖X t ω₀‖ ^ 2 ≤ G)
    (hg_sq : ∀ t, Integrable (fun ω₀ ↦ ‖g t ω₀‖ ^ 2) μ)
    (hg_int_le : ∀ t, ∫ ω₀, ‖g t ω₀‖ ^ 2 ∂μ ≤ (G + σ ^ 2) * μ.real Set.univ)
    (hunbiased : ∀ t, μ[g t | σs t] =ᵐ[μ] X t)
    (hδ_sq : Summable (fun t ↦ δ t ^ 2)) :
    ∀ᵐ ω₀ ∂μ, ∃ L : EuclideanSpace ℂ (Fin dim),
      Tendsto (fun T ↦ ∑ k ∈ Finset.range T, δ k • (X k ω₀ - g k ω₀)) atTop (𝓝 L) := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  have : SecondCountableTopology (EuclideanSpace ℂ (Fin dim)) := inferInstance
  have : BorelSpace (EuclideanSpace ℂ (Fin dim)) := inferInstance
  have hX_sm : ∀ t, StronglyMeasurable[σs t] (X t) := fun t ↦
    stronglyMeasurable_of_measurable_sigma (m1 := σs t) (hX_m t)
  have hg_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t) := fun t ↦
    stronglyMeasurable_of_measurable_sigma (m1 := ℱ (t + 1)) (hg_m t)
  have hX_sq : ∀ t, Integrable (fun ω₀ ↦ ‖X t ω₀‖ ^ 2) μ := fun t ↦
    Integrable.of_bound
      (((hX_m t).mono (hσ_le t) le_rfl).norm.pow_const 2).aestronglyMeasurable
      G (ae_of_all _ fun ω₀ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hX_bdd t ω₀)
  have hl2_to_l1 : ∀ {f : Ω₀ → EuclideanSpace ℂ (Fin dim)},
      AEStronglyMeasurable f μ → Integrable (fun ω₀ ↦ ‖f ω₀‖ ^ 2) μ → Integrable f μ :=
    fun {f} hm hsq ↦ ((integrable_const (1 : ℝ)).add hsq).mono hm (ae_of_all _ fun ω₀ ↦ by
      change ‖f ω₀‖ ≤ ‖(1 : ℝ) + ‖f ω₀‖ ^ 2‖
      rw [Real.norm_of_nonneg (add_nonneg zero_le_one (sq_nonneg _))]
      nlinarith [sq_nonneg (‖f ω₀‖ - 1 / 2)])
  have hdiff_sq : ∀ a b : EuclideanSpace ℂ (Fin dim),
      ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b ↦ by
    have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
    have h2 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  refine ae_exists_tendsto_sum_range_euclidean_of_condExp_zero ℱ
    (fun t ω₀ ↦ δ t • (X t ω₀ - g t ω₀)) ?_ ?_ ?_ ?_
  · intro t
    exact ((hX_sm t).mono (hσ_le_succ t) |>.sub (hg_sm t)).const_smul (δ t)
  · intro t
    have hbd := (((hX_sq t).fun_add (hg_sq t)).const_mul (2 * δ t ^ 2))
    refine hbd.mono ?_ (ae_of_all _ fun ω₀ ↦ ?_)
    · have hm := (((hX_m t).mono (hσ_le t) le_rfl).sub
        ((hg_m t).mono (ℱ.le (t + 1)) le_rfl))
      exact ((hm.const_smul (δ t)).norm.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))),
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      calc δ t ^ 2 * ‖X t ω₀ - g t ω₀‖ ^ 2
          ≤ δ t ^ 2 * (2 * (‖X t ω₀‖ ^ 2 + ‖g t ω₀‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hdiff_sq _ _) (sq_nonneg _)
        _ = 2 * δ t ^ 2 * (‖X t ω₀‖ ^ 2 + ‖g t ω₀‖ ^ 2) := by ring
  · intro t
    have hX_int : Integrable (X t) μ :=
      hl2_to_l1 ((hX_sm t).mono (hσ_le t)).aestronglyMeasurable (hX_sq t)
    have hg_int : Integrable (g t) μ :=
      hl2_to_l1 ((hg_sm t).mono (ℱ.le (t + 1))).aestronglyMeasurable (hg_sq t)
    have htower := @condExp_condExp_of_le Ω₀ _ (g t) _ _ _ (ℱ t) (σs t) mΩ μ
      (hℱ_le_σ t) (hσ_le t) _
    have hce_g : μ[g t | ℱ t] =ᵐ[μ] μ[X t | ℱ t] :=
      htower.symm.trans (condExp_congr_ae (hunbiased t))
    have hsub := (condExp_smul (δ t) (fun ω₀ ↦ X t ω₀ - g t ω₀) (ℱ t)).trans
      ((condExp_sub hX_int hg_int (ℱ t)).const_smul (δ t))
    filter_upwards [hsub, hce_g] with ω₀ h1 h2
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [show (fun ω₀ ↦ δ t • (X t ω₀ - g t ω₀)) = δ t • (fun ω₀ ↦ X t ω₀ - g t ω₀) from rfl,
      h1, h2, sub_self, smul_zero]
  · refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
      (hδ_sq.mul_right (2 * (G + (G + σ ^ 2)) * μ.real Set.univ))
    have hle : ∀ ω₀, ‖δ t • (X t ω₀ - g t ω₀)‖ ^ 2 ≤ 2 * δ t ^ 2 * (G + ‖g t ω₀‖ ^ 2) :=
      fun ω₀ ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        calc δ t ^ 2 * ‖X t ω₀ - g t ω₀‖ ^ 2
            ≤ δ t ^ 2 * (2 * (‖X t ω₀‖ ^ 2 + ‖g t ω₀‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (hdiff_sq _ _) (sq_nonneg _)
          _ ≤ δ t ^ 2 * (2 * (G + ‖g t ω₀‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (add_le_add (hX_bdd t ω₀) le_rfl) zero_le_two)
                (sq_nonneg _)
          _ = 2 * δ t ^ 2 * (G + ‖g t ω₀‖ ^ 2) := by ring
    have hdom : Integrable (fun ω₀ ↦ 2 * δ t ^ 2 * (G + ‖g t ω₀‖ ^ 2)) μ :=
      ((integrable_const G).add (hg_sq t)).const_mul _
    have hint_sq : Integrable (fun ω₀ ↦ ‖δ t • (X t ω₀ - g t ω₀)‖ ^ 2) μ := by
      have hm := (((hX_m t).mono (hσ_le t) le_rfl).sub
        ((hg_m t).mono (ℱ.le (t + 1)) le_rfl))
      exact hdom.mono ((hm.const_smul (δ t)).norm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω₀ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _),
            Real.norm_of_nonneg (mul_nonneg (by positivity)
              (add_nonneg hG.le (sq_nonneg _)))]
          exact hle ω₀)
    have hi := integral_mono hint_sq hdom hle
    rw [integral_const_mul, integral_add (integrable_const G) (hg_sq t),
      integral_const, smul_eq_mul, mul_comm (μ.real Set.univ) G] at hi
    have hle_g := hg_int_le t
    have hpos_σ : 0 ≤ σ ^ 2 := sq_nonneg σ
    nlinarith [sq_nonneg (δ t), hpos_σ]

/-- Almost-sure convergence of partial sums of the `ω`- and `z`-martingale difference terms
`δ_ω^t (∇_ω ℒ(ω^t) - g_ω^t)` and `δ_z^t (∇_z ℒ(z^t) - g_z^t)`. -/
theorem ae_exists_tendsto_sum_martingale {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] (m n N : ℕ) [NeZero m] [NeZero n]
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ}
    (hassume : StochasticGradAssumption μ m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ A₁ A₂ A₃)
    {C R_dual : ℝ} (hC : 0 ≤ C) (hRd : 0 ≤ R_dual)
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
    (hδω_sq : Summable (fun t ↦ δω t ^ 2)) (hδz_sq : Summable (fun t ↦ δz t ^ 2)) :
    ∀ᵐ ω₀ ∂μ,
      let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
      (∃ Lω : EuclideanSpace ℂ (Fin (m * m)),
        Tendsto (fun T ↦ ∑ k ∈ Finset.range T,
          δω k • (gradOmegaAugLagrangian m n N S β₁
            (run (k + 1) ω₀).u (run k ω₀).ω (run k ω₀).z (run k ω₀).Λ -
            gOmega k (batch k ω₀) (run (k + 1) ω₀).u (run k ω₀).ω (run k ω₀).v
              (run k ω₀).z (run k ω₀).Λ (run k ω₀).y)) atTop (𝓝 Lω)) ∧
      (∃ Lz : EuclideanSpace ℂ (Fin (n * n)),
        Tendsto (fun T ↦ ∑ k ∈ Finset.range T,
          δz k • (gradZAugLagrangian m n N S β₁ β₂
            (run (k + 1) ω₀).u (run (k + 1) ω₀).ω (run (k + 1) ω₀).v
            (run k ω₀).z (run k ω₀).Λ (run k ω₀).y -
            gZ k (batch k ω₀) (run (k + 1) ω₀).u (run (k + 1) ω₀).ω (run (k + 1) ω₀).v
              (run k ω₀).z (run k ω₀).Λ (run k ω₀).y)) atTop (𝓝 Lz)) := by
  obtain ⟨G, σ, hG_pos, _, hgrad_bdd, hg_int_le⟩ :=
    integral_sq_estimators_le m n N hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂ δω δz gOmega gZ batch
      hbatch pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
  let ℱ := batchFiltration batch hbatch
  let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  let Xω : ℕ → Ω₀ → EuclideanSpace ℂ (Fin (m * m)) := fun t ω₀ ↦
    gradOmegaAugLagrangian m n N S β₁ (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ
  let gω : ℕ → Ω₀ → EuclideanSpace ℂ (Fin (m * m)) := fun t ω₀ ↦
    gOmega t (batch t ω₀) (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).v (run t ω₀).z
      (run t ω₀).Λ (run t ω₀).y
  let Xz : ℕ → Ω₀ → EuclideanSpace ℂ (Fin (n * n)) := fun t ω₀ ↦
    gradZAugLagrangian m n N S β₁ β₂ (run (t + 1) ω₀).u (run (t + 1) ω₀).ω
      (run (t + 1) ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y
  let gz : ℕ → Ω₀ → EuclideanSpace ℂ (Fin (n * n)) := fun t ω₀ ↦
    gZ t (batch t ω₀) (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
      (run t ω₀).z (run t ω₀).Λ (run t ω₀).y
  have hrun_m : ∀ k, Measurable[ℱ k] (run k) := fun k ↦
    measurable_admmRun_batchFiltration m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ k
  have hXω_m : ∀ t,
      Measurable[omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch
        hbatch pt₀ t] (Xω t) := fun t ↦ by
    have hpt_m : Measurable[omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ
        batch hbatch pt₀ t] (run t) :=
      (hrun_m t).mono (batchFiltration_le_omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂
        δω δz gOmega gZ batch hbatch pt₀ t) le_rfl
    have hc := measurable_admmPoint_components_sigma
      (m1 := omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch
        pt₀ t) hpt_m
    have hu1_m := measurable_u_succ_omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t
    exact @measurable_gradOmegaAugLagrangian_of_components Ω₀
      (omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t)
      m n N _ S β₁ _ _ _ _ hu1_m hc.1 hc.2.2.1 hc.2.2.2.1
  have hXz_m : ∀ t,
      Measurable[zStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch
        hbatch pt₀ t] (Xz t) := fun t ↦ by
    have hpt_m : Measurable[zStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ
        batch hbatch pt₀ t] (run t) :=
      (hrun_m t).mono (batchFiltration_le_zStepSigma m n N true c₀ metric S d lam α β₁ β₂
        δω δz gOmega gZ batch hbatch pt₀ t) le_rfl
    have hc := measurable_admmPoint_components_sigma
      (m1 := zStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch
        pt₀ t) hpt_m
    have hu1_m := measurable_u_succ_zStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t
    have hω1_m := measurable_omega_succ_zStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t
    have hv1_m := measurable_v_succ_zStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t
    exact @measurable_gradZAugLagrangian_of_components Ω₀
      (zStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t)
      m n N _ _ S β₁ β₂ _ _ _ _ _ _ hu1_m hω1_m hv1_m hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
  have hgω_m : ∀ t, Measurable[ℱ (t + 1)] (gω t) := fun t ↦
    measurable_gOmega_filtration_succ m n N c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t
  have hgz_m : ∀ t, Measurable[ℱ (t + 1)] (gz t) := fun t ↦
    measurable_gZ_filtration_succ m n N c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t
  have hae_ω := ae_tendsto_sum_step_martingale ℱ
    (omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀)
    (omegaStepSigma_le m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀)
    (batchFiltration_le_omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ
      batch hbatch pt₀)
    (omegaStepSigma_le_batchFiltration_succ m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀)
    δω Xω gω hXω_m hgω_m hG_pos (σ := σ) (fun t ω₀ ↦ (hgrad_bdd t ω₀).1)
    hassume.integrable_sq_gOmega (fun t ↦ (hg_int_le t).1) hassume.unbiased_omega hδω_sq
  have hae_z := ae_tendsto_sum_step_martingale ℱ
    (zStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀)
    (zStepSigma_le m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀)
    (batchFiltration_le_zStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ
      batch hbatch pt₀)
    (zStepSigma_le_batchFiltration_succ m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀)
    δz Xz gz hXz_m hgz_m hG_pos (σ := σ) (fun t ω₀ ↦ (hgrad_bdd t ω₀).2)
    hassume.integrable_sq_gZ (fun t ↦ (hg_int_le t).2) hassume.unbiased_z hδz_sq
  exact hae_ω.and hae_z

end MartingaleResidues

end Papers.arxiv_2301_02386
