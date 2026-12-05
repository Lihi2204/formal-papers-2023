module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Qua Nguyen, Taejoon Kim, "On the
   Stability of Approximate Message Passing with Independent Measurement Ensembles",
   arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2305_08754.AMPAlgorithm
public import Papers.arxiv_2305_08754.ControlledFunctions
public import Papers.arxiv_2305_08754.EmpiricalStatistics
public import Papers.arxiv_2305_08754.GaussianControlled
public import Papers.arxiv_2305_08754.MeasurementMatrix
public import Papers.arxiv_2305_08754.SingleMatrixSE
public import Papers.arxiv_2305_08754.StateEvolutionSteps
public import Papers.arxiv_2305_08754.SubspaceConditioning
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.MeasureTheory.Measure.VagueCompactness
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# State Evolution Synthesis and Frobenius-Projected Stability

This module proves the Appendix G state evolution equivalence and the repaired multi-step surrogate
covariance tower and Frobenius-projected stability bridges for Dang Qua Nguyen and Taejoon Kim,
*"On the Stability of Approximate Message Passing with Independent Measurement Ensembles"*
(`arXiv:2305.08754v4`), under standard Lean axioms (see `Theorem1Refutations` and
`ParetoCounterexample` for the standard-Lean refutations of literal Theorem 1, and
`JointNonVacuity` for the standing-hypothesis joint non-vacuity witness):

* **Part A (Appendix G)**: Derivation of the scalar state evolution recursion (`eq:SE`) from
  Theorem 1(c) quadratic inner-product identities and Theorem 1(d) marginal empirical-average
  limits (`seTauSq_step_of_amp_limits`, `seSigmaSq_succ_step_of_amp_limits`,
  `se_sequences_eq_seSigmaSq_seTauSq`).
* **Part B (Repaired Surrogate Tower & Frobenius Stability)**: Multi-step `PosSemidef` surrogate
  covariance tower (`surrogateCov`), iterated partial-Gaussian expectation (`iterTildePhi`),
  continuity and controlled-function closure (`continuous_iterTildePhi`,
  `iterTildePhi_controlled_continuous`), inductive stepwise surrogate SLLN
  (`ae_tendsto_surrogate_step`) with unconditional non-vacuity witness
  (`exists_ae_tendsto_surrogate_step_nonvacuous`), and order-2 pseudo-Lipschitz stability
  bridges for Frobenius-projected AMP iterates
  (`ae_tendsto_avg_pseudoLipschitz_frobenius_ampQ_succ`,
  `ae_tendsto_avg_pseudoLipschitz_frobenius_ampM`).

## Source correspondence

* Appendix G (`Appendix.tex` lines 71–85) ↔ Part A.
* Section III.C (`MainResult.tex` lines 248–256), Section IV
  (`Proof2Steps.tex`), and Appendix H (`Appendix.tex` lines 86–504) ↔ Part B.
-/

namespace Papers.arxiv_2305_08754

open Filter MeasureTheory ProbabilityTheory Real Set CompactlySupportedContinuousMap
open TauCeti.Probability (rademacherMeasure rademacherMeasure_eq rademacherMeasure_singleton
  integral_rademacherMeasure integrable_rademacherMeasure integral_id_rademacherMeasure
  integral_sq_gaussianReal integral_withDensity_ofReal)
open scoped ENNReal Matrix NNReal Topology CompactlySupported

public section

/-! ### Part A: Appendix G — Scalar State Evolution from Theorem 1(c)–(d) Limits -/

/-- Marginalization of a 2-argument integrand depending on coordinate `s` of a standard i.i.d.
Gaussian vector `(Fin (t + 1) → ℝ)` and an independent scalar coordinate distributed as `μ`. -/
theorem integral_pi_gaussianReal_prod_marginal {t : ℕ} (s : Fin (t + 1)) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (ψ : ℝ → ℝ → ℝ) (c : ℝ) :
    ∫ p : (Fin (t + 1) → ℝ) × ℝ, ψ (c * p.1 s) p.2
        ∂((Measure.pi fun _ : Fin (t + 1) ↦ gaussianReal 0 1).prod μ) =
      ∫ q : ℝ × ℝ, ψ (c * q.1) q.2 ∂((gaussianReal 0 1).prod μ) := by
  let ν : Measure (Fin t → ℝ) := Measure.pi fun _ : Fin t ↦ gaussianReal 0 1
  let e₁ : (Fin (t + 1) → ℝ) × ℝ ≃ᵐ (ℝ × (Fin t → ℝ)) × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ ℝ) s).prodCongr
      (MeasurableEquiv.refl ℝ)
  let e₂ : (ℝ × (Fin t → ℝ)) × ℝ ≃ᵐ (Fin t → ℝ) × (ℝ × ℝ) :=
    ((MeasurableEquiv.prodComm (α := ℝ) (β := Fin t → ℝ)).prodCongr
      (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodAssoc
  let e := e₁.trans e₂
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := Fin t → ℝ))
      ((gaussianReal 0 1).prod ν) (ν.prod (gaussianReal 0 1)) := by
    refine ⟨MeasurableEquiv.measurable _, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
    rw [Measure.map_apply (MeasurableEquiv.measurable _) (hA.prod hB),
      show ⇑(MeasurableEquiv.prodComm (α := ℝ) (β := Fin t → ℝ)) ⁻¹' (A ×ˢ B) = B ×ˢ A by
        ext ⟨a, b⟩; simp [MeasurableEquiv.prodComm],
      Measure.prod_prod, mul_comm]
  have hmp₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ gaussianReal 0 1) s).prod
    (MeasurePreserving.id μ)
  have hmp₂ := hswap.prod (MeasurePreserving.id μ)
  have hmp₃ := measurePreserving_prodAssoc ν (gaussianReal 0 1) μ
  have hmp_fun :
      (⇑e) = (⇑MeasurableEquiv.prodAssoc ∘ Prod.map (⇑MeasurableEquiv.prodComm) id) ∘
        Prod.map (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ ℝ) s)) id := by
    ext ⟨p, w⟩ <;> rfl
  have hmp : MeasurePreserving e ((Measure.pi fun _ : Fin (t + 1) ↦ gaussianReal 0 1).prod μ)
      (ν.prod ((gaussianReal 0 1).prod μ)) :=
    hmp_fun ▸ ((hmp₃.comp hmp₂).comp hmp₁)
  let h : ℝ × ℝ → ℝ := fun q ↦ ψ (c * q.1) q.2
  have he_eq : (fun p : (Fin (t + 1) → ℝ) × ℝ ↦ ψ (c * p.1 s) p.2) = fun p ↦ h (e p).2 := by
    ext ⟨p, w⟩; rfl
  rw [he_eq, hmp.integral_comp' (fun q : (Fin t → ℝ) × (ℝ × ℝ) ↦ h q.2)]
  by_cases hm : AEStronglyMeasurable h ((gaussianReal 0 1).prod μ)
  · have hsnd := measurePreserving_snd (μ := ν) (ν := (gaussianReal 0 1).prod μ)
    calc ∫ q : (Fin t → ℝ) × (ℝ × ℝ), h q.2 ∂(ν.prod ((gaussianReal 0 1).prod μ))
        = ∫ x : ℝ × ℝ, h x ∂((ν.prod ((gaussianReal 0 1).prod μ)).map Prod.snd) :=
          (integral_map measurable_snd.aemeasurable (by simpa [hsnd.map_eq] using hm)).symm
      _ = ∫ x : ℝ × ℝ, h x ∂((gaussianReal 0 1).prod μ) := by rw [hsnd.map_eq]
  · have hnot : ¬ AEStronglyMeasurable (fun q : (Fin t → ℝ) × (ℝ × ℝ) ↦ h q.2)
        (ν.prod ((gaussianReal 0 1).prod μ)) := by
      rintro ⟨g, hg_sm, h_ae⟩
      obtain ⟨y, hy⟩ := (Measure.ae_ae_of_ae_prod h_ae).exists
      exact hm ⟨fun x ↦ g (y, x), hg_sm.comp_measurable measurable_prodMk_left,
        hy.mono fun _ hxy ↦ hxy⟩
    rw [integral_undef (fun hi ↦ hnot hi.aestronglyMeasurable),
      integral_undef (fun hi ↦ hm hi.aestronglyMeasurable)]

/-- Evaluation of the single-coordinate squared Gaussian expectation
`∫ (c * p.1 s) ^ 2 = c ^ 2` under `(Measure.pi (fun _ ↦ gaussianReal 0 1)).prod μ`. -/
theorem integral_pi_gaussianReal_prod_sq_coord {t : ℕ} (c : ℝ) (s : Fin (t + 1))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∫ p : (Fin (t + 1) → ℝ) × ℝ, (c * p.1 s) ^ 2
        ∂((Measure.pi fun _ : Fin (t + 1) ↦ gaussianReal 0 1).prod μ) =
      c ^ 2 := by
  rw [integral_pi_gaussianReal_prod_marginal s (fun x _ ↦ x ^ 2) c]
  have hprod : ∫ q : ℝ × ℝ, (c * q.1) ^ 2 ∂((gaussianReal 0 1).prod μ) =
      (∫ z : ℝ, (c * z) ^ 2 ∂gaussianReal 0 1) * (∫ _ : ℝ, (1 : ℝ) ∂μ) := by
    simpa using integral_prod_mul (μ := gaussianReal 0 1) (ν := μ)
      (fun z : ℝ ↦ (c * z) ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
  rw [hprod, integral_const, probReal_univ, one_smul, mul_one]
  calc ∫ z : ℝ, (c * z) ^ 2 ∂gaussianReal 0 1
      = c ^ 2 * ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 := by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    _ = c ^ 2 := by
        have h1 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
          simpa using integral_sq_gaussianReal 0 1
        rw [h1, mul_one]

/-- Appendix G half 1 (`eq:SE` for $\tau_t^2$): from Theorem 1(c) `eq:h2` and the two
Theorem 1(d) limits at $\phi_h(\mathbf{v}_j^t) = (h_j^{t+1})^2$ and
$\phi_b(\mathbf{u}_i^t) = g_t(b_i^t, w_i)^2$, deduce
$\tau_t^2 = \mathbb{E}[g_t^2(\sigma_t Z, W)]$. -/
theorem seTauSq_step_of_amp_limits
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N_dim : ℕ → ℕ} {ρ : ℝ} {A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ}
    {q₀ x₀ : (N : ℕ) → Ω → Fin (N_dim N) → ℝ} {w : (N : ℕ) → Ω → Fin (n N) → ℝ}
    {f g : ℕ → ℝ → ℝ → ℝ} {μ_X0 μ_W : Measure ℝ}
    [IsProbabilityMeasure μ_X0] [IsProbabilityMeasure μ_W]
    (σ_t τ_t : ℝ) (t : ℕ)
    (h_eq_h2 : ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun N ↦ vecInner (ampH ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))
        (ampH ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))) atTop (𝓝 L) ∧
      Tendsto (fun N ↦ vecInner (ampM ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t)
        (ampM ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t)) atTop (𝓝 L))
    (h_bh : ∀ᵐ ω ∂P, Tendsto (fun N ↦ (N_dim N : ℝ)⁻¹ * ∑ j : Fin (N_dim N),
        (ampVecV ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t j (Fin.last t).castSucc) ^ 2)
      atTop (𝓝 (∫ p : (Fin (t + 1) → ℝ) × ℝ, (τ_t * p.1 (Fin.last t)) ^ 2
        ∂((Measure.pi fun _ : Fin (t + 1) ↦ gaussianReal 0 1).prod μ_X0))))
    (h_bb : ∀ᵐ ω ∂P, Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
        (g t (ampVecU ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t i (Fin.last t).castSucc)
          (ampVecU ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t i (Fin.last (t + 1)))) ^ 2)
      atTop (𝓝 (∫ p : (Fin (t + 1) → ℝ) × ℝ, (g t (σ_t * p.1 (Fin.last t)) p.2) ^ 2
        ∂((Measure.pi fun _ : Fin (t + 1) ↦ gaussianReal 0 1).prod μ_W)))) :
    τ_t ^ 2 = ∫ q : ℝ × ℝ, (g t (σ_t * q.1) q.2) ^ 2 ∂((gaussianReal 0 1).prod μ_W) := by
  obtain ⟨ω, ⟨L, hLH, hLM⟩, hV, hU⟩ := (h_eq_h2.and (h_bh.and h_bb)).exists
  have hV_id : (fun N ↦ (N_dim N : ℝ)⁻¹ * ∑ j : Fin (N_dim N),
      (ampVecV ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t j (Fin.last t).castSucc) ^ 2) =
      fun N ↦ vecInner (ampH ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))
        (ampH ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1)) := by
    ext N; simp [vecInner_def, ampVecV_castSucc, sq]
  have hU_id : (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
      (g t (ampVecU ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t i (Fin.last t).castSucc)
        (ampVecU ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t i (Fin.last (t + 1)))) ^ 2) =
      fun N ↦ vecInner (ampM ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t)
        (ampM ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t) := by
    ext N; simp [vecInner_def, ampVecU_castSucc, ampVecU_last, ampM_apply, sq]
  rw [hV_id] at hV; rw [hU_id] at hU
  have hL1 := tendsto_nhds_unique hLH hV
  have hL2 := tendsto_nhds_unique hLM hU
  rw [integral_pi_gaussianReal_prod_sq_coord τ_t (Fin.last t)] at hL1
  rw [integral_pi_gaussianReal_prod_marginal (Fin.last t) (fun x y ↦ (g t x y) ^ 2) σ_t] at hL2
  exact hL1.symm.trans hL2

/-- Appendix G half 2 (`eq:SE` for $\sigma_{t+1}^2$): from Theorem 1(c) `eq:b2` and the two
Theorem 1(d) limits at $\phi_b(\mathbf{u}_i^{t+1}) = (b_i^{t+1})^2$ and
$\phi_h(\mathbf{v}_j^t) = f_{t+1}(h_j^{t+1}, x_{0j})^2$, deduce
$\sigma_{t+1}^2 = \mathbb{E}[f_{t+1}^2(\tau_t Z, X_0)] / \rho$. -/
theorem seSigmaSq_succ_step_of_amp_limits
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N_dim : ℕ → ℕ} {ρ : ℝ}
    {A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ}
    {q₀ x₀ : (N : ℕ) → Ω → Fin (N_dim N) → ℝ} {w : (N : ℕ) → Ω → Fin (n N) → ℝ}
    {f g : ℕ → ℝ → ℝ → ℝ} {μ_X0 μ_W : Measure ℝ}
    [IsProbabilityMeasure μ_X0] [IsProbabilityMeasure μ_W]
    (σ_succ τ_t : ℝ) (t : ℕ)
    (h_eq_b2 : ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun N ↦ vecInner (ampB ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))
        (ampB ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))) atTop (𝓝 (L / ρ)) ∧
      Tendsto (fun N ↦ vecInner (ampQ ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))
        (ampQ ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))) atTop (𝓝 L))
    (h_bb : ∀ᵐ ω ∂P, Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
        (ampVecU ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1) i
          (Fin.last (t + 1)).castSucc) ^ 2)
      atTop (𝓝 (∫ p : (Fin (t + 2) → ℝ) × ℝ, (σ_succ * p.1 (Fin.last (t + 1))) ^ 2
        ∂((Measure.pi fun _ : Fin (t + 2) ↦ gaussianReal 0 1).prod μ_W))))
    (h_bh : ∀ᵐ ω ∂P, Tendsto (fun N ↦ (N_dim N : ℝ)⁻¹ * ∑ j : Fin (N_dim N),
        (f (t + 1) (ampVecV ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t j (Fin.last t).castSucc)
          (ampVecV ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t j (Fin.last (t + 1)))) ^ 2)
      atTop (𝓝 (∫ p : (Fin (t + 1) → ℝ) × ℝ, (f (t + 1) (τ_t * p.1 (Fin.last t)) p.2) ^ 2
        ∂((Measure.pi fun _ : Fin (t + 1) ↦ gaussianReal 0 1).prod μ_X0)))) :
    σ_succ ^ 2 =
      (∫ q : ℝ × ℝ, (f (t + 1) (τ_t * q.1) q.2) ^ 2 ∂((gaussianReal 0 1).prod μ_X0)) / ρ := by
  obtain ⟨ω, ⟨L, hLB, hLQ⟩, hU, hV⟩ := (h_eq_b2.and (h_bb.and h_bh)).exists
  have hU_id : (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
      (ampVecU ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1) i
        (Fin.last (t + 1)).castSucc) ^ 2) =
      fun N ↦ vecInner (ampB ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))
        (ampB ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1)) := by
    ext N; simp [vecInner_def, ampVecU_castSucc, sq]
  have hV_id : (fun N ↦ (N_dim N : ℝ)⁻¹ * ∑ j : Fin (N_dim N),
      (f (t + 1) (ampVecV ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t j (Fin.last t).castSucc)
        (ampVecV ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t j (Fin.last (t + 1)))) ^ 2) =
      fun N ↦ vecInner (ampQ ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))
        (ampQ ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1)) := by
    ext N; simp [vecInner_def, ampVecV_castSucc, ampVecV_last, ampQ_succ, sq]
  rw [hU_id] at hU; rw [hV_id] at hV
  have hL1 := tendsto_nhds_unique hLB hU
  have hL2 := tendsto_nhds_unique hLQ hV
  rw [integral_pi_gaussianReal_prod_sq_coord σ_succ (Fin.last (t + 1))] at hL1
  rw [integral_pi_gaussianReal_prod_marginal (Fin.last t) (fun x y ↦ (f (t + 1) x y) ^ 2)
    τ_t] at hL2
  rw [← hL1, hL2]

/-- Appendix G global induction (`eq:SE`): any nonnegative sequences `σ τ : ℕ → ℝ` with `σ 0 = σ₀`
satisfying the Theorem 1(c)–(d) marginal relations at every step `t : ℕ` coincide identically with
`seSigma`, `seSigmaSq`, `seTau`, and `seTauSq`. -/
theorem se_sequences_eq_seSigmaSq_seTauSq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N_dim : ℕ → ℕ} {σ₀ ρ : ℝ}
    {A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ}
    {q₀ x₀ : (N : ℕ) → Ω → Fin (N_dim N) → ℝ} {w : (N : ℕ) → Ω → Fin (n N) → ℝ}
    {f g : ℕ → ℝ → ℝ → ℝ} {μ_X0 μ_W : Measure ℝ}
    [IsProbabilityMeasure μ_X0] [IsProbabilityMeasure μ_W]
    {σ τ : ℕ → ℝ} (hσ₀ : σ 0 = σ₀) (hσ_nn : ∀ t, 0 ≤ σ (t + 1)) (hτ_nn : ∀ t, 0 ≤ τ t)
    (h_eq_h2 : ∀ t : ℕ, ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun N ↦ vecInner (ampH ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))
        (ampH ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))) atTop (𝓝 L) ∧
      Tendsto (fun N ↦ vecInner (ampM ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t)
        (ampM ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t)) atTop (𝓝 L))
    (h_eq_b2 : ∀ t : ℕ, ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun N ↦ vecInner (ampB ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))
        (ampB ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))) atTop (𝓝 (L / ρ)) ∧
      Tendsto (fun N ↦ vecInner (ampQ ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))
        (ampQ ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1))) atTop (𝓝 L))
    (h_bh_h : ∀ t : ℕ, ∀ᵐ ω ∂P, Tendsto (fun N ↦ (N_dim N : ℝ)⁻¹ * ∑ j : Fin (N_dim N),
        (ampVecV ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t j (Fin.last t).castSucc) ^ 2)
      atTop (𝓝 (∫ p : (Fin (t + 1) → ℝ) × ℝ, (τ t * p.1 (Fin.last t)) ^ 2
        ∂((Measure.pi fun _ : Fin (t + 1) ↦ gaussianReal 0 1).prod μ_X0))))
    (h_bb_g : ∀ t : ℕ, ∀ᵐ ω ∂P, Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
        (g t (ampVecU ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t i (Fin.last t).castSucc)
          (ampVecU ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t i (Fin.last (t + 1)))) ^ 2)
      atTop (𝓝 (∫ p : (Fin (t + 1) → ℝ) × ℝ, (g t (σ t * p.1 (Fin.last t)) p.2) ^ 2
        ∂((Measure.pi fun _ : Fin (t + 1) ↦ gaussianReal 0 1).prod μ_W))))
    (h_bb_b : ∀ t : ℕ, ∀ᵐ ω ∂P, Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
        (ampVecU ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g (t + 1) i
          (Fin.last (t + 1)).castSucc) ^ 2)
      atTop (𝓝 (∫ p : (Fin (t + 2) → ℝ) × ℝ, (σ (t + 1) * p.1 (Fin.last (t + 1))) ^ 2
        ∂((Measure.pi fun _ : Fin (t + 2) ↦ gaussianReal 0 1).prod μ_W))))
    (h_bh_f : ∀ t : ℕ, ∀ᵐ ω ∂P, Tendsto (fun N ↦ (N_dim N : ℝ)⁻¹ * ∑ j : Fin (N_dim N),
        (f (t + 1) (ampVecV ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t j (Fin.last t).castSucc)
          (ampVecV ρ (A N ω) (q₀ N ω) (x₀ N ω) (w N ω) f g t j (Fin.last (t + 1)))) ^ 2)
      atTop (𝓝 (∫ p : (Fin (t + 1) → ℝ) × ℝ, (f (t + 1) (τ t * p.1 (Fin.last t)) p.2) ^ 2
        ∂((Measure.pi fun _ : Fin (t + 1) ↦ gaussianReal 0 1).prod μ_X0)))) :
    ∀ t : ℕ,
      σ t = seSigma σ₀ ρ μ_X0 μ_W f g t ∧
      (σ t) ^ 2 = seSigmaSq σ₀ ρ μ_X0 μ_W f g t ∧
      τ t = seTau σ₀ ρ μ_X0 μ_W f g t ∧
      (τ t) ^ 2 = seTauSq σ₀ ρ μ_X0 μ_W f g t := by
  have hstep : ∀ t : ℕ,
      σ t = seSigma σ₀ ρ μ_X0 μ_W f g t ∧ (σ t) ^ 2 = seSigmaSq σ₀ ρ μ_X0 μ_W f g t := by
    intro t; induction t with
    | zero => exact ⟨hσ₀.trans (seSigma_zero ..).symm, by rw [hσ₀, seSigmaSq_zero]⟩
    | succ t ih =>
      have hτ_sq : (τ t) ^ 2 = seTauSq σ₀ ρ μ_X0 μ_W f g t := by
        rw [seTauSq_def, ← ih.1]
        exact seTauSq_step_of_amp_limits (σ t) (τ t) t (h_eq_h2 t) (h_bh_h t) (h_bb_g t)
      have hτ : τ t = seTau σ₀ ρ μ_X0 μ_W f g t := by
        rw [seTau_def, ← hτ_sq, Real.sqrt_sq (hτ_nn t)]
      have hσ_sq : (σ (t + 1)) ^ 2 = seSigmaSq σ₀ ρ μ_X0 μ_W f g (t + 1) := by
        rw [seSigmaSq_succ, ← hτ]
        exact seSigmaSq_succ_step_of_amp_limits (σ (t + 1)) (τ t) t
          (h_eq_b2 t) (h_bb_b t) (h_bh_f t)
      exact ⟨by rw [seSigma_succ, ← hσ_sq, Real.sqrt_sq (hσ_nn t)], hσ_sq⟩
  intro t
  have hτ_sq : (τ t) ^ 2 = seTauSq σ₀ ρ μ_X0 μ_W f g t := by
    rw [seTauSq_def, ← (hstep t).1]
    exact seTauSq_step_of_amp_limits (σ t) (τ t) t (h_eq_h2 t) (h_bh_h t) (h_bb_g t)
  exact ⟨(hstep t).1, (hstep t).2, by rw [seTau_def, ← hτ_sq, Real.sqrt_sq (hτ_nn t)], hτ_sq⟩

/-! ### Part B: Repaired Surrogate Covariance Tower and Frobenius-Projected Stability -/

/-- Recursive `((t + 1) × (t + 1))` Gaussian surrogate covariance matrix along coefficients
`β : (s : ℕ) → Fin (s + 1) → ℝ` and innovation scales `γ : ℕ → ℝ` starting from `σ₀ ^ 2`. -/
@[expose] noncomputable def surrogateCov (σ₀ : ℝ) (β : (s : ℕ) → Fin (s + 1) → ℝ)
    (γ : ℕ → ℝ) : (t : ℕ) → Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ
  | 0 => Matrix.of fun _ _ ↦ σ₀ ^ 2
  | t + 1 => extendCovMatrix (surrogateCov σ₀ β γ t) (β t) (γ t)

/-- Base equation for `surrogateCov`. -/
@[simp, grind =] theorem surrogateCov_zero (σ₀ : ℝ) (β : (s : ℕ) → Fin (s + 1) → ℝ)
    (γ : ℕ → ℝ) :
    surrogateCov σ₀ β γ 0 = Matrix.of fun _ _ : Fin 1 ↦ σ₀ ^ 2 := rfl

/-- Step equation for `surrogateCov`. -/
@[simp, grind =] theorem surrogateCov_succ (σ₀ : ℝ) (β : (s : ℕ) → Fin (s + 1) → ℝ)
    (γ : ℕ → ℝ) (t : ℕ) :
    surrogateCov σ₀ β γ (t + 1) = extendCovMatrix (surrogateCov σ₀ β γ t) (β t) (γ t) := rfl

/-- Every matrix `surrogateCov σ₀ β γ t` in the surrogate tower is positive semidefinite. -/
theorem posSemidef_surrogateCov (σ₀ : ℝ) (β : (s : ℕ) → Fin (s + 1) → ℝ) (γ : ℕ → ℝ)
    (t : ℕ) : (surrogateCov σ₀ β γ t).PosSemidef := by
  induction t with
  | zero =>
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i; fin_cases j; simp) fun x ↦ ?_
    rw [show star x ⬝ᵥ (surrogateCov σ₀ β γ 0).mulVec x = (σ₀ * x 0) ^ 2 by
      simp [dotProduct, Matrix.mulVec]; ring]
    exact sq_nonneg _
  | succ t ih => exact posSemidef_extendCovMatrix ih (β t) (γ t)

/-- Iterated partial-Gaussian expectation reducing a `(t + 2)`-variable test function `φ`
along `((β 0, γ 0), …, (β (t - 1), γ (t - 1)))` down to a `2`-variable function. -/
@[expose] noncomputable def iterTildePhi (β : (s : ℕ) → Fin (s + 1) → ℝ) (γ : ℕ → ℝ) :
    (t : ℕ) → ((Fin (t + 2) → ℝ) → ℝ) → ((Fin 2 → ℝ) → ℝ)
  | 0, φ => φ
  | t + 1, φ => iterTildePhi β γ t (tildePhi (β t) (γ t) φ)

/-- Base equation for `iterTildePhi`. -/
@[simp, grind =] theorem iterTildePhi_zero (β : (s : ℕ) → Fin (s + 1) → ℝ) (γ : ℕ → ℝ)
    (φ : (Fin 2 → ℝ) → ℝ) : iterTildePhi β γ 0 φ = φ := rfl

/-- Step equation for `iterTildePhi`. -/
@[simp, grind =] theorem iterTildePhi_succ (β : (s : ℕ) → Fin (s + 1) → ℝ) (γ : ℕ → ℝ)
    (t : ℕ) (φ : (Fin (t + 3) → ℝ) → ℝ) :
    iterTildePhi β γ (t + 1) φ = iterTildePhi β γ t (tildePhi (β t) (γ t) φ) := rfl

/-- Iterated `tildePhi` preserves measurability and the `IsControlledFunction` class. -/
theorem iterTildePhi_controlled_measurable (β : (s : ℕ) → Fin (s + 1) → ℝ) (γ : ℕ → ℝ) (t : ℕ)
    {φ : (Fin (t + 2) → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hmeas : Measurable φ) :
    IsControlledFunction (iterTildePhi β γ t φ) ∧ Measurable (iterTildePhi β γ t φ) := by
  induction t with
  | zero => exact ⟨hφ, hmeas⟩
  | succ t ih =>
    exact ih (hφ.tildePhi hmeas (β t) (γ t)) (measurable_tildePhi (β t) (γ t) hmeas)

/-- Iterated `tildePhi` preserves continuity for controlled functions. -/
@[fun_prop]
theorem continuous_iterTildePhi (β : (s : ℕ) → Fin (s + 1) → ℝ) (γ : ℕ → ℝ) (t : ℕ)
    {φ : (Fin (t + 2) → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hcont : Continuous φ) :
    Continuous (iterTildePhi β γ t φ) := by
  induction t with
  | zero => exact hcont
  | succ t ih =>
    exact ih (hφ.tildePhi hcont.measurable (β t) (γ t))
      (continuous_tildePhi (β t) (γ t) hφ hcont)

/-- Iterated `tildePhi` preserves continuity and the `IsControlledFunction` class. -/
theorem iterTildePhi_controlled_continuous (β : (s : ℕ) → Fin (s + 1) → ℝ) (γ : ℕ → ℝ) (t : ℕ)
    {φ : (Fin (t + 2) → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hcont : Continuous φ) :
    IsControlledFunction (iterTildePhi β γ t φ) ∧ Continuous (iterTildePhi β γ t φ) :=
  ⟨(iterTildePhi_controlled_measurable β γ t hφ hcont.measurable).1,
    continuous_iterTildePhi β γ t hφ hcont⟩

/-- Exact Fubini evaluation of `(multivariateGaussian 0 (surrogateCov σ₀ β γ t)).prod μ`
expectations via iterated 1D partial Gaussian expectations `iterTildePhi`. -/
theorem integral_surrogateCov_eq_iterated_tildePhi (σ₀ : ℝ) (β : (s : ℕ) → Fin (s + 1) → ℝ)
    (γ : ℕ → ℝ) (t : ℕ) {φ : (Fin (t + 2) → ℝ) → ℝ} (hφ : IsControlledFunction φ)
    (hmeas : Measurable φ) {μ : Measure ℝ}
    (hμ : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) μ) :
    ∫ q : EuclideanSpace ℝ (Fin (t + 1)) × ℝ, φ (Fin.snoc (WithLp.ofLp q.1) q.2)
        ∂((multivariateGaussian 0 (surrogateCov σ₀ β γ t)).prod μ) =
      ∫ p : ℝ × ℝ, iterTildePhi β γ t φ ![σ₀ * p.1, p.2] ∂((gaussianReal 0 1).prod μ) := by
  induction t with
  | zero =>
    rw [iterTildePhi_zero, surrogateCov_zero]
    exact integral_multivariateGaussian_fin_one_prod σ₀ hmeas hμ
  | succ t ih =>
    rw [iterTildePhi_succ, surrogateCov_succ,
      ← integral_tildePhi_multivariateGaussian_prod (posSemidef_surrogateCov σ₀ β γ t)
        (β t) (γ t) hφ hmeas hμ]
    exact ih (hφ.tildePhi hmeas (β t) (γ t)) (measurable_tildePhi (β t) (γ t) hmeas)

private noncomputable def expEnv {d : ℕ} (n k : ℕ) (x : Fin d → ℝ) : ℝ :=
  Real.exp ((n : ℝ) * vecLpSum (2 - ((k + 1 : ℝ)⁻¹)) x)

private lemma expEnv_exponent_ge_one (k : ℕ) : (1 : ℝ) ≤ 2 - ((k + 1 : ℝ)⁻¹) := by
  have hk : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hinv : (k + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  linarith

private lemma expEnv_exponent_lt_two (k : ℕ) : 2 - ((k + 1 : ℝ)⁻¹) < 2 := by
  have hpos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  linarith

private lemma continuous_expEnv {d : ℕ} (n k : ℕ) : Continuous (expEnv (d := d) n k) := by
  have hlam : (0 : ℝ) < 2 - ((k + 1 : ℝ)⁻¹) := by linarith [expEnv_exponent_ge_one k]
  change Continuous fun x : Fin d → ℝ ↦
    Real.exp ((n : ℝ) * ∑ i : Fin d, |x i| ^ (2 - ((k + 1 : ℝ)⁻¹)))
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    (continuous_abs.comp (continuous_apply i)).rpow_const fun _ ↦ Or.inr hlam.le))

private lemma isControlledFunction_expEnv {d : ℕ} (n k : ℕ) :
    IsControlledFunction (expEnv (d := d) n k) := by
  cases n with
  | zero => simpa [expEnv] using isControlledFunction_const 1
  | succ n =>
    simpa [expEnv, one_mul] using isControlledFunction_exp_vecLpSum (t := d) zero_lt_one
      (Nat.cast_pos.mpr (Nat.succ_pos n)) (expEnv_exponent_ge_one k) (expEnv_exponent_lt_two k)

private lemma isControlledFunction_compactlySupported {d : ℕ} (f : C_c(Fin d → ℝ, ℝ)) :
    IsControlledFunction (f : (Fin d → ℝ) → ℝ) := by
  let C : ℝ := ‖f.toBoundedContinuousFunction‖ + 1
  refine ⟨C, by positivity, 1, zero_lt_one, 1, le_rfl, one_lt_two, fun x ↦ ?_⟩
  have hfx : |f x| ≤ C := by
    have h := BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction x
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  have hexp : 1 ≤ Real.exp (1 * (vecL2Norm x) ^ (1 : ℝ)) := by
    rw [Real.rpow_one, one_mul]; exact Real.one_le_exp (vecL2Norm_nonneg x)
  calc |f x| ≤ C * 1 := by simpa using hfx
    _ ≤ C * Real.exp (1 * (vecL2Norm x) ^ (1 : ℝ)) := by gcongr

private noncomputable def cutoffBox {d : ℕ} (R : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, max 0 (min 1 (R + 1 - |x j|))

private lemma cutoffBox_nonneg {d : ℕ} (R : ℝ) (x : Fin d → ℝ) : 0 ≤ cutoffBox R x :=
  Finset.prod_nonneg fun _ _ ↦ le_max_left _ _

private lemma cutoffBox_le_one {d : ℕ} (R : ℝ) (x : Fin d → ℝ) : cutoffBox R x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ le_max_left _ _) fun _ _ ↦ max_le zero_le_one (min_le_left _ _)

private lemma continuous_cutoffBox {d : ℕ} (R : ℝ) : Continuous (cutoffBox (d := d) R) :=
  continuous_finsetProd _ fun j _ ↦
    continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_abs.comp (continuous_apply j))))

private lemma cutoffBox_eq_one_of_abs_le {d : ℕ} {R : ℝ} {x : Fin d → ℝ}
    (hx : ∀ j : Fin d, |x j| ≤ R) : cutoffBox R x = 1 :=
  Finset.prod_eq_one fun j _ ↦ by
    have hj := hx j
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma cutoffBox_eq_zero_of_notMem_pi {d : ℕ} {R : ℝ} {x : Fin d → ℝ}
    (hx : x ∉ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-(R + 1)) (R + 1)) :
    cutoffBox R x = 0 := by
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  have hlt : R + 1 < |x j| := by
    rcases lt_or_ge (x j) (-(R + 1)) with h1 | h1
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs (x j))
    · exact lt_of_lt_of_le (lt_of_not_ge fun hle ↦ hj ⟨h1, hle⟩) (le_abs_self (x j))
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma hasCompactSupport_mul_cutoffBox {d : ℕ} (φ : (Fin d → ℝ) → ℝ) (R : ℝ) :
    HasCompactSupport (fun x : Fin d → ℝ ↦ φ x * cutoffBox R x) := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-(R + 1)) (R + 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : Function.support (fun x : Fin d → ℝ ↦ φ x * cutoffBox R x) ⊆ K := by
    intro x hx; by_contra hnx
    simp only [Function.mem_support, ne_eq] at hx
    exact hx (by rw [cutoffBox_eq_zero_of_notMem_pi hnx, mul_zero])
  rw [hasCompactSupport_def]
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

private lemma exists_tail_bound_controlled {d : ℕ} {φ : (Fin d → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) :
    ∃ C₀ > 0, ∃ n₀ k₀ : ℕ,
      (∀ x : Fin d → ℝ, |φ x| ≤ C₀ * expEnv n₀ k₀ x) ∧
      (∀ (R : ℝ) (x : Fin d → ℝ),
        |φ x - φ x * cutoffBox R x| ≤ C₀ * Real.exp (-R) * expEnv n₀ k₀ x) := by
  rcases isControlledFunction_iff_vecLpSum.mp hφ with
    ⟨c₁, hc₁, c₂, hc₂, lam, hlam1, hlam2, hbound⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (sub_pos.mpr hlam2)
  let lam' : ℝ := 2 - ((k₀ + 1 : ℝ)⁻¹)
  have hlam'_ge : 1 ≤ lam' := expEnv_exponent_ge_one k₀
  have hlam_lt : lam < lam' := by dsimp [lam']; rw [one_div] at hk₀; linarith
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (c₂ + 1)
  let C₀ : ℝ := c₁ * Real.exp (c₂ * (d : ℝ) + 1)
  have hC₀ : 0 < C₀ := by positivity
  have hrpow_le : ∀ (u p q : ℝ), 0 ≤ u → 0 ≤ p → p ≤ q → u ^ p ≤ 1 + u ^ q := by
    intro u p q hu hp hpq
    rcases le_or_gt u 1 with hu1 | hu1
    · linarith [Real.rpow_le_one hu hu1 hp, Real.rpow_nonneg hu q]
    · linarith [Real.rpow_le_rpow_of_exponent_le hu1.le hpq]
  have hsum_le (x : Fin d → ℝ) : vecLpSum lam x ≤ (d : ℝ) + vecLpSum lam' x := by
    rw [vecLpSum_def, vecLpSum_def]
    calc ∑ i : Fin d, |x i| ^ lam
        ≤ ∑ i : Fin d, (1 + |x i| ^ lam') := Finset.sum_le_sum fun i _ ↦
          hrpow_le |x i| lam lam' (abs_nonneg _) (by linarith) hlam_lt.le
      _ = (d : ℝ) + ∑ i : Fin d, |x i| ^ lam' := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
  refine ⟨C₀, hC₀, n₀, k₀, fun x ↦ ?_, fun R x ↦ ?_⟩
  · have hexp_arg : c₂ * vecLpSum lam x ≤ (c₂ * (d : ℝ) + 1) + (n₀ : ℝ) * vecLpSum lam' x := by
      have h1 := mul_le_mul_of_nonneg_left (hsum_le x) hc₂.le
      have h2 := mul_le_mul_of_nonneg_right (by linarith : c₂ ≤ n₀) (vecLpSum_nonneg lam' x)
      linarith
    calc |φ x| ≤ c₁ * Real.exp (c₂ * vecLpSum lam x) := hbound x
      _ ≤ c₁ * Real.exp ((c₂ * (d : ℝ) + 1) + (n₀ : ℝ) * vecLpSum lam' x) := by gcongr
      _ = C₀ * expEnv n₀ k₀ x := by dsimp [C₀, expEnv, lam']; rw [Real.exp_add, ← mul_assoc]
  · by_cases hbox : ∀ j : Fin d, |x j| ≤ R
    · rw [cutoffBox_eq_one_of_abs_le hbox, mul_one, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hC₀.le (Real.exp_pos _).le) (Real.exp_pos _).le
    · push Not at hbox
      obtain ⟨j, hj⟩ := hbox
      have hsub_le : |φ x - φ x * cutoffBox R x| ≤ |φ x| := by
        rw [show φ x - φ x * cutoffBox R x = φ x * (1 - cutoffBox R x) by ring, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (cutoffBox_le_one R x))]
        exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [cutoffBox_nonneg R x])
      have htail_r : R < 1 + vecLpSum lam' x := by
        have hxj : |x j| ≤ 1 + |x j| ^ lam' := by
          simpa only [Real.rpow_one] using
            hrpow_le |x j| 1 lam' (abs_nonneg _) zero_le_one hlam'_ge
        have hxj2 : 1 + |x j| ^ lam' ≤ 1 + vecLpSum lam' x := by
          gcongr; exact rpow_abs_apply_le_vecLpSum lam' x j
        exact hj.trans_le (hxj.trans hxj2)
      have hexp_arg :
          c₂ * vecLpSum lam x ≤ (c₂ * (d : ℝ) + 1) + (-R) + (n₀ : ℝ) * vecLpSum lam' x := by
        have h1 := mul_le_mul_of_nonneg_left (hsum_le x) hc₂.le
        have h2 := mul_le_mul_of_nonneg_right hn₀ (vecLpSum_nonneg lam' x)
        linarith
      calc |φ x - φ x * cutoffBox R x| ≤ |φ x| := hsub_le
        _ ≤ c₁ * Real.exp (c₂ * vecLpSum lam x) := hbound x
        _ ≤ c₁ * Real.exp ((c₂ * (d : ℝ) + 1) + (-R) + (n₀ : ℝ) * vecLpSum lam' x) := by gcongr
        _ = C₀ * Real.exp (-R) * expEnv n₀ k₀ x := by
            dsimp [C₀, expEnv, lam']; rw [Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc]

private lemma tendsto_continuous_controlled_of_countable {d : ℕ} {m : ℕ → ℕ}
    (v : (N : ℕ) → Fin (m N) → Fin d → ℝ) {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {D : ℕ → C_c(Fin d → ℝ, ℝ)}
    (hD : ∀ f : C_c(Fin d → ℝ, ℝ), ∀ δ > 0, ∃ j : ℕ, ∀ x : Fin d → ℝ, |f x - D j x| ≤ δ)
    (hD_lim : ∀ j : ℕ, Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), D j (v N i)) atTop
      (𝓝 (∫ x : Fin d → ℝ, D j x ∂ν)))
    (hexp_int : ∀ n k : ℕ, Integrable (expEnv (d := d) n k) ν)
    (hexp_lim : ∀ n k : ℕ,
      Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), expEnv (d := d) n k (v N i)) atTop
        (𝓝 (∫ x : Fin d → ℝ, expEnv (d := d) n k x ∂ν))) :
    ∀ φ : (Fin d → ℝ) → ℝ, Continuous φ → IsControlledFunction φ →
      Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), φ (v N i)) atTop
        (𝓝 (∫ x : Fin d → ℝ, φ x ∂ν)) := by
  intro φ hcont hφ
  rcases exists_tail_bound_controlled hφ with ⟨C₀, hC₀, n₀, k₀, hle_all, htail⟩
  have hφ_int : Integrable φ ν :=
    ((hexp_int n₀ k₀).const_mul C₀).mono' hcont.measurable.aestronglyMeasurable
      (ae_of_all ν fun x ↦ by rw [Real.norm_eq_abs]; exact hle_all x)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let E : ℝ := ∫ x : Fin d → ℝ, expEnv (d := d) n₀ k₀ x ∂ν
  have hE_nn : 0 ≤ E := integral_nonneg fun x ↦ (Real.exp_pos _).le
  let M₀ : ℝ := C₀ * (E + 1)
  have hM₀_pos : 0 < M₀ := by positivity
  let R : ℝ := Real.log (6 * M₀ / ε) + 1
  have hR_bound : C₀ * Real.exp (-R) * (E + 1) < ε / 6 := by
    have ha_pos : 0 < 6 * M₀ / ε := by positivity
    have hexp_gt : 6 * M₀ / ε < Real.exp R := by
      simpa [R, Real.exp_log ha_pos] using Real.exp_lt_exp.mpr (lt_add_one (Real.log (6 * M₀ / ε)))
    have hmul : M₀ * Real.exp (-R) < ε / 6 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos R)]
      have h1 := (div_lt_iff₀ hε).mp hexp_gt
      linarith
    simpa [M₀, mul_assoc, mul_comm (E + 1)] using hmul
  let Φ_R : C_c(Fin d → ℝ, ℝ) :=
    ⟨⟨fun x ↦ φ x * cutoffBox R x, hcont.mul (continuous_cutoffBox R)⟩,
      hasCompactSupport_mul_cutoffBox φ R⟩
  have hΦ_R_coe : ∀ x, (Φ_R : (Fin d → ℝ) → ℝ) x = φ x * cutoffBox R x := fun _ ↦ rfl
  let δ : ℝ := ε / (6 * (ν.real Set.univ + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨j, hj⟩ := hD Φ_R δ hδ_pos
  have hM_delta : ν.real Set.univ * δ ≤ ε / 6 :=
    calc ν.real Set.univ * δ
        ≤ (ν.real Set.univ + 1) * (ε / (6 * (ν.real Set.univ + 1))) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ_pos.le
      _ = ε / 6 := by field_simp
  have hδ_le : δ ≤ ε / 6 :=
    calc δ = 1 * (ε / (6 * (ν.real Set.univ + 1))) := (one_mul _).symm
      _ ≤ (ν.real Set.univ + 1) * (ε / (6 * (ν.real Set.univ + 1))) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ENNReal.toReal_nonneg) hδ_pos.le
      _ = ε / 6 := by field_simp
  have hint_tail : |∫ x : Fin d → ℝ, φ x ∂ν - ∫ x : Fin d → ℝ, Φ_R x ∂ν| < ε / 6 := by
    rw [← integral_sub hφ_int Φ_R.integrable]
    calc |∫ x : Fin d → ℝ, (φ x - Φ_R x) ∂ν|
        ≤ ∫ x : Fin d → ℝ, |φ x - Φ_R x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ x : Fin d → ℝ, C₀ * Real.exp (-R) * expEnv (d := d) n₀ k₀ x ∂ν :=
          integral_mono (hφ_int.sub Φ_R.integrable).abs ((hexp_int n₀ k₀).const_mul _)
            fun x ↦ by simpa only [hΦ_R_coe] using htail R x
      _ = C₀ * Real.exp (-R) * E := by rw [integral_const_mul]
      _ ≤ C₀ * Real.exp (-R) * (E + 1) := by gcongr; linarith
      _ < ε / 6 := hR_bound
  have hint_dense : |∫ x : Fin d → ℝ, Φ_R x ∂ν - ∫ x : Fin d → ℝ, D j x ∂ν| ≤ ε / 6 := by
    rw [← integral_sub Φ_R.integrable (D j).integrable]
    calc |∫ x : Fin d → ℝ, (Φ_R x - D j x) ∂ν|
        ≤ ∫ x : Fin d → ℝ, |Φ_R x - D j x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin d → ℝ, δ ∂ν :=
          integral_mono (Φ_R.integrable.sub (D j).integrable).abs (integrable_const δ) hj
      _ = ν.real Set.univ * δ := by simp [MeasureTheory.integral_const]
      _ ≤ ε / 6 := hM_delta
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (((tendsto_order.mp (hexp_lim n₀ k₀)).2 (E + 1) (by linarith)).mono fun _ h ↦ h.le)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hD_lim j) (ε / 6) (by positivity)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have havg_tail : |(m N : ℝ)⁻¹ * ∑ i : Fin (m N), φ (v N i) -
      (m N : ℝ)⁻¹ * ∑ i : Fin (m N), Φ_R (v N i)| < ε / 6 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc (m N : ℝ)⁻¹ * |∑ i : Fin (m N), (φ (v N i) - Φ_R (v N i))|
        ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), |φ (v N i) - Φ_R (v N i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), C₀ * Real.exp (-R) * expEnv (d := d) n₀ k₀ (v N i) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ by simpa only [hΦ_R_coe] using htail R (v N i))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = C₀ * Real.exp (-R) * ((m N : ℝ)⁻¹ * ∑ i : Fin (m N), expEnv (d := d) n₀ k₀ (v N i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ C₀ * Real.exp (-R) * (E + 1) := by gcongr; exact hN₁ N (le_trans (le_max_left _ _) hN)
      _ < ε / 6 := hR_bound
  have havg_dense : |(m N : ℝ)⁻¹ * ∑ i : Fin (m N), Φ_R (v N i) -
      (m N : ℝ)⁻¹ * ∑ i : Fin (m N), D j (v N i)| ≤ ε / 6 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hm_inv : (m N : ℝ)⁻¹ * (m N : ℝ) ≤ 1 := by
      cases hm : m N with
      | zero => simp
      | succ k => rw [inv_mul_cancel₀ (by positivity)]
    calc (m N : ℝ)⁻¹ * |∑ i : Fin (m N), (Φ_R (v N i) - D j (v N i))|
        ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), |Φ_R (v N i) - D j (v N i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (m N : ℝ)⁻¹ * ∑ _ : Fin (m N), δ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hj (v N i))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (m N : ℝ)⁻¹ * (m N : ℝ) * δ := by simp [Finset.sum_const]; ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hm_inv hδ_pos.le
      _ ≤ ε / 6 := by simpa using hδ_le
  have hDj_N : |(m N : ℝ)⁻¹ * ∑ i : Fin (m N), D j (v N i) - ∫ x : Fin d → ℝ, D j x ∂ν| < ε / 6 :=
    by simpa [Real.dist_eq] using hN₂ N (le_trans (le_max_right _ _) hN)
  rw [Real.dist_eq]
  have h1 := abs_sub_le ((m N : ℝ)⁻¹ * ∑ i : Fin (m N), φ (v N i))
    ((m N : ℝ)⁻¹ * ∑ i : Fin (m N), Φ_R (v N i)) (∫ x : Fin d → ℝ, φ x ∂ν)
  have h2 := abs_sub_le ((m N : ℝ)⁻¹ * ∑ i : Fin (m N), Φ_R (v N i))
    ((m N : ℝ)⁻¹ * ∑ i : Fin (m N), D j (v N i)) (∫ x : Fin d → ℝ, φ x ∂ν)
  have h3 := abs_sub_le ((m N : ℝ)⁻¹ * ∑ i : Fin (m N), D j (v N i))
    (∫ x : Fin d → ℝ, D j x ∂ν) (∫ x : Fin d → ℝ, φ x ∂ν)
  have h4 := abs_sub_le (∫ x : Fin d → ℝ, D j x ∂ν) (∫ x : Fin d → ℝ, Φ_R x ∂ν)
    (∫ x : Fin d → ℝ, φ x ∂ν)
  rw [abs_sub_comm (∫ x, D j x ∂ν) (∫ x, Φ_R x ∂ν),
    abs_sub_comm (∫ x, Φ_R x ∂ν) (∫ x, φ x ∂ν)] at h4
  linarith

private lemma continuous_snoc_ofLp {t : ℕ} :
    Continuous (fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦
      (Fin.snoc (WithLp.ofLp q.1) q.2 : Fin (t + 1) → ℝ)) := by
  refine continuous_pi fun i ↦ i.lastCases ?_ fun j ↦ ?_
  · simp only [Fin.snoc_last]; exact continuous_snd
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)

private noncomputable def countableTestFamily {d : ℕ} (D : ℕ → C_c(Fin d → ℝ, ℝ)) :
    ℕ → (Fin d → ℝ) → ℝ := fun r ↦
  if r % 2 = 0 then D (r / 2) else let nk := Nat.unpair (r / 2); expEnv nk.1 nk.2

private lemma isControlledFunction_countableTestFamily {d : ℕ} (D : ℕ → C_c(Fin d → ℝ, ℝ))
    (r : ℕ) : IsControlledFunction (countableTestFamily D r) := by
  dsimp [countableTestFamily]; split_ifs
  · exact isControlledFunction_compactlySupported _
  · exact isControlledFunction_expEnv _ _

private lemma continuous_countableTestFamily {d : ℕ} (D : ℕ → C_c(Fin d → ℝ, ℝ)) (r : ℕ) :
    Continuous (countableTestFamily D r) := by
  dsimp [countableTestFamily]; split_ifs
  · exact (D _).continuous
  · exact continuous_expEnv _ _

private lemma countableTestFamily_even {d : ℕ} (D : ℕ → C_c(Fin d → ℝ, ℝ)) (j : ℕ) :
    countableTestFamily D (2 * j) = D j := by simp [countableTestFamily]

private lemma countableTestFamily_odd {d : ℕ} (D : ℕ → C_c(Fin d → ℝ, ℝ)) (n k : ℕ) :
    countableTestFamily D (2 * Nat.pair n k + 1) = expEnv n k := by
  have hmod : (2 * Nat.pair n k + 1) % 2 = 1 := by omega
  have hdiv : (2 * Nat.pair n k + 1) / 2 = Nat.pair n k := by omega
  simp [countableTestFamily, hmod, hdiv]

/-- Stepwise conditional-Gaussian SLLN along the surrogate covariance tower `surrogateCov`. -/
theorem ae_tendsto_surrogate_step
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℕ} {m : ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hm_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (m N : ℝ))
    (Z : (N : ℕ) → Fin (m N) → Ω → ℝ)
    (hZ_law : ∀ N i, HasLaw (Z N i) (gaussianReal 0 1) P)
    (hZ_indep : ∀ N, iIndepFun (Z N) P)
    (u : (N : ℕ) → Fin (m N) → Fin (t + 2) → ℝ)
    (σ₀ : ℝ) (β : (s : ℕ) → Fin (s + 1) → ℝ) (γ : ℕ → ℝ)
    {μ : Measure ℝ}
    (hμ : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) μ)
    (hu_lim : ∀ ψ : (Fin (t + 2) → ℝ) → ℝ, Continuous ψ → IsControlledFunction ψ →
      Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ψ (u N i)) atTop
        (𝓝 (∫ p : EuclideanSpace ℝ (Fin (t + 1)) × ℝ,
          ψ (Fin.snoc (WithLp.ofLp p.1) p.2)
            ∂((multivariateGaussian 0 (surrogateCov σ₀ β γ t)).prod μ)))) :
    ∀ᵐ ω ∂P, ∀ φ : (Fin (t + 3) → ℝ) → ℝ, Continuous φ → IsControlledFunction φ →
      Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
          φ (tildeVec (β t) (γ t) (u N i) (Z N i ω))) atTop
        (𝓝 (∫ q : EuclideanSpace ℝ (Fin (t + 2)) × ℝ,
          φ (Fin.snoc (WithLp.ofLp q.1) q.2)
            ∂((multivariateGaussian 0 (surrogateCov σ₀ β γ (t + 1))).prod μ))) := by
  have : IsFiniteMeasure μ := by
    have h1 := (hμ _ (isControlledFunction_const 1) measurable_const).hasFiniteIntegral
    simp only [HasFiniteIntegral, eNorm_one, lintegral_const, one_mul] at h1
    exact ⟨h1⟩
  let g_snoc : EuclideanSpace ℝ (Fin (t + 2)) × ℝ → (Fin (t + 3) → ℝ) :=
    fun q ↦ Fin.snoc (WithLp.ofLp q.1) q.2
  have hg_meas : Measurable g_snoc := continuous_snoc_ofLp.measurable
  let ν_prod : Measure (EuclideanSpace ℝ (Fin (t + 2)) × ℝ) :=
    (multivariateGaussian 0 (surrogateCov σ₀ β γ (t + 1))).prod μ
  let ν : Measure (Fin (t + 3) → ℝ) := ν_prod.map g_snoc
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map ν_prod g_snoc
  have hint_eq (f : (Fin (t + 3) → ℝ) → ℝ) (hf : Measurable f) :
      ∫ x : Fin (t + 3) → ℝ, f x ∂ν = ∫ q, f (g_snoc q) ∂ν_prod :=
    integral_map hg_meas.aemeasurable hf.aestronglyMeasurable
  have hexp_int (n k : ℕ) : Integrable (expEnv (d := t + 3) n k) ν :=
    (integrable_map_measure (continuous_expEnv n k).measurable.aestronglyMeasurable
      hg_meas.aemeasurable).mpr
      ((isControlledFunction_expEnv n k).integrable_multivariateGaussian_prod
        (continuous_expEnv n k).measurable 0 (surrogateCov σ₀ β γ (t + 1)) hμ)
  obtain ⟨D, hD⟩ := exists_countable_dense_compactlySupported (α := Fin (t + 3) → ℝ)
  have hae := ae_tendsto_forall_tildeVec_eq_integral hc₀ hm_lin Z hZ_law hZ_indep u (β t) (γ t)
    (posSemidef_surrogateCov σ₀ β γ t) hμ (fun ψ hψ hψc ↦ hu_lim ψ hψc hψ)
    (countableTestFamily D) (isControlledFunction_countableTestFamily D)
    (continuous_countableTestFamily D)
  refine hae.mono fun ω hω φ hcont hφ ↦ ?_
  have hD_lim (j : ℕ) : Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
      D j (tildeVec (β t) (γ t) (u N i) (Z N i ω))) atTop (𝓝 (∫ x, D j x ∂ν)) := by
    have hspec := hω (2 * j)
    rwa [countableTestFamily_even, ← surrogateCov_succ,
      ← hint_eq (D j) (D j).continuous.measurable] at hspec
  have hexp_lim (n k : ℕ) : Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
      expEnv n k (tildeVec (β t) (γ t) (u N i) (Z N i ω))) atTop (𝓝 (∫ x, expEnv n k x ∂ν)) := by
    have hspec := hω (2 * Nat.pair n k + 1)
    rwa [countableTestFamily_odd, ← surrogateCov_succ,
      ← hint_eq (expEnv n k) (continuous_expEnv n k).measurable] at hspec
  have hlim := tendsto_continuous_controlled_of_countable
    (fun N i ↦ tildeVec (β t) (γ t) (u N i) (Z N i ω))
    (fun f δ hδ ↦ let ⟨_, _, _, h⟩ := hD f; let ⟨j, _, hj⟩ := h δ hδ; ⟨j, hj⟩)
    hD_lim hexp_int hexp_lim φ hcont hφ
  rwa [hint_eq φ hcont.measurable] at hlim

/-- Unconditional non-vacuity witness for `ae_tendsto_surrogate_step` at `t = 0`: there exist
linearly growing sample sizes, a sequence `u : (N : ℕ) → Fin (m N) → Fin 2 → ℝ`, nonzero
parameters `σ₀`, `γ 0`, `β 1`, and a controlled-integrable measure `μ` satisfying every
standing and empirical-convergence hypothesis of `ae_tendsto_surrogate_step`. -/
theorem exists_ae_tendsto_surrogate_step_nonvacuous :
    ∃ (m : ℕ → ℕ) (c₀ : ℝ) (u : (N : ℕ) → Fin (m N) → Fin 2 → ℝ)
      (σ₀ : ℝ) (β : (s : ℕ) → Fin (s + 1) → ℝ) (γ : ℕ → ℝ) (μ : Measure ℝ),
      0 < c₀ ∧ (∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (m N : ℝ)) ∧
      σ₀ ≠ 0 ∧ γ 0 ≠ 0 ∧ β 1 ≠ 0 ∧
      (∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
        Integrable (fun w : ℝ ↦ ψ ![w]) μ) ∧
      (∀ ψ : (Fin 2 → ℝ) → ℝ, Continuous ψ → IsControlledFunction ψ →
        Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ψ (u N i)) atTop
          (𝓝 (∫ p : EuclideanSpace ℝ (Fin 1) × ℝ,
            ψ (Fin.snoc (WithLp.ofLp p.1) p.2)
              ∂((multivariateGaussian 0 (surrogateCov σ₀ β γ 0)).prod μ)))) := by
  let m : ℕ → ℕ := fun N ↦ 2 * (N + 1)
  let β : (s : ℕ) → Fin (s + 1) → ℝ := fun _ _ ↦ 1
  let γ : ℕ → ℝ := fun _ ↦ 1
  let w : (N : ℕ) → Fin (m N) → ℝ := fun _ i ↦ if Even i.val then 1 else -1
  let P_row (N : ℕ) : Measure (Fin (m N) → ℝ) := Measure.pi fun _ : Fin (m N) ↦ gaussianReal 0 1
  let Ω : Type := (N : ℕ) → Fin (m N) → ℝ
  let P : Measure Ω := Measure.infinitePi P_row
  let Z₀ : (N : ℕ) → Fin (m N) → Ω → ℝ := fun N i ω ↦ ω N i
  have hm_lin : ∀ᶠ N : ℕ in atTop, (1 : ℝ) * (N : ℝ) ≤ (m N : ℝ) :=
    Eventually.of_forall fun N ↦ by
      rw [one_mul]; exact_mod_cast (by omega : N ≤ 2 * (N + 1))
  have hZ₀_law (N : ℕ) (i : Fin (m N)) : HasLaw (Z₀ N i) (gaussianReal 0 1) P := by
    have hmp : MeasurePreserving (Z₀ N i) P (gaussianReal 0 1) :=
      (measurePreserving_eval _ i).comp (measurePreserving_eval_infinitePi P_row N)
    exact ⟨hmp.aemeasurable, hmp.map_eq⟩
  have hZ₀_indep (N : ℕ) : iIndepFun (Z₀ N) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hZ₀_law N i).aemeasurable)]
    rw [show (fun ω i ↦ Z₀ N i ω) = fun ω ↦ ω N from rfl,
      (measurePreserving_eval_infinitePi P_row N).map_eq]
    exact congrArg Measure.pi (funext fun i ↦ (hZ₀_law N i).map_eq.symm)
  have hμ : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun x : ℝ ↦ ψ ![x]) rademacherMeasure :=
    fun _ _ _ ↦ integrable_rademacherMeasure _
  have hw_lim : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Continuous ψ →
      Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ψ ![w N i]) atTop
        (𝓝 (∫ x : ℝ, ψ ![x] ∂rademacherMeasure)) := by
    intro ψ _ _
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ ?_)
    let e : Fin (N + 1) × Fin 2 ≃ Fin (m N) :=
      { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by dsimp [m]; omega⟩
        invFun := fun i ↦
          ⟨⟨i.val / 2, by have hi := i.isLt; dsimp [m] at hi; omega⟩, ⟨i.val % 2, by omega⟩⟩
        left_inv := fun ⟨⟨k, hk⟩, ⟨j, hj⟩⟩ ↦ by ext <;> simp <;> omega
        right_inv := fun ⟨i, hi⟩ ↦ by ext; simp; omega }
    have hsum : ∑ i : Fin (m N), ψ ![w N i] = ((N : ℝ) + 1) * (ψ ![1] + ψ ![-1]) := by
      rw [← Fintype.sum_equiv e (fun p ↦ ψ ![w N (e p)]) (fun i ↦ ψ ![w N i]) fun _ ↦ rfl,
        Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      have hpair (k : Fin (N + 1)) : ψ ![w N (e (k, 0))] + ψ ![w N (e (k, 1))] =
          ψ ![1] + ψ ![-1] := by
        have h0 : Even (e (k, 0)).val := by simp [e]
        have h1 : ¬ Even (e (k, 1)).val := by simp [e]
        simp only [w, h0, h1, ↓reduceIte]
      simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    dsimp only
    rw [integral_rademacherMeasure, smul_eq_mul, smul_eq_mul, hsum]
    have hNp : (N : ℝ) + 1 ≠ 0 := by positivity
    have hm_cast : (m N : ℝ) = 2 * ((N : ℝ) + 1) := by simp only [m]; push_cast; ring
    rw [hm_cast]; field_simp [hNp]; ring
  obtain ⟨D, hD⟩ := exists_countable_dense_compactlySupported (α := Fin 2 → ℝ)
  have hae := ae_tendsto_forall_pair_eq_integral zero_lt_one hm_lin Z₀ hZ₀_law hZ₀_indep
    w 1 hμ hw_lim (countableTestFamily D) (isControlledFunction_countableTestFamily D)
    (continuous_countableTestFamily D)
  obtain ⟨ω₀, hω₀⟩ := hae.exists
  let u : (N : ℕ) → Fin (m N) → Fin 2 → ℝ := fun N i ↦ ![1 * Z₀ N i ω₀, w N i]
  let g_snoc : EuclideanSpace ℝ (Fin 1) × ℝ → (Fin 2 → ℝ) :=
    fun p ↦ Fin.snoc (WithLp.ofLp p.1) p.2
  have hg_meas : Measurable g_snoc := continuous_snoc_ofLp.measurable
  let ν_prod : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    (multivariateGaussian 0 (surrogateCov 1 β γ 0)).prod rademacherMeasure
  let ν : Measure (Fin 2 → ℝ) := ν_prod.map g_snoc
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map ν_prod g_snoc
  have hint_eq (f : (Fin 2 → ℝ) → ℝ) (hf : Measurable f) :
      ∫ x : Fin 2 → ℝ, f x ∂ν = ∫ p, f (g_snoc p) ∂ν_prod :=
    integral_map hg_meas.aemeasurable hf.aestronglyMeasurable
  have hint_pair (f : (Fin 2 → ℝ) → ℝ) (hf : Measurable f) :
      ∫ p : ℝ × ℝ, f ![1 * p.1, p.2] ∂((gaussianReal 0 1).prod rademacherMeasure) =
        ∫ x : Fin 2 → ℝ, f x ∂ν := by
    rw [hint_eq f hf]; dsimp only [ν_prod]; rw [surrogateCov_zero]
    exact (integral_multivariateGaussian_fin_one_prod 1 hf hμ).symm
  have hexp_int (n k : ℕ) : Integrable (expEnv (d := 2) n k) ν :=
    (integrable_map_measure (continuous_expEnv n k).measurable.aestronglyMeasurable
      hg_meas.aemeasurable).mpr
      ((isControlledFunction_expEnv n k).integrable_multivariateGaussian_prod
        (continuous_expEnv n k).measurable 0 (surrogateCov 1 β γ 0) hμ)
  have hD_lim (j : ℕ) : Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), D j (u N i)) atTop
      (𝓝 (∫ x : Fin 2 → ℝ, D j x ∂ν)) := by
    have hspec := hω₀ (2 * j)
    rwa [countableTestFamily_even, hint_pair (D j) (D j).continuous.measurable] at hspec
  have hexp_lim (n k : ℕ) : Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
      expEnv (d := 2) n k (u N i)) atTop (𝓝 (∫ x : Fin 2 → ℝ, expEnv (d := 2) n k x ∂ν)) := by
    have hspec := hω₀ (2 * Nat.pair n k + 1)
    rwa [countableTestFamily_odd, hint_pair (expEnv n k) (continuous_expEnv n k).measurable] at
      hspec
  have hu_lim : ∀ ψ : (Fin 2 → ℝ) → ℝ, Continuous ψ → IsControlledFunction ψ →
      Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ψ (u N i)) atTop
        (𝓝 (∫ p : EuclideanSpace ℝ (Fin 1) × ℝ, ψ (Fin.snoc (WithLp.ofLp p.1) p.2) ∂ν_prod)) :=
    fun ψ hψ_cont hψ_ctrl ↦ by
      have hgoal := tendsto_continuous_controlled_of_countable u
        (fun f δ hδ ↦ let ⟨_, _, _, h⟩ := hD f; let ⟨j, _, hj⟩ := h δ hδ; ⟨j, hj⟩)
        hD_lim hexp_int hexp_lim ψ hψ_cont hψ_ctrl
      rwa [hint_eq ψ hψ_cont.measurable] at hgoal
  exact ⟨m, 1, u, 1, β, γ, rademacherMeasure, one_pos, hm_lin, one_ne_zero, one_ne_zero,
    fun h ↦ one_ne_zero (congrFun h 0), hμ, hu_lim⟩

private lemma tendsto_vecSecondMoment_linComb_basis {d : ℕ} {m : ℕ → ℕ}
    (H : (N : ℕ) → Matrix (Fin (m N)) (Fin d) ℝ)
    {G_lim : Matrix (Fin d) (Fin d) ℝ}
    (hG : Tendsto (fun N ↦ gramMatrix (H N)) atTop (𝓝 G_lim))
    {c : ℕ → Fin d → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun N ↦ vecSecondMoment ((H N).mulVec (c N))) atTop (𝓝 0) := by
  have hlin (N : ℕ) : (H N).mulVec (c N) = linCombVec (c N) (fun r i ↦ H N i r) := by
    ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  simp_rw [hlin]
  refine tendsto_vecSecondMoment_linCombVec_zero (L := fun r ↦ G_lim r r)
    (fun r ↦ (continuous_apply r).tendsto 0 |>.comp hc) (fun r ↦ ?_)
  have hgr : Tendsto (fun N ↦ (gramMatrix (H N)) r r) atTop (𝓝 (G_lim r r)) :=
    ((continuous_apply r).tendsto (G_lim r)).comp
      ((continuous_apply r).tendsto G_lim |>.comp hG)
  simpa [gramMatrix_apply] using hgr

private lemma vecSecondMoment_sub_le_two_mul {m : ℕ} (u v : Fin m → ℝ) :
    vecSecondMoment (u - v) ≤ 2 * vecSecondMoment u + 2 * vecSecondMoment v := by
  have hpt (i : Fin m) : (u i - v i) ^ 2 ≤ 2 * (u i) ^ 2 + 2 * (v i) ^ 2 := by
    nlinarith [sq_nonneg (u i + v i)]
  have hle : ∑ i : Fin m, (u i - v i) ^ 2 ≤
      2 * ∑ i : Fin m, (u i) ^ 2 + 2 * ∑ i : Fin m, (v i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hpt i
  have hm0 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
  rw [vecSecondMoment_def, vecSecondMoment_def, vecSecondMoment_def]
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, (u i - v i) ^ 2
      ≤ (m : ℝ)⁻¹ * (2 * ∑ i : Fin m, (u i) ^ 2 + 2 * ∑ i : Fin m, (v i) ^ 2) :=
        mul_le_mul_of_nonneg_left hle hm0
    _ = 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, (u i) ^ 2) +
          2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, (v i) ^ 2) := by ring

/-- Repaired Step 3a stability bridge for order-2 pseudo-Lipschitz test functions on the
Frobenius-projected AMP update `A_proj * q^{t+1} - λ_{t+1} m^t` (`eq:3.1`, `tendsto_onsagerB`,
`colProj` vanishing, and `tendsto_avg_pseudoLipschitz_two_sub_zero`). -/
theorem ae_tendsto_avg_pseudoLipschitz_frobenius_ampQ_succ
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℕ} {n N_dim : ℕ → ℕ} {ρ α M_bd C_q C_w c₀ : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ))
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A₀ : (N : ℕ) → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (A_tilde : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA_tilde : ∀ N, IsIndependentMeasurementMatrix P α M_bd (A_tilde N))
    (q₀ x₀ : (N : ℕ) → Fin (N_dim N) → ℝ) (w : (N : ℕ) → Fin (n N) → ℝ)
    (f g : ℕ → ℝ → ℝ → ℝ)
    {G_M : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ}
    (hG_M : Tendsto (fun N ↦
      gramMatrix (ampMatM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))) atTop (𝓝 G_M))
    (hG_M_unit : IsUnit G_M.det)
    (hM_det : ∀ᶠ N in atTop,
      IsUnit ((ampMatM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))ᵀ *
        ampMatM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)).det)
    (hQ_det : ∀ᶠ N in atTop,
      IsUnit ((ampMatQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))ᵀ *
        ampMatQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)).det)
    (hq_perp_bdd : ∀ᶠ N in atTop,
      vecInner (projPerp (ampMatQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))
        (ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)))
        (projPerp (ampMatQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))
          (ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))) ≤ C_q)
    (honsager : Tendsto (fun N ↦
      onsagerVecB (t := t) ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g) atTop (𝓝 0))
    (hu_bdd : ∀ᵐ ω ∂P, ∃ C_u : ℝ, ∀ᶠ N in atTop,
      (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
        ((∑ j : Fin (t + 1), projCoeffs (ampMatQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))
            (ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)) j •
            ampB ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g j.val) i +
          ((A_tilde N ω).mulVec (projPerp (ampMatQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))
            (ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)))) i) ^ 2 ≤ C_u)
    (hw_bdd : ∀ᶠ N in atTop, vecSecondMoment (w N) ≤ C_w)
    {φ : (Fin 2 → ℝ) → ℝ} (hφ : IsPseudoLipschitz 2 φ) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦
      let M := ampMatM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)
      let Q := ampMatQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)
      let X := ampMatX ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)
      let Y := ampMatY ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)
      let A_proj := affineMatrixProj M Q X Y (A_tilde N ω)
      let b_proj := A_proj.mulVec (ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)) -
        ampLambda ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1) •
          ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t
      let β := projCoeffs Q (ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))
      let q_perp := projPerp Q (ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))
      let b_ideal := (∑ j : Fin (t + 1), β j • ampB ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g j.val) +
        (A_tilde N ω).mulVec q_perp
      (n N : ℝ)⁻¹ * ∑ i : Fin (n N), (φ ![b_proj i, w N i] - φ ![b_ideal i, w N i]))
      atTop (𝓝 0) := by
  let M (N : ℕ) := ampMatM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)
  let Q (N : ℕ) := ampMatQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)
  let q_perp (N : ℕ) := projPerp (Q N) (ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))
  have hcol := ae_tendsto_vecSecondMoment_colProj_mulVec_zero hρ hα hc₀ hn_lin hratio
    A_tilde hA_tilde M hG_M hG_M_unit q_perp hq_perp_bdd
  have hons : Tendsto (fun N ↦ vecSecondMoment
      ((M N).mulVec (onsagerVecB (t := t) ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g))) atTop (𝓝 0) :=
    tendsto_vecSecondMoment_linComb_basis M hG_M honsager
  have hn_pos : ∀ᶠ N in atTop, 0 < n N := by
    filter_upwards [hn_lin, eventually_ge_atTop 1] with N hNn hN1
    exact_mod_cast lt_of_lt_of_le (mul_pos hc₀ (Nat.cast_pos.mpr hN1)) hNn
  have hN_pos : ∀ᶠ N in atTop, 0 < N_dim N := by
    filter_upwards [(tendsto_order.mp hratio).1 0 hρ] with N hN
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; simp [h0] at hN
  filter_upwards [hcol, hu_bdd] with ω hcolω ⟨C_u, huω⟩
  let u (N : ℕ) (i : Fin (n N)) : Fin 2 → ℝ :=
    ![((∑ j : Fin (t + 1), projCoeffs (Q N) (ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)) j •
        ampB ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g j.val) +
      (A_tilde N ω).mulVec (q_perp N)) i, w N i]
  let δ (N : ℕ) (i : Fin (n N)) : Fin 2 → ℝ :=
    ![(-((colProj (M N)).mulVec ((A_tilde N ω).mulVec (q_perp N))) +
      (M N).mulVec (onsagerVecB (t := t) ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g)) i, 0]
  have hδ₀ : Tendsto (fun N ↦ vecSecondMoment (fun i ↦ δ N i 0)) atTop (𝓝 0) := by
    have hbd (N : ℕ) : vecSecondMoment (fun i ↦ δ N i 0) ≤
        2 * vecSecondMoment ((M N).mulVec (onsagerVecB (t := t) ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g)) +
          2 * vecSecondMoment ((colProj (M N)).mulVec ((A_tilde N ω).mulVec (q_perp N))) := by
      have hsub : (fun i ↦ δ N i 0) =
          (M N).mulVec (onsagerVecB (t := t) ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g) -
            (colProj (M N)).mulVec ((A_tilde N ω).mulVec (q_perp N)) := by
        ext i; simp [δ, sub_eq_add_neg, add_comm]
      rw [hsub]; exact vecSecondMoment_sub_le_two_mul _ _
    exact squeeze_zero (fun _ ↦ vecSecondMoment_nonneg _) hbd
      (by simpa using (hons.const_mul 2).add (hcolω.const_mul 2))
  have hδ_coord : ∀ k : Fin 2, Tendsto (fun N ↦ vecSecondMoment (fun i ↦ δ N i k)) atTop (𝓝 0) :=
    fun k ↦ by
      fin_cases k
      · exact hδ₀
      · simp [δ, vecInner_def]
  have hu_sq : ∃ C : ℝ, ∀ᶠ N in atTop,
      (n N : ℝ)⁻¹ * ∑ i : Fin (n N), (vecL2Norm (u N i)) ^ 2 ≤ C := by
    refine ⟨C_u + C_w, ?_⟩
    filter_upwards [huω, hw_bdd] with N huN hwN
    have hsplit : (n N : ℝ)⁻¹ * ∑ i : Fin (n N), (vecL2Norm (u N i)) ^ 2 =
        ((n N : ℝ)⁻¹ * ∑ i : Fin (n N), (u N i 0) ^ 2) + vecSecondMoment (w N) := by
      simp_rw [sq_vecL2Norm, Fin.sum_univ_two, Finset.sum_add_distrib, mul_add, vecSecondMoment_def,
        u]; simp
    rw [hsplit]; exact add_le_add huN hwN
  have hmain := tendsto_avg_pseudoLipschitz_two_sub_zero hφ u δ hn_pos hu_sq hδ_coord
  refine hmain.congr' ?_
  filter_upwards [hn_pos, hN_pos, hM_det, hQ_det] with N hnN hNN hMN hQN
  have hdec := affineMatrixProj_mulVec_ampQ_succ hnN hNN ρ (A₀ N) (A_tilde N ω)
    (q₀ N) (x₀ N) (w N) f g t hMN hQN
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb_eq : (affineMatrixProj (M N) (Q N) (ampMatX ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))
      (ampMatY ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)) (A_tilde N ω)).mulVec
        (ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)) i -
      (ampLambda ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1) •
        ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t) i = (u N i + δ N i) 0 := by
    have hi := congr_fun hdec i
    rw [ampM_def] at hi
    simp only [M, Q, q_perp, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      ampM_apply, u, δ, Matrix.cons_val_zero] at hi ⊢
    linarith
  have hw_eq : w N i = (u N i + δ N i) 1 := by simp [u, δ]
  have h1 : ![ (affineMatrixProj (M N) (Q N)
      (ampMatX ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))
      (ampMatY ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)) (A_tilde N ω)).mulVec
        (ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)) i -
      (ampLambda ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1) •
        ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t) i, w N i ] = u N i + δ N i := by
    ext k
    fin_cases k
    · exact hb_eq
    · exact hw_eq
  have h2 : ![((∑ j : Fin (t + 1), projCoeffs (Q N) (ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g
      (t + 1)) j • ampB ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g j.val) +
      (A_tilde N ω).mulVec (q_perp N)) i, w N i] = u N i := by
    ext k; fin_cases k <;> rfl
  change φ (u N i + δ N i) - φ (u N i) = _
  rw [← h1, ← h2]
  rfl

/-- Repaired Step 4a stability bridge for order-2 pseudo-Lipschitz test functions on the
Frobenius-projected AMP update `A_projᵀ * m^t - ξ_t q^t` (`eq:4.1`, `tendsto_onsagerH`,
`colProj` vanishing, and `tendsto_avg_pseudoLipschitz_two_sub_zero`). -/
theorem ae_tendsto_avg_pseudoLipschitz_frobenius_ampM
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℕ} {n N_dim : ℕ → ℕ} {ρ α M_bd C_m C_x c₀ : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ))
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A₀ : (N : ℕ) → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (A_tilde : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA_tilde : ∀ N, IsIndependentMeasurementMatrix P α M_bd (A_tilde N))
    (q₀ x₀ : (N : ℕ) → Fin (N_dim N) → ℝ) (w : (N : ℕ) → Fin (n N) → ℝ)
    (f g : ℕ → ℝ → ℝ → ℝ)
    {G_Q : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ}
    (hG_Q : Tendsto (fun N ↦
      gramMatrix (ampMatQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))) atTop (𝓝 G_Q))
    (hG_Q_unit : IsUnit G_Q.det)
    (hM_det : ∀ᶠ N in atTop,
      IsUnit ((ampMatM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t)ᵀ *
        ampMatM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t).det)
    (hQ_det : ∀ᶠ N in atTop,
      IsUnit ((ampMatQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1))ᵀ *
        ampMatQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)).det)
    (hm_perp_bdd : ∀ᶠ N in atTop,
      vecInner (projPerp (ampMatM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t)
        (ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t))
        (projPerp (ampMatM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t)
          (ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t)) ≤ C_m)
    (honsager : Tendsto (fun N ↦
      onsagerVecH ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t) atTop (𝓝 0))
    (hu_bdd : ∀ᵐ ω ∂P, ∃ C_u : ℝ, ∀ᶠ N in atTop,
      (N_dim N : ℝ)⁻¹ * ∑ j : Fin (N_dim N),
        ((∑ r : Fin t, projCoeffs (ampMatM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t)
            (ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t) r •
            ampH ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (r.val + 1)) j +
          ((A_tilde N ω)ᵀ.mulVec (projPerp (ampMatM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t)
            (ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t))) j) ^ 2 ≤ C_u)
    (hx_bdd : ∀ᶠ N in atTop, vecSecondMoment (x₀ N) ≤ C_x)
    {φ : (Fin 2 → ℝ) → ℝ} (hφ : IsPseudoLipschitz 2 φ) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦
      let M := ampMatM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t
      let Q := ampMatQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)
      let X := ampMatX ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t
      let Y := ampMatY ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)
      let A_proj := affineMatrixProj M Q X Y (A_tilde N ω)
      let h_proj := A_projᵀ.mulVec (ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t) -
        ampXi ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t •
          ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t
      let ζ := projCoeffs M (ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t)
      let m_perp := projPerp M (ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t)
      let h_ideal := (∑ r : Fin t, ζ r • ampH ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (r.val + 1)) +
        (A_tilde N ω)ᵀ.mulVec m_perp
      (N_dim N : ℝ)⁻¹ * ∑ j : Fin (N_dim N), (φ ![h_proj j, x₀ N j] - φ ![h_ideal j, x₀ N j]))
      atTop (𝓝 0) := by
  let M (N : ℕ) := ampMatM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t
  let Q (N : ℕ) := ampMatQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)
  let m_perp (N : ℕ) := projPerp (M N) (ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t)
  have hcol := ae_tendsto_vecSecondMoment_colProj_transpose_mulVec_zero hρ hα hc₀ hn_lin hratio
    A_tilde hA_tilde Q hG_Q hG_Q_unit m_perp hm_perp_bdd
  have hons : Tendsto (fun N ↦ vecSecondMoment
      ((Q N).mulVec (onsagerVecH ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t))) atTop (𝓝 0) :=
    tendsto_vecSecondMoment_linComb_basis Q hG_Q honsager
  have hn_pos : ∀ᶠ N in atTop, 0 < n N := by
    filter_upwards [hn_lin, eventually_ge_atTop 1] with N hNn hN1
    exact_mod_cast lt_of_lt_of_le (mul_pos hc₀ (Nat.cast_pos.mpr hN1)) hNn
  have hN_pos : ∀ᶠ N in atTop, 0 < N_dim N := by
    filter_upwards [(tendsto_order.mp hratio).1 0 hρ] with N hN
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; simp [h0] at hN
  filter_upwards [hcol, hu_bdd] with ω hcolω ⟨C_u, huω⟩
  let u (N : ℕ) (j : Fin (N_dim N)) : Fin 2 → ℝ :=
    ![((∑ r : Fin t, projCoeffs (M N) (ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t) r •
        ampH ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (r.val + 1)) +
      (A_tilde N ω)ᵀ.mulVec (m_perp N)) j, x₀ N j]
  let δ (N : ℕ) (j : Fin (N_dim N)) : Fin 2 → ℝ :=
    ![(-((colProj (Q N)).mulVec ((A_tilde N ω)ᵀ.mulVec (m_perp N))) +
      (Q N).mulVec (onsagerVecH ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t)) j, 0]
  have hδ₀ : Tendsto (fun N ↦ vecSecondMoment (fun j ↦ δ N j 0)) atTop (𝓝 0) := by
    have hbd (N : ℕ) : vecSecondMoment (fun j ↦ δ N j 0) ≤
        2 * vecSecondMoment ((Q N).mulVec (onsagerVecH ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t)) +
          2 * vecSecondMoment ((colProj (Q N)).mulVec ((A_tilde N ω)ᵀ.mulVec (m_perp N))) := by
      have hsub : (fun j ↦ δ N j 0) =
          (Q N).mulVec (onsagerVecH ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t) -
            (colProj (Q N)).mulVec ((A_tilde N ω)ᵀ.mulVec (m_perp N)) := by
        ext j; simp [δ, sub_eq_add_neg, add_comm]
      rw [hsub]; exact vecSecondMoment_sub_le_two_mul _ _
    exact squeeze_zero (fun _ ↦ vecSecondMoment_nonneg _) hbd
      (by simpa using (hons.const_mul 2).add (hcolω.const_mul 2))
  have hδ_coord : ∀ k : Fin 2, Tendsto (fun N ↦ vecSecondMoment (fun j ↦ δ N j k)) atTop (𝓝 0) :=
    fun k ↦ by
      fin_cases k
      · exact hδ₀
      · simp [δ, vecInner_def]
  have hu_sq : ∃ C : ℝ, ∀ᶠ N in atTop,
      (N_dim N : ℝ)⁻¹ * ∑ j : Fin (N_dim N), (vecL2Norm (u N j)) ^ 2 ≤ C := by
    refine ⟨C_u + C_x, ?_⟩
    filter_upwards [huω, hx_bdd] with N huN hxN
    have hsplit : (N_dim N : ℝ)⁻¹ * ∑ j : Fin (N_dim N), (vecL2Norm (u N j)) ^ 2 =
        ((N_dim N : ℝ)⁻¹ * ∑ j : Fin (N_dim N), (u N j 0) ^ 2) + vecSecondMoment (x₀ N) := by
      simp_rw [sq_vecL2Norm, Fin.sum_univ_two, Finset.sum_add_distrib, mul_add, vecSecondMoment_def,
        u]; simp
    rw [hsplit]; exact add_le_add huN hxN
  have hmain := tendsto_avg_pseudoLipschitz_two_sub_zero hφ u δ hN_pos hu_sq hδ_coord
  refine hmain.congr' ?_
  filter_upwards [hn_pos, hN_pos, hM_det, hQ_det] with N hnN hNN hMN hQN
  have hdec := transpose_affineMatrixProj_mulVec_ampM hnN hNN ρ (A₀ N) (A_tilde N ω)
    (q₀ N) (x₀ N) (w N) f g t hMN hQN
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hh_eq : (affineMatrixProj (M N) (Q N) (ampMatX ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t)
      (ampMatY ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)) (A_tilde N ω))ᵀ.mulVec
        (ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t) j -
      (ampXi ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t •
        ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t) j = (u N j + δ N j) 0 := by
    have hj := congr_fun hdec j
    simp only [M, Q, m_perp, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      u, δ, Matrix.cons_val_zero] at hj ⊢
    linarith
  have hx_eq : x₀ N j = (u N j + δ N j) 1 := by simp [u, δ]
  have h1 : ![(affineMatrixProj (M N) (Q N)
      (ampMatX ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t)
      (ampMatY ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (t + 1)) (A_tilde N ω))ᵀ.mulVec
        (ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t) j -
      (ampXi ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t •
        ampQ ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t) j, x₀ N j] = u N j + δ N j := by
    ext k
    fin_cases k
    · exact hh_eq
    · exact hx_eq
  have h2 : ![((∑ r : Fin t, projCoeffs (M N) (ampM ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g t) r •
      ampH ρ (A₀ N) (q₀ N) (x₀ N) (w N) f g (r.val + 1)) +
      (A_tilde N ω)ᵀ.mulVec (m_perp N)) j, x₀ N j] = u N j := by
    ext k; fin_cases k <;> rfl
  change φ (u N j + δ N j) - φ (u N j) = _
  rw [← h1, ← h2]
  rfl

end

end Papers.arxiv_2305_08754
