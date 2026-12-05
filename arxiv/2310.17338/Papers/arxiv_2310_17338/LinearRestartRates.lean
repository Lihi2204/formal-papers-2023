/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Tondji, Ion Necoara, Dirk A. Lorenz,
   "Acceleration and restart for the randomized Bregman-Kaczmarz method", arXiv:2310.17338,
   https://arxiv.org/abs/2310.17338, DOI: https://doi.org/10.1016/j.laa.2024.07.009. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.CoordinateDescent.RestartedDescent
public import Papers.arxiv_2310_17338.ErrorBounds

/-!
# Linear Convergence of BK and Restarted ARBK

Sections 4.2 (linear BK rate) and 4.3 (Restarted ARBK) of Tondji, Necoara, and Lorenz,
*Acceleration and restart for the randomized Bregman-Kaczmarz method* (`arXiv:2310.17338`):

- Linear convergence of `BK` under `α`-importance sampling
  (`Papers.arxiv_2310_17338.bk_linear_convergence`) with repaired maximum block Lipschitz
  factor `maxBlockLip L ^ (1 - α)` and its `α = 1`, `M = m` Frobenius-norm specialization
  (`Papers.arxiv_2310_17338.bk_linear_convergence_lip_singleton`).
- Monotone Restarted-ARBK (`RARBK`, `Papers.arxiv_2310_17338.rarbkDualIter`, `rarbkPrimalD`,
  `rarbkPrimalX`), one-epoch conditional restart contraction (`arbk_cond_restart_contraction`),
  fixed-period linear convergence (`rarbk_fixed_linear_convergence`, `rarbk_fixed_exp_two`), and
  parameter-free doubling-schedule linear convergence (`rarbk_doubling_linear_convergence`) with the
  corrected dual PL constant `μ = (2 γ)⁻¹`, corrected `e` placement, and required `i ≤ p` regime.
- Concrete non-degenerate sparse instantiation
  (`Papers.arxiv_2310_17338.exists_sparse_linear_restart_witness`) verifying joint satisfiability
  of the regularity, BK, and RARBK convergence hypotheses.

## Main declarations

- `Papers.arxiv_2310_17338.bk_linear_convergence`,
  `Papers.arxiv_2310_17338.bk_linear_convergence_lip_singleton`
- `Papers.arxiv_2310_17338.rarbkDualIter`, `Papers.arxiv_2310_17338.rarbkPrimalD`,
  `Papers.arxiv_2310_17338.rarbkPrimalX`, `Papers.arxiv_2310_17338.rarbkPrimal_eq_dual`
- `Papers.arxiv_2310_17338.arbk_cond_restart_contraction`,
  `Papers.arxiv_2310_17338.rarbk_fixed_linear_convergence`,
  `Papers.arxiv_2310_17338.rarbk_fixed_exp_two`,
  `Papers.arxiv_2310_17338.rarbk_doubling_linear_convergence`,
  `Papers.arxiv_2310_17338.rarbk_doubling_linear_convergence_of_regularity`,
  `Papers.arxiv_2310_17338.exists_sparse_linear_restart_witness`

## Source correspondence

Corresponds to `arbk_new.tex` (Sections 4.2–4.3, lines 699–907):
- `\label{th:linear_convergence_bk}`, Remark 4.9
- `\label{alg:RARBK1}`, `\label{eq:nb_of_steps1}`
- `\label{th:linear_convergence_restart}`

## Formalization Notes

- `\label{th:linear_convergence_bk}` and Remarks 4.9/4.13 (lines 710, 715, 734, 737, 750, 896) print
  `L̄^{1 - α}` where `L_max^{1 - α}` is required for `α < 1`.
- Section 4.3 (`\label{lm:cond_rest}`, Remark 4.13, lines 796–848, 901–904) uses `γ(x̂)` where
  the dual PL modulus is `μ = (2 γ(x̂))⁻¹` (replacing `L_max / γ` by `2 γ L_max`) and places `e`
  outside `√· - 1` instead of multiplying `√(2 γ L_max + 1)`.
- `\label{th:linear_convergence_restart}` (lines 851–890) writes "after `p` epochs" with index `k`
  for the `2^p`-epoch iterate and omits the hypothesis `i ≤ p` (equivalently `2^p K₀ ≥ K^*`).
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2310_17338

section LinearBK

/-- **Linear convergence of `BK` under `α`-importance sampling (repaired `L_max^{1 - α}`)**:
under calmness, linear subdifferential growth, and linear regularity at `x̂ = primalSol A b f`,
for `α ∈ [0, 1]`, there exists `γ > 0` such that the dual objective satisfies the `(2 γ)⁻¹`-PL
error bound and the iterates of `BK` satisfy:
1. one-step expected Bregman contraction by `1 - (2 M γ L̄_α L_max^{1 - α})⁻¹`,
2. multi-step expected Bregman decay by `(1 - (2 M γ L̄_α L_max^{1 - α})⁻¹)^k`,
3. multi-step expected squared-error decay `𝔼[‖x^k - x̂‖₂²] ≤ 2 ρ^k D_f^{d₀}(x₀, x̂)`. -/
theorem bk_linear_convergence {m n M : ℕ} [NeZero M] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (blockOf : Fin m → Fin M) (hsurj : Function.Surjective blockOf)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ (1 : ℝ) f)
    (hcalm : IsSubdiffCalmAt f (primalSol A b f))
    (hgrowth : HasLinearSubdiffGrowth f)
    (hreg : IsLinearlyRegular (Optimization.hilbertSubdiff f (primalSol A b f))
      (LinearMap.range (matrixCLM A).adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin n))))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (y₀ : EuclideanSpace ℝ (Fin m)) :
    let L := blockLip A blockOf
    let hL := blockLip_pos A hrow blockOf hsurj
    let μ := Optimization.iidSampleMeasure (Optimization.alphaBlockPMF L hL α)
    let d₀ := (matrixCLM A).adjoint y₀
    let x₀ := conjGrad f d₀
    let xHat := primalSol A b f
    ∃ γ : ℝ, 0 < γ ∧
      IsPolyakLojasiewiczOn (dualObj A b f) (dualGrad A b f) Set.univ
        (dualOptVal A b f) (1 / (2 * γ)) ∧
      let ρ := 1 - 1 / (2 * (M : ℝ) * γ * Optimization.meanBlockLip L α *
        Optimization.maxBlockLip L ^ (1 - α))
      (∀ k : ℕ,
        ∫ ω, Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω (k + 1)) xHat
            (bkPrimalX A b f blockOf d₀ ω (k + 1)) ∂μ ≤
          ρ * ∫ ω, Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
            (bkPrimalX A b f blockOf d₀ ω k) ∂μ) ∧
      (∀ k : ℕ,
        ∫ ω, Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
            (bkPrimalX A b f blockOf d₀ ω k) ∂μ ≤
          ρ ^ k * Optimization.subgradBregmanDiv f d₀ xHat x₀) ∧
      (∀ k : ℕ,
        ∫ ω, ‖bkPrimalX A b f blockOf d₀ ω k - xHat‖ ^ 2 ∂μ ≤
          2 * ρ ^ k * Optimization.subgradBregmanDiv f d₀ xHat x₀) := by
  intro L hL μ d₀ x₀ xHat
  obtain ⟨γ, hγ_pos, hpl, -⟩ :=
    dual_error_bound_of_regularity zero_lt_one hcons hf hcalm hgrowth hreg
  refine ⟨γ, hγ_pos, hpl, ?_⟩
  let ρ := 1 - 1 / (2 * (M : ℝ) * γ * Optimization.meanBlockLip L α *
    Optimization.maxBlockLip L ^ (1 - α))
  have hrate_eq : 1 - (1 / (2 * γ)) / ((M : ℝ) * Optimization.meanBlockLip L α *
      Optimization.maxBlockLip L ^ (1 - α)) = ρ := by
    dsimp only [ρ]; ring
  have hpoint_eq : ∀ k (ω : ℕ → Fin M),
      Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
          (bkPrimalX A b f blockOf d₀ ω k) =
        dualObj A b f (bkDualIter A b f blockOf y₀ ω k) - dualOptVal A b f := fun k ω ↦ by
    obtain ⟨hd, hx⟩ := bkPrimal_eq_dual A b f blockOf y₀ ω k
    rw [hd, hx]
    exact (subgradBregmanDiv_eq_dualObj_sub zero_lt_one hcons hf
      (bkDualIter A b f blockOf y₀ ω k)).2
  have hinit_eq : dualObj A b f y₀ - dualOptVal A b f =
      Optimization.subgradBregmanDiv f d₀ xHat x₀ :=
    (subgradBregmanDiv_eq_dualObj_sub zero_lt_one hcons hf y₀).2.symm
  have hU := Optimization.isOrthogonalBlockFamily_partition blockOf
  have hLip := hasBlockLipschitzGrad_dualObj_one A b blockOf hf
  have hpl_tau := hpl.to_isPolyakLojasiewicz
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hstep := Optimization.rbcd_pl_step_expectation_le hU hLip hL hpl_tau hα y₀ k
    rw [hrate_eq] at hstep
    simpa only [bkDualIter_def, hpoint_eq] using hstep
  · have hpl_k := Optimization.rbcd_pl_expectation_le hU hLip hL hpl_tau hα y₀ k
    rw [hrate_eq, hinit_eq] at hpl_k
    simpa only [bkDualIter_def, hpoint_eq] using hpl_k
  · have hpl_k := Optimization.rbcd_pl_expectation_le hU hLip hL hpl_tau hα y₀ k
    rw [hrate_eq, hinit_eq] at hpl_k
    have hpoint_lb : ∀ ω : ℕ → Fin M,
        (1 / 2 : ℝ) * ‖bkPrimalX A b f blockOf d₀ ω k - xHat‖ ^ 2 ≤
          Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
            (bkPrimalX A b f blockOf d₀ ω k) := fun ω ↦ by
      have hsub : bkPrimalD A b f blockOf d₀ ω k ∈
          Optimization.hilbertSubdiff f (bkPrimalX A b f blockOf d₀ ω k) := by
        rw [bkPrimalX_apply]; exact conjGrad_mem_hilbertSubdiff zero_lt_one hf _
      simpa [norm_sub_rev] using strongConvexOn_subgradBregmanDiv_ge hf hsub (y := xHat)
    let U := Optimization.partitionBlockU blockOf
    let p := Optimization.alphaBlockPMF L hL α
    have hi_norm : Integrable (fun ω ↦ ‖bkPrimalX A b f blockOf d₀ ω k - xHat‖ ^ 2) μ := by
      let F : (Fin k → Fin M) → ℝ := fun u ↦
        ‖conjGrad f ((matrixCLM A).adjoint (Optimization.rbcdIterFin U L (dualGrad A b f) y₀ k u)) -
          xHat‖ ^ 2
      have hrew : (fun ω ↦ ‖bkPrimalX A b f blockOf d₀ ω k - xHat‖ ^ 2) =
          fun ω ↦ F (Optimization.prefixView k ω) := by
        ext ω
        rw [(bkPrimal_eq_dual A b f blockOf y₀ ω k).2, bkDualIter_def,
          Optimization.rbcdIter_eq_rbcdIterFin]
      rw [hrew, show μ = Optimization.coordSampleMeasure (fun _ ↦ p) from rfl]
      exact Optimization.integrable_comp_prefixView (fun _ ↦ p) k F
    have hi_breg : Integrable (fun ω ↦
        Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
          (bkPrimalX A b f blockOf d₀ ω k)) μ := by
      let F : (Fin k → Fin M) → ℝ := fun u ↦
        dualObj A b f (Optimization.rbcdIterFin U L (dualGrad A b f) y₀ k u) - dualOptVal A b f
      have hrew : (fun ω ↦ Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
          (bkPrimalX A b f blockOf d₀ ω k)) = fun ω ↦ F (Optimization.prefixView k ω) := by
        ext ω
        rw [hpoint_eq k ω, bkDualIter_def, Optimization.rbcdIter_eq_rbcdIterFin]
      rw [hrew, show μ = Optimization.coordSampleMeasure (fun _ ↦ p) from rfl]
      exact Optimization.integrable_comp_prefixView (fun _ ↦ p) k F
    have h1 : (1 / 2 : ℝ) * ∫ ω, ‖bkPrimalX A b f blockOf d₀ ω k - xHat‖ ^ 2 ∂μ ≤
        ∫ ω, Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
          (bkPrimalX A b f blockOf d₀ ω k) ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono (hi_norm.const_mul (1 / 2 : ℝ)) hi_breg hpoint_lb
    have hint_eq : ∫ ω, Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
        (bkPrimalX A b f blockOf d₀ ω k) ∂μ =
        ∫ ω, (dualObj A b f (bkDualIter A b f blockOf y₀ ω k) - dualOptVal A b f) ∂μ :=
      integral_congr_ae (Eventually.of_forall (hpoint_eq k))
    have h2 : (1 / 2 : ℝ) * ∫ ω, ‖bkPrimalX A b f blockOf d₀ ω k - xHat‖ ^ 2 ∂μ ≤
        ρ ^ k * Optimization.subgradBregmanDiv f d₀ xHat x₀ := by
      simpa only [bkDualIter_def, hint_eq] using h1.trans (hint_eq ▸ hpl_k)
    linarith [h2, show 2 * (ρ ^ k * Optimization.subgradBregmanDiv f d₀ xHat x₀) =
      2 * ρ ^ k * Optimization.subgradBregmanDiv f d₀ xHat x₀ by ring]

/-- Singleton-row Lipschitz-proportional (`α = 1`, `M = m`, `blockOf = id`) specialization of
`bk_linear_convergence`: the contraction factor equals `1 - 1 / (2 * γ * ‖A‖_F ^ 2)`. -/
theorem bk_linear_convergence_lip_singleton {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ (1 : ℝ) f)
    (hcalm : IsSubdiffCalmAt f (primalSol A b f))
    (hgrowth : HasLinearSubdiffGrowth f)
    (hreg : IsLinearlyRegular (Optimization.hilbertSubdiff f (primalSol A b f))
      (LinearMap.range (matrixCLM A).adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin n))))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    let L := blockLip A id
    let hL := blockLip_pos A hrow id Function.surjective_id
    let μ := Optimization.iidSampleMeasure (Optimization.alphaBlockPMF L hL 1)
    let d₀ := (matrixCLM A).adjoint y₀
    let x₀ := conjGrad f d₀
    let xHat := primalSol A b f
    ∃ γ : ℝ, 0 < γ ∧
      ∀ k : ℕ,
        ∫ ω, Optimization.subgradBregmanDiv f (bkPrimalD A b f id d₀ ω k) xHat
            (bkPrimalX A b f id d₀ ω k) ∂μ ≤
          (1 - 1 / (2 * γ * ‖A‖ ^ 2)) ^ k * Optimization.subgradBregmanDiv f d₀ xHat x₀ := by
  obtain ⟨γ, hγ_pos, -, -, hdecay, -⟩ :=
    bk_linear_convergence hrow hcons id Function.surjective_id hf hcalm hgrowth hreg
      ⟨zero_le_one, le_rfl⟩ y₀
  refine ⟨γ, hγ_pos, fun k ↦ ?_⟩
  have hmean : (m : ℝ) * Optimization.meanBlockLip (blockLip A id) 1 = ‖A‖ ^ 2 := by
    rw [Optimization.mul_meanBlockLip_eq_sum]
    simpa [Real.rpow_one] using sum_blockLip_id_eq_frobenius_norm_sq A
  have hrate : 1 - 1 / (2 * (m : ℝ) * γ * Optimization.meanBlockLip (blockLip A id) 1 *
      Optimization.maxBlockLip (blockLip A id) ^ (1 - (1 : ℝ))) = 1 - 1 / (2 * γ * ‖A‖ ^ 2) := by
    rw [sub_self, Real.rpow_zero, mul_one,
      show 2 * (m : ℝ) * γ * Optimization.meanBlockLip (blockLip A id) 1 =
        2 * γ * ((m : ℝ) * Optimization.meanBlockLip (blockLip A id) 1) by ring, hmean]
  simpa only [hrate] using hdecay k

end LinearBK

section RestartedARBK

variable {m n M : ℕ}

/-- Monotone Restarted-ARBK (`RARBK`) outer dual iterate sequence `ỹ^r` under epoch schedule
`K : ℕ → ℕ`. -/
noncomputable def rarbkDualIter (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M) (K : ℕ → ℕ)
    (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (r : ℕ) : EuclideanSpace ℝ (Fin m) :=
  Optimization.restartedApproxIter (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
    (dualGrad A b f) (dualObj A b f) K y₀ ω r

/-- Defining formula for `Papers.arxiv_2310_17338.rarbkDualIter`. -/
theorem rarbkDualIter_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M) (K : ℕ → ℕ)
    (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (r : ℕ) :
    rarbkDualIter A b f blockOf K y₀ ω r =
      Optimization.restartedApproxIter (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
        (dualGrad A b f) (dualObj A b f) K y₀ ω r :=
  rfl

/-- Initial value `rarbkDualIter ... 0 = y₀`. -/
@[simp, grind =]
theorem rarbkDualIter_zero (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M) (K : ℕ → ℕ)
    (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) :
    rarbkDualIter A b f blockOf K y₀ ω 0 = y₀ :=
  rfl

/-- Primal dual-slope iterate `d̃^r = Aᵀ ỹ^r` of `RARBK`. -/
noncomputable def rarbkPrimalD (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M) (K : ℕ → ℕ)
    (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (r : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (matrixCLM A).adjoint (rarbkDualIter A b f blockOf K y₀ ω r)

/-- Defining formula for `Papers.arxiv_2310_17338.rarbkPrimalD`. -/
theorem rarbkPrimalD_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M) (K : ℕ → ℕ)
    (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (r : ℕ) :
    rarbkPrimalD A b f blockOf K y₀ ω r =
      (matrixCLM A).adjoint (rarbkDualIter A b f blockOf K y₀ ω r) :=
  rfl

/-- Primal output iterate `x̃^r = ∇ f*(d̃^r)` of `RARBK`. -/
noncomputable def rarbkPrimalX (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M) (K : ℕ → ℕ)
    (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (r : ℕ) : EuclideanSpace ℝ (Fin n) :=
  conjGrad f (rarbkPrimalD A b f blockOf K y₀ ω r)

/-- Defining formula for `Papers.arxiv_2310_17338.rarbkPrimalX`. -/
theorem rarbkPrimalX_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M) (K : ℕ → ℕ)
    (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (r : ℕ) :
    rarbkPrimalX A b f blockOf K y₀ ω r = conjGrad f (rarbkPrimalD A b f blockOf K y₀ ω r) :=
  rfl

/-- Exact primal-dual coupling for `RARBK`. -/
theorem rarbkPrimal_eq_dual (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M) (K : ℕ → ℕ)
    (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (r : ℕ) :
    rarbkPrimalD A b f blockOf K y₀ ω r =
        (matrixCLM A).adjoint (rarbkDualIter A b f blockOf K y₀ ω r) ∧
      rarbkPrimalX A b f blockOf K y₀ ω r =
        conjGrad f ((matrixCLM A).adjoint (rarbkDualIter A b f blockOf K y₀ ω r)) :=
  ⟨rfl, rfl⟩

/-- **One-epoch conditional restart contraction for `ARBK` (repaired PL modulus)**:
given a dual error bound `Ψ(y) - Ψ̂ ≤ γ ‖∇Ψ(y)‖²` (`μ = (2 γ)⁻¹`), let `ỹ` be the conditional
restart of `ARBK` at step `k` (`ỹ = y^k` if `Ψ(y^k) ≤ Ψ(y₀)` else `y₀`), `d̃ = Aᵀ ỹ`,
`x̃ = ∇ f*(d̃)`. Then:
1. For `1 ≤ k`, `𝔼[D_f^{d̃}(x̃, x̂)] ≤ θ_{k-1}² ((1 - θ₀)/θ₀² + 2 γ L_max / θ₀²) D_f^{d₀}(x₀, x̂)`.
2. For `ζ ∈ (0, 1)`, once `2 M (√((2 γ L_max + 1)/ζ) - 1) + 1 ≤ k`,
   `𝔼[D_f^{d̃}(x̃, x̂)] ≤ ζ · D_f^{d₀}(x₀, x̂)`. -/
theorem arbk_cond_restart_contraction [NeZero M] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (blockOf : Fin m → Fin M) (hsurj : Function.Surjective blockOf)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ (1 : ℝ) f)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hpl : IsPolyakLojasiewiczOn (dualObj A b f) (dualGrad A b f) Set.univ
      (dualOptVal A b f) (1 / (2 * γ)))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    let L := blockLip A blockOf
    let Lmax := Optimization.maxBlockLip L
    let θ₀ := (M : ℝ)⁻¹
    let μ := Optimization.uniformIidMeasure M
    let yTilde := fun ω ↦ Optimization.monotoneRestartStep (dualObj A b f) y₀
      (arbkDualY A b f blockOf y₀ y₀ ω k)
    let dTilde := fun ω ↦ (matrixCLM A).adjoint (yTilde ω)
    let xTilde := fun ω ↦ conjGrad f (dTilde ω)
    let xHat := primalSol A b f
    let d₀ := (matrixCLM A).adjoint y₀
    let x₀ := conjGrad f d₀
    (1 ≤ k →
      ∫ ω, Optimization.subgradBregmanDiv f (dTilde ω) xHat (xTilde ω) ∂μ ≤
        Optimization.tsengTheta θ₀ (k - 1) ^ 2 *
          ((1 - θ₀) / θ₀ ^ 2 + 2 * γ * Lmax / θ₀ ^ 2) *
          Optimization.subgradBregmanDiv f d₀ xHat x₀) ∧
    (∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
      2 * (M : ℝ) * (Real.sqrt ((2 * γ * Lmax + 1) / ζ) - 1) + 1 ≤ k →
      ∫ ω, Optimization.subgradBregmanDiv f (dTilde ω) xHat (xTilde ω) ∂μ ≤
        ζ * Optimization.subgradBregmanDiv f d₀ xHat x₀) := by
  intro L Lmax θ₀ μ yTilde dTilde xTilde xHat d₀ x₀
  have hpoint : ∀ ω : ℕ → Fin M,
      Optimization.subgradBregmanDiv f (dTilde ω) xHat (xTilde ω) =
        dualObj A b f (yTilde ω) - dualOptVal A b f := fun ω ↦
    (subgradBregmanDiv_eq_dualObj_sub zero_lt_one hcons hf (yTilde ω)).2
  have hinit : dualObj A b f y₀ - dualOptVal A b f =
      Optimization.subgradBregmanDiv f d₀ xHat x₀ :=
    (subgradBregmanDiv_eq_dualObj_sub zero_lt_one hcons hf y₀).2.symm
  have hU := Optimization.isOrthogonalBlockFamily_partition blockOf
  have hconv := convexOn_dualObj zero_lt_one A b hf
  have hLip := hasBlockLipschitzGrad_dualObj_one A b blockOf hf
  have hL := blockLip_pos A hrow blockOf hsurj
  have hpl_tau := hpl.to_isPolyakLojasiewicz
  have hLmax_eq : Lmax / (1 / (2 * γ)) = 2 * γ * Lmax := by
    field_simp [hγ_pos.ne']
  have hint_eq : ∫ ω, Optimization.subgradBregmanDiv f (dTilde ω) xHat (xTilde ω) ∂μ =
      ∫ ω, (dualObj A b f (yTilde ω) - dualOptVal A b f) ∂μ :=
    integral_congr_ae (Eventually.of_forall hpoint)
  refine ⟨fun hk ↦ ?_, fun ζ hζ hk ↦ ?_⟩
  · have hlyap := Optimization.approx_cond_restart_lyapunov_le hU hconv hLip hL hpl_tau y₀ hk
    have hcoeff : Lmax / ((1 / (2 * γ)) * θ₀ ^ 2) = 2 * γ * Lmax / θ₀ ^ 2 := by
      field_simp [hγ_pos.ne']
    rw [hint_eq, ← hinit]
    simpa only [yTilde, arbkDualY_def, Lmax, L, θ₀, hcoeff] using hlyap
  · have hcond := Optimization.approx_cond_restart_expectation_le hU hconv hLip hL hpl_tau hζ y₀
      (by rwa [hLmax_eq])
    rw [hint_eq, ← hinit]
    simpa only [yTilde, arbkDualY_def] using hcond

/-- **Fixed-period linear convergence of `RARBK` (repaired)**: if `K_fix` meets the repaired
restart threshold `2 M (√((2 γ L_max + 1)/ζ) - 1) + 1 ≤ K_fix` (`ζ ∈ (0, 1)`), then after `r`
restart epochs of length `K_fix`,
`𝔼[D_f^{d̃^r}(x̃^r, x̂)] ≤ ζ^r D_f^{d₀}(x₀, x̂)` and
`𝔼[‖x̃^r - x̂‖₂²] ≤ 2 ζ^r D_f^{d₀}(x₀, x̂)`. -/
theorem rarbk_fixed_linear_convergence [NeZero M] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (blockOf : Fin m → Fin M) (hsurj : Function.Surjective blockOf)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ (1 : ℝ) f)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hpl : IsPolyakLojasiewiczOn (dualObj A b f) (dualGrad A b f) Set.univ
      (dualOptVal A b f) (1 / (2 * γ)))
    {ζ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1) {K_fix : ℕ}
    (hK : 2 * (M : ℝ) * (Real.sqrt ((2 * γ * Optimization.maxBlockLip (blockLip A blockOf) + 1) /
      ζ) - 1) + 1 ≤ K_fix)
    (y₀ : EuclideanSpace ℝ (Fin m)) (r : ℕ) :
    let μ := Optimization.uniformIidMeasure M
    let K := fun _ : ℕ ↦ K_fix
    let d₀ := (matrixCLM A).adjoint y₀
    let x₀ := conjGrad f d₀
    let xHat := primalSol A b f
    ∫ ω, Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K y₀ ω r) xHat
        (rarbkPrimalX A b f blockOf K y₀ ω r) ∂μ ≤
      ζ ^ r * Optimization.subgradBregmanDiv f d₀ xHat x₀ ∧
    ∫ ω, ‖rarbkPrimalX A b f blockOf K y₀ ω r - xHat‖ ^ 2 ∂μ ≤
      2 * ζ ^ r * Optimization.subgradBregmanDiv f d₀ xHat x₀ := by
  intro μ K d₀ x₀ xHat
  let U := Optimization.partitionBlockU blockOf
  let L := blockLip A blockOf
  have hpoint : ∀ ω : ℕ → Fin M,
      Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K y₀ ω r) xHat
          (rarbkPrimalX A b f blockOf K y₀ ω r) =
        dualObj A b f (rarbkDualIter A b f blockOf K y₀ ω r) - dualOptVal A b f := fun ω ↦ by
    obtain ⟨hd, hx⟩ := rarbkPrimal_eq_dual A b f blockOf K y₀ ω r
    rw [hd, hx]
    exact (subgradBregmanDiv_eq_dualObj_sub zero_lt_one hcons hf
      (rarbkDualIter A b f blockOf K y₀ ω r)).2
  have hinit : dualObj A b f y₀ - dualOptVal A b f =
      Optimization.subgradBregmanDiv f d₀ xHat x₀ :=
    (subgradBregmanDiv_eq_dualObj_sub zero_lt_one hcons hf y₀).2.symm
  have hLmax_eq : Optimization.maxBlockLip L / (1 / (2 * γ)) =
      2 * γ * Optimization.maxBlockLip L := by
    field_simp [hγ_pos.ne']
  have hfix := Optimization.restartedApproxIter_fixed_expectation_le
    (Optimization.isOrthogonalBlockFamily_partition blockOf)
    (convexOn_dualObj zero_lt_one A b hf)
    (hasBlockLipschitzGrad_dualObj_one A b blockOf hf)
    (blockLip_pos A hrow blockOf hsurj)
    hpl.to_isPolyakLojasiewicz hζ (by rwa [hLmax_eq]) y₀ r
  have hint_eq : ∫ ω, Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K y₀ ω r) xHat
      (rarbkPrimalX A b f blockOf K y₀ ω r) ∂μ =
      ∫ ω, (dualObj A b f (rarbkDualIter A b f blockOf K y₀ ω r) - dualOptVal A b f) ∂μ :=
    integral_congr_ae (Eventually.of_forall hpoint)
  have h1 : ∫ ω, Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K y₀ ω r) xHat
      (rarbkPrimalX A b f blockOf K y₀ ω r) ∂μ ≤
      ζ ^ r * Optimization.subgradBregmanDiv f d₀ xHat x₀ := by
    rw [hint_eq, ← hinit]
    exact hfix
  refine ⟨h1, ?_⟩
  have hpoint_lb : ∀ ω : ℕ → Fin M,
      (1 / 2 : ℝ) * ‖rarbkPrimalX A b f blockOf K y₀ ω r - xHat‖ ^ 2 ≤
        Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K y₀ ω r) xHat
          (rarbkPrimalX A b f blockOf K y₀ ω r) := fun ω ↦ by
    have hsub : rarbkPrimalD A b f blockOf K y₀ ω r ∈
        Optimization.hilbertSubdiff f (rarbkPrimalX A b f blockOf K y₀ ω r) := by
      rw [rarbkPrimalX_def]; exact conjGrad_mem_hilbertSubdiff zero_lt_one hf _
    simpa [norm_sub_rev] using strongConvexOn_subgradBregmanDiv_ge hf hsub (y := xHat)
  have hi_norm : Integrable (fun ω ↦ ‖rarbkPrimalX A b f blockOf K y₀ ω r - xHat‖ ^ 2) μ := by
    let F : (Fin (Optimization.cumSteps K r) → Fin M) → ℝ := fun u ↦
      ‖conjGrad f ((matrixCLM A).adjoint (Optimization.restartedApproxIterFin U L
        (dualGrad A b f) (dualObj A b f) K y₀ r u)) - xHat‖ ^ 2
    have hrew : (fun ω ↦ ‖rarbkPrimalX A b f blockOf K y₀ ω r - xHat‖ ^ 2) =
        fun ω ↦ F (Optimization.prefixView (Optimization.cumSteps K r) ω) := by
      ext ω
      rw [rarbkPrimalX_def, rarbkPrimalD_def, rarbkDualIter_def,
        Optimization.restartedApproxIter_eq_restartedApproxIterFin]
    rw [hrew, show μ = Optimization.coordSampleMeasure (fun _ ↦ Optimization.uniformFinPMF M) from
      rfl]
    exact Optimization.integrable_comp_prefixView (fun _ ↦ Optimization.uniformFinPMF M) _ F
  have hi_breg : Integrable (fun ω ↦
      Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K y₀ ω r) xHat
        (rarbkPrimalX A b f blockOf K y₀ ω r)) μ := by
    let F : (Fin (Optimization.cumSteps K r) → Fin M) → ℝ := fun u ↦
      dualObj A b f (Optimization.restartedApproxIterFin U L (dualGrad A b f)
        (dualObj A b f) K y₀ r u) - dualOptVal A b f
    have hrew : (fun ω ↦ Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K y₀ ω r)
        xHat (rarbkPrimalX A b f blockOf K y₀ ω r)) =
        fun ω ↦ F (Optimization.prefixView (Optimization.cumSteps K r) ω) := by
      ext ω
      rw [hpoint ω, rarbkDualIter_def,
        Optimization.restartedApproxIter_eq_restartedApproxIterFin]
    rw [hrew, show μ = Optimization.coordSampleMeasure (fun _ ↦ Optimization.uniformFinPMF M) from
      rfl]
    exact Optimization.integrable_comp_prefixView (fun _ ↦ Optimization.uniformFinPMF M) _ F
  have h2 : (1 / 2 : ℝ) * ∫ ω, ‖rarbkPrimalX A b f blockOf K y₀ ω r - xHat‖ ^ 2 ∂μ ≤
      ∫ ω, Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K y₀ ω r) xHat
        (rarbkPrimalX A b f blockOf K y₀ ω r) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hi_norm.const_mul (1 / 2 : ℝ)) hi_breg hpoint_lb
  linarith [h1, h2, show 2 * (ζ ^ r * Optimization.subgradBregmanDiv f d₀ xHat x₀) =
    2 * ζ ^ r * Optimization.subgradBregmanDiv f d₀ xHat x₀ by ring]

/-- Optimal `ζ = exp (-2)` specialization of `rarbk_fixed_linear_convergence` with the repaired
restart period `K* = ⌈2 M (e √(2 γ L_max + 1) - 1) + 1⌉`. -/
theorem rarbk_fixed_exp_two [NeZero M] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (blockOf : Fin m → Fin M) (hsurj : Function.Surjective blockOf)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ (1 : ℝ) f)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hpl : IsPolyakLojasiewiczOn (dualObj A b f) (dualGrad A b f) Set.univ
      (dualOptVal A b f) (1 / (2 * γ)))
    (y₀ : EuclideanSpace ℝ (Fin m)) (r : ℕ) :
    let Lmax := Optimization.maxBlockLip (blockLip A blockOf)
    let KStar := Nat.ceil (2 * (M : ℝ) * (Real.exp 1 * Real.sqrt (2 * γ * Lmax + 1) - 1) + 1)
    let μ := Optimization.uniformIidMeasure M
    let K := fun _ : ℕ ↦ KStar
    let d₀ := (matrixCLM A).adjoint y₀
    let x₀ := conjGrad f d₀
    let xHat := primalSol A b f
    ∫ ω, Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K y₀ ω r) xHat
        (rarbkPrimalX A b f blockOf K y₀ ω r) ∂μ ≤
      Real.exp (-2) ^ r * Optimization.subgradBregmanDiv f d₀ xHat x₀ := by
  intro Lmax KStar μ K d₀ x₀ xHat
  have hζ : Real.exp (-2) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hK : 2 * (M : ℝ) * (Real.sqrt ((2 * γ * Lmax + 1) / Real.exp (-2)) - 1) + 1 ≤ KStar := by
    have hLmax : 0 ≤ 2 * γ * Lmax + 1 := by
      have hpos := Optimization.maxBlockLip_pos (blockLip_pos A hrow blockOf hsurj)
      positivity
    have hdiv : (2 * γ * Lmax + 1) / Real.exp (-2) =
        (Real.exp 1) ^ 2 * (2 * γ * Lmax + 1) := by
      rw [div_eq_mul_inv, Real.exp_neg, inv_inv, ← Real.exp_nat_mul]
      norm_num; ring
    rw [hdiv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos 1).le]
    exact Nat.le_ceil _
  exact (rarbk_fixed_linear_convergence hrow hcons blockOf hsurj hf hγ_pos hpl hζ hK y₀ r).1

/-- **Parameter-free doubling-schedule linear convergence of `RARBK` (repaired)**: under any
doubling epoch schedule `K` (`0 < K₀`, `K (2^p - 1) = 2^p K₀`,
`|{0 ≤ r < 2^p - 1 | K r = 2^j K₀}| = 2^{p - 1 - j}` for `j < p`) with `i ≤ p` large enough
that `2 M (e √(2 γ L_max + 1) - 1) + 1 ≤ 2^i K₀`, after `2^p` epochs (`k = cumSteps K (2^p) =
(p + 2) * 2^p * K₀ / 2` inner steps),
`𝔼[D_f^{d̃^{2^p}}(x̃^{2^p}, x̂)] ≤ exp(-4 / ((p + 2) 2^i K₀))^k D_f^{d₀}(x₀, x̂)`. -/
theorem rarbk_doubling_linear_convergence [NeZero M] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (blockOf : Fin m → Fin M) (hsurj : Function.Surjective blockOf)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ (1 : ℝ) f)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hpl : IsPolyakLojasiewiczOn (dualObj A b f) (dualGrad A b f) Set.univ
      (dualOptVal A b f) (1 / (2 * γ)))
    {K : ℕ → ℕ} {K₀ p i : ℕ} (hK₀ : 0 < K₀) (hip : i ≤ p)
    (hK_last : K (2 ^ p - 1) = 2 ^ p * K₀)
    (hK_count : ∀ j < p,
      ({r ∈ Finset.range (2 ^ p - 1) | K r = 2 ^ j * K₀}).card = 2 ^ (p - 1 - j))
    (hK_thresh :
      2 * (M : ℝ) * (Real.exp 1 *
          Real.sqrt (2 * γ * Optimization.maxBlockLip (blockLip A blockOf) + 1) - 1) + 1 ≤
        ((2 ^ i * K₀ : ℕ) : ℝ))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    let k := Optimization.cumSteps K (2 ^ p)
    let μ := Optimization.uniformIidMeasure M
    let d₀ := (matrixCLM A).adjoint y₀
    let x₀ := conjGrad f d₀
    let xHat := primalSol A b f
    k = (p + 2) * 2 ^ p * K₀ / 2 ∧
      ∫ ω, Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K y₀ ω (2 ^ p)) xHat
          (rarbkPrimalX A b f blockOf K y₀ ω (2 ^ p)) ∂μ ≤
        Real.exp (-4 / (((p : ℝ) + 2) * (2 : ℝ) ^ i * (K₀ : ℝ))) ^ k *
          Optimization.subgradBregmanDiv f d₀ xHat x₀ := by
  intro k μ d₀ x₀ xHat
  have hpoint : ∀ ω : ℕ → Fin M,
      Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K y₀ ω (2 ^ p)) xHat
          (rarbkPrimalX A b f blockOf K y₀ ω (2 ^ p)) =
        dualObj A b f (rarbkDualIter A b f blockOf K y₀ ω (2 ^ p)) - dualOptVal A b f := fun ω ↦ by
    obtain ⟨hd, hx⟩ := rarbkPrimal_eq_dual A b f blockOf K y₀ ω (2 ^ p)
    rw [hd, hx]
    exact (subgradBregmanDiv_eq_dualObj_sub zero_lt_one hcons hf
      (rarbkDualIter A b f blockOf K y₀ ω (2 ^ p))).2
  have hinit : dualObj A b f y₀ - dualOptVal A b f =
      Optimization.subgradBregmanDiv f d₀ xHat x₀ :=
    (subgradBregmanDiv_eq_dualObj_sub zero_lt_one hcons hf y₀).2.symm
  have hLmax_eq : Optimization.maxBlockLip (blockLip A blockOf) / (1 / (2 * γ)) =
      2 * γ * Optimization.maxBlockLip (blockLip A blockOf) := by
    field_simp [hγ_pos.ne']
  have hdbl := Optimization.restartedApproxIter_doubling_expectation_le
    (Optimization.isOrthogonalBlockFamily_partition blockOf)
    (convexOn_dualObj zero_lt_one A b hf)
    (hasBlockLipschitzGrad_dualObj_one A b blockOf hf)
    (blockLip_pos A hrow blockOf hsurj)
    hpl.to_isPolyakLojasiewicz hK₀ hip hK_last hK_count (by rwa [hLmax_eq]) y₀
  have hint_eq : ∫ ω, Optimization.subgradBregmanDiv f
      (rarbkPrimalD A b f blockOf K y₀ ω (2 ^ p)) xHat
      (rarbkPrimalX A b f blockOf K y₀ ω (2 ^ p)) ∂μ =
      ∫ ω, (dualObj A b f (rarbkDualIter A b f blockOf K y₀ ω (2 ^ p)) - dualOptVal A b f) ∂μ :=
    integral_congr_ae (Eventually.of_forall hpoint)
  exact ⟨hdbl.1, by rw [hint_eq, ← hinit]; exact hdbl.2⟩

/-- End-to-end doubling-schedule linear convergence of `RARBK` directly from calmness, linear
subdifferential growth, and linear regularity at `x̂ = primalSol A b f`. -/
theorem rarbk_doubling_linear_convergence_of_regularity [NeZero M] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (blockOf : Fin m → Fin M) (hsurj : Function.Surjective blockOf)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ (1 : ℝ) f)
    (hcalm : IsSubdiffCalmAt f (primalSol A b f))
    (hgrowth : HasLinearSubdiffGrowth f)
    (hreg : IsLinearlyRegular (Optimization.hilbertSubdiff f (primalSol A b f))
      (LinearMap.range (matrixCLM A).adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin n))))
    {K : ℕ → ℕ} {K₀ p : ℕ} (hK₀ : 0 < K₀)
    (hK_last : K (2 ^ p - 1) = 2 ^ p * K₀)
    (hK_count : ∀ j < p,
      ({r ∈ Finset.range (2 ^ p - 1) | K r = 2 ^ j * K₀}).card = 2 ^ (p - 1 - j))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {i : ℕ}, i ≤ p →
      2 * (M : ℝ) * (Real.exp 1 *
          Real.sqrt (2 * γ * Optimization.maxBlockLip (blockLip A blockOf) + 1) - 1) + 1 ≤
        ((2 ^ i * K₀ : ℕ) : ℝ) →
      let k := Optimization.cumSteps K (2 ^ p)
      let μ := Optimization.uniformIidMeasure M
      let d₀ := (matrixCLM A).adjoint y₀
      let x₀ := conjGrad f d₀
      let xHat := primalSol A b f
      k = (p + 2) * 2 ^ p * K₀ / 2 ∧
        ∫ ω, Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K y₀ ω (2 ^ p)) xHat
            (rarbkPrimalX A b f blockOf K y₀ ω (2 ^ p)) ∂μ ≤
          Real.exp (-4 / (((p : ℝ) + 2) * (2 : ℝ) ^ i * (K₀ : ℝ))) ^ k *
            Optimization.subgradBregmanDiv f d₀ xHat x₀ := by
  obtain ⟨γ, hγ_pos, hpl, -⟩ :=
    dual_error_bound_of_regularity zero_lt_one hcons hf hcalm hgrowth hreg
  refine ⟨γ, hγ_pos, fun {i} hip hK_thresh ↦
    rarbk_doubling_linear_convergence hrow hcons blockOf hsurj hf hγ_pos hpl hK₀ hip
      hK_last hK_count hK_thresh y₀⟩

/-- Non-degenerate sparse Bregman linear-system witness verifying joint satisfiability of the
nonzero-row, consistency, surjective multi-block partition, `1`-strong convexity, calmness,
linear growth, and linear regularity hypotheses on `m = 3, n = 3, M = 2, λ = 1`. -/
theorem exists_sparse_linear_restart_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 2]]
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 4, 2]
    let blockOf : Fin 3 → Fin 2 := ![0, 0, 1]
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := sparseBregmanObj 1
    (∀ r : Fin 3, ∃ c : Fin 3, A r c ≠ 0) ∧
      (∃ x₀, matrixCLM A x₀ = b) ∧
      Function.Surjective blockOf ∧
      StrongConvexOn Set.univ (1 : ℝ) f ∧
      IsSubdiffCalmAt f (primalSol A b f) ∧
      HasLinearSubdiffGrowth f ∧
      IsLinearlyRegular (Optimization.hilbertSubdiff f (primalSol A b f))
        (LinearMap.range (matrixCLM A).adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin 3))) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 2]]
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 4, 2]
  let blockOf : Fin 3 → Fin 2 := ![0, 0, 1]
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := sparseBregmanObj 1
  have hrow : ∀ r : Fin 3, ∃ c : Fin 3, A r c ≠ 0 := by
    intro r
    fin_cases r
    · exact ⟨0, by simp [A]⟩
    · exact ⟨0, by simp [A]⟩
    · exact ⟨2, by simp [A]⟩
  have hcons : ∃ x₀, matrixCLM A x₀ = b := by
    refine ⟨WithLp.toLp 2 ![2, 2, 1], ?_⟩
    ext i
    fin_cases i <;> simp [A, b, matrixCLM_apply]; norm_num
  have hsurj : Function.Surjective blockOf := fun j ↦ by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  have hf : StrongConvexOn Set.univ (1 : ℝ) f := strongConvexOn_sparseBregmanObj zero_le_one
  have hcalm : IsSubdiffCalmAt f (primalSol A b f) :=
    isSubdiffCalmAt_sparseBregmanObj zero_le_one _
  have hgrowth : HasLinearSubdiffGrowth f := hasLinearSubdiffGrowth_sparseBregmanObj zero_le_one
  have hreg : IsLinearlyRegular (Optimization.hilbertSubdiff f (primalSol A b f))
      (LinearMap.range (matrixCLM A).adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin 3))) := by
    have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one A b hcons hf
    obtain ⟨yOpt, hyOpt⟩ := hopt.1
    exact isLinearlyRegular_subdiff_sparseBregmanObj_range_adjoint zero_le_one (matrixCLM A)
      ⟨(matrixCLM A).adjoint yOpt, (hopt.2.2.2 yOpt hyOpt).2, yOpt, rfl⟩
  exact ⟨hrow, hcons, hsurj, hf, hcalm, hgrowth, hreg⟩

end RestartedARBK

end Papers.arxiv_2310_17338
