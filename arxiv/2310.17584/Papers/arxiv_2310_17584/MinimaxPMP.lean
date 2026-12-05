module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Cipriani, Alessandro Scagliotti,
   Tobias Wöhrer, "A minimax optimal control approach for robust neural ODEs", arXiv:2310.17584,
   https://arxiv.org/abs/2310.17584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ConvexTaylor
public import PaperLib.Optimization.Control.MaximumPrinciple.AbstractMaximumPrinciple
public import Papers.arxiv_2310_17584.NeedleReachable
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sion
import Papers.arxiv_2310_17584.NumericsAndWitnesses

/-!
# Pontryagin Maximum Principle for Minimax Optimal Control of Neural ODEs

Formalization of Theorem 1, Remark 4,
and Section 2.2 ("Interpretation of the PMP") of Cipriani, Scagliotti, and Wöhrer, "A minimax
optimal control approach for robust neural ODEs" (`arXiv:2310.17584`), together with a constructive
counterexample showing that the literal compiled-source adjoint ODE sign in `\eqref{eq:pmp_covect}`
fails without the minus sign:

1. **Backward adjoint flow and subdifferential weight decomposition**:
   `continuousBackwardAdjointTraj` (linear in the terminal covector `P_T` and solving the backward
   adjoint ODE), `exists_weights_of_neg_mem_subdifferential` (unpacking `-P_T ∈ ∂Ψ(X̄(T))` into
   active simplex weights `γ_i^j` via Lemma `\label{lem:max_rule}`), and finite-collection minimax
   separation via the Abstract Maximum Principle and Sion's minimax
   theorem.
2. **Main theorem (`Theorem 1`)**: `minimax_pmp`, proving that every
   strong local minimizer `(u_bar, X_bar)` satisfies `IsMinimaxPMPExtremal F T U g u_bar X_bar`.
3. **Weighted smooth interpretation (`Section 2.2`) & measure-valued formulation (`Remark 4`)**:
   `minimax_pmp_weighted_smooth`, `perturbationWeightMeasure`, and
   `IsMinimaxPMPExtremal.to_measure_formulation`.
4. **Source erratum counterexample**: `not_isMinimaxPMPExtremalUnrepaired_counterexample`,
   demonstrating on a 2D rotational linear neural ODE satisfying all standing hypotheses `(A1)`,
   `(A2)`, compact `U`, and global/strong local optimality that `IsMinimaxPMPExtremalUnrepaired`
   fails.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2310_17584

/-! ### 1. Backward Adjoint Flow and Subdifferential Weight Decomposition -/

section BackwardAdjointAndSubdiff

/-- Unique backward adjoint particle trajectory `p : ℝ → StateVec d` on `[0, T]` solving
`p(t) = P_T_ij + ∫ τ in t..T, (D_x F(x_bar(τ), u_bar(τ)))* p(τ)`. -/
private noncomputable def backwardAdjointParticle {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (u_bar : AdmissibleControl T m U)
    {x_bar : ℝ → StateVec d} (hx_bar : ContinuousOn x_bar (Set.Icc 0 T))
    (P_T_ij : StateVec d) : ℝ → StateVec d :=
  (ODE.existsUnique_backwardAdjointSol hT
    (aestronglyMeasurable_and_integrableOn_fderiv_state hF hT u_bar hx_bar).1
    (aestronglyMeasurable_and_integrableOn_fderiv_state hF hT u_bar hx_bar).2
    (integrableOn_zero (μ := volume)) P_T_ij).choose

private lemma backwardAdjointParticle_spec {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (u_bar : AdmissibleControl T m U)
    {x_bar : ℝ → StateVec d} (hx_bar : ContinuousOn x_bar (Set.Icc 0 T))
    (P_T_ij : StateVec d) :
    AbsolutelyContinuousOnInterval (backwardAdjointParticle hF hT u_bar hx_bar P_T_ij) 0 T ∧
      backwardAdjointParticle hF hT u_bar hx_bar P_T_ij T = P_T_ij ∧
      (∀ t ∈ Set.Icc 0 T,
        backwardAdjointParticle hF hT u_bar hx_bar P_T_ij t =
          P_T_ij + ∫ τ in t..T,
            (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint
              (backwardAdjointParticle hF hT u_bar hx_bar P_T_ij τ)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        HasDerivAt (backwardAdjointParticle hF hT u_bar hx_bar P_T_ij)
          (-(fderiv ℝ (fun z ↦ F z (u_bar.toLp t)) (x_bar t)).adjoint
            (backwardAdjointParticle hF hT u_bar hx_bar P_T_ij t)) t) := by
  dsimp only [backwardAdjointParticle]
  have hspec := (ODE.existsUnique_backwardAdjointSol hT
    (aestronglyMeasurable_and_integrableOn_fderiv_state hF hT u_bar hx_bar).1
    (aestronglyMeasurable_and_integrableOn_fderiv_state hF hT u_bar hx_bar).2
    (integrableOn_zero (μ := volume)) P_T_ij).choose_spec
  refine ⟨hspec.1, hspec.2.1, fun t ht ↦ ?_, ?_⟩
  · simpa only [add_zero] using hspec.2.2.1 t ht
  · filter_upwards [hspec.2.2.2.1] with t ht
    simpa only [sub_zero] using ht

private lemma backwardAdjointParticle_unique {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (u_bar : AdmissibleControl T m U)
    {x_bar : ℝ → StateVec d} (hx_bar : ContinuousOn x_bar (Set.Icc 0 T))
    (P_T_ij : StateVec d) {q : ℝ → StateVec d} (hq_cont : ContinuousOn q (Set.Icc 0 T))
    (hq_sol : ∀ t ∈ Set.Icc 0 T,
      q t = P_T_ij + ∫ τ in t..T,
        (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint (q τ)) :
    Set.EqOn q (backwardAdjointParticle hF hT u_bar hx_bar P_T_ij) (Set.Icc 0 T) :=
  (ODE.existsUnique_backwardAdjointSol hT
    (aestronglyMeasurable_and_integrableOn_fderiv_state hF hT u_bar hx_bar).1
    (aestronglyMeasurable_and_integrableOn_fderiv_state hF hT u_bar hx_bar).2
    (integrableOn_zero (μ := volume)) P_T_ij).choose_spec.2.2.2.2 q hq_cont
    (fun t ht ↦ by simpa only [add_zero] using hq_sol t ht)

private lemma backwardAdjointParticle_add {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (u_bar : AdmissibleControl T m U)
    {x_bar : ℝ → StateVec d} (hx_bar : ContinuousOn x_bar (Set.Icc 0 T))
    (v₁ v₂ : StateVec d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    backwardAdjointParticle hF hT u_bar hx_bar (v₁ + v₂) t =
      backwardAdjointParticle hF hT u_bar hx_bar v₁ t +
        backwardAdjointParticle hF hT u_bar hx_bar v₂ t := by
  let p₁ := backwardAdjointParticle hF hT u_bar hx_bar v₁
  let p₂ := backwardAdjointParticle hF hT u_bar hx_bar v₂
  have h1 := backwardAdjointParticle_spec hF hT u_bar hx_bar v₁
  have h2 := backwardAdjointParticle_spec hF hT u_bar hx_bar v₂
  have hcont₁ : ContinuousOn p₁ (Set.Icc 0 T) := Set.uIcc_of_le hT ▸ h1.1.continuousOn
  have hcont₂ : ContinuousOn p₂ (Set.Icc 0 T) := Set.uIcc_of_le hT ▸ h2.1.continuousOn
  have hAJ := aestronglyMeasurable_and_integrableOn_fderiv_state hF hT u_bar hx_bar
  have hint : ∀ (p : ℝ → StateVec d) (hp : ContinuousOn p (Set.Icc 0 T)) (r : ℝ),
      r ∈ Set.Icc 0 T →
      IntervalIntegrable
        (fun τ ↦ (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint (p τ)) volume r T := by
    intro p hp r hr
    obtain ⟨M_p, hM_p⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.2]
    have hsub : Set.Icc r T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left hr.1
    have hmeas : AEStronglyMeasurable
        (fun τ ↦ (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint (p τ))
        (volume.restrict (Set.Icc r T)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := StateVec d)
            (F := StateVec d)).continuous.comp_aestronglyMeasurable
          (hAJ.1.mono_measure (Measure.restrict_mono hsub le_rfl))).prodMk
          ((hp.mono hsub).aestronglyMeasurable measurableSet_Icc))
    refine ((hAJ.2.mono_set hsub).mul_const (max M_p 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hadj_norm :
        ‖(fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint‖ =
          ‖fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)‖ :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := StateVec d) (F := StateVec d)).norm_map _
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hadj_norm]
    exact mul_le_mul_of_nonneg_left
      ((hM_p τ (hsub hτ)).trans (le_max_left M_p (0 : ℝ))) (norm_nonneg _)
  refine (backwardAdjointParticle_unique hF hT u_bar hx_bar (v₁ + v₂) (hcont₁.add hcont₂)
    (fun r hr ↦ ?_) ht).symm
  change backwardAdjointParticle hF hT u_bar hx_bar v₁ r +
    backwardAdjointParticle hF hT u_bar hx_bar v₂ r = (v₁ + v₂) + ∫ τ in r..T,
    (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint (p₁ τ + p₂ τ)
  have hmap : (fun τ ↦ (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint (p₁ τ + p₂ τ)) =
      fun τ ↦ (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint (p₁ τ) +
        (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint (p₂ τ) := by
    funext τ; exact (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint.map_add (p₁ τ) (p₂ τ)
  rw [hmap, intervalIntegral.integral_add (hint p₁ hcont₁ r hr) (hint p₂ hcont₂ r hr),
    h1.2.2.1 r hr, h2.2.2.1 r hr]
  abel

private lemma backwardAdjointParticle_smul {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (u_bar : AdmissibleControl T m U)
    {x_bar : ℝ → StateVec d} (hx_bar : ContinuousOn x_bar (Set.Icc 0 T))
    (c : ℝ) (v : StateVec d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    backwardAdjointParticle hF hT u_bar hx_bar (c • v) t =
      c • backwardAdjointParticle hF hT u_bar hx_bar v t := by
  let p := backwardAdjointParticle hF hT u_bar hx_bar v
  have h1 := backwardAdjointParticle_spec hF hT u_bar hx_bar v
  have hcont : ContinuousOn p (Set.Icc 0 T) := Set.uIcc_of_le hT ▸ h1.1.continuousOn
  refine (backwardAdjointParticle_unique hF hT u_bar hx_bar (c • v)
    ((continuousOn_const (c := c)).smul hcont) (fun r hr ↦ ?_) ht).symm
  change c • backwardAdjointParticle hF hT u_bar hx_bar v r = c • v + ∫ τ in r..T,
    (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint (c • p τ)
  have hmap : (fun τ ↦ (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint (c • p τ)) =
      fun τ ↦ c • (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint (p τ) := by
    funext τ; exact (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)).adjoint.map_smul c (p τ)
  rw [hmap, intervalIntegral.integral_smul, h1.2.2.1 r hr, smul_add]

/-- Whole-ensemble continuous backward adjoint trajectory `t ↦ P(t) ∈ EnsembleState M N d` with
terminal value `P(T) = P_T`. -/
noncomputable def continuousBackwardAdjointTraj {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) (P_T : EnsembleState M N d) (t : ℝ) :
    EnsembleState M N d :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦
    backwardAdjointParticle hF hT u_bar
      (continuousOn_coord (ensembleTraj hF hT hU u_bar x₀ α)
        (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j) (P_T i j) t

/-- Terminal value `continuousBackwardAdjointTraj ... P_T T = P_T`. -/
@[simp, grind =]
theorem continuousBackwardAdjointTraj_T {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) (P_T : EnsembleState M N d) :
    continuousBackwardAdjointTraj hF hT hU u_bar x₀ α P_T T = P_T := by
  dsimp only [continuousBackwardAdjointTraj]
  refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
  exact (backwardAdjointParticle_spec hF hT u_bar
    (continuousOn_coord (ensembleTraj hF hT hU u_bar x₀ α)
      (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j) (P_T i j)).2.1

/-- Linear map `P_T ↦ continuousBackwardAdjointTraj ... P_T t` at a fixed time `t ∈ [0, T]`. -/
private noncomputable def backwardAdjointEvalLM {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    EnsembleState M N d →ₗ[ℝ] EnsembleState M N d where
  toFun P_T := continuousBackwardAdjointTraj hF hT hU u_bar x₀ α P_T t
  map_add' P₁ P₂ := by
    dsimp only [continuousBackwardAdjointTraj]
    exact PiLp.ext fun i ↦ PiLp.ext fun j ↦
      backwardAdjointParticle_add hF hT u_bar
        (continuousOn_coord (ensembleTraj hF hT hU u_bar x₀ α)
          (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j) (P₁ i j) (P₂ i j) ht
  map_smul' c P := by
    dsimp only [continuousBackwardAdjointTraj]
    exact PiLp.ext fun i ↦ PiLp.ext fun j ↦
      backwardAdjointParticle_smul hF hT u_bar
        (continuousOn_coord (ensembleTraj hF hT hU u_bar x₀ α)
          (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j) c (P i j) ht

private lemma continuous_backwardAdjointTraj_at {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Continuous
      (fun P_T : EnsembleState M N d ↦ continuousBackwardAdjointTraj hF hT hU u_bar x₀ α P_T t) :=
  (backwardAdjointEvalLM hF hT hU u_bar x₀ α ht).continuous_of_finiteDimensional

/-- Unpacking `-P_T ∈ ∂(ensembleTerminalCost g)(X_bar T)` into simplex weights `γ_i^j ≥ 0`
supported on active maximizers with `P_T i j = -(1 / M) γ_i^j ∇g_i(X_bar T i j)`
(Lemma `\label{lem:max_rule}`). -/
private lemma exists_weights_of_neg_mem_subdifferential {M N d : ℕ} [NeZero N]
    {g : Fin M → StateVec d → ℝ} (hg : IsAdmissibleTerminalCost g)
    (X_T P_T : EnsembleState M N d)
    (hsub : -P_T ∈ TauCeti.subdifferential (innerₗ (EnsembleState M N d))
      (fun X ↦ (ensembleTerminalCost (N := N) g X : EReal)) X_T) :
    ∃ γ : Fin M → Fin N → ℝ,
      (∀ i j, 0 ≤ γ i j) ∧
      (∀ i, ∑ j : Fin N, γ i j = 1) ∧
      (∀ i j, 0 < γ i j →
        g i (X_T i j) =
          Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun k : Fin N ↦ g i (X_T i k))) ∧
      (∀ i j, P_T i j = -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_T i j)) := by
  by_cases hM : M = 0
  · subst hM
    refine ⟨fun _ _ ↦ (N : ℝ)⁻¹, fun i _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i _ _ ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i⟩
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    let Φ : Fin M → PerturbedStates N d → ℝ := fun i Y ↦
      Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun j : Fin N ↦ g i (Y j))
    have hsum_sub : ((M : ℝ) • (-P_T)) ∈
        TauCeti.subdifferential (innerₗ (EnsembleState M N d))
          (fun X ↦ ((∑ i : Fin M, Φ i (X i) : ℝ) : EReal)) X_T := by
      rw [TauCeti.mem_subdifferential_coe_iff] at hsub ⊢
      intro Z
      have hZ := hsub Z
      rw [innerₗ_apply_apply] at hZ ⊢
      simp only [ensembleTerminalCost_def] at hZ
      have hmul := mul_le_mul_of_nonneg_left hZ hM_pos.le
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul, one_mul] at hmul
      rw [real_inner_smul_right]
      linarith
    have hcoord_sub : ∀ i : Fin M, ((M : ℝ) • (-P_T)) i ∈
        TauCeti.subdifferential (innerₗ (PerturbedStates N d))
          (fun Y ↦ (Φ i Y : EReal)) (X_T i) := fun i ↦
      Optimization.subdifferential_piLp_sum_subset Φ X_T ((M : ℝ) • (-P_T)) hsum_sub i
    choose γ p hγ_nn hγ_sum hγ_inact hp_mem hp_eq using fun i : Fin M ↦
      Optimization.subdifferential_finsetSup_pi_subset (fun j ↦ hg.convexOn i) (hcoord_sub i)
    refine ⟨γ, hγ_nn, hγ_sum, fun i j hpos ↦ ?_, fun i j ↦ ?_⟩
    · have hle : g i (X_T i j) ≤ Φ i (X_T i) :=
        Finset.le_sup' (fun k : Fin N ↦ g i (X_T i k)) (Finset.mem_univ j)
      have hnotlt : ¬ (g i (X_T i j) < Φ i (X_T i)) := fun hlt ↦
        (ne_of_gt hpos) (hγ_inact i j hlt)
      exact le_antisymm hle (not_lt.mp hnotlt)
    · have hp_sing := Optimization.subdifferential_innerₗ_eq_singleton_of_hasFDerivAt
        (hg.convexOn i) ((hg.differentiable i (X_T i j)).hasFDerivAt)
      have hp_eq_grad : p i j = gradient (g i) (X_T i j) := by
        have hmem := hp_mem i j
        rw [hp_sing, Set.mem_singleton_iff] at hmem
        exact hmem
      have hM_eq : (M : ℝ) • (-P_T i j) = γ i j • gradient (g i) (X_T i j) := by
        have h1 : ((M : ℝ) • (-P_T)) i j = γ i j • p i j := hp_eq i j
        rw [hp_eq_grad] at h1
        exact h1
      calc P_T i j
          = -((M : ℝ)⁻¹ • ((M : ℝ) • (-P_T i j))) := by
              rw [smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul, neg_neg]
        _ = -((M : ℝ)⁻¹ • (γ i j • gradient (g i) (X_T i j))) := by rw [hM_eq]
        _ = -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_T i j) := by
              rw [smul_smul, neg_smul]

/-- Finite-collection minimax separation (`root.tex:517-547`): for any finite set `S` of
`(t, ω)` pairs with `t` an ensemble Lebesgue point and `ω ∈ U`, there exists a terminal covector
`P_T_star ∈ -∂Ψ(X̄(T))` whose backward adjoint trajectory `P` maximizes the Hamiltonian at every
`(t, ω) ∈ S`. -/
private lemma exists_terminalCovector_forall_mem_finset {M N d m : ℕ} [NeZero N]
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    {g : Fin M → StateVec d → ℝ} (hg : IsAdmissibleTerminalCost g)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d)
    {u_bar : AdmissibleControl T m U}
    (hmin : IsStrongLocalMin hF hT hU g x₀ α u_bar)
    (S : Finset (ℝ × ControlVec m))
    (hS : ∀ q ∈ S, IsEnsembleLebesguePoint F T U u_bar (ensembleTraj hF hT hU u_bar x₀ α) q.1 ∧
      q.2 ∈ U) :
    let X_bar := ensembleTraj hF hT hU u_bar x₀ α
    let K_neg : Set (EnsembleState M N d) :=
      Neg.neg '' TauCeti.subdifferential (innerₗ (EnsembleState M N d))
        (fun X ↦ (ensembleTerminalCost (N := N) g X : EReal)) (X_bar T)
    ∃ P_T ∈ K_neg, ∀ q ∈ S,
      ensembleHamiltonian F (X_bar q.1)
          (continuousBackwardAdjointTraj hF hT hU u_bar x₀ α P_T q.1) q.2 ≤
        ensembleHamiltonian F (X_bar q.1)
          (continuousBackwardAdjointTraj hF hT hU u_bar x₀ α P_T q.1) (u_bar.toLp q.1) := by
  intro X_bar K_neg
  let Ψ : EnsembleState M N d → ℝ := ensembleTerminalCost (N := N) g
  let subdiffΨ : Set (EnsembleState M N d) :=
    TauCeti.subdifferential (innerₗ (EnsembleState M N d))
      (fun X ↦ (Ψ X : EReal)) (X_bar T)
  have hΨ_conv : ConvexOn ℝ Set.univ Ψ := convexOn_ensembleTerminalCost fun i ↦ hg.convexOn i
  have hsubdiff_ne : subdiffΨ.Nonempty :=
    Optimization.nonempty_subdifferential_innerₗ_of_finiteDimensional hΨ_conv (X_bar T)
  have hsubdiff_comp : IsCompact subdiffΨ :=
    Optimization.isCompact_subdifferential_innerₗ hΨ_conv (X_bar T)
  have hsubdiff_conv : Convex ℝ subdiffΨ :=
    TauCeti.convex_subdifferential (innerₗ (EnsembleState M N d))
      (fun X ↦ (Ψ X : EReal)) (X_bar T)
  have hK_ne : K_neg.Nonempty := hsubdiff_ne.image _
  have hK_comp : IsCompact K_neg := hsubdiff_comp.image continuous_neg
  have hK_conv : Convex ℝ K_neg := by
    have hlin := hsubdiff_conv.linear_image
      (-LinearMap.id : EnsembleState M N d →ₗ[ℝ] EnsembleState M N d)
    convert hlin using 1
  by_cases hS_empty : S = ∅
  · obtain ⟨P_T, hP_T⟩ := hK_ne
    exact ⟨P_T, hP_T, fun q hq ↦ by simp [hS_empty] at hq⟩
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
    let r : ℕ := S.card
    have hr_pos : 0 < r := Finset.Nonempty.card_pos hS_ne
    let e : Fin r ≃ S := S.equivFin.symm
    let t_pts : Fin r → ℝ := fun k ↦ (e k).1.1
    let ω : Fin r → ControlVec m := fun k ↦ (e k).1.2
    have ht_leb : ∀ k : Fin r, IsEnsembleLebesguePoint F T U u_bar X_bar (t_pts k) :=
      fun k ↦ (hS (e k).1 (e k).2).1
    have hω : ∀ k : Fin r, ω k ∈ U := fun k ↦ (hS (e k).1 (e k).2).2
    let L : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EnsembleState M N d :=
      needleConeLinearMap hF hT hU u_bar x₀ α t_pts ω
    let C_ball : Set (EuclideanSpace ℝ (Fin r)) := nonnegOrthant r ∩ Metric.closedBall 0 1
    have hclosed_nn : IsClosed (nonnegOrthant r) := by
      have hcl : IsClosed (⋂ k : Fin r, { c : EuclideanSpace ℝ (Fin r) | (0 : ℝ) ≤ c k }) :=
        isClosed_iInter fun k ↦ isClosed_le continuous_const
          (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) k)
      convert hcl using 1
      ext c
      simp [nonnegOrthant_def]
    have hC_ne : C_ball.Nonempty :=
      ⟨0, fun _ ↦ le_rfl, Metric.mem_closedBall_self zero_le_one⟩
    have hC_comp : IsCompact C_ball :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin r)) 1).inter_left hclosed_nn
    have hC_conv : Convex ℝ C_ball :=
      (convex_nonnegOrthant r).inter (convex_closedBall 0 1)
    let V_ball : Set (EnsembleState M N d) := L '' C_ball
    have hV_ne : V_ball.Nonempty := hC_ne.image L
    have hV_comp : IsCompact V_ball := hC_comp.image L.toContinuousLinearMap.continuous
    have hV_conv : Convex ℝ V_ball := hC_conv.linear_image L
    obtain ⟨P_T_star, hP_T_star, v_star, hv_star, hsaddle⟩ :=
      Sion.exists_isSaddlePointOn (f := fun P v : EnsembleState M N d ↦ inner ℝ P v)
        hK_ne hK_conv hK_comp
        (fun v _ ↦ (continuous_id.inner continuous_const).continuousOn.lowerSemicontinuousOn)
        (fun v _ ↦ ConvexOn.quasiconvexOn ⟨hK_conv, fun P₁ _ P₂ _ a b _ _ _ ↦ by
          simp only [inner_add_left, real_inner_smul_left]; exact le_rfl⟩)
        hV_conv hV_ne hV_comp
        (fun P _ ↦ (continuous_const.inner continuous_id).continuousOn.upperSemicontinuousOn)
        (fun P _ ↦ ConcaveOn.quasiconcaveOn ⟨hV_conv, fun v₁ _ v₂ _ a b _ _ _ ↦ by
          simp only [inner_add_right, real_inner_smul_right]; exact le_rfl⟩)
    have hv_star_cone : v_star ∈ L '' nonnegOrthant r := by
      rcases hv_star with ⟨c, hc, rfl⟩
      exact ⟨c, hc.1, rfl⟩
    obtain ⟨ε₀, hε₀, hball_min⟩ := hmin.metric_local_min
    let R_ball : Set (EnsembleState M N d) :=
      (fun u : AdmissibleControl T m U ↦ ensembleTraj hF hT hU u x₀ α T) '' Metric.ball u_bar ε₀
    have hamp := Optimization.abstract_maximum_principle_unconstrained (R := R_ball) hΨ_conv
      ⟨u_bar, Metric.mem_ball_self hε₀, rfl⟩ zero_lt_one
      (fun z ⟨⟨u, hu_mem, hu_eq⟩, _⟩ ↦ hu_eq ▸ hball_min u hu_mem)
      (isBoltyanskiCone_reachableBall hF hT hU u_bar x₀ α t_pts ω (hr := hr_pos) ht_leb hω hε₀)
    obtain ⟨q_star, hq_star_mem, hq_star_nonneg⟩ := hamp.2 v_star hv_star_cone
    have hneg_q_star_mem : -q_star ∈ K_neg := ⟨q_star, hq_star_mem, rfl⟩
    have hv_star_le_zero : inner ℝ P_T_star v_star ≤ 0 := by
      have hs1 := hsaddle (-q_star) hneg_q_star_mem v_star hv_star
      dsimp only at hs1
      rw [inner_neg_left] at hs1
      linarith
    refine ⟨P_T_star, hP_T_star, fun q hq ↦ ?_⟩
    let k : Fin r := e.symm ⟨q, hq⟩
    have hq_eq : (e k).1 = q := by simp [k]
    let e_k : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single k 1
    have hek_mem : e_k ∈ C_ball := by
      refine ⟨fun m ↦ ?_, ?_⟩
      · simp only [e_k, PiLp.single_apply]
        split_ifs <;> norm_num
      · rw [Metric.mem_closedBall, dist_zero_right]
        simp [e_k]
    have hLek_eq : L e_k =
        ensemblePropagator hF hT hU u_bar
          (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) (t_pts k) T
          (needleDir hF hT hU u_bar x₀ α (t_pts k) (ω k)) := by
      simp only [L, needleConeLinearMap_apply, e_k]
      rw [Finset.sum_eq_single k
        (fun m _ hmk ↦ by simp [hmk])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp [needleDir_def]
    have hinner_prop_le : inner ℝ P_T_star
        (ensemblePropagator hF hT hU u_bar
          (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) (t_pts k) T
          (needleDir hF hT hU u_bar x₀ α (t_pts k) (ω k))) ≤ 0 := by
      rw [← hLek_eq]
      exact (hsaddle P_T_star hP_T_star (L e_k) ⟨e_k, hek_mem, rfl⟩).trans hv_star_le_zero
    let P_traj := continuousBackwardAdjointTraj hF hT hU u_bar x₀ α P_T_star
    have hP_T : P_traj T = P_T_star :=
      continuousBackwardAdjointTraj_T hF hT hU u_bar x₀ α P_T_star
    have hx_coord : ∀ i j,
        ContinuousOn (fun t ↦ (X_bar t) i j) (Set.Icc 0 T) := fun i j ↦
      continuousOn_coord (ensembleTraj hF hT hU u_bar x₀ α)
        (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j
    have hP_cont : ∀ i j, ContinuousOn (fun t ↦ P_traj t i j) (Set.Icc 0 T) := fun i j ↦
      Set.uIcc_of_le hT ▸
        (backwardAdjointParticle_spec hF hT u_bar (hx_coord i j) (P_T_star i j)).1.continuousOn
    have hP_ode : ∀ i j, ∀ t ∈ Set.Icc 0 T,
        P_traj t i j = P_traj T i j + ∫ τ in t..T,
          (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (X_bar τ i j)).adjoint (P_traj τ i j) := by
      intro i j t ht
      rw [hP_T]
      exact (backwardAdjointParticle_spec hF hT u_bar (hx_coord i j) (P_T_star i j)).2.2.1 t ht
    have hdual := inner_backwardAdjoint_ensemblePropagator hF hT hU u_bar
      (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) hP_cont hP_ode
      (Set.Ioo_subset_Icc_self (ht_leb k).1)
      (needleDir hF hT hU u_bar x₀ α (t_pts k) (ω k))
    rw [hP_T] at hdual
    have hinner_tk : inner ℝ (P_traj (t_pts k))
        (needleDir hF hT hU u_bar x₀ α (t_pts k) (ω k)) ≤ 0 := by
      rw [← hdual]
      exact hinner_prop_le
    simp only [needleDir_def, inner_sub_right, sub_nonpos] at hinner_tk
    have htk_eq : t_pts k = q.1 := congrArg Prod.fst hq_eq
    have hωk_eq : ω k = q.2 := congrArg Prod.snd hq_eq
    simpa only [P_traj, htk_eq, hωk_eq, ensembleHamiltonian_def] using hinner_tk

/-- Compact finite-intersection step (`root.tex:556`): existence of a single terminal covector
`P_T_star ∈ -∂Ψ(X̄(T))` whose backward adjoint trajectory maximizes the Hamiltonian at every
ensemble Lebesgue point `t` and every `ω ∈ U`. -/
private lemma exists_terminalCovector_forall_lebesgue_mem {M N d m : ℕ} [NeZero N]
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    {g : Fin M → StateVec d → ℝ} (hg : IsAdmissibleTerminalCost g)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d)
    {u_bar : AdmissibleControl T m U}
    (hmin : IsStrongLocalMin hF hT hU g x₀ α u_bar) :
    let X_bar := ensembleTraj hF hT hU u_bar x₀ α
    let K_neg : Set (EnsembleState M N d) :=
      Neg.neg '' TauCeti.subdifferential (innerₗ (EnsembleState M N d))
        (fun X ↦ (ensembleTerminalCost (N := N) g X : EReal)) (X_bar T)
    ∃ P_T ∈ K_neg, ∀ (t : ℝ) (ω : ControlVec m),
      IsEnsembleLebesguePoint F T U u_bar X_bar t → ω ∈ U →
        ensembleHamiltonian F (X_bar t)
            (continuousBackwardAdjointTraj hF hT hU u_bar x₀ α P_T t) ω ≤
          ensembleHamiltonian F (X_bar t)
            (continuousBackwardAdjointTraj hF hT hU u_bar x₀ α P_T t) (u_bar.toLp t) := by
  intro X_bar K_neg
  let Ψ : EnsembleState M N d → ℝ := ensembleTerminalCost (N := N) g
  have hΨ_conv : ConvexOn ℝ Set.univ Ψ := convexOn_ensembleTerminalCost fun i ↦ hg.convexOn i
  have hK_comp : IsCompact K_neg := by
    dsimp only [K_neg]
    exact (Optimization.isCompact_subdifferential_innerₗ hΨ_conv (X_bar T)).image continuous_neg
  let Idx := { q : ℝ × ControlVec m // IsEnsembleLebesguePoint F T U u_bar X_bar q.1 ∧ q.2 ∈ U }
  let C : Idx → Set (EnsembleState M N d) := fun q ↦
    { P_T | ensembleHamiltonian F (X_bar q.1.1)
          (continuousBackwardAdjointTraj hF hT hU u_bar x₀ α P_T q.1.1) q.1.2 ≤
        ensembleHamiltonian F (X_bar q.1.1)
          (continuousBackwardAdjointTraj hF hT hU u_bar x₀ α P_T q.1.1) (u_bar.toLp q.1.1) }
  have hC_closed : ∀ q : Idx, IsClosed (C q) := fun q ↦ by
    have ht_Icc : q.1.1 ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self q.2.1.1
    have hcont_adj := continuous_backwardAdjointTraj_at hF hT hU u_bar x₀ α ht_Icc
    have hcont_lhs : Continuous (fun P_T : EnsembleState M N d ↦
        ensembleHamiltonian F (X_bar q.1.1)
          (continuousBackwardAdjointTraj hF hT hU u_bar x₀ α P_T q.1.1) q.1.2) :=
      hcont_adj.inner continuous_const
    have hcont_rhs : Continuous (fun P_T : EnsembleState M N d ↦
        ensembleHamiltonian F (X_bar q.1.1)
          (continuousBackwardAdjointTraj hF hT hU u_bar x₀ α P_T q.1.1) (u_bar.toLp q.1.1)) :=
      hcont_adj.inner continuous_const
    exact isClosed_le hcont_lhs hcont_rhs
  have hnonempty : (K_neg ∩ ⋂ q : Idx, C q).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨s, hs⟩ := hK_comp.elim_finite_subfamily_closed C hC_closed
      (Set.disjoint_iff_inter_eq_empty.mpr hempty)
    let S : Finset (ℝ × ControlVec m) := s.image Subtype.val
    have hS : ∀ p ∈ S, IsEnsembleLebesguePoint F T U u_bar X_bar p.1 ∧ p.2 ∈ U := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact q.2
    obtain ⟨P_T, hP_T_mem, hP_T_all⟩ :=
      exists_terminalCovector_forall_mem_finset hF hT hU hg x₀ α hmin S hS
    have hmem_inter : P_T ∈ K_neg ∩ ⋂ q ∈ s, C q := by
      refine ⟨hP_T_mem, Set.mem_iInter₂.mpr fun q hqs ↦ ?_⟩
      exact hP_T_all q.1 (Finset.mem_image_of_mem Subtype.val hqs)
    exact Set.disjoint_left.mp hs hmem_inter.1 hmem_inter.2
  obtain ⟨P_T_star, hP_T_star_mem, hP_T_star_all⟩ := hnonempty
  refine ⟨P_T_star, hP_T_star_mem, fun t ω ht hω ↦ ?_⟩
  exact Set.mem_iInter.mp hP_T_star_all ⟨(t, ω), ht, hω⟩

end BackwardAdjointAndSubdiff

/-! ### 2. Main Minimax Pontryagin Maximum Principle (`Theorem 1`) -/

section MainTheorem

/-- **Pontryagin Maximum Principle for minimax optimal control** (`Theorem 1`): if `(u_bar,
X_bar)` is a strong local minimizer of the minimax
ensemble control problem on `[0, T]` with compact control set `U` under `(A1)` and `(A2)`, then
there exist simplex weights `γ_i^j ≥ 0` (`∑_j γ_i^j = 1`) supported on active terminal worst-case
indices and an absolutely continuous adjoint curve `P` solving the backward adjoint system
`ṗ_i^j(t) = -D_x F(x̄_i^j(t), ū(t))* p_i^j(t)` with terminal condition
`p_i^j(T) = -(1 / M) γ_i^j ∇g_i(x̄_i^j(T))` and maximizing `H(X̄(t), P(t), ·)` over `U` a.e. -/
theorem minimax_pmp {M N d m : ℕ} [NeZero N]
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    {g : Fin M → StateVec d → ℝ} (hg : IsAdmissibleTerminalCost g)
    {x₀ : Fin M → StateVec d} {α : Fin M → Fin N → StateVec d}
    {u_bar : AdmissibleControl T m U} {X_bar : ℝ → EnsembleState M N d}
    (hproc : IsAdmissibleProcess F T U x₀ α u_bar X_bar)
    (hmin : IsStrongLocalMin hF hT hU g x₀ α u_bar) :
    IsMinimaxPMPExtremal F T U g u_bar X_bar := by
  have heq_traj := hproc.eqOn_ensembleTraj hF hT hU
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hXT_eq : X_bar T = ensembleTraj hF hT hU u_bar x₀ α T := heq_traj hT_mem
  obtain ⟨P_T_star, hP_T_star_mem, hH_leb⟩ :=
    exists_terminalCovector_forall_lebesgue_mem hF hT hU hg x₀ α hmin
  rcases hP_T_star_mem with ⟨q_star, hq_star_sub, hP_T_star_eq⟩
  have hneg_P_T_star : -P_T_star ∈ TauCeti.subdifferential (innerₗ (EnsembleState M N d))
      (fun X ↦ (ensembleTerminalCost (N := N) g X : EReal))
      (ensembleTraj hF hT hU u_bar x₀ α T) := by
    rw [← hP_T_star_eq, neg_neg]
    exact hq_star_sub
  obtain ⟨γ, hγ_nn, hγ_sum, hcomp, hP_T_form⟩ :=
    exists_weights_of_neg_mem_subdifferential hg (ensembleTraj hF hT hU u_bar x₀ α T)
      P_T_star hneg_P_T_star
  let P := continuousBackwardAdjointTraj hF hT hU u_bar x₀ α P_T_star
  refine ⟨γ, P, hγ_nn, hγ_sum, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact (backwardAdjointParticle_spec hF hT u_bar
      (continuousOn_coord (ensembleTraj hF hT hU u_bar x₀ α)
        (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j) (P_T_star i j)).1
  · intro i j
    dsimp only [P]
    rw [continuousBackwardAdjointTraj_T, hXT_eq]
    exact hP_T_form i j
  · intro i j
    have hae_ode := (backwardAdjointParticle_spec hF hT u_bar
      (continuousOn_coord (ensembleTraj hF hT hU u_bar x₀ α)
        (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j) (P_T_star i j)).2.2.2
    rw [ae_restrict_iff' measurableSet_Icc] at hae_ode ⊢
    filter_upwards [hae_ode] with t hderiv ht
    have hxt : X_bar t i j = ensembleTraj hF hT hU u_bar x₀ α t i j :=
      congrArg (fun Z : EnsembleState M N d ↦ Z i j) (heq_traj ht)
    rw [hxt]
    exact hderiv ht
  · have hae_leb := ae_isEnsembleLebesguePoint hF hT hU u_bar
      (continuousOn_ensembleTraj hF hT hU u_bar x₀ α)
    rw [ae_restrict_iff' measurableSet_Icc] at hae_leb ⊢
    filter_upwards [hae_leb] with t hleb ht ω hω
    rw [heq_traj ht]
    exact hH_leb t ω (hleb ht) hω
  · intro i j hpos
    rw [hXT_eq]
    exact hcomp i j hpos

/-- **Weighted smooth PMP characterization (`Section 2.2`, "Interpretation of the PMP")**:
any strong local minimizer `(u_bar, X_bar)` of the minimax control problem `J` admits simplex
weights `γ_i^j ≥ 0` supported on active terminal maximizers such that `(u_bar, X_bar)` is a PMP
extremal for the smooth weighted control problem `J_Γ`. -/
theorem minimax_pmp_weighted_smooth {M N d m : ℕ} [NeZero N]
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    {g : Fin M → StateVec d → ℝ} (hg : IsAdmissibleTerminalCost g)
    {x₀ : Fin M → StateVec d} {α : Fin M → Fin N → StateVec d}
    {u_bar : AdmissibleControl T m U} {X_bar : ℝ → EnsembleState M N d}
    (hproc : IsAdmissibleProcess F T U x₀ α u_bar X_bar)
    (hmin : IsStrongLocalMin hF hT hU g x₀ α u_bar) :
    ∃ γ : Fin M → Fin N → ℝ,
      (∀ i j, 0 ≤ γ i j) ∧
      (∀ i, ∑ j : Fin N, γ i j = 1) ∧
      (∀ i j, 0 < γ i j →
        g i (X_bar T i j) =
          Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
            (fun k : Fin N ↦ g i (X_bar T i k))) ∧
      IsWeightedSmoothPMPExtremal F T U g γ u_bar X_bar :=
  (minimax_pmp hF hT hU hg hproc hmin).to_weightedSmooth

end MainTheorem

/-! ### 3. Measure-Valued Adjoint Formulation (`Remark 4`) -/

section MeasureFormulation

/-- Discrete perturbation probability measure `Γ_i = ∑_j γ_i^j δ_j` on `Fin N` (`Remark 4`). -/
@[expose] noncomputable def perturbationWeightMeasure {N : ℕ} (γ_i : Fin N → ℝ) : Measure (Fin N) :=
  ∑ j : Fin N, ENNReal.ofReal (γ_i j) • Measure.dirac j

/-- Definitional unfolding of `perturbationWeightMeasure`. -/
theorem perturbationWeightMeasure_def {N : ℕ} (γ_i : Fin N → ℝ) :
    perturbationWeightMeasure γ_i =
      ∑ j : Fin N, ENNReal.ofReal (γ_i j) • Measure.dirac j := rfl

/-- When `γ_i` lies on the probability simplex (`γ_i j ≥ 0` and `∑_j γ_i j = 1`),
`perturbationWeightMeasure γ_i` is a probability measure on `Fin N`. -/
theorem isProbabilityMeasure_perturbationWeightMeasure {N : ℕ} {γ_i : Fin N → ℝ}
    (hnn : ∀ j, 0 ≤ γ_i j) (hsum : ∑ j : Fin N, γ_i j = 1) :
    IsProbabilityMeasure (perturbationWeightMeasure γ_i) := by
  refine ⟨?_⟩
  rw [perturbationWeightMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnn j), hsum, ENNReal.ofReal_one]

/-- Integral against `perturbationWeightMeasure γ_i` equals the weighted finite sum
`∑_j γ_i j * f j` when `γ_i j ≥ 0`. -/
theorem integral_perturbationWeightMeasure {N : ℕ} {γ_i : Fin N → ℝ}
    (hnn : ∀ j, 0 ≤ γ_i j) (f : Fin N → ℝ) :
    (∫ j : Fin N, f j ∂(perturbationWeightMeasure γ_i)) = ∑ j : Fin N, γ_i j * f j := by
  rw [perturbationWeightMeasure_def, ← Measure.sum_fintype,
    integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_ne_top) (hasSum_fintype _).summable,
    tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_ofReal (hnn j), smul_eq_mul]

/-- **Measure-valued PMP formulation (`Remark 4`)**:
rescaling the terminal covector to `Q_i^j(T) = -∇g_i(x̄_i^j(T))` and encoding `(γ_i^j)_j` as the
probability measure `Γ_i` on `Fin N`, the Hamiltonian maximization condition takes the
expectation form `(1 / M) ∑_i ∫ ⟪Q_i^j(t), F(x̄_i^j(t), ū(t))⟫ dΓ_i(j) ≥ ...` a.e. on `[0, T]`. -/
theorem IsMinimaxPMPExtremal.to_measure_formulation {M N d m : ℕ} [NeZero N]
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (g : Fin M → StateVec d → ℝ)
    {x₀ : Fin M → StateVec d} {α : Fin M → Fin N → StateVec d}
    {u_bar : AdmissibleControl T m U} {X_bar : ℝ → EnsembleState M N d}
    (hproc : IsAdmissibleProcess F T U x₀ α u_bar X_bar)
    (hext : IsMinimaxPMPExtremal F T U g u_bar X_bar) :
    ∃ (Γ : Fin M → Measure (Fin N)) (Q : ℝ → EnsembleState M N d),
      (∀ i, IsProbabilityMeasure (Γ i)) ∧
      (∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ Q t i j) 0 T) ∧
      (∀ i j, Q T i j = -gradient (g i) (X_bar T i j)) ∧
      (∀ i j, ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        HasDerivAt (fun s ↦ Q s i j)
          (-(fderiv ℝ (fun z ↦ F z (u_bar.toLp t)) (X_bar t i j)).adjoint (Q t i j)) t) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        ∀ ω ∈ U,
          (M : ℝ)⁻¹ * ∑ i : Fin M,
            (∫ j : Fin N, inner ℝ (Q t i j) (F (X_bar t i j) ω) ∂(Γ i)) ≤
          (M : ℝ)⁻¹ * ∑ i : Fin M,
            (∫ j : Fin N, inner ℝ (Q t i j) (F (X_bar t i j) (u_bar.toLp t)) ∂(Γ i))) := by
  obtain ⟨γ, P, hγ_nn, hγ_sum, hP_ac, hP_T, hP_ode, hH, _⟩ := hext
  have heq_traj := hproc.eqOn_ensembleTraj hF hT hU
  let Q_T : EnsembleState M N d :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ -gradient (g i) (X_bar T i j)
  let Q : ℝ → EnsembleState M N d := continuousBackwardAdjointTraj hF hT hU u_bar x₀ α Q_T
  refine ⟨fun i ↦ perturbationWeightMeasure (γ i), Q,
    fun i ↦ isProbabilityMeasure_perturbationWeightMeasure (hγ_nn i) (hγ_sum i),
    fun i j ↦ ?_,
    fun i j ↦ by simp [Q, Q_T],
    fun i j ↦ ?_, ?_⟩
  · dsimp only [Q, continuousBackwardAdjointTraj]
    exact (backwardAdjointParticle_spec hF hT u_bar
      (continuousOn_coord (ensembleTraj hF hT hU u_bar x₀ α)
        (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j) (Q_T i j)).1
  · dsimp only [Q, continuousBackwardAdjointTraj]
    have hae := (backwardAdjointParticle_spec hF hT u_bar
      (continuousOn_coord (ensembleTraj hF hT hU u_bar x₀ α)
        (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j) (Q_T i j)).2.2.2
    rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
    filter_upwards [hae] with t hd ht
    have hxt : X_bar t i j = ensembleTraj hF hT hU u_bar x₀ α t i j :=
      congrArg (fun Z : EnsembleState M N d ↦ Z i j) (heq_traj ht)
    rw [hxt]
    exact hd ht
  · have hP_eq_scaled : ∀ i j, ∀ t ∈ Set.Icc 0 T,
        P t i j = ((M : ℝ)⁻¹ * γ i j) • Q t i j := by
      intro i j t ht
      have hAJ := aestronglyMeasurable_and_integrableOn_fderiv_state hF hT u_bar
        (continuousOn_coord (ensembleTraj hF hT hU u_bar x₀ α)
          (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j)
      have hP_int :=
        (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
          (x := fun s ↦ P s i j)
          (g := fun s ↦ -(fderiv ℝ (fun z ↦ F z (u_bar.toLp s)) (X_bar s i j)).adjoint (P s i j))
          hT ?_).mp ⟨hP_ac i j, hP_ode i j⟩
      · have hP_back : ∀ r ∈ Set.Icc 0 T, P r i j = P T i j + ∫ τ in r..T,
            (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ))
              (ensembleTraj hF hT hU u_bar x₀ α τ i j)).adjoint (P τ i j) := by
          intro r hr
          have hT_eq := hP_int T ⟨hT, le_rfl⟩
          have hr_eq := hP_int r hr
          have hsub : Set.Icc r T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left hr.1
          have h_ii : IntervalIntegrable
              (fun τ ↦ (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ))
                (ensembleTraj hF hT hU u_bar x₀ α τ i j)).adjoint (P τ i j)) volume r T := by
            obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
              (Set.uIcc_of_le hT ▸ (hP_ac i j).continuousOn)
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.2]
            have hmeas : AEStronglyMeasurable
                (fun τ ↦ (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ))
                  (ensembleTraj hF hT hU u_bar x₀ α τ i j)).adjoint (P τ i j))
                (volume.restrict (Set.Icc r T)) :=
              isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
                (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := StateVec d)
                    (F := StateVec d)).continuous.comp_aestronglyMeasurable
                  (hAJ.1.mono_measure (Measure.restrict_mono hsub le_rfl))).prodMk
                  (((Set.uIcc_of_le hT ▸ (hP_ac i j).continuousOn).mono hsub).aestronglyMeasurable
                    measurableSet_Icc))
            refine ((hAJ.2.mono_set hsub).mul_const (max Mp 0)).mono' hmeas ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
            have hadj_norm :
                ‖(fderiv ℝ (fun z ↦ F z (u_bar.toLp τ))
                  (ensembleTraj hF hT hU u_bar x₀ α τ i j)).adjoint‖ =
                  ‖fderiv ℝ (fun z ↦ F z (u_bar.toLp τ))
                    (ensembleTraj hF hT hU u_bar x₀ α τ i j)‖ :=
              (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := StateVec d)
                (F := StateVec d)).norm_map _
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            rw [hadj_norm]
            exact mul_le_mul_of_nonneg_left
              ((hMp τ (hsub hτ)).trans (le_max_left Mp (0 : ℝ))) (norm_nonneg _)
          have h0r_ii : IntervalIntegrable
              (fun τ ↦ -(fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (X_bar τ i j)).adjoint (P τ i j))
              volume 0 r := by
            obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
              (Set.uIcc_of_le hT ▸ (hP_ac i j).continuousOn)
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1]
            have hsub0 : Set.Icc 0 r ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hr.2
            have hcongr_eq : Set.EqOn
                (fun τ ↦ -(fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (X_bar τ i j)).adjoint (P τ i j))
                (fun τ ↦ -(fderiv ℝ (fun z ↦ F z (u_bar.toLp τ))
                  (ensembleTraj hF hT hU u_bar x₀ α τ i j)).adjoint (P τ i j))
                (Set.Icc 0 r) := fun τ hτ ↦ by
              have hxt : X_bar τ i j = ensembleTraj hF hT hU u_bar x₀ α τ i j :=
                congrArg (fun Z : EnsembleState M N d ↦ Z i j) (heq_traj (hsub0 hτ))
              exact congrArg
                (fun z ↦ -(fderiv ℝ (fun w ↦ F w (u_bar.toLp τ)) z).adjoint (P τ i j)) hxt
            refine IntegrableOn.congr_fun ?_ hcongr_eq.symm measurableSet_Icc
            have hmeas : AEStronglyMeasurable
                (fun τ ↦ -(fderiv ℝ (fun z ↦ F z (u_bar.toLp τ))
                  (ensembleTraj hF hT hU u_bar x₀ α τ i j)).adjoint (P τ i j))
                (volume.restrict (Set.Icc 0 r)) :=
              (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
                (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := StateVec d)
                    (F := StateVec d)).continuous.comp_aestronglyMeasurable
                  (hAJ.1.mono_measure (Measure.restrict_mono hsub0 le_rfl))).prodMk
                  (((Set.uIcc_of_le hT ▸ (hP_ac i j).continuousOn).mono hsub0).aestronglyMeasurable
                    measurableSet_Icc))).neg
            refine ((hAJ.2.mono_set hsub0).mul_const (max Mp 0)).mono' hmeas ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
            rw [norm_neg]
            have hadj_norm :
                ‖(fderiv ℝ (fun z ↦ F z (u_bar.toLp τ))
                  (ensembleTraj hF hT hU u_bar x₀ α τ i j)).adjoint‖ =
                  ‖fderiv ℝ (fun z ↦ F z (u_bar.toLp τ))
                    (ensembleTraj hF hT hU u_bar x₀ α τ i j)‖ :=
              (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := StateVec d)
                (F := StateVec d)).norm_map _
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            rw [hadj_norm]
            exact mul_le_mul_of_nonneg_left
              ((hMp τ (hsub0 hτ)).trans (le_max_left Mp (0 : ℝ))) (norm_nonneg _)
          have hrT_ii : IntervalIntegrable
              (fun τ ↦ -(fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (X_bar τ i j)).adjoint (P τ i j))
              volume r T := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.2]
            have hcongr_eq : Set.EqOn
                (fun τ ↦ -(fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (X_bar τ i j)).adjoint (P τ i j))
                (fun τ ↦ -(fderiv ℝ (fun z ↦ F z (u_bar.toLp τ))
                  (ensembleTraj hF hT hU u_bar x₀ α τ i j)).adjoint (P τ i j))
                (Set.Icc r T) := fun τ hτ ↦ by
              have hxt : X_bar τ i j = ensembleTraj hF hT hU u_bar x₀ α τ i j :=
                congrArg (fun Z : EnsembleState M N d ↦ Z i j) (heq_traj (hsub hτ))
              exact congrArg
                (fun z ↦ -(fderiv ℝ (fun w ↦ F w (u_bar.toLp τ)) z).adjoint (P τ i j)) hxt
            exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mp h_ii.neg).congr_fun
              hcongr_eq.symm measurableSet_Icc
          have hsplit_eq : (∫ s in 0..T,
              -(fderiv ℝ (fun z ↦ F z (u_bar.toLp s)) (X_bar s i j)).adjoint (P s i j)) =
              (∫ s in 0..r,
                -(fderiv ℝ (fun z ↦ F z (u_bar.toLp s)) (X_bar s i j)).adjoint (P s i j)) +
              (∫ s in r..T,
                -(fderiv ℝ (fun z ↦ F z (u_bar.toLp s)) (X_bar s i j)).adjoint (P s i j)) :=
            (intervalIntegral.integral_add_adjacent_intervals h0r_ii hrT_ii).symm
          rw [hsplit_eq, ← add_assoc, ← hr_eq] at hT_eq
          have hrT_eq : (∫ τ in r..T,
              -(fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (X_bar τ i j)).adjoint (P τ i j)) =
              -(∫ τ in r..T,
                (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ))
                  (ensembleTraj hF hT hU u_bar x₀ α τ i j)).adjoint (P τ i j)) := by
            rw [← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ ?_)
            rw [Set.uIoc_of_le hr.2] at hτ
            have hxt : X_bar τ i j = ensembleTraj hF hT hU u_bar x₀ α τ i j :=
              congrArg (fun Z : EnsembleState M N d ↦ Z i j)
                (heq_traj (hsub ⟨hτ.1.le, hτ.2⟩))
            exact congrArg
              (fun z ↦ -(fderiv ℝ (fun w ↦ F w (u_bar.toLp τ)) z).adjoint (P τ i j)) hxt
          rw [hrT_eq] at hT_eq
          exact eq_add_of_sub_eq hT_eq.symm
        have hP_uniq := backwardAdjointParticle_unique hF hT u_bar
          (continuousOn_coord (ensembleTraj hF hT hU u_bar x₀ α)
            (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j) (P T i j)
          (Set.uIcc_of_le hT ▸ (hP_ac i j).continuousOn) hP_back ht
        have hPT_smul : P T i j = ((M : ℝ)⁻¹ * γ i j) • Q_T i j := by
          rw [hP_T i j]
          simp [Q_T, neg_smul]
        rw [hP_uniq, hPT_smul, backwardAdjointParticle_smul hF hT u_bar _ _ _ ht]
        rfl
      · obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (Set.uIcc_of_le hT ▸ (hP_ac i j).continuousOn)
        have hmeas : AEStronglyMeasurable
            (fun s ↦ -(fderiv ℝ (fun z ↦ F z (u_bar.toLp s)) (X_bar s i j)).adjoint (P s i j))
            (volume.restrict (Set.Icc 0 T)) := by
          have hcongr_eq : ∀ s ∈ Set.Icc 0 T,
              -(fderiv ℝ (fun z ↦ F z (u_bar.toLp s)) (X_bar s i j)).adjoint (P s i j) =
                -(fderiv ℝ (fun z ↦ F z (u_bar.toLp s))
                  (ensembleTraj hF hT hU u_bar x₀ α s i j)).adjoint (P s i j) := fun s hs ↦ by
            have hxt : X_bar s i j = ensembleTraj hF hT hU u_bar x₀ α s i j :=
              congrArg (fun Z : EnsembleState M N d ↦ Z i j) (heq_traj hs)
            rw [hxt]
          refine AEStronglyMeasurable.congr ?_
            (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ (hcongr_eq s hs).symm)
          exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
            (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := StateVec d)
                (F := StateVec d)).continuous.comp_aestronglyMeasurable
              hAJ.1).prodMk
              ((Set.uIcc_of_le hT ▸ (hP_ac i j).continuousOn).aestronglyMeasurable
                measurableSet_Icc))).neg
        refine (hAJ.2.mul_const (max Mp 0)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hxt : X_bar s i j = ensembleTraj hF hT hU u_bar x₀ α s i j :=
          congrArg (fun Z : EnsembleState M N d ↦ Z i j) (heq_traj hs)
        rw [hxt, norm_neg]
        have hadj_norm :
            ‖(fderiv ℝ (fun z ↦ F z (u_bar.toLp s))
              (ensembleTraj hF hT hU u_bar x₀ α s i j)).adjoint‖ =
              ‖fderiv ℝ (fun z ↦ F z (u_bar.toLp s))
                (ensembleTraj hF hT hU u_bar x₀ α s i j)‖ :=
          (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := StateVec d)
            (F := StateVec d)).norm_map _
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [hadj_norm]
        exact mul_le_mul_of_nonneg_left
          ((hMp s hs).trans (le_max_left Mp (0 : ℝ))) (norm_nonneg _)
    rw [ae_restrict_iff' measurableSet_Icc] at hH ⊢
    filter_upwards [hH] with t hHt ht ω hω
    have hH_rew : ∀ v : ControlVec m,
        ensembleHamiltonian F (X_bar t) (P t) v =
          (M : ℝ)⁻¹ * ∑ i : Fin M,
            (∫ j : Fin N, inner ℝ (Q t i j) (F (X_bar t i j) v)
              ∂(perturbationWeightMeasure (γ i))) := by
      intro v
      rw [ensembleHamiltonian_eq_sum]
      simp_rw [fun i ↦ integral_perturbationWeightMeasure (hγ_nn i),
        fun i j ↦ hP_eq_scaled i j t ht, real_inner_smul_left]
      simp only [Finset.mul_sum, mul_assoc]
    rw [← hH_rew ω, ← hH_rew (u_bar.toLp t)]
    exact hHt ht ω hω

end MeasureFormulation

/-! ### 4. Source Erratum Counterexample for Unrepaired Adjoint Sign (`Eq. (7)`) -/

section ErratumCounterexample

private noncomputable def stateCoordCLM (idx : Fin 2) : StateVec 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) idx).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma stateCoordCLM_apply (idx : Fin 2) (x : StateVec 2) :
    stateCoordCLM idx x = x idx := rfl

/-- Rotational 2D neural ODE dynamics `F((x₁, x₂), (ω₁, ω₂)) = (-x₂ + ω₁, x₁ + ω₂)`. -/
noncomputable def rotCounterexampleField : StateVec 2 → ControlVec 2 → StateVec 2 :=
  fun x ω ↦ WithLp.toLp 2 ![-x 1 + ω 0, x 0 + ω 1]

/-- `rotCounterexampleField` satisfies standing regularity assumption `(A1)`. -/
theorem isRegularDynamics_rotCounterexampleField : IsRegularDynamics rotCounterexampleField := by
  let L_x : StateVec 2 →L[ℝ] StateVec 2 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![-x 1, x 0]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  have heq : ∀ x ω, rotCounterexampleField x ω = L_x x + ω := fun x ω ↦ by
    ext i; fin_cases i <;> simp [rotCounterexampleField, L_x, add_comm]
  refine ⟨?_, fun ω ↦ ?_, ⟨1, zero_lt_one, fun x y ω ↦ ?_⟩⟩
  · have hfn : Function.uncurry rotCounterexampleField =
        fun p : StateVec 2 × ControlVec 2 ↦ L_x p.1 + p.2 := by
      ext ⟨x, ω⟩ i; exact congrFun (congrArg WithLp.ofLp (heq x ω)) i
    rw [hfn]
    exact (L_x.continuous.comp continuous_fst).add continuous_snd
  · have hfn : (fun x : StateVec 2 ↦ rotCounterexampleField x ω) = fun x ↦ L_x x + ω :=
      funext fun x ↦ heq x ω
    rw [hfn]
    exact L_x.contDiff.add contDiff_const
  · rw [heq x ω, heq y ω, add_sub_add_right_eq_sub, ← map_sub]
    have hnorm_Lx : ∀ z : StateVec 2, ‖L_x z‖ = ‖z‖ := fun z ↦ by
      refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;>
        simp [L_x, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] <;> nlinarith
    rw [hnorm_Lx (x - y), one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg ω])

/-- Compact control set `U = [-1, 0] × {0}` in `ℝ²`. -/
noncomputable def rotCounterexampleControlSet : Set (ControlVec 2) :=
  (fun s : ℝ ↦ WithLp.toLp 2 ![s, 0]) '' Set.Icc (-1 : ℝ) 0

/-- `rotCounterexampleControlSet` is compact. -/
theorem isCompact_rotCounterexampleControlSet : IsCompact rotCounterexampleControlSet := by
  have hcont : Continuous (fun s : ℝ ↦ (WithLp.toLp 2 ![s, 0] : ControlVec 2)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const])
  exact isCompact_Icc.image hcont

/-- Initial state `x₀ = (1, 0)` in `ℝ²`. -/
noncomputable def rotCounterexampleX0 : Fin 1 → StateVec 2 :=
  fun _ ↦ WithLp.toLp 2 ![1, 0]

/-- Zero initial perturbation `α = 0`. -/
noncomputable def rotCounterexampleAlpha : Fin 1 → Fin 1 → StateVec 2 :=
  fun _ _ ↦ 0

/-- Convex `C¹` lower-bounded terminal cost `g(x) = (1 / 2) ‖x - (0, 2)‖²`. -/
noncomputable def rotCounterexampleCost : Fin 1 → StateVec 2 → ℝ :=
  quadraticClassLoss (fun _ ↦ WithLp.toLp 2 ![0, 2])

/-- `rotCounterexampleCost` satisfies standing assumption `(A2)`. -/
theorem isAdmissibleTerminalCost_rotCounterexampleCost :
    IsAdmissibleTerminalCost rotCounterexampleCost :=
  isAdmissibleTerminalCost_quadraticClassLoss _

/-- Constant zero admissible control `ū(t) = (0, 0)` on `[0, π / 2]`. -/
noncomputable def rotCounterexampleControl :
    AdmissibleControl (Real.pi / 2) 2 rotCounterexampleControlSet where
  toLp := 0
  ae_mem := by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (Set.Icc (0 : ℝ) (Real.pi / 2)))] with t ht
    rw [ht]
    exact ⟨0, ⟨by norm_num, le_rfl⟩, by ext i; fin_cases i <;> simp⟩

/-- Reference rotational trajectory `X̄(t) = (cos t, sin t)` on `[0, π / 2]`. -/
noncomputable def rotCounterexampleTraj : ℝ → EnsembleState 1 1 2 :=
  fun t ↦ WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]

/-- `(rotCounterexampleControl, rotCounterexampleTraj)` is an admissible process on `[0, π / 2]`. -/
theorem isAdmissibleProcess_rotCounterexample :
    IsAdmissibleProcess rotCounterexampleField (Real.pi / 2) rotCounterexampleControlSet
      rotCounterexampleX0 rotCounterexampleAlpha
      rotCounterexampleControl rotCounterexampleTraj := by
  have hcont_vec :
      Continuous (fun t : ℝ ↦ (WithLp.toLp 2 ![Real.cos t, Real.sin t] : StateVec 2)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun i ↦ by
        fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin])
  refine ⟨?_, fun t ht i j ↦ ?_⟩
  · let toEns :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ PerturbedStates 1 2)).symm
    let toPert :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ StateVec 2)).symm
    exact (toEns.continuous.comp
      (continuous_pi fun _ ↦ toPert.continuous.comp
        (continuous_pi fun _ ↦ hcont_vec))).continuousOn
  · have hi0 : i = 0 := Subsingleton.elim _ _
    have hj0 : j = 0 := Subsingleton.elim _ _
    subst hi0 hj0
    have hae_rhs : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (Real.pi / 2))),
        rotCounterexampleField (rotCounterexampleTraj s 0 0) (rotCounterexampleControl.toLp s) =
          WithLp.toLp 2 ![-Real.sin s, Real.cos s] := by
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (Set.Icc (0 : ℝ) (Real.pi / 2)))] with s hs
      have hctrl : rotCounterexampleControl.toLp s = 0 := hs
      rw [hctrl]
      ext r; fin_cases r <;> simp [rotCounterexampleField, rotCounterexampleTraj]
    have hsub : Set.uIoc 0 t ⊆ Set.Icc (0 : ℝ) (Real.pi / 2) := by
      intro s hs
      rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1.le, h2.trans ht.2⟩
      · exact ⟨ht.1.trans h1.le, h2.trans (ht.1.trans ht.2)⟩
    rw [intervalIntegral.integral_congr_ae_restrict
      (ae_mono (Measure.restrict_mono hsub le_rfl) hae_rhs)]
    let e₀ : StateVec 2 := WithLp.toLp 2 ![1, 0]
    let e₁ : StateVec 2 := WithLp.toLp 2 ![0, 1]
    have hvec_eq : (fun r : ℝ ↦ (WithLp.toLp 2 ![Real.cos r, Real.sin r] : StateVec 2)) =
        fun r ↦ Real.cos r • e₀ + Real.sin r • e₁ := by
      ext r idx; fin_cases idx <;> simp [e₀, e₁]
    have hderiv_vec : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun r : ℝ ↦ Real.cos r • e₀ + Real.sin r • e₁)
          (-Real.sin s • e₀ + Real.cos s • e₁) s := fun s _ ↦
      ((Real.hasDerivAt_cos s).smul_const e₀).add ((Real.hasDerivAt_sin s).smul_const e₁)
    have hderiv : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun r : ℝ ↦ (WithLp.toLp 2 ![Real.cos r, Real.sin r] : StateVec 2))
          (WithLp.toLp 2 ![-Real.sin s, Real.cos s]) s := by
      intro s hs
      rw [hvec_eq]
      convert hderiv_vec s hs using 1
      ext idx; fin_cases idx <;> simp [e₀, e₁]
    have hcont_deriv :
        Continuous (fun s : ℝ ↦ (WithLp.toLp 2 ![-Real.sin s, Real.cos s] : StateVec 2)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun i ↦ by
          fin_cases i <;> [exact Real.continuous_sin.neg; exact Real.continuous_cos])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_deriv.intervalIntegrable 0 t)]
    ext r; fin_cases r <;> simp [rotCounterexampleTraj, rotCounterexampleX0, rotCounterexampleAlpha]

/-- `(rotCounterexampleControl, rotCounterexampleTraj)` is a global (hence strong local)
minimizer on `[0, π / 2]`: any admissible trajectory satisfies `x₂(π / 2) ≤ 1`, so
`g(x(π / 2)) ≥ 1 / 2 = g(X̄(π / 2))`. -/
theorem isStrongLocalMin_rotCounterexample :
    IsStrongLocalMin isRegularDynamics_rotCounterexampleField
      (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      isCompact_rotCounterexampleControlSet rotCounterexampleCost
      rotCounterexampleX0 rotCounterexampleAlpha rotCounterexampleControl := by
  have hT : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hproc0 := isAdmissibleProcess_rotCounterexample
  have heq0 := hproc0.eqOn_ensembleTraj isRegularDynamics_rotCounterexampleField hT
    isCompact_rotCounterexampleControlSet
  refine ⟨1, zero_lt_one, fun u X hproc _ ↦ ?_⟩
  simp only [ensembleTerminalCost_def, Nat.cast_one, inv_one, one_mul,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sup'_singleton,
    minimaxCost_def, ← heq0 ⟨hT, le_rfl⟩]
  have hval0 : rotCounterexampleCost 0 (rotCounterexampleTraj (Real.pi / 2) 0 0) = 1 / 2 := by
    have hnorm_sq :
        ‖(WithLp.toLp 2 ![(0 : ℝ), 1] : StateVec 2) - WithLp.toLp 2 ![0, 2]‖ ^ 2 = 1 := by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      norm_num
    have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 1] : StateVec 2) - WithLp.toLp 2 ![0, 2]‖ = 1 := by
      nlinarith [norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), 1] : StateVec 2) - WithLp.toLp 2 ![0, 2])]
    simp [rotCounterexampleCost, quadraticClassLoss_apply, rotCounterexampleTraj,
      Real.cos_pi_div_two, Real.sin_pi_div_two, hnorm]
  rw [hval0]
  let x : ℝ → StateVec 2 := fun t ↦ X t 0 0
  have hx_cont : ContinuousOn x (Set.Icc 0 (Real.pi / 2)) :=
    continuousOn_coord X hproc.1 0 0
  have hx0 : x 0 = WithLp.toLp 2 ![1, 0] := by
    have h0 := hproc.2 0 ⟨le_rfl, hT⟩ 0 0
    simpa only [rotCounterexampleX0, rotCounterexampleAlpha, intervalIntegral.integral_same,
      add_zero] using h0
  let φ : ℝ → ℝ := fun t ↦ x t 0 * Real.cos t + x t 1 * Real.sin t
  have hφ_int_rhs : ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      IntegrableOn (fun s ↦ u.toLp s 0 * Real.cos s + u.toLp s 1 * Real.sin s)
        (Set.Icc 0 t) := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 (Real.pi / 2) := Set.Icc_subset_Icc_right ht.2
    obtain ⟨R_u, hR_u⟩ := isCompact_rotCounterexampleControlSet.isBounded.exists_norm_le
    have hu_meas : AEStronglyMeasurable u.toLp (volume.restrict (Set.Icc 0 t)) :=
      (Lp.aestronglyMeasurable u.toLp).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hmeas : AEStronglyMeasurable
        (fun s ↦ u.toLp s 0 * Real.cos s + u.toLp s 1 * Real.sin s)
        (volume.restrict (Set.Icc 0 t)) := by
      have hm0 : AEStronglyMeasurable (fun s ↦ u.toLp s 0) (volume.restrict (Set.Icc 0 t)) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_aestronglyMeasurable hu_meas
      have hm1 : AEStronglyMeasurable (fun s ↦ u.toLp s 1) (volume.restrict (Set.Icc 0 t)) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_aestronglyMeasurable hu_meas
      exact (hm0.mul Real.continuous_cos.aestronglyMeasurable).add
        (hm1.mul Real.continuous_sin.aestronglyMeasurable)
    refine (integrable_const (2 * max R_u 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub u.ae_mem] with s hsu
    have hu_bd : ‖u.toLp s‖ ≤ max R_u 0 := (hR_u _ hsu).trans (le_max_left R_u (0 : ℝ))
    have h0_bd : |u.toLp s 0| ≤ max R_u 0 := by
      have hle := PiLp.norm_apply_le (u.toLp s) 0
      rw [Real.norm_eq_abs] at hle
      exact hle.trans hu_bd
    have h1_bd : |u.toLp s 1| ≤ max R_u 0 := by
      have hle := PiLp.norm_apply_le (u.toLp s) 1
      rw [Real.norm_eq_abs] at hle
      exact hle.trans hu_bd
    calc ‖u.toLp s 0 * Real.cos s + u.toLp s 1 * Real.sin s‖
        ≤ |u.toLp s 0| * |Real.cos s| + |u.toLp s 1| * |Real.sin s| := by
          rw [Real.norm_eq_abs, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ max R_u 0 * 1 + max R_u 0 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one s
          · exact Real.abs_sin_le_one s
      _ = 2 * max R_u 0 := by ring
  have hφ_int : ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      φ t = 1 + ∫ s in 0..t, (u.toLp s 0 * Real.cos s + u.toLp s 1 * Real.sin s) := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 (Real.pi / 2) := Set.Icc_subset_Icc_right ht.2
    have hF_int : IntegrableOn (fun s ↦ rotCounterexampleField (x s) (u.toLp s)) (Set.Icc 0 t) := by
      obtain ⟨R_u, hR_u⟩ := isCompact_rotCounterexampleControlSet.isBounded.exists_norm_le
      obtain ⟨M_x, hM_x⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
      have hu_meas : AEStronglyMeasurable u.toLp (volume.restrict (Set.Icc 0 t)) :=
        (Lp.aestronglyMeasurable u.toLp).mono_measure (Measure.restrict_mono hsub le_rfl)
      have hmeas : AEStronglyMeasurable (fun s ↦ rotCounterexampleField (x s) (u.toLp s))
          (volume.restrict (Set.Icc 0 t)) :=
        isRegularDynamics_rotCounterexampleField.continuous.comp_aestronglyMeasurable
          (((hx_cont.mono hsub).aestronglyMeasurable measurableSet_Icc).prodMk hu_meas)
      refine (integrable_const (max M_x 0 + max R_u 0)).mono' hmeas ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub u.ae_mem,
        ae_restrict_mem measurableSet_Icc] with s hsu hst
      have h1 : ‖rotCounterexampleField (x s) (u.toLp s)‖ ≤ ‖x s‖ + ‖u.toLp s‖ := by
        have hdecomp : rotCounterexampleField (x s) (u.toLp s) =
            (WithLp.toLp 2 ![-x s 1, x s 0] : StateVec 2) + u.toLp s := by
          ext i; fin_cases i <;> simp [rotCounterexampleField, add_comm]
        have hrot_norm : ‖(WithLp.toLp 2 ![-x s 1, x s 0] : StateVec 2)‖ = ‖x s‖ := by
          refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;>
            simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] <;> nlinarith
        rw [hdecomp, ← hrot_norm]
        exact norm_add_le _ _
      exact h1.trans (add_le_add ((hM_x s (hsub hst)).trans (le_max_left M_x (0 : ℝ)))
        ((hR_u _ hsu).trans (le_max_left R_u (0 : ℝ))))
    have hx_sol_t : ∀ r ∈ Set.Icc 0 t,
        x r = x 0 + ∫ s in 0..r, rotCounterexampleField (x s) (u.toLp s) := fun r hr ↦ by
      have hsol := hproc.2 r (hsub hr) 0 0
      have h0_eq : x 0 = rotCounterexampleX0 0 + rotCounterexampleAlpha 0 0 := by
        simp [hx0, rotCounterexampleX0, rotCounterexampleAlpha]
      rw [h0_eq]
      exact hsol
    have hx_ac_ae :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := x) (g := fun s ↦ rotCounterexampleField (x s) (u.toLp s)) ht.1 hF_int).mpr hx_sol_t
    have hx_ac : AbsolutelyContinuousOnInterval x 0 t := hx_ac_ae.1
    have hx_ae := hx_ac_ae.2
    have hφ_ac : AbsolutelyContinuousOnInterval φ 0 t := by
      have h0_ac : AbsolutelyContinuousOnInterval (fun s ↦ x s 0) 0 t :=
        (stateCoordCLM 0).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac
      have h1_ac : AbsolutelyContinuousOnInterval (fun s ↦ x s 1) 0 t :=
        (stateCoordCLM 1).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac
      have hcos_ac : AbsolutelyContinuousOnInterval Real.cos 0 t := by
        have hiff :=
          ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
            (x := Real.cos) (g := fun s ↦ -Real.sin s) ht.1
            Real.continuous_sin.neg.continuousOn.integrableOn_Icc
        refine (hiff.mpr fun r _ ↦ ?_).1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ Real.hasDerivAt_cos s) (Real.continuous_sin.neg.intervalIntegrable 0 r),
          Real.cos_zero]
        ring
      have hsin_ac : AbsolutelyContinuousOnInterval Real.sin 0 t := by
        have hiff :=
          ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
            (x := Real.sin) (g := Real.cos) ht.1
            Real.continuous_cos.continuousOn.integrableOn_Icc
        refine (hiff.mpr fun r _ ↦ ?_).1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ Real.hasDerivAt_sin s) (Real.continuous_cos.intervalIntegrable 0 r),
          Real.sin_zero]
        ring
      exact (h0_ac.mul hcos_ac).add (h1_ac.mul hsin_ac)
    have hφ_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)),
        HasDerivAt φ (u.toLp s 0 * Real.cos s + u.toLp s 1 * Real.sin s) s := by
      filter_upwards [hx_ae] with s hs
      have h0 : HasDerivAt (fun r ↦ x r 0) (-x s 1 + u.toLp s 0) s := by
        convert (stateCoordCLM 0).hasFDerivAt.comp_hasDerivAt s hs using 1
        · rfl
        · simp [stateCoordCLM_apply, rotCounterexampleField]
      have h1 : HasDerivAt (fun r ↦ x r 1) (x s 0 + u.toLp s 1) s := by
        convert (stateCoordCLM 1).hasFDerivAt.comp_hasDerivAt s hs using 1
        · rfl
        · simp [stateCoordCLM_apply, rotCounterexampleField]
      convert (h0.mul (Real.hasDerivAt_cos s)).add (h1.mul (Real.hasDerivAt_sin s)) using 1
      ring
    have hφ_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := φ) (g := fun s ↦ u.toLp s 0 * Real.cos s + u.toLp s 1 * Real.sin s)
      ht.1 (hφ_int_rhs t ht)).mp ⟨hφ_ac, hφ_ae⟩ t ⟨ht.1, le_rfl⟩
    have hφ0 : φ 0 = 1 := by simp [φ, hx0]
    rwa [hφ0] at hφ_eq
  have hx2_le_one : x (Real.pi / 2) 1 ≤ 1 := by
    have hφT := hφ_int (Real.pi / 2) ⟨hT, le_rfl⟩
    have hφT_val : φ (Real.pi / 2) = x (Real.pi / 2) 1 := by
      simp [φ, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [hφT_val] at hφT
    have hint_nonpos : (∫ s in 0..(Real.pi / 2),
        (u.toLp s 0 * Real.cos s + u.toLp s 1 * Real.sin s)) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hT]
      have hae_Icc : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (Real.pi / 2))),
          u.toLp s 0 * Real.cos s + u.toLp s 1 * Real.sin s ≤ 0 := by
        filter_upwards [u.ae_mem, ae_restrict_mem measurableSet_Icc] with s hs hsIcc
        obtain ⟨r, ⟨_, hr0⟩, hr_eq⟩ := hs
        have hu0 : u.toLp s 0 = r := congrFun (congrArg WithLp.ofLp hr_eq.symm) 0
        have hu1 : u.toLp s 1 = 0 := congrFun (congrArg WithLp.ofLp hr_eq.symm) 1
        rw [hu0, hu1, zero_mul, add_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hr0 (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [hsIcc.1, Real.pi_pos], hsIcc.2⟩)
      exact integral_nonpos_of_ae
        (ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hae_Icc)
    linarith
  simp only [rotCounterexampleCost, quadraticClassLoss_apply, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x (Real.pi / 2) 0), sq_nonneg (x (Real.pi / 2) 1 - 1)]

/-- **Erratum counterexample (`root.tex:260`, Eq. `\eqref{eq:pmp_covect}`)**: the literal
compiled-source adjoint equation `ṗ_i^j(t) = +D_x F(x̄_i^j(t), ū(t))* p_i^j(t)` (missing the
minus sign) fails on `(rotCounterexampleControl, rotCounterexampleTraj)` even though all
standing hypotheses `(A1)`, `(A2)`, compact `U`, admissible process, and strong local optimality
hold. -/
theorem not_isMinimaxPMPExtremalUnrepaired_counterexample :
    ¬ IsMinimaxPMPExtremalUnrepaired rotCounterexampleField (Real.pi / 2)
        rotCounterexampleControlSet rotCounterexampleCost
        rotCounterexampleControl rotCounterexampleTraj := by
  rintro ⟨γ, P, _, hγ_sum, hP_ac, hP_T, hP_ode, hH, _⟩
  have hT : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hγ00 : γ 0 0 = 1 := by simpa [Fin.sum_univ_one] using hγ_sum 0
  have hPT00 : P (Real.pi / 2) 0 0 = WithLp.toLp 2 ![(0 : ℝ), 1] := by
    have h1 := hP_T 0 0
    rw [hγ00, Nat.cast_one, inv_one, mul_one] at h1
    ext r; fin_cases r
    · simp [h1, rotCounterexampleCost, gradient_quadraticClassLoss, rotCounterexampleTraj,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
    · simp [h1, rotCounterexampleCost, gradient_quadraticClassLoss, rotCounterexampleTraj,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
  have hadj_apply : ∀ (t : ℝ) (v : StateVec 2),
      (fderiv ℝ (fun z ↦ rotCounterexampleField z (rotCounterexampleControl.toLp t))
        (rotCounterexampleTraj t 0 0)).adjoint v = WithLp.toLp 2 ![v 1, -v 0] := by
    intro t v
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    let L_x : StateVec 2 →L[ℝ] StateVec 2 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 ![-x 1, x 0]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    have hfn : (fun z : StateVec 2 ↦ rotCounterexampleField z (rotCounterexampleControl.toLp t)) =
        fun z ↦ L_x z + rotCounterexampleControl.toLp t := by
      ext z i; fin_cases i <;> simp [rotCounterexampleField, L_x]
    have hfderiv : fderiv ℝ (fun z ↦ rotCounterexampleField z (rotCounterexampleControl.toLp t))
        (rotCounterexampleTraj t 0 0) = L_x := by
      rw [hfn, fderiv_add_const, L_x.fderiv]
    rw [hfderiv]
    simp only [L_x, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    ring
  let ψ : ℝ → ℝ := fun t ↦ (P t 0 0 0 + Real.cos t) ^ 2 + (P t 0 0 1 - Real.sin t) ^ 2
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 (Real.pi / 2) := by
    have h0_ac : AbsolutelyContinuousOnInterval (fun t ↦ P t 0 0 0) 0 (Real.pi / 2) :=
      (stateCoordCLM 0).lipschitzWith.comp_absolutelyContinuousOnInterval (hP_ac 0 0)
    have h1_ac : AbsolutelyContinuousOnInterval (fun t ↦ P t 0 0 1) 0 (Real.pi / 2) :=
      (stateCoordCLM 1).lipschitzWith.comp_absolutelyContinuousOnInterval (hP_ac 0 0)
    have hcos_ac : AbsolutelyContinuousOnInterval Real.cos 0 (Real.pi / 2) := by
      have hiff := ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := Real.cos) (g := fun s ↦ -Real.sin s) hT
        Real.continuous_sin.neg.continuousOn.integrableOn_Icc
      refine (hiff.mpr fun r _ ↦ ?_).1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ Real.hasDerivAt_cos s) (Real.continuous_sin.neg.intervalIntegrable 0 r),
        Real.cos_zero]
      ring
    have hsin_ac : AbsolutelyContinuousOnInterval Real.sin 0 (Real.pi / 2) := by
      have hiff := ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := Real.sin) (g := Real.cos) hT
        Real.continuous_cos.continuousOn.integrableOn_Icc
      refine (hiff.mpr fun r _ ↦ ?_).1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ Real.hasDerivAt_sin s) (Real.continuous_cos.intervalIntegrable 0 r),
        Real.sin_zero]
      ring
    exact (((h0_ac.add hcos_ac).mul (h0_ac.add hcos_ac)).add
      ((h1_ac.sub hsin_ac).mul (h1_ac.sub hsin_ac))).congr fun t _ ↦ by
        simp only [ψ, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
  have hψ_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) (Real.pi / 2))),
      HasDerivAt ψ 0 t := by
    filter_upwards [hP_ode 0 0] with t ht
    rw [hadj_apply] at ht
    have h0 : HasDerivAt (fun s ↦ P s 0 0 0) (P t 0 0 1) t :=
      (stateCoordCLM 0).hasFDerivAt.comp_hasDerivAt t ht
    have h1 : HasDerivAt (fun s ↦ P s 0 0 1) (-P t 0 0 0) t :=
      (stateCoordCLM 1).hasFDerivAt.comp_hasDerivAt t ht
    have h0c : HasDerivAt (fun s ↦ P s 0 0 0 + Real.cos s) (P t 0 0 1 + -Real.sin t) t :=
      h0.add (Real.hasDerivAt_cos t)
    have h1s : HasDerivAt (fun s ↦ P s 0 0 1 - Real.sin s) (-P t 0 0 0 - Real.cos t) t :=
      h1.sub (Real.hasDerivAt_sin t)
    have hsq0 : HasDerivAt (fun s ↦ (P s 0 0 0 + Real.cos s) ^ 2)
        ((P t 0 0 1 + -Real.sin t) * (P t 0 0 0 + Real.cos t) +
          (P t 0 0 0 + Real.cos t) * (P t 0 0 1 + -Real.sin t)) t := by
      convert h0c.mul h0c using 1
      ext s; simp only [Pi.mul_apply]; ring
    have hsq1 : HasDerivAt (fun s ↦ (P s 0 0 1 - Real.sin s) ^ 2)
        ((-P t 0 0 0 - Real.cos t) * (P t 0 0 1 - Real.sin t) +
          (P t 0 0 1 - Real.sin t) * (-P t 0 0 0 - Real.cos t)) t := by
      convert h1s.mul h1s using 1
      ext s; simp only [Pi.mul_apply]; ring
    convert hsq0.add hsq1 using 1
    ring
  have hψ_const := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := ψ) (g := fun _ : ℝ ↦ (0 : ℝ)) hT integrableOn_zero).mp ⟨hψ_ac, hψ_ae⟩
  have hψT : ψ (Real.pi / 2) = 0 := by
    simp [ψ, hPT00, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hψ0_eq : ψ 0 = 0 := by
    have h1 := hψ_const (Real.pi / 2) ⟨hT, le_rfl⟩
    rw [intervalIntegral.integral_zero, add_zero, hψT] at h1
    exact h1.symm
  have hP_formula : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      P t 0 0 0 = -Real.cos t := by
    intro t ht
    have h1 := hψ_const t ht
    rw [intervalIntegral.integral_zero, add_zero, hψ0_eq] at h1
    have hsq : (P t 0 0 0 + Real.cos t) ^ 2 = 0 := by
      nlinarith [sq_nonneg (P t 0 0 0 + Real.cos t), sq_nonneg (P t 0 0 1 - Real.sin t)]
    linarith [sq_eq_zero_iff.mp hsq]
  let ω_neg : ControlVec 2 := WithLp.toLp 2 ![(-1 : ℝ), 0]
  have hω_mem : ω_neg ∈ rotCounterexampleControlSet :=
    ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hae_cos : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) (Real.pi / 2))),
      Real.cos t ≤ 0 := by
    have hzero :
        (rotCounterexampleControl.toLp : ℝ → ControlVec 2) =ᵐ[volume.restrict
          (Set.Icc (0 : ℝ) (Real.pi / 2))] 0 :=
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Set.Icc (0 : ℝ) (Real.pi / 2)))
    filter_upwards [hH, hzero, ae_restrict_mem measurableSet_Icc] with t hHt hctrl ht
    have hmax := hHt ω_neg hω_mem
    have hctrl_t : rotCounterexampleControl.toLp t = 0 := hctrl
    rw [hctrl_t] at hmax
    simp only [ensembleHamiltonian_eq_sum, Fin.sum_univ_one, PiLp.inner_apply, Fin.sum_univ_two,
      rotCounterexampleField, rotCounterexampleTraj, ω_neg, PiLp.zero_apply, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] at hmax
    have hp0 := hP_formula t ht
    nlinarith
  have hint_cos_le : (∫ t in 0..(Real.pi / 2), Real.cos t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hT]
    exact integral_nonpos_of_ae
      (ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hae_cos)
  have hint_cos_eq : (∫ t in 0..(Real.pi / 2), Real.cos t) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_sin t)
      (Real.continuous_cos.intervalIntegrable 0 (Real.pi / 2)), Real.sin_pi_div_two,
      Real.sin_zero, sub_zero]
  linarith

end ErratumCounterexample

end Papers.arxiv_2310_17584

end
