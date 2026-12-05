module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, Miguel A. Lejeune,
   "Risk-Adaptive Local Decision Rules", arXiv:2310.09844, https://arxiv.org/abs/2310.09844.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09844.Defs
public import Papers.arxiv_2310_09844.TrainingProblems
public import Papers.arxiv_2310_09844.RiskMeasures
public import Papers.arxiv_2310_09844.LocalConsistency
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Counterexamples for Compiled-Source Discrepancies in `arXiv:2310.09844`

This module provides compiling Lean 4 counterexamples on genuine carriers for the four
statement discrepancies documented in `README.md#formalization-notes` against
`RoysetLejeune_decisionrules_revision2a.tex` (`arXiv:2310.09844`):

1. `erratum_thm_convergence_const_reg_counterexample`: the final sentence of
   `\label{thm:convergence}` (lines 303 and 1273–1277) omits `h(0, 0) = 0`, allowing constant
   regularization `h ≡ 1` to admit non-constant limit rules with `h(F^\star, G^\star) ≠ 0`.
2. `erratum_cor_convergenceNoIneq_shift_counterexample`,
   `erratum_cor_convergenceNoIneq_zero_mem_counterexample`,
   `erratum_cor_convergenceNoIneq_margin_shift_counterexample`: `\label{cor:convergenceNoIneq}`
   (lines 327–348) omits the `C`-interiority condition of assumption `(e)` (with two variants:
   shift-invariant `Fset = {ξ + a}` with `h = 0`, and `0 ∈ Fset, 0 ∈ Gset` with
   `h(F, G) = max 0 (1 - |A|)`) and uses a `G`-shift at line 346 that can leave `D_ε(δ)` when
   `δ^ν > δ`.
3. `erratum_affine_two_eps_not_const_on_domain`: the Section 4 remark (line 599) claiming an
   affine rule `G` with `κ_G · diam Ξ < 2ε` has constant sign over all `ξ ∈ Ξ` fails outside the
   training points (`Ξ = [0, 1]`, `ξ⁰ = 0`, `G(ξ) = (3 / 2) ξ - 1`).
4. `erratum_decom_step1_inexact_lower_bound`: Section 5.1 Step 1 (lines 648 and 673) solves
   `(AP)(ξ^ν(ω))` using exact `ψ₀`, which fails to lower-bound `(TP)^ν` when `ψ₀^ν ≠ ψ₀`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open Filter ProbabilityTheory Set Topology

namespace Papers.arxiv_2310_09844

private lemma isCompact_unitBall1 :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  isCompact_closedBall 0 1

private lemma mem_unitBall1 {c : ℝ} (hc : |c| ≤ 1) :
    (WithLp.toLp 2 fun _ : Fin 1 ↦ c) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
  simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hc

private lemma tendsto_one_div_add_five :
    Tendsto (fun ν : ℕ ↦ 1 / ((ν : ℝ) + 5)) atTop (𝓝 0) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 4)).congr fun ν ↦ by
      dsimp only [Function.comp_def]; push_cast; rw [one_div]; ring

private lemma tendsto_fin1_toLp_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun ν ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ f ν : EuclideanSpace ℝ (Fin 1)))
      atTop (𝓝 0) := by
  rw [show (0 : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 (0 : Fin 1 → ℝ) from rfl]
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).tendsto 0).comp
    (tendsto_pi_nhds.mpr fun _ ↦ hf)

private lemma affineContRule_add_const_err {r n : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (A : Matrix (Fin n) (Fin r) ℝ) (a₀ a : EuclideanSpace ℝ (Fin n)) :
    affineContRule Ξ A a₀ + ContinuousMap.const ↥Ξ a = affineContRule Ξ A (a₀ + a) := by
  ext ξ i; simp [affineContRule_apply, affineRule_apply, add_assoc]

/-! ### Erratum 1: `\label{thm:convergence}` final sentence (`h ≡ 1`) -/

section Erratum1

/-- Counterexample to the unamended final sentence of `\label{thm:convergence}` (`line 303`):
with `Ξ = [-1, 1]`, `Fset = Gset = affine rules` (containing `0`), `C = ℝ × {0, 1}`,
`ψ₀(ξ, x, y) = (x 0)^2 + y 0`, `R₀ = E`, and `h^ν ≡ h ≡ 1`, every assumption `(a)–(f)` holds and
`h(F, G) = 0 → IsConst F ∧ IsConst G` holds vacuously, yet the exact minimizers `(Fhat ν, Ghat ν)`
converge to `(id, -1/2)` where `Fstar` is non-constant and `h(Fstar, Gstar) = 1 ≠ 0`. -/
theorem erratum_thm_convergence_const_reg_counterexample :
    ∃ (Ξ : Set (EuclideanSpace ℝ (Fin 1)))
      (C : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (ψ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) → ℝ)
      (R₀ : (Fin 1 → ℝ) → ℝ)
      (Fset Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin 1)))
      (h : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) × C(↥Ξ, EuclideanSpace ℝ (Fin 1)) → ℝ)
      (ξbar : ↥Ξ) (ξν : ℕ → Fin 1 → ↥Ξ) (ε : ℝ) (δ : EReal)
      (Fhat Ghat : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin 1)))
      (Fstar Gstar : C(↥Ξ, EuclideanSpace ℝ (Fin 1))),
      IsCompact Ξ ∧ IsClosed C ∧ (∀ xy ∈ C, xy.2 ∈ binaryVecSet 1) ∧ Continuous ψ₀ ∧
        IsRealRiskConstancy R₀ ∧ Continuous R₀ ∧ 0 < ε ∧ (ε : EReal) < δ ∧
        (0 : C(↥Ξ, EuclideanSpace ℝ (Fin 1))) ∈ Fset ∧
        (0 : C(↥Ξ, EuclideanSpace ℝ (Fin 1))) ∈ Gset ∧
        (∀ F ∈ Fset, ∀ a, F + ContinuousMap.const ↥Ξ a ∈ Fset) ∧
        (∀ G ∈ Gset, ∀ b, G + ContinuousMap.const ↥Ξ b ∈ Gset) ∧
        (∀ F G, 0 ≤ h (F, G)) ∧ Continuous h ∧
        (∀ F ∈ Fset, ∀ G ∈ Gset, ∀ a b,
          h (F + ContinuousMap.const ↥Ξ a, G + ContinuousMap.const ↥Ξ b) = h (F, G)) ∧
        (∀ F ∈ Fset, ∀ G ∈ Gset, h (F, G) = 0 →
          (∃ cF, ∀ ξ', F ξ' = cF) ∧ (∃ cG, ∀ ξ', G ξ' = cG)) ∧
        (∃ F ∈ Fset, ∃ G ∈ Gset, G ξbar ∈ marginSet 1 ε δ ∧
          IsActualFeasible C Fin.elim0 (ξbar : EuclideanSpace ℝ (Fin 1)) (F ξbar)
            (heaviside (G ξbar))) ∧
        (∀ F ∈ Fset, ∀ G ∈ Gset, G ξbar ∈ marginSet 1 ε δ →
          IsActualFeasible C Fin.elim0 (ξbar : EuclideanSpace ℝ (Fin 1)) (F ξbar)
            (heaviside (G ξbar)) →
          ∃ (xseq : ℕ → EuclideanSpace ℝ (Fin 1)) (γseq : ℕ → ℝ), (∀ μ, 0 < γseq μ) ∧
            Tendsto xseq atTop (𝓝 (F ξbar)) ∧ Tendsto γseq atTop (𝓝 0) ∧
            ∀ μ z, z ∈ Metric.closedBall (xseq μ) (γseq μ) → (z, heaviside (G ξbar)) ∈ C) ∧
        (∀ ν, IsTpContTauMinimizer C ψ₀ Fin.elim0 R₀ Fin.elim0 Fset Gset h
          (ξν ν) ε δ 0 (Fhat ν, Ghat ν)) ∧
        Fstar ∈ Fset ∧ Gstar ∈ Gset ∧
        (∀ ω, Tendsto (fun ν ↦ ξν ν ω) atTop (𝓝 ξbar)) ∧
        Tendsto (fun ν ↦ (Fhat ν, Ghat ν)) atTop (𝓝 (Fstar, Gstar)) ∧
        (¬ ∃ cF, ∀ ξ', Fstar ξ' = cF) ∧ h (Fstar, Gstar) ≠ 0 := by
  let Ξ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let ξbar : ↥Ξ := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let ξν : ℕ → Fin 1 → ↥Ξ := fun _ _ ↦ ξbar
  let C : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := Set.univ ×ˢ binaryVecSet 1
  let ψ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) → ℝ := fun (_, x, y) ↦ (x 0) ^ 2 + y 0
  let P : Fin 1 → ℝ := fun _ ↦ 1
  have hP : IsProbDist P := ⟨fun _ ↦ zero_le_one, by simp [P]⟩
  let R₀ : (Fin 1 → ℝ) → ℝ := expectationRisk P
  let Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := {F | ∃ A a, F = affineContRule Ξ A a}
  let h : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) × C(↥Ξ, EuclideanSpace ℝ (Fin 1)) → ℝ := fun _ ↦ 1
  let b0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 / 2 : ℝ)
  let Fstar : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := affineContRule Ξ 1 0
  let Gstar : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := affineContRule Ξ 0 b0
  have hC_closed : IsClosed C := isClosed_univ.prod (isClosed_binaryVecSet 1)
  have h0F : (0 : C(↥Ξ, EuclideanSpace ℝ (Fin 1))) ∈ Fset := ⟨0, 0, by
    ext ξ i; simp [affineContRule_apply, affineRule_apply]⟩
  have hshift : ∀ F ∈ Fset, ∀ a : EuclideanSpace ℝ (Fin 1),
      F + ContinuousMap.const ↥Ξ a ∈ Fset := by
    rintro F ⟨A, a₀, rfl⟩ a; exact ⟨A, a₀ + a, affineContRule_add_const_err A a₀ a⟩
  have hGm : Gstar ξbar ∈ marginSet 1 (1 / 4) (1 : EReal) := fun i ↦ by
    fin_cases i; rw [affineContRule_apply, affineRule_apply]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, b0]
    refine Or.inl ⟨?_, by rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; norm_num⟩
    change ((-1 : ℝ) : EReal) ≤ ((-1 / 2 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num
  have hmin : ∀ ν, IsTpContTauMinimizer C ψ₀ Fin.elim0 R₀ Fin.elim0 Fset Fset h
      (ξν ν) (1 / 4) (1 : EReal) 0 (Fstar, Gstar) := fun ν ↦ by
    rw [isTpContTauMinimizer_iff]
    have hF0 : Fstar ξbar 0 = 0 := by
      simp [Fstar, affineContRule_apply, affineRule_apply, ξbar]
    have hG0 : heaviside (Gstar ξbar) = 0 := by
      ext i; fin_cases i
      rw [PiLp.zero_apply, heaviside_eq_zero_iff, affineContRule_apply, affineRule_apply]
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, b0]; norm_num
    have hfeas : IsTpContFeasible C Fin.elim0 Fin.elim0 Fset Fset (ξν ν) (1 / 4) (1 : EReal)
        Fstar Gstar :=
      isTpContFeasible_finZero_iff.mpr ⟨⟨1, 0, rfl⟩, ⟨0, b0, rfl⟩,
        fun _ ↦ ⟨Set.mem_univ _, hG0 ▸ fun i ↦ Or.inl rfl⟩, fun _ ↦ hGm⟩
    have hobj : tpContObj ψ₀ R₀ h (ξν ν) Fstar Gstar = 1 := by
      rw [tpContObj_apply]; dsimp only [ξν, R₀, P, ψ₀, h]
      rw [expectationRisk_apply, Fin.sum_univ_one, hF0, hG0]; norm_num
    have hge : (1 : EReal) ≤ tpContMinVal C ψ₀ Fin.elim0 R₀ Fin.elim0 Fset Fset h
        (ξν ν) (1 / 4) (1 : EReal) := by
      rw [le_tpContMinVal_iff]; intro F G hFG
      rw [isTpContFeasible_finZero_iff] at hFG
      rw [← EReal.coe_one, EReal.coe_le_coe_iff, tpContObj_apply]
      dsimp only [R₀, P, ψ₀, h]
      rw [expectationRisk_apply, Fin.sum_univ_one]
      rcases (hFG.2.2.1 0).2 0 with hy0 | hy1 <;>
        linarith [sq_nonneg (F (ξν ν 0) 0)]
    refine ⟨hfeas, ?_⟩
    rw [hobj, show ((0 : ℝ) : EReal) = 0 from rfl, add_zero, EReal.coe_one]
    exact hge
  have hnot_const : ¬ ∃ cF, ∀ ξ' : ↥Ξ, Fstar ξ' = cF := by
    rintro ⟨cF, hcF⟩
    have h0 := congrArg (· 0) (hcF ξbar)
    have h1 := congrArg (· 0) (hcF ⟨WithLp.toLp 2 fun _ ↦ (1 : ℝ), mem_unitBall1 (by norm_num)⟩)
    simp only [Fstar, affineContRule_apply, affineRule_apply, ξbar, Fin.sum_univ_one, Fin.isValue,
      Matrix.one_apply_eq, one_mul, PiLp.zero_apply, add_zero] at h0 h1
    linarith
  have hR₀_const : IsRealRiskConstancy R₀ := isRealRiskConstancy_of_isMonetaryRiskMeasure
    (isCoherentRiskMeasure_expectationRisk hP).isMonetaryRiskMeasure
    (by dsimp only [R₀]; simp [expectationRisk_apply])
  exact ⟨Ξ, C, ψ₀, R₀, Fset, Fset, h, ξbar, ξν, 1 / 4, 1, fun _ ↦ Fstar, fun _ ↦ Gstar,
    Fstar, Gstar, isCompact_unitBall1, hC_closed, fun _ hxy ↦ hxy.2, by dsimp [ψ₀]; fun_prop,
    hR₀_const, continuous_expectationRisk P, by norm_num, EReal.coe_lt_coe_iff.mpr (by norm_num),
    h0F, h0F, hshift, hshift, fun _ _ ↦ zero_le_one, continuous_const, fun _ _ _ _ _ _ ↦ rfl,
    fun _ _ _ _ hz ↦ absurd hz (by norm_num [h]),
    ⟨Fstar, ⟨1, 0, rfl⟩, Gstar, ⟨0, b0, rfl⟩, hGm,
      isActualFeasible_finZero_iff.mpr ⟨Set.mem_univ _, heaviside_mem_binaryVecSet _⟩⟩,
    fun F _ G _ _ _ ↦ ⟨fun _ ↦ F ξbar, fun μ ↦ 1 / ((μ : ℝ) + 1), fun _ ↦ by positivity,
      tendsto_const_nhds, tendsto_one_div_add_atTop_nhds_zero_nat,
      fun _ z _ ↦ ⟨Set.mem_univ z, heaviside_mem_binaryVecSet _⟩⟩,
    hmin, ⟨1, 0, rfl⟩, ⟨0, b0, rfl⟩, fun _ ↦ tendsto_const_nhds, tendsto_const_nhds, hnot_const,
    by norm_num [h]⟩

end Erratum1

/-! ### Erratum 2: `\label{cor:convergenceNoIneq}` (`C`-interiority and `G`-shift) -/

section Erratum2

/-- Counterexample 2a to `\label{cor:convergenceNoIneq}` (`lines 327–348`): with `Ω = Fin 2`,
`Ξ = [-1, 1]`, `ξν ν = (±(ν + 5)⁻¹) → 0`, `C = ({0} ∪ [1, 2]) × {0, 1}` (closed, nonempty,
lacking `x`-interiority at `(0, 0)`), `ψ₀(ξ, x, y) = (x 0)^2`, `Fset = {ξ + a}`, `Gset = univ`,
`h = 0`, all assumptions `(a)–(d)` of `cor:convergenceNoIneq` hold, yet `(Fhat ν, Ghat ν)`
converges to `(ξ ↦ ξ + 1, -1/2)` which fails to minimize `(AP)(0)` (`1 > 0`). -/
theorem erratum_cor_convergenceNoIneq_shift_counterexample :
    ∃ (Ξ : Set (EuclideanSpace ℝ (Fin 1)))
      (C : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (ψ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) → ℝ)
      (R₀ : (Fin 2 → ℝ) → ℝ)
      (Fset Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin 1)))
      (h : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) × C(↥Ξ, EuclideanSpace ℝ (Fin 1)) → ℝ)
      (ξbar : ↥Ξ) (ξν : ℕ → Fin 2 → ↥Ξ) (ε : ℝ) (δ : EReal)
      (Fhat Ghat : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin 1)))
      (Fstar Gstar : C(↥Ξ, EuclideanSpace ℝ (Fin 1))),
      IsCompact Ξ ∧ IsClosed C ∧ (∀ xy ∈ C, xy.2 ∈ binaryVecSet 1) ∧ Continuous ψ₀ ∧
        IsRealRiskConstancy R₀ ∧ Continuous R₀ ∧ 0 < ε ∧ (ε : EReal) < δ ∧
        (∀ F ∈ Fset, ∀ a, F + ContinuousMap.const ↥Ξ a ∈ Fset) ∧
        (∀ G ∈ Gset, ∀ b, G + ContinuousMap.const ↥Ξ b ∈ Gset) ∧
        (∀ F G, 0 ≤ h (F, G)) ∧ Continuous h ∧
        (∀ F ∈ Fset, ∀ G ∈ Gset, ∀ a b,
          h (F + ContinuousMap.const ↥Ξ a, G + ContinuousMap.const ↥Ξ b) = h (F, G)) ∧
        (∀ ω, Tendsto (fun ν ↦ ξν ν ω) atTop (𝓝 ξbar)) ∧
        (∀ ν, IsTpContTauMinimizer C ψ₀ Fin.elim0 R₀ Fin.elim0 Fset Gset h
          (ξν ν) ε δ 0 (Fhat ν, Ghat ν)) ∧
        Fstar ∈ Fset ∧ Gstar ∈ Gset ∧
        Tendsto (fun ν ↦ (Fhat ν, Ghat ν)) atTop (𝓝 (Fstar, Gstar)) ∧
        ¬ IsActualTauMinimizer C ψ₀ Fin.elim0 (ξbar : EuclideanSpace ℝ (Fin 1)) 0
          (Fstar ξbar) (heaviside (Gstar ξbar)) := by
  let Ξ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let ξbar : ↥Ξ := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let s : ℕ → ℝ := fun ν ↦ 1 / ((ν : ℝ) + 5)
  have hs_pos : ∀ ν, 0 < s ν := fun ν ↦ by dsimp [s]; positivity
  have hs_le : ∀ ν, s ν ≤ 1 / 5 := fun ν ↦ by
    dsimp [s]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let ξν : ℕ → Fin 2 → ↥Ξ := fun ν ω ↦
    ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ if ω = 0 then -s ν else s ν,
      mem_unitBall1 (by fin_cases ω <;> (simp [abs_of_pos (hs_pos ν)]; linarith [hs_le ν]))⟩
  let S0 : Set ℝ := {0} ∪ Set.Icc 1 2
  have hS0 : IsClosed S0 := isClosed_singleton.union isClosed_Icc
  let C : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    {x | x 0 ∈ S0} ×ˢ binaryVecSet 1
  have hC : IsClosed C := by
    dsimp only [C]
    exact IsClosed.prod
      (hS0.preimage (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (by fun_prop))
      (isClosed_binaryVecSet 1)
  let ψ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) → ℝ := fun (_, x, _) ↦ (x 0) ^ 2
  let P : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hP : IsProbDist P := ⟨fun _ ↦ by norm_num, by simp [P]⟩
  let R₀ : (Fin 2 → ℝ) → ℝ := expectationRisk P
  let Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := {F | ∃ a, F = affineContRule Ξ 1 a}
  let Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := Set.univ
  let h : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) × C(↥Ξ, EuclideanSpace ℝ (Fin 1)) → ℝ := fun _ ↦ 0
  let ahat : ℕ → EuclideanSpace ℝ (Fin 1) := fun ν ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ 1 + s ν
  let Fhat : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := fun ν ↦ affineContRule Ξ 1 (ahat ν)
  let b0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 / 2 : ℝ)
  let G0 : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := affineContRule Ξ 0 b0
  let Fstar : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) :=
    affineContRule Ξ 1 (WithLp.toLp 2 fun _ : Fin 1 ↦ 1)
  have hξ_lim : ∀ ω : Fin 2, Tendsto (fun ν ↦ ξν ν ω) atTop (𝓝 ξbar) := fun ω ↦ by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun ν ↦ if ω = (0 : Fin 2) then -s ν else s ν) atTop (𝓝 0) := by
      have ht : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_five
      fin_cases ω
      · simpa using ht.neg
      · simpa using ht
    exact tendsto_fin1_toLp_zero h0
  have hF_lower : ∀ ν (F : C(↥Ξ, EuclideanSpace ℝ (Fin 1))),
      F ∈ Fset → (∀ ω, (F (ξν ν ω), heaviside (G0 (ξν ν ω))) ∈ C) →
      1 + s ν ≤ (F ξbar) 0 := by
    rintro ν F ⟨a, rfl⟩ hFC
    have hdiff : affineContRule Ξ 1 a (ξν ν 1) 0 - affineContRule Ξ 1 a (ξν ν 0) 0 = 2 * s ν := by
      simp [affineContRule_apply, affineRule_apply, ξν]; ring
    have h0m : affineContRule Ξ 1 a (ξν ν 0) 0 ∈ S0 := (hFC 0).1
    have h1m : affineContRule Ξ 1 a (ξν ν 1) 0 ∈ S0 := (hFC 1).1
    have ha_ge : 1 ≤ affineContRule Ξ 1 a (ξν ν 0) 0 := by
      rcases h0m with h0eq | ⟨h0ge, _⟩
      · rcases h1m with h1eq | ⟨h1ge, _⟩
        · linarith [hs_pos ν, show affineContRule Ξ 1 a (ξν ν 0) 0 = 0 from h0eq,
            show affineContRule Ξ 1 a (ξν ν 1) 0 = 0 from h1eq]
        · linarith [hs_le ν, show affineContRule Ξ 1 a (ξν ν 0) 0 = 0 from h0eq]
      · exact h0ge
    have hsub : affineContRule Ξ 1 a (ξν ν 0) 0 =
        affineContRule Ξ 1 a ξbar 0 - s ν := by
      simp [affineContRule_apply, affineRule_apply, ξν, ξbar]; ring
    linarith
  have hmin : ∀ ν, IsTpContTauMinimizer C ψ₀ Fin.elim0 R₀ Fin.elim0 Fset Gset h
      (ξν ν) (1 / 4) (1 : EReal) 0 (Fhat ν, G0) := fun ν ↦ by
    have hG_m : ∀ ω, G0 (ξν ν ω) ∈ marginSet 1 (1 / 4) (1 : EReal) := fun _ i ↦ by
      fin_cases i; rw [affineContRule_apply, affineRule_apply]
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, b0]
      refine Or.inl ⟨?_, by rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; norm_num⟩
      change ((-1 : ℝ) : EReal) ≤ ((-1 / 2 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num
    have hF_m : ∀ ω, (Fhat ν (ξν ν ω), heaviside (G0 (ξν ν ω))) ∈ C := fun ω ↦ by
      refine ⟨Or.inr ?_, heaviside_mem_binaryVecSet _⟩
      fin_cases ω
      · simp [Fhat, affineContRule_apply, affineRule_apply, ξν, ahat]
      · have hval : Fhat ν (ξν ν 1) 0 = 1 + 2 * s ν := by
          simp [Fhat, affineContRule_apply, affineRule_apply, ξν, ahat]; ring
        rw [Fin.mk_one, hval]
        exact ⟨by linarith [hs_pos ν], by linarith [hs_le ν]⟩
    have hfeas : IsTpContFeasible C Fin.elim0 Fin.elim0 Fset Gset (ξν ν) (1 / 4) (1 : EReal)
        (Fhat ν) G0 :=
      isTpContFeasible_finZero_iff.mpr ⟨⟨ahat ν, rfl⟩, Set.mem_univ _, hF_m, hG_m⟩
    have hobj : tpContObj ψ₀ R₀ h (ξν ν) (Fhat ν) G0 = 1 + 2 * s ν + 2 * (s ν) ^ 2 := by
      rw [tpContObj_apply]; dsimp only [R₀, P, ψ₀, h]
      rw [expectationRisk_apply, Fin.sum_univ_two]
      simp only [Fhat, affineContRule_apply, affineRule_apply, ξν, ahat, Fin.sum_univ_one,
        Matrix.one_apply_eq, one_mul, Fin.isValue, ↓reduceIte, one_ne_zero, add_zero]
      ring
    have hge : ((1 + 2 * s ν + 2 * (s ν) ^ 2 : ℝ) : EReal) ≤
        tpContMinVal C ψ₀ Fin.elim0 R₀ Fin.elim0 Fset Gset h (ξν ν) (1 / 4) (1 : EReal) := by
      rw [le_tpContMinVal_iff]; intro F G hFG
      rw [isTpContFeasible_finZero_iff] at hFG
      rcases hFG.1 with ⟨a, rfl⟩
      have hge1 := hF_lower ν (affineContRule Ξ 1 a) ⟨a, rfl⟩ (fun ω ↦ by
        have hmem := hFG.2.2.1 ω; exact ⟨hmem.1, heaviside_mem_binaryVecSet _⟩)
      have ha_ge : 1 + s ν ≤ a 0 := by
        simpa [affineContRule_apply, affineRule_apply, ξbar] using hge1
      rw [EReal.coe_le_coe_iff, tpContObj_apply]; dsimp only [R₀, P, ψ₀, h]
      rw [expectationRisk_apply, Fin.sum_univ_two]
      simp only [affineContRule_apply, affineRule_apply, ξν, Fin.sum_univ_one, Matrix.one_apply_eq,
        one_mul, Fin.isValue, ↓reduceIte, one_ne_zero, add_zero]
      nlinarith [sq_nonneg (a 0 - (1 + s ν)), hs_pos ν]
    rw [isTpContTauMinimizer_iff]
    refine ⟨hfeas, ?_⟩
    rw [hobj, show ((0 : ℝ) : EReal) = 0 from rfl, add_zero]
    exact hge
  have hconv : Tendsto (fun ν ↦ (Fhat ν, G0)) atTop (𝓝 (Fstar, G0)) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    have heq : Fhat = fun ν ↦ Fstar + ContinuousMap.const ↥Ξ
        (WithLp.toLp 2 fun _ : Fin 1 ↦ s ν) := funext fun ν ↦ by
      ext ξ' i; fin_cases i
      simp [Fhat, Fstar, ahat, affineContRule_apply, affineRule_apply]; ring
    rw [heq]
    exact tendsto_add_const_continuousMap Fstar (tendsto_fin1_toLp_zero tendsto_one_div_add_five)
  have hnot_min : ¬ IsActualTauMinimizer C ψ₀ Fin.elim0 (ξbar : EuclideanSpace ℝ (Fin 1)) 0
      (Fstar ξbar) (heaviside (G0 ξbar)) := by
    rw [isActualTauMinimizer_zero_iff]
    intro hcontra
    have h0feas : IsActualFeasible C (Fin.elim0 : Fin 0 → _) (ξbar : EuclideanSpace ℝ (Fin 1))
        0 0 :=
      isActualFeasible_finZero_iff.mpr ⟨Or.inl rfl, fun i ↦ Or.inl rfl⟩
    have hle := hcontra.2 0 0 h0feas
    simp only [ψ₀, Fstar, affineContRule_apply, affineRule_apply, ξbar, PiLp.zero_apply,
      Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, Fin.isValue, zero_add,
      one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle
    linarith
  have hR₀_const : IsRealRiskConstancy R₀ := isRealRiskConstancy_of_isMonetaryRiskMeasure
    (isCoherentRiskMeasure_expectationRisk hP).isMonetaryRiskMeasure
    (by dsimp only [R₀]; simp [expectationRisk_apply])
  exact ⟨Ξ, C, ψ₀, R₀, Fset, Gset, h, ξbar, ξν, 1 / 4, 1, Fhat, fun _ ↦ G0, Fstar, G0,
    isCompact_unitBall1, hC, fun _ hxy ↦ hxy.2, by dsimp [ψ₀]; fun_prop, hR₀_const,
    continuous_expectationRisk P, by norm_num, EReal.coe_lt_coe_iff.mpr (by norm_num),
    fun F ⟨a₀, ha₀⟩ a ↦ ⟨a₀ + a, ha₀ ▸ affineContRule_add_const_err 1 a₀ a⟩,
    fun _ _ _ ↦ Set.mem_univ _, fun _ _ ↦ le_rfl, continuous_const, fun _ _ _ _ _ _ ↦ rfl,
    hξ_lim, hmin, ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ 1, rfl⟩, Set.mem_univ _, hconv, hnot_min⟩

/-- Counterexample 2b to `\label{cor:convergenceNoIneq}` (`lines 327–348`): even with
`0 ∈ Fset` and `0 ∈ Gset`, taking `C = ({0} ∪ [1/2, 2]) × {0, 1}`, `ψ₀(ξ, x, y) = (x 0)^2`,
`Fset = {affineContRule Ξ A a | A = 0 ∨ A = 1}`, and `h(F, G) = max 0 (1 - |slope F|)` satisfies
every hypothesis `(a)–(d)`, yet the exact minimizers `(Fhat ν, Ghat ν)` converge to `Fstar(0) = 1/2`
which fails to minimize `(AP)(0)` (`1/4 > 0`). -/
theorem erratum_cor_convergenceNoIneq_zero_mem_counterexample :
    ∃ (Ξ : Set (EuclideanSpace ℝ (Fin 1)))
      (C : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (ψ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) → ℝ)
      (R₀ : (Fin 2 → ℝ) → ℝ)
      (Fset Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin 1)))
      (h : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) × C(↥Ξ, EuclideanSpace ℝ (Fin 1)) → ℝ)
      (ξbar : ↥Ξ) (ξν : ℕ → Fin 2 → ↥Ξ) (ε : ℝ) (δ : EReal)
      (Fhat Ghat : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin 1)))
      (Fstar Gstar : C(↥Ξ, EuclideanSpace ℝ (Fin 1))),
      IsCompact Ξ ∧ IsClosed C ∧ (∀ xy ∈ C, xy.2 ∈ binaryVecSet 1) ∧ Continuous ψ₀ ∧
        IsRealRiskConstancy R₀ ∧ Continuous R₀ ∧ 0 < ε ∧ (ε : EReal) < δ ∧
        (0 : C(↥Ξ, EuclideanSpace ℝ (Fin 1))) ∈ Fset ∧
        (0 : C(↥Ξ, EuclideanSpace ℝ (Fin 1))) ∈ Gset ∧
        (∀ F ∈ Fset, ∀ a, F + ContinuousMap.const ↥Ξ a ∈ Fset) ∧
        (∀ G ∈ Gset, ∀ b, G + ContinuousMap.const ↥Ξ b ∈ Gset) ∧
        (∀ F G, 0 ≤ h (F, G)) ∧ Continuous h ∧
        (∀ F ∈ Fset, ∀ G ∈ Gset, ∀ a b,
          h (F + ContinuousMap.const ↥Ξ a, G + ContinuousMap.const ↥Ξ b) = h (F, G)) ∧
        (∀ ω, Tendsto (fun ν ↦ ξν ν ω) atTop (𝓝 ξbar)) ∧
        (∀ ν, IsTpContTauMinimizer C ψ₀ Fin.elim0 R₀ Fin.elim0 Fset Gset h
          (ξν ν) ε δ 0 (Fhat ν, Ghat ν)) ∧
        Fstar ∈ Fset ∧ Gstar ∈ Gset ∧
        Tendsto (fun ν ↦ (Fhat ν, Ghat ν)) atTop (𝓝 (Fstar, Gstar)) ∧
        ¬ IsActualTauMinimizer C ψ₀ Fin.elim0 (ξbar : EuclideanSpace ℝ (Fin 1)) 0
          (Fstar ξbar) (heaviside (Gstar ξbar)) := by
  let Ξ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let ξbar : ↥Ξ := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let x1 : ↥Ξ := ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ 1, mem_unitBall1 (by norm_num)⟩
  let s : ℕ → ℝ := fun ν ↦ 1 / ((ν : ℝ) + 5)
  have hs_pos : ∀ ν, 0 < s ν := fun ν ↦ by dsimp [s]; positivity
  have hs_le : ∀ ν, s ν ≤ 1 / 5 := fun ν ↦ by
    dsimp [s]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let ξν : ℕ → Fin 2 → ↥Ξ := fun ν ω ↦
    ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ if ω = 0 then -s ν else s ν,
      mem_unitBall1 (by fin_cases ω <;> (simp [abs_of_pos (hs_pos ν)]; linarith [hs_le ν]))⟩
  let S0 : Set ℝ := {0} ∪ Set.Icc (1 / 2) 2
  have hS0 : IsClosed S0 := isClosed_singleton.union isClosed_Icc
  let C : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    {x | x 0 ∈ S0} ×ˢ binaryVecSet 1
  have hC : IsClosed C := by
    dsimp only [C]
    exact IsClosed.prod
      (hS0.preimage (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (by fun_prop))
      (isClosed_binaryVecSet 1)
  let ψ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) → ℝ := fun (_, x, _) ↦ (x 0) ^ 2
  let P : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hP : IsProbDist P := ⟨fun _ ↦ by norm_num, by simp [P]⟩
  let R₀ : (Fin 2 → ℝ) → ℝ := expectationRisk P
  let Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin 1)) :=
    {F | ∃ A a, (A = 0 ∨ A = 1) ∧ F = affineContRule Ξ A a}
  let Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := Set.univ
  let h : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) × C(↥Ξ, EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun FG ↦ max 0 (1 - |FG.1 x1 0 - FG.1 ξbar 0|)
  let ahat : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun ν ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ 1 / 2 + s ν
  let Fhat : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := fun ν ↦ affineContRule Ξ 1 (ahat ν)
  let b0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 / 2 : ℝ)
  let G0 : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := affineContRule Ξ 0 b0
  let Fstar : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) :=
    affineContRule Ξ 1 (WithLp.toLp 2 fun _ : Fin 1 ↦ 1 / 2)
  have h0F : (0 : C(↥Ξ, EuclideanSpace ℝ (Fin 1))) ∈ Fset := ⟨0, 0, Or.inl rfl, by
    ext ξ i; simp [affineContRule_apply, affineRule_apply]⟩
  have hF_shift : ∀ F ∈ Fset, ∀ a, F + ContinuousMap.const ↥Ξ a ∈ Fset := by
    rintro F ⟨A, a₀, hA, rfl⟩ a; exact ⟨A, a₀ + a, hA, affineContRule_add_const_err A a₀ a⟩
  have hh_cont : Continuous h := by
    let _ := isCompact_iff_compactSpace.mp isCompact_unitBall1
    have h1 : Continuous fun FG : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) ×
        C(↥Ξ, EuclideanSpace ℝ (Fin 1)) ↦ FG.1 x1 0 :=
      (EuclideanSpace.proj 0).continuous.comp ((continuous_eval_const x1).comp continuous_fst)
    have h2 : Continuous fun FG : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) ×
        C(↥Ξ, EuclideanSpace ℝ (Fin 1)) ↦ FG.1 ξbar 0 :=
      (EuclideanSpace.proj 0).continuous.comp ((continuous_eval_const ξbar).comp continuous_fst)
    exact continuous_const.max (continuous_const.sub (h1.sub h2).abs)
  have hh_shift : ∀ F ∈ Fset, ∀ G ∈ Gset, ∀ a b,
      h (F + ContinuousMap.const ↥Ξ a, G + ContinuousMap.const ↥Ξ b) = h (F, G) :=
    fun F _ G _ a b ↦ by dsimp only [h]; simp only [ContinuousMap.add_apply,
      ContinuousMap.const_apply, PiLp.add_apply, add_sub_add_right_eq_sub]
  have hξ_lim : ∀ ω : Fin 2, Tendsto (fun ν ↦ ξν ν ω) atTop (𝓝 ξbar) := fun ω ↦ by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun ν ↦ if ω = (0 : Fin 2) then -s ν else s ν) atTop (𝓝 0) := by
      have ht : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_five
      fin_cases ω
      · simpa using ht.neg
      · simpa using ht
    exact tendsto_fin1_toLp_zero h0
  have hmin : ∀ ν, IsTpContTauMinimizer C ψ₀ Fin.elim0 R₀ Fin.elim0 Fset Gset h
      (ξν ν) (1 / 4) (1 : EReal) 0 (Fhat ν, G0) := fun ν ↦ by
    have hG_m : ∀ ω, G0 (ξν ν ω) ∈ marginSet 1 (1 / 4) (1 : EReal) := fun _ i ↦ by
      fin_cases i; rw [affineContRule_apply, affineRule_apply]
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, b0]
      refine Or.inl ⟨?_, by rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; norm_num⟩
      change ((-1 : ℝ) : EReal) ≤ ((-1 / 2 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num
    have hF_m : ∀ ω, (Fhat ν (ξν ν ω), heaviside (G0 (ξν ν ω))) ∈ C := fun ω ↦ by
      refine ⟨Or.inr ?_, heaviside_mem_binaryVecSet _⟩
      fin_cases ω
      · simp [Fhat, affineContRule_apply, affineRule_apply, ξν, ahat]; norm_num
      · have hval : Fhat ν (ξν ν 1) 0 = 1 / 2 + 2 * s ν := by
          simp [Fhat, affineContRule_apply, affineRule_apply, ξν, ahat]; ring
        rw [Fin.mk_one, hval]
        exact ⟨by linarith [hs_pos ν], by linarith [hs_le ν]⟩
    have hfeas : IsTpContFeasible C Fin.elim0 Fin.elim0 Fset Gset (ξν ν) (1 / 4) (1 : EReal)
        (Fhat ν) G0 :=
      isTpContFeasible_finZero_iff.mpr ⟨⟨1, ahat ν, Or.inr rfl, rfl⟩, Set.mem_univ _, hF_m, hG_m⟩
    have hobj : tpContObj ψ₀ R₀ h (ξν ν) (Fhat ν) G0 =
        1 / 4 + s ν + 2 * (s ν) ^ 2 := by
      have hh0 : h (Fhat ν, G0) = 0 := by
        dsimp only [h, Fhat, x1, ξbar]
        simp only [affineContRule_apply, affineRule_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
          one_mul, Fin.isValue, PiLp.zero_apply, zero_add, add_sub_cancel_right, abs_one,
          sub_self, max_self]
      rw [tpContObj_apply]; dsimp only [R₀, P, ψ₀]
      rw [expectationRisk_apply, Fin.sum_univ_two, hh0, add_zero]
      simp only [Fhat, affineContRule_apply, affineRule_apply, ξν, ahat, Fin.sum_univ_one,
        Matrix.one_apply_eq, one_mul, Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    have hge : ((1 / 4 + s ν + 2 * (s ν) ^ 2 : ℝ) : EReal) ≤
        tpContMinVal C ψ₀ Fin.elim0 R₀ Fin.elim0 Fset Gset h (ξν ν) (1 / 4) (1 : EReal) := by
      rw [le_tpContMinVal_iff]; intro F G hFG
      rw [isTpContFeasible_finZero_iff] at hFG
      rcases hFG.1 with ⟨A, a, rfl | rfl, rfl⟩
      · have hh1 : h (affineContRule Ξ 0 a, G) = 1 := by
          dsimp only [h, x1, ξbar]
          simp [affineContRule_apply, affineRule_apply]
        rw [EReal.coe_le_coe_iff, tpContObj_apply]; dsimp only [R₀, P, ψ₀]
        rw [expectationRisk_apply, Fin.sum_univ_two, hh1]
        nlinarith [hs_pos ν, hs_le ν, sq_nonneg ((affineContRule Ξ 0 a) (ξν ν 0) 0),
          sq_nonneg ((affineContRule Ξ 0 a) (ξν ν 1) 0)]
      · have hh0 : h (affineContRule Ξ 1 a, G) = 0 := by
          dsimp only [h, x1, ξbar]
          simp [affineContRule_apply, affineRule_apply]
        have h0m : affineContRule Ξ 1 a (ξν ν 0) 0 ∈ S0 := (hFG.2.2.1 0).1
        have h1m : affineContRule Ξ 1 a (ξν ν 1) 0 ∈ S0 := (hFG.2.2.1 1).1
        have hdiff : affineContRule Ξ 1 a (ξν ν 1) 0 - affineContRule Ξ 1 a (ξν ν 0) 0 =
            2 * s ν := by
          simp [affineContRule_apply, affineRule_apply, ξν]; ring
        have h0ge : 1 / 2 ≤ affineContRule Ξ 1 a (ξν ν 0) 0 := by
          rcases h0m with h0eq | ⟨h0ge, _⟩
          · rcases h1m with h1eq | ⟨h1ge, _⟩
            · linarith [hs_pos ν, show affineContRule Ξ 1 a (ξν ν 0) 0 = 0 from h0eq,
                show affineContRule Ξ 1 a (ξν ν 1) 0 = 0 from h1eq]
            · linarith [hs_le ν, show affineContRule Ξ 1 a (ξν ν 0) 0 = 0 from h0eq]
          · exact h0ge
        have ha_ge : 1 / 2 + s ν ≤ a 0 := by
          have : affineContRule Ξ 1 a (ξν ν 0) 0 = a 0 - s ν := by
            simp [affineContRule_apply, affineRule_apply, ξν]; ring
          linarith
        rw [EReal.coe_le_coe_iff, tpContObj_apply]; dsimp only [R₀, P, ψ₀]
        rw [expectationRisk_apply, Fin.sum_univ_two, hh0, add_zero]
        simp only [affineContRule_apply, affineRule_apply, ξν, Fin.sum_univ_one,
          Matrix.one_apply_eq, one_mul, Fin.isValue, ↓reduceIte, one_ne_zero]
        nlinarith [sq_nonneg (a 0 - (1 / 2 + s ν)), hs_pos ν]
    rw [isTpContTauMinimizer_iff]
    refine ⟨hfeas, ?_⟩
    rw [hobj, show ((0 : ℝ) : EReal) = 0 from rfl, add_zero]
    exact hge
  have hconv : Tendsto (fun ν ↦ (Fhat ν, G0)) atTop (𝓝 (Fstar, G0)) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    have heq : Fhat = fun ν ↦ Fstar + ContinuousMap.const ↥Ξ
        (WithLp.toLp 2 fun _ : Fin 1 ↦ s ν) := funext fun ν ↦ by
      ext ξ' i; fin_cases i
      simp [Fhat, Fstar, ahat, affineContRule_apply, affineRule_apply]; ring
    rw [heq]
    exact tendsto_add_const_continuousMap Fstar (tendsto_fin1_toLp_zero tendsto_one_div_add_five)
  have hnot_min : ¬ IsActualTauMinimizer C ψ₀ Fin.elim0 (ξbar : EuclideanSpace ℝ (Fin 1)) 0
      (Fstar ξbar) (heaviside (G0 ξbar)) := by
    rw [isActualTauMinimizer_zero_iff]
    intro hcontra
    have h0feas : IsActualFeasible C (Fin.elim0 : Fin 0 → _) (ξbar : EuclideanSpace ℝ (Fin 1))
        0 0 :=
      isActualFeasible_finZero_iff.mpr ⟨Or.inl rfl, fun i ↦ Or.inl rfl⟩
    have hle := hcontra.2 0 0 h0feas
    simp only [ψ₀, Fstar, affineContRule_apply, affineRule_apply, ξbar, PiLp.zero_apply,
      Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, Fin.isValue, zero_add,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle
    norm_num at hle
  have hR₀_const : IsRealRiskConstancy R₀ := isRealRiskConstancy_of_isMonetaryRiskMeasure
    (isCoherentRiskMeasure_expectationRisk hP).isMonetaryRiskMeasure
    (by dsimp only [R₀]; simp [expectationRisk_apply])
  exact ⟨Ξ, C, ψ₀, R₀, Fset, Gset, h, ξbar, ξν, 1 / 4, 1, Fhat, fun _ ↦ G0, Fstar, G0,
    isCompact_unitBall1, hC, fun _ hxy ↦ hxy.2, by dsimp [ψ₀]; fun_prop, hR₀_const,
    continuous_expectationRisk P, by norm_num, EReal.coe_lt_coe_iff.mpr (by norm_num), h0F,
    Set.mem_univ _, hF_shift, fun _ _ _ ↦ Set.mem_univ _, fun _ _ ↦ le_max_left _ _, hh_cont,
    hh_shift, hξ_lim, hmin, ⟨1, WithLp.toLp 2 fun _ : Fin 1 ↦ 1 / 2, Or.inr rfl, rfl⟩,
    Set.mem_univ _, hconv, hnot_min⟩

/-- Counterexample 2c (`cor:convergenceNoIneq` proof line 346): when `δ < δν` (`δ = 2 < δν = 3`),
the constant shift `G(ξ) = Ghat(ξ) + Ghat(ξν) - Ghat(ξbar)` satisfies `G(ξbar) = Ghat(ξν) ∈ D_ε(δν)`
but fails `G(ξbar) ∈ D_ε(δ)`. -/
theorem erratum_cor_convergenceNoIneq_margin_shift_counterexample :
    let Ξ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let ξbar : ↥Ξ := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let ξν : ↥Ξ := ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ),
      Metric.mem_closedBall.mpr (by rw [dist_zero_right, PiLp.norm_eq_of_L2]; simp)⟩
    let Ghat : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) :=
      affineContRule Ξ 1 (WithLp.toLp 2 fun _ : Fin 1 ↦ (2 : ℝ))
    let G : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) :=
      Ghat + ContinuousMap.const ↥Ξ (Ghat ξν - Ghat ξbar)
    Ghat ξν ∈ marginSet 1 1 (3 : EReal) ∧ G ξbar ∉ marginSet 1 1 (2 : EReal) := by
  intro Ξ ξbar ξν Ghat G
  have hGhat : Ghat ξν 0 = 3 := by
    simp [Ghat, affineContRule_apply, affineRule_apply, ξν]; norm_num
  refine ⟨fun i ↦ by
    obtain rfl := Fin.eq_zero i; rw [hGhat]; refine Or.inr ⟨?_, ?_⟩
    · change ((1 : ℝ) : EReal) ≤ ((3 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num
    · change ((3 : ℝ) : EReal) ≤ ((3 : ℝ) : EReal); rw [EReal.coe_le_coe_iff], ?_⟩
  intro hmem
  have hi := mem_marginSet_iff.mp hmem 0
  have hval : G ξbar 0 = 3 := by
    simp [G, Ghat, affineContRule_apply, affineRule_apply, ξν, ξbar]; norm_num
  rw [hval] at hi
  rcases hi with ⟨_, hle⟩ | ⟨_, hle⟩
  · change ((3 : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) at hle; rw [EReal.coe_le_coe_iff] at hle
    norm_num at hle
  · change ((3 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal) at hle; rw [EReal.coe_le_coe_iff] at hle
    norm_num at hle

end Erratum2

/-! ### Erratum 3: Section 4 `2ε` affine sign-constancy remark (`line 599`) -/

section Erratum3

/-- Counterexample to the Section 4 remark (`line 599`): on `Ξ = [0, 1]`, `ε = 1`, `δν = 2`,
`κG = 3 / 2`, the affine map `G(ξ) = (3 / 2) ξ - 1` satisfies `κG * diam Ξ < 2 * ε` and
`G(ξ 0) ∈ D_ε(δν)` at `ξ 0 = 0`, yet `G(1) = 1 / 2 > 0`, so `heaviside (G 1) ≠ heaviside (G 0)`. -/
theorem erratum_affine_two_eps_not_const_on_domain :
    ∃ (Ξ : Set (EuclideanSpace ℝ (Fin 1))) (ξ : Fin 1 → ↥Ξ)
      (G : C(↥Ξ, EuclideanSpace ℝ (Fin 1))) (ε κG : ℝ) (δν : EReal),
      IsCompact Ξ ∧ 0 < ε ∧ (ε : EReal) < δν ∧ (∃ B b, G = affineContRule Ξ B b) ∧
        (∀ ω, G (ξ ω) ∈ marginSet 1 ε δν) ∧
        (∀ ξ₁ ξ₂ : ↥Ξ, ∀ i, |G ξ₁ i - G ξ₂ i| ≤ κG * dist ξ₁ ξ₂) ∧
        κG * Metric.diam Ξ < 2 * ε ∧
        ∃ ξ' : ↥Ξ, heaviside (G ξ') ≠ heaviside (G (ξ 0)) := by
  let Ξ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  have hΞ : IsCompact Ξ := by
    have hsub : Ξ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
      have hx' : 0 ≤ x 0 ∧ x 0 ≤ 1 := hx
      simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using abs_le.mpr ⟨by linarith, hx'.2⟩
    exact (isCompact_closedBall 0 1).of_isClosed_subset
      (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous) hsub
  let x0 : EuclideanSpace ℝ (Fin 1) := 0
  let x1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have hx0 : x0 ∈ Ξ := ⟨le_rfl, zero_le_one⟩
  have hx1 : x1 ∈ Ξ := ⟨zero_le_one, le_rfl⟩
  let ξ : Fin 1 → ↥Ξ := fun _ ↦ ⟨x0, hx0⟩
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (3 / 2 : ℝ)
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)
  let G : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := affineContRule Ξ B b
  have hdiam : Metric.diam Ξ ≤ 1 := by
    refine Metric.diam_le_of_forall_dist_le zero_le_one fun u hu v hv ↦ ?_
    rw [PiLp.dist_eq_of_L2]
    have hu' : 0 ≤ u 0 ∧ u 0 ≤ 1 := hu
    have hv' : 0 ≤ v 0 ∧ v 0 ≤ 1 := hv
    simpa [Real.dist_eq, Real.sqrt_sq_eq_abs] using abs_sub_le_of_le_of_le hu'.1 hu'.2 hv'.1 hv'.2
  have hG0_val : G (ξ 0) 0 = -1 := by
    simp [G, affineContRule_apply, affineRule_apply, ξ, x0, b]
  refine ⟨Ξ, ξ, G, 1, 3 / 2, (2 : EReal), hΞ, zero_lt_one, EReal.coe_lt_coe_iff.mpr (by norm_num),
    ⟨B, b, rfl⟩, fun ω i ↦ ?_, fun ξ₁ ξ₂ i ↦ ?_, ?_, ⟨⟨x1, hx1⟩, ?_⟩⟩
  · obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero ω; rw [hG0_val]; refine Or.inl ⟨?_, ?_⟩
    · change ((-2 : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num
    · change ((-1 : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]
  · fin_cases i
    simp only [G, affineContRule_apply, affineRule_apply, Fin.sum_univ_one, Fin.isValue, B,
      Matrix.of_apply, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
      show |(3 / 2 : ℝ)| = 3 / 2 by norm_num]
    have hpi : |((ξ₁ : EuclideanSpace ℝ (Fin 1)) 0) - ((ξ₂ : EuclideanSpace ℝ (Fin 1)) 0)| ≤
        dist ξ₁ ξ₂ := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using
        PiLp.dist_apply_le (ξ₁ : EuclideanSpace ℝ (Fin 1)) (ξ₂ : EuclideanSpace ℝ (Fin 1)) 0
    exact mul_le_mul_of_nonneg_left hpi (by norm_num)
  · nlinarith [hdiam]
  · intro heq
    have h0 := congrArg (· 0) heq
    have hG1 : G ⟨x1, hx1⟩ 0 = 1 / 2 := by
      simp [G, affineContRule_apply, affineRule_apply, x1, B, b]; norm_num
    have h1 : heaviside (G ⟨x1, hx1⟩) 0 = 1 := (heaviside_eq_one_iff _ _).mpr (by linarith)
    have h2 : heaviside (G (ξ 0)) 0 = 0 := (heaviside_eq_zero_iff _ _).mpr (by linarith)
    rw [h1, h2] at h0; norm_num at h0

end Erratum3

/-! ### Erratum 4: Section 5.1 Step 1 `L^ν ≤ m^ν` under `ψ₀^ν ≠ ψ₀` -/

section Erratum4

/-- Counterexample to the Section 5.1 Step 1 lower bound (`lines 648, 673`) when `ψ₀^ν ≠ ψ₀`:
with `ψ₀ ≡ 1` and `ψ₀^ν ≡ 0`, `(AP)(ξ(0))` has minimum value `L^ν = 1`, whereas `(TP)^ν` has
minimum value `0 < 1`. -/
theorem erratum_decom_step1_inexact_lower_bound :
    ∃ (Ξ : Set (EuclideanSpace ℝ (Fin 1)))
      (C : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (ψ₀ ψ₀ν : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) → ℝ)
      (R₀ : (Fin 1 → ℝ) → ℝ) (ξ : Fin 1 → ↥Ξ) (Lν : Fin 1 → ℝ),
      IsCompact Ξ ∧ IsClosed C ∧ (∀ xy ∈ C, xy.2 ∈ binaryVecSet 1) ∧ Continuous ψ₀ ∧
        Continuous ψ₀ν ∧ Monotone R₀ ∧ IsRealRiskConstancy R₀ ∧ Continuous R₀ ∧
        (∀ ω, (Lν ω : EReal) ≤ actualMinVal C ψ₀ Fin.elim0 (ξ ω)) ∧
        tpContMinVal C ψ₀ν Fin.elim0 R₀ Fin.elim0 Set.univ Set.univ 0 ξ (1 / 4) (1 : EReal) <
          (R₀ Lν : EReal) := by
  let Ξ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let C : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := Set.univ ×ˢ binaryVecSet 1
  let P : Fin 1 → ℝ := fun _ ↦ 1
  have hP : IsProbDist P := ⟨fun _ ↦ zero_le_one, by simp [P]⟩
  let R₀ : (Fin 1 → ℝ) → ℝ := expectationRisk P
  let ξ : Fin 1 → ↥Ξ := fun _ ↦ ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let Lν : Fin 1 → ℝ := fun _ ↦ 1
  have hL : ∀ ω, (Lν ω : EReal) ≤
      actualMinVal C (fun _ ↦ 1) Fin.elim0 (ξ ω : EuclideanSpace ℝ (Fin 1)) := fun ω ↦ by
    rw [le_actualMinVal_iff]; intro x y _; rfl
  let F0 : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := 0
  let G0 : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) :=
    affineContRule Ξ 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 / 2 : ℝ))
  have hfeas : IsTpContFeasible C Fin.elim0 Fin.elim0 Set.univ Set.univ ξ (1 / 4) (1 : EReal)
      F0 G0 := by
    rw [isTpContFeasible_finZero_iff]
    refine ⟨Set.mem_univ _, Set.mem_univ _, fun ω ↦ ⟨Set.mem_univ _, heaviside_mem_binaryVecSet _⟩,
      fun ω i ↦ by
        fin_cases i; rw [affineContRule_apply, affineRule_apply]
        simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        refine Or.inl ⟨?_, by rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; norm_num⟩
        change ((-1 : ℝ) : EReal) ≤ ((-1 / 2 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num⟩
  have hm_le : tpContMinVal C (fun _ ↦ 0) Fin.elim0 R₀ Fin.elim0 Set.univ Set.univ
      0 ξ (1 / 4) (1 : EReal) ≤ (0 : EReal) := by
    have h0 := tpContMinVal_le_of_feasible (ψ₀ := fun _ ↦ 0) (R₀ := R₀) (h := 0) hfeas
    have hobj : tpContObj (fun _ ↦ 0) R₀ 0 ξ F0 G0 = 0 := by
      rw [tpContObj_apply]; dsimp only [R₀, P]; rw [expectationRisk_apply, Fin.sum_univ_one]
      simp
    rw [hobj] at h0; exact h0
  have hR_val : (R₀ Lν : EReal) = 1 := by
    rw [show R₀ Lν = 1 by
      dsimp only [R₀, P, Lν]; rw [expectationRisk_apply, Fin.sum_univ_one]; simp]
    rfl
  have hR₀_const : IsRealRiskConstancy R₀ := isRealRiskConstancy_of_isMonetaryRiskMeasure
    (isCoherentRiskMeasure_expectationRisk hP).isMonetaryRiskMeasure
    (by dsimp only [R₀]; simp [expectationRisk_apply])
  refine ⟨Ξ, C, fun _ ↦ 1, fun _ ↦ 0, R₀, ξ, Lν, isCompact_unitBall1,
    isClosed_univ.prod (isClosed_binaryVecSet 1), fun _ hxy ↦ hxy.2, continuous_const,
    continuous_const, (isCoherentRiskMeasure_expectationRisk hP).monotone, hR₀_const,
    continuous_expectationRisk P, hL, ?_⟩
  rw [hR_val]
  refine hm_le.trans_lt ?_
  change ((0 : ℝ) : EReal) < ((1 : ℝ) : EReal); rw [EReal.coe_lt_coe_iff]; norm_num

end Erratum4

end Papers.arxiv_2310_09844

end
