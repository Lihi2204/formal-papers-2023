module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Alternating Proximity Mapping
   Method for Strongly Convex-Strongly Concave Saddle-Point Problems", arXiv:2310.20156 (v1),
   https://arxiv.org/abs/2310.20156. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20156.FunctionLinearConvergence

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Counterexamples for Source Discrepancies and Non-Vacuity Witnesses

Machine-checked genuine-carrier counterexamples for every false compiled statement or proof step
in `arXiv:2310.20156v1`, together with polymorphic non-vacuity witnesses on arbitrary nontrivial
real Hilbert spaces verifying joint satisfiability of the hypotheses of all main theorems.

## Main declarations

- `counterexample_eta1_normSq_literal`: refutes the literal statement of `Lemma 2.2(viii)`
  (`ccspp_proximity_stronglyconvex.tex:1016`).
- `counterexample_eta2_normSq_literal`: refutes the literal statement of `Lemma 2.2(x)`
  (`ccspp_proximity_stronglyconvex.tex:1033`).
- `counterexample_saddleFun_bar_diff_literal`: refutes the literal identity of `Lemma 2.3(vii)`
  (`ccspp_proximity_stronglyconvex.tex:1291-1296`).
- `counterexample_weightedStepLyapunov_literal`: refutes the literal statement of `Lemma 3.1`
  (Eq. (3.1), `ccspp_proximity_stronglyconvex.tex:1693`).
- `counterexample_step_lyapunov_normSq_literal`: refutes the literal statement of
  `Proposition 3.2(i)` (`ccspp_proximity_stronglyconvex.tex:1878`).
- `counterexample_iterates_linear_conv_unsquared`: refutes the literal unsquared primal norm
  bound of `Theorems 3.1–3.2` and `Corollaries 3.1–3.2`.
- `counterexample_iterates_linear_conv_uninverted_dual`: refutes the literal uninverted dual
  prefactor of `Theorems 3.1–3.2` and `Corollaries 3.1–3.2` even with squared left-hand side.
- `counterexample_iterates_proof_step_normSq_factor`: refutes the intermediate proof inequality
  in `Theorem 3.1` (`ccspp_proximity_stronglyconvex.tex:2071`).
- `counterexample_geom_sum_formula_literal`: refutes the intermediate geometric-sum identity
  in the proof of `Proposition 4.2` (Eq. (4.4), `ccspp_proximity_stronglyconvex.tex:2939`).
- `nonvacuity_iterates_linear_conv_norm`, `nonvacuity_iterates_linear_conv_normSq`,
  `nonvacuity_functionValues_linear_conv_norm`, `nonvacuity_functionValues_linear_conv_normSq`:
  polymorphic nontrivial Hilbert-space non-vacuity witnesses instantiating all main theorems
  jointly with nonzero coupling operator `K = id` and nonzero extrapolation `β > 0`.

## Source correspondence

Companion verification module for
`ccspp_proximity_stronglyconvex.tex` (`arXiv:2310.20156v1`) and
`README.md#formalization-notes`.

## Formalization Notes

Collects machine-checked counterexamples for all nine compiled-source discrepancies documented in
`README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2310_20156

section PrivateHelpers

private lemma real_inner_eq (a b : ℝ) : ⟪a, b⟫_ℝ = b * a := by
  simp [RCLike.inner_apply]

private lemma quadPot_proper {H : Type*} [NormedAddCommGroup H] (c : ℝ) :
    VariationalAnalysis.IsProperPotential (fun x : H ↦ (((c / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private lemma quadPot_stronglyConvex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : ℝ) :
    VariationalAnalysis.IsStronglyConvexWith c
      (fun x : H ↦ (((c / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) :=
  VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq c

private lemma quadPot_lsc {H : Type*} [NormedAddCommGroup H] (c : ℝ) :
    LowerSemicontinuous (fun x : H ↦ (((c / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) :=
  (EReal.continuous_coe_iff.mpr (by fun_prop)).lowerSemicontinuous

private lemma proximalOp_quadPot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {c : ℝ} (hc : 0 < c) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    VariationalAnalysis.proximalOp (fun z : H ↦ (((c / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) τ x =
      (1 + c * (τ : ℝ))⁻¹ • x := by
  have hden : 0 < 1 + c * (τ : ℝ) := by positivity
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_forall_toReal_add_le
    (quadPot_proper c) (quadPot_stronglyConvex c) hc.le (quadPot_lsc c) hτ]
  refine ⟨EReal.coe_ne_top _, fun y _ ↦ ?_⟩
  set p : H := (1 + c * (τ : ℝ))⁻¹ • x
  have hxp : x - p = (c * (τ : ℝ)) • p := by
    have h1 : (1 + c * (τ : ℝ)) • p = x := by
      simp only [p, smul_smul, mul_inv_cancel₀ hden.ne', one_smul]
    calc x - p = (1 + c * (τ : ℝ)) • p - p := by rw [h1]
      _ = (c * (τ : ℝ)) • p := by rw [add_smul, one_smul, add_sub_cancel_left]
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hτ).ne'
  simp only [EReal.toReal_coe]
  rw [hxp, inner_smul_left, RCLike.conj_to_real]
  have hcoef : (τ : ℝ)⁻¹ * (c * (τ : ℝ)) = c := by field_simp
  rw [← mul_assoc, hcoef]
  have hnorm : ‖y - p‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪p, y⟫_ℝ + ‖p‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hin : ⟪p, y - p⟫_ℝ = ⟪p, y⟫_ℝ - ‖p‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  rw [hnorm, hin]
  linarith

private lemma saddlePoint_zero_quadPot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : H →L[ℝ] H) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    IsSaddlePointOn Set.univ Set.univ
      (saddleFun K (fun x : H ↦ (((c₁ / 2) * ‖x‖ ^ 2 : ℝ) : EReal))
        (fun y : H ↦ (((c₂ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))) 0 0 := by
  intro x _ y _
  simp only [saddleFun_apply, map_zero, inner_zero_left, inner_zero_right, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, EReal.coe_zero, add_zero,
    zero_add, sub_zero]
  rw [← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have h1 : 0 ≤ c₁ / 2 * ‖x‖ ^ 2 := by positivity
  have h2 : 0 ≤ c₂ / 2 * ‖y‖ ^ 2 := by positivity
  linarith

private lemma quadIccPot_proper :
    VariationalAnalysis.IsProperPotential
      (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then ((x ^ 2 : ℝ) : EReal) else ⊤) := by
  refine ⟨fun x ↦ ?_, 0, ?_⟩
  · dsimp only
    split_ifs
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  · simp

private lemma quadIccPot_stronglyConvex :
    VariationalAnalysis.IsStronglyConvexWith 2
      (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then ((x ^ 2 : ℝ) : EReal) else ⊤) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff_forall_comb quadIccPot_proper.ne_bot]
  intro x y hx hy a b ha hb hab
  have hxI : x ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra h; exact hx (by simp [h])
  have hyI : y ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra h; exact hy (by simp [h])
  have hcomb : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [smul_eq_mul] using (convex_Icc (0 : ℝ) 1) hxI hyI ha hb hab
  simp only [smul_eq_mul, hxI, hyI, hcomb, ↓reduceIte, EReal.toReal_coe, Real.norm_eq_abs, sq_abs]
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hba : b = 1 - a := by linarith
  subst hba
  nlinarith

private lemma quadIccPot_lsc :
    LowerSemicontinuous
      (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then ((x ^ 2 : ℝ) : EReal) else ⊤) := by
  intro x b hlt
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have hcont : ContinuousAt (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal)) x :=
      (EReal.continuous_coe_iff.mpr (by fun_prop)).continuousAt
    have hlt' : b < ((x ^ 2 : ℝ) : EReal) := by simpa [hx] using hlt
    filter_upwards [hcont.eventually (eventually_gt_nhds hlt')] with z hz
    split_ifs
    · exact hz
    · exact lt_of_lt_of_le hz le_top
  · have hmem : (Set.Icc (0 : ℝ) 1)ᶜ ∈ 𝓝 x := isClosed_Icc.isOpen_compl.mem_nhds hx
    filter_upwards [hmem] with z hz
    have hz' : z ∉ Set.Icc (0 : ℝ) 1 := hz
    simp only [hz', ↓reduceIte]
    exact lt_of_lt_of_le hlt le_top

private lemma proximalOp_quadIccPot {p x : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (heq : 2 * p = x) :
    VariationalAnalysis.proximalOp
      (fun z : ℝ ↦ if z ∈ Set.Icc (0 : ℝ) 1 then ((z ^ 2 : ℝ) : EReal) else ⊤)
      (1 / 2 : ℝ≥0) x = p := by
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_forall_toReal_add_le
    quadIccPot_proper quadIccPot_stronglyConvex (by norm_num) quadIccPot_lsc (by positivity)]
  refine ⟨by simp only [hp, ↓reduceIte]; exact EReal.coe_ne_top _, fun y hy ↦ ?_⟩
  have hyI : y ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra h; exact hy (by simp [h])
  simp only [hp, hyI, ↓reduceIte, EReal.toReal_coe, real_inner_eq, Real.norm_eq_abs, sq_abs]
  push_cast
  have hinv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  rw [hinv]
  subst heq
  exact le_of_eq (by ring)

private lemma norm_id_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] : ‖ContinuousLinearMap.id ℝ H‖ = 1 :=
  ContinuousLinearMap.norm_id

private lemma apmmY_one {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal) (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ)
    (x₀ : H₁) (y₀ : H₂) :
    apmmY K g h τ σ α β x₀ y₀ 1 =
      VariationalAnalysis.proximalOp h (σ 0) ((σ 0 : ℝ) • K x₀ + y₀) := by
  simpa only [Nat.cast_zero, zero_add, apmmXBar_zero, apmmY_zero] using
    apmmY_succ K g h τ σ α β x₀ y₀ 0

private lemma apmmYBar_one {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal) (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ)
    (x₀ : H₁) (y₀ : H₂) :
    apmmYBar K g h τ σ α β x₀ y₀ 1 =
      apmmY K g h τ σ α β x₀ y₀ 1 + β 0 • (apmmY K g h τ σ α β x₀ y₀ 1 - y₀) := by
  simpa only [Nat.cast_zero, zero_add, apmmY_zero] using apmmYBar_succ K g h τ σ α β x₀ y₀ 0

private lemma apmmX_one {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal) (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ)
    (x₀ : H₁) (y₀ : H₂) :
    apmmX K g h τ σ α β x₀ y₀ 1 =
      VariationalAnalysis.proximalOp g (τ 0)
        (-(τ 0 : ℝ) • K.adjoint (apmmYBar K g h τ σ α β x₀ y₀ 1) + x₀) := by
  simpa only [Nat.cast_zero, zero_add, apmmX_zero] using apmmX_succ K g h τ σ α β x₀ y₀ 0

private lemma apmmXBar_one {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal) (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ)
    (x₀ : H₁) (y₀ : H₂) :
    apmmXBar K g h τ σ α β x₀ y₀ 1 =
      apmmX K g h τ σ α β x₀ y₀ 1 + α 0 • (apmmX K g h τ σ α β x₀ y₀ 1 - x₀) := by
  simpa only [Nat.cast_zero, zero_add, apmmX_zero] using apmmXBar_succ K g h τ σ α β x₀ y₀ 0

private lemma apmmY_two {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal) (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ)
    (x₀ : H₁) (y₀ : H₂) :
    apmmY K g h τ σ α β x₀ y₀ 2 =
      VariationalAnalysis.proximalOp h (σ 1)
        ((σ 1 : ℝ) • K (apmmXBar K g h τ σ α β x₀ y₀ 1) + apmmY K g h τ σ α β x₀ y₀ 1) := by
  simpa only [Nat.cast_one, show (1 : ℤ) + 1 = 2 from rfl] using
    apmmY_succ K g h τ σ α β x₀ y₀ 1

private lemma apmmYBar_two {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal) (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ)
    (x₀ : H₁) (y₀ : H₂) :
    apmmYBar K g h τ σ α β x₀ y₀ 2 =
      apmmY K g h τ σ α β x₀ y₀ 2 +
        β 1 • (apmmY K g h τ σ α β x₀ y₀ 2 - apmmY K g h τ σ α β x₀ y₀ 1) := by
  simpa only [Nat.cast_one, show (1 : ℤ) + 1 = 2 from rfl] using
    apmmYBar_succ K g h τ σ α β x₀ y₀ 1

private lemma apmmX_two {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal) (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ)
    (x₀ : H₁) (y₀ : H₂) :
    apmmX K g h τ σ α β x₀ y₀ 2 =
      VariationalAnalysis.proximalOp g (τ 1)
        (-(τ 1 : ℝ) • K.adjoint (apmmYBar K g h τ σ α β x₀ y₀ 2) +
          apmmX K g h τ σ α β x₀ y₀ 1) := by
  simpa only [Nat.cast_one, show (1 : ℤ) + 1 = 2 from rfl] using
    apmmX_succ K g h τ σ α β x₀ y₀ 1

end PrivateHelpers

/-! ### Counterexamples for source discrepancies in `arXiv:2310.20156v1` -/

section SourceErrataCounterexamples

/-- Counterexample showing that the literal `η₁` lower bound with denominator `η₃ - σ * ‖K‖`
is incompatible with `α * τ * η₁ * ‖K‖ ^ 2 < 1` when `‖K‖ = 2`: with `K = 2 • id`, `τ = σ = 1`,
`α = 1 / 8`, and `η₃ = 21 / 10`, all hypotheses hold (with strictly positive denominator
`η₃ - σ * ‖K‖`), yet no `η₁ > 0` satisfies both inequalities. -/
theorem counterexample_eta1_normSq_literal :
    let K : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let τ : ℝ := 1
    let σ : ℝ := 1
    let α : ℝ := 1 / 8
    let η₃ : ℝ := 21 / 10
    0 < τ ∧ 0 < σ ∧ 0 < α ∧ 0 < η₃ ∧ 0 < 1 - α * τ * σ * ‖K‖ ^ 2 ∧
      σ / (1 - α * τ * σ * ‖K‖ ^ 2) < η₃ ∧ 0 < η₃ - σ * ‖K‖ ∧
      ¬ ∃ η₁ : ℝ, 0 < η₁ ∧ σ * η₃ / (η₃ - σ * ‖K‖) ≤ η₁ ∧
        α * τ * η₁ * ‖K‖ ^ 2 < 1 := by
  dsimp only
  have hK : ‖(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ = 2 := by
    rw [norm_smul, norm_id_hilbert]; norm_num
  rw [hK]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  rintro ⟨η₁, _, hge, hlt⟩
  norm_num at hge hlt
  linarith

/-- Counterexample showing that the literal `η₂` lower bound with denominator
`α - τ * η₁ * ‖K‖ * α ^ 2` (missing the square on `‖K‖`) does not imply
`η₁ * ‖K‖ ^ 2 * α + 1 / (η₂ * α) ≤ 1 / τ`: with `K = 2 • id`, `τ = 1`, `α = 1 / 2`,
`η₁ = 1 / 4`, and `η₂ = 3`, all hypotheses hold (with strictly positive denominator `3 / 8`),
yet the left-hand side equals `7 / 6 > 1`. -/
theorem counterexample_eta2_normSq_literal :
    let K : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let τ : ℝ := 1
    let α : ℝ := 1 / 2
    let η₁ : ℝ := 1 / 4
    let η₂ : ℝ := 3
    0 < τ ∧ 0 < α ∧ 0 < η₁ ∧ 0 < η₂ ∧ α * τ * η₁ * ‖K‖ ^ 2 < 1 ∧
      0 < α - τ * η₁ * ‖K‖ * α ^ 2 ∧
      τ / (α - τ * η₁ * ‖K‖ * α ^ 2) ≤ η₂ ∧
      ¬ (η₁ * ‖K‖ ^ 2 * α + 1 / (η₂ * α) ≤ 1 / τ) := by
  dsimp only
  have hK : ‖(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ = 2 := by
    rw [norm_smul, norm_id_hilbert]; norm_num
  rw [hK]
  norm_num

/-- Counterexample showing that the extrapolated saddle-function difference identity fails
without effective-domain hypotheses on `x̄^k`: on `H₁ = H₂ = ℝ` with `K = 0`,
`g(x) = x ^ 2 + ι_{[0, 1]}(x)`, `h(y) = y ^ 2`, `τ ≡ σ ≡ 1 / 2`, `α ≡ 2`, `β ≡ 0`, and
`(x₀, y₀) = (1, 0)`, all standing assumptions hold, yet `x̄^1 = -1 / 2 ∉ [0, 1]`, giving
`f(x̄^1, y) = ⊤` for all `y : ℝ` so that no binary extended-real interpretation of
`f(x̄^1, y) - f(x̄^1, y^2)` can match the `y`-dependent finite left-hand side. -/
theorem counterexample_saddleFun_bar_diff_literal :
    let K : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → EReal := fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then ((x ^ 2 : ℝ) : EReal) else ⊤
    let h : ℝ → EReal := fun y ↦ (((2 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)
    let τ : ℤ → ℝ≥0 := fun _ ↦ (1 / 2 : ℝ≥0)
    let σ : ℤ → ℝ≥0 := fun _ ↦ (1 / 2 : ℝ≥0)
    let α : ℤ → ℝ := fun _ ↦ 2
    let β : ℤ → ℝ := fun _ ↦ 0
    let x₀ : ℝ := 1
    let y₀ : ℝ := 0
    VariationalAnalysis.IsProperPotential g ∧ VariationalAnalysis.IsStronglyConvexWith 2 g ∧
      LowerSemicontinuous g ∧
      VariationalAnalysis.IsProperPotential h ∧ VariationalAnalysis.IsStronglyConvexWith 2 h ∧
      LowerSemicontinuous h ∧
      IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) 0 0 ∧
      g (apmmXBar K g h τ σ α β x₀ y₀ 1) = ⊤ ∧
      (∀ y : ℝ, saddleFun K g h (apmmXBar K g h τ σ α β x₀ y₀ 1) y = ⊤) ∧
      ∀ sub : EReal → EReal → EReal, ∃ y : ℝ,
        ((⟪K (apmmXBar K g h τ σ α β x₀ y₀ 1),
            y - apmmY K g h τ σ α β x₀ y₀ 2⟫_ℝ -
          ⟪apmmYBar K g h τ σ α β x₀ y₀ 2,
            K (0 - apmmX K g h τ σ α β x₀ y₀ 2)⟫_ℝ : ℝ) : EReal) +
          g (apmmX K g h τ σ α β x₀ y₀ 2) - h y +
          h (apmmY K g h τ σ α β x₀ y₀ 2) - g 0 ≠
        sub (saddleFun K g h (apmmXBar K g h τ σ α β x₀ y₀ 1) y)
            (saddleFun K g h (apmmXBar K g h τ σ α β x₀ y₀ 1)
              (apmmY K g h τ σ α β x₀ y₀ 2)) +
          (saddleFun K g h (apmmX K g h τ σ α β x₀ y₀ 2)
              (apmmYBar K g h τ σ α β x₀ y₀ 2) -
            saddleFun K g h 0 (apmmYBar K g h τ σ α β x₀ y₀ 2)) := by
  intro K g h τ σ α β x₀ y₀
  have hsp : IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) 0 0 := by
    intro x _ y _
    simp only [saddleFun_apply, K, zero_apply, inner_zero_left, EReal.coe_zero, zero_add]
    have hg0 : g 0 = 0 := by simp [g]
    have hh0 : h 0 = 0 := by simp [h]
    rw [hg0, hh0, sub_zero]
    have hle0 : (0 : EReal) - h y ≤ 0 := by
      simp only [h, Real.norm_eq_abs, sq_abs]
      rw [← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [sq_nonneg y]
    have h0le : (0 : EReal) ≤ g x := by
      dsimp only [g]
      split_ifs
      · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
      · exact le_top
    exact hle0.trans h0le
  have hy1 : apmmY K g h τ σ α β x₀ y₀ 1 = 0 := by
    rw [apmmY_one]
    simp only [K, zero_apply, smul_zero, zero_add, y₀, σ]
    have hp0 := proximalOp_quadPot (H := ℝ) (c := 2) (by norm_num)
      (τ := (1 / 2 : ℝ≥0)) (by positivity) (0 : ℝ)
    dsimp only [h]
    rw [hp0, smul_zero]
  have hx1 : apmmX K g h τ σ α β x₀ y₀ 1 = 1 / 2 := by
    rw [apmmX_one]
    simp only [K, map_zero, zero_apply, smul_zero, zero_add, x₀, τ]
    exact proximalOp_quadIccPot (by norm_num) (by norm_num)
  have hxb1 : apmmXBar K g h τ σ α β x₀ y₀ 1 = -(1 / 2) := by
    rw [apmmXBar_one, hx1]; simp only [α, x₀, smul_eq_mul]; norm_num
  have hy2 : apmmY K g h τ σ α β x₀ y₀ 2 = 0 := by
    rw [apmmY_two, hy1]
    simp only [K, zero_apply, smul_zero, zero_add, σ]
    have hp0 := proximalOp_quadPot (H := ℝ) (c := 2) (by norm_num)
      (τ := (1 / 2 : ℝ≥0)) (by positivity) (0 : ℝ)
    dsimp only [h]
    rw [hp0, smul_zero]
  have hx2 : apmmX K g h τ σ α β x₀ y₀ 2 = 1 / 4 := by
    rw [apmmX_two, hx1]
    simp only [K, map_zero, zero_apply, smul_zero, zero_add, τ]
    exact proximalOp_quadIccPot (by norm_num) (by norm_num)
  have hgxb1 : g (apmmXBar K g h τ σ α β x₀ y₀ 1) = ⊤ := by
    rw [hxb1]
    have hnot : (-(1 / 2 : ℝ)) ∉ Set.Icc (0 : ℝ) 1 := by simp
    simp only [g, hnot, ↓reduceIte]
  have hf_top : ∀ y : ℝ, saddleFun K g h (apmmXBar K g h τ σ α β x₀ y₀ 1) y = ⊤ := by
    intro y
    rw [saddleFun_apply, hgxb1]
    simp only [K, zero_apply, inner_zero_left, EReal.coe_zero, zero_add, h]
    exact EReal.top_sub_coe _
  refine ⟨quadIccPot_proper, quadIccPot_stronglyConvex, quadIccPot_lsc,
    quadPot_proper 2, quadPot_stronglyConvex 2, quadPot_lsc 2, hsp, hgxb1, hf_top, ?_⟩
  intro sub
  by_contra hall
  have h0 :
      ((⟪K (apmmXBar K g h τ σ α β x₀ y₀ 1),
          (0 : ℝ) - apmmY K g h τ σ α β x₀ y₀ 2⟫_ℝ -
        ⟪apmmYBar K g h τ σ α β x₀ y₀ 2,
          K (0 - apmmX K g h τ σ α β x₀ y₀ 2)⟫_ℝ : ℝ) : EReal) +
        g (apmmX K g h τ σ α β x₀ y₀ 2) - h 0 +
        h (apmmY K g h τ σ α β x₀ y₀ 2) - g 0 =
      sub (saddleFun K g h (apmmXBar K g h τ σ α β x₀ y₀ 1) 0)
          (saddleFun K g h (apmmXBar K g h τ σ α β x₀ y₀ 1)
            (apmmY K g h τ σ α β x₀ y₀ 2)) +
        (saddleFun K g h (apmmX K g h τ σ α β x₀ y₀ 2)
            (apmmYBar K g h τ σ α β x₀ y₀ 2) -
          saddleFun K g h 0 (apmmYBar K g h τ σ α β x₀ y₀ 2)) := by
    by_contra hne; exact hall ⟨0, hne⟩
  have h1 :
      ((⟪K (apmmXBar K g h τ σ α β x₀ y₀ 1),
          (1 : ℝ) - apmmY K g h τ σ α β x₀ y₀ 2⟫_ℝ -
        ⟪apmmYBar K g h τ σ α β x₀ y₀ 2,
          K (0 - apmmX K g h τ σ α β x₀ y₀ 2)⟫_ℝ : ℝ) : EReal) +
        g (apmmX K g h τ σ α β x₀ y₀ 2) - h 1 +
        h (apmmY K g h τ σ α β x₀ y₀ 2) - g 0 =
      sub (saddleFun K g h (apmmXBar K g h τ σ α β x₀ y₀ 1) 1)
          (saddleFun K g h (apmmXBar K g h τ σ α β x₀ y₀ 1)
            (apmmY K g h τ σ α β x₀ y₀ 2)) +
        (saddleFun K g h (apmmX K g h τ σ α β x₀ y₀ 2)
            (apmmYBar K g h τ σ α β x₀ y₀ 2) -
          saddleFun K g h 0 (apmmYBar K g h τ σ α β x₀ y₀ 2)) := by
    by_contra hne; exact hall ⟨1, hne⟩
  rw [hf_top 0, hf_top (apmmY K g h τ σ α β x₀ y₀ 2)] at h0
  rw [hf_top 1, hf_top (apmmY K g h τ σ α β x₀ y₀ 2)] at h1
  have heq := h0.trans h1.symm
  rw [hx2, hy2] at heq
  simp only [K, zero_apply, inner_zero_left, inner_zero_right, sub_self, EReal.coe_zero, zero_add,
    g, h, Real.norm_eq_abs, sq_abs] at heq
  norm_num at heq
  rw [← EReal.coe_one, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq
  norm_num at heq

/-- Counterexample showing that replacing `‖x^k - x^{k-1}‖ ^ 2` by `‖x^k - x^{k+1}‖ ^ 2` in the
telescoping Lyapunov hypothesis falsifies the summed bound: with `K = 0`, `g(x) = 2 * x ^ 2`,
`h(y) = 2 * y ^ 2`, `τ(-1) = 1 / 100`, `τ(0) = 1`, `τ(1) = 1 / 20`, `τ(k) = 1 (k ≥ 2)`,
`σ ≡ 1`, `α ≡ β ≡ 0`, `ξ = 1 / 2`, `η₄ = 1`, and `(x₀, y₀) = (1, 0)`, the literal hypothesis
holds for every `k : ℕ`, yet the conclusion fails at `N = 0` (`4 / 5 ≤ 1 / 2`). -/
theorem counterexample_weightedStepLyapunov_literal :
    let K : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → EReal := fun x ↦ (((4 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    let h : ℝ → EReal := fun y ↦ (((4 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)
    let τ : ℤ → ℝ≥0 := fun k ↦
      if k = -1 then (1 / 100 : ℝ≥0) else if k = 1 then (1 / 20 : ℝ≥0) else 1
    let σ : ℤ → ℝ≥0 := fun _ ↦ 1
    let α : ℤ → ℝ := fun _ ↦ 0
    let β : ℤ → ℝ := fun _ ↦ 0
    let ξ : ℝ := 1 / 2
    let η₄ : ℝ := 1
    let x := apmmX K g h τ σ α β 1 0
    let y := apmmY K g h τ σ α β 1 0
    VariationalAnalysis.IsProperPotential g ∧ VariationalAnalysis.IsStronglyConvexWith 4 g ∧
      LowerSemicontinuous g ∧
      VariationalAnalysis.IsProperPotential h ∧ VariationalAnalysis.IsStronglyConvexWith 4 h ∧
      LowerSemicontinuous h ∧
      IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) 0 0 ∧
      (∀ k : ℤ, -1 ≤ k → 0 < τ k) ∧ (∀ k : ℤ, -1 ≤ k → 0 < σ k) ∧
      0 < ξ ∧ 0 < η₄ ∧ (∀ k : ℕ, 0 ≤ (τ k : ℝ)⁻¹ - η₄⁻¹) ∧
      (∀ k : ℕ,
        (2 * (τ (k + 1) : ℝ) * ξ)⁻¹ * ‖(0 : ℝ) - x (k + 1)‖ ^ 2 +
          (2 * (σ (k + 1) : ℝ) * ξ)⁻¹ * ‖(0 : ℝ) - y (k + 1)‖ ^ 2 +
          (2 * (τ k : ℝ))⁻¹ * ‖x k - x (k + 1)‖ ^ 2 -
          ξ / (2 * (τ (k - 1) : ℝ)) * ‖x k - x (k + 1)‖ ^ 2 +
          ⟪K (x (k + 1) - x k), y (k + 1) - 0⟫_ℝ -
          ξ * ⟪K (x k - (if k = 0 then x 0 else x (k - 1))), y k - 0⟫_ℝ ≤
        (2 * (τ k : ℝ))⁻¹ * ‖(0 : ℝ) - x k‖ ^ 2 +
          (2 * (σ k : ℝ))⁻¹ * ‖(0 : ℝ) - y k‖ ^ 2) ∧
      ¬ ((τ 1 : ℝ)⁻¹ * ‖(0 : ℝ) - x 1‖ ^ 2 +
          ((σ 1 : ℝ)⁻¹ - ξ * η₄ * ‖K‖ ^ 2) * ‖(0 : ℝ) - y 1‖ ^ 2 ≤
        ξ ^ 1 * ((τ 0 : ℝ)⁻¹ * ‖(0 : ℝ) - x 0‖ ^ 2 + (σ 0 : ℝ)⁻¹ * ‖(0 : ℝ) - y 0‖ ^ 2)) := by
  intro K g h τ σ α β ξ η₄ x y
  have hτ_pos : ∀ k : ℤ, -1 ≤ k → 0 < τ k := by
    intro k _; dsimp only [τ]; split_ifs <;> positivity
  have hy_zero : ∀ k : ℕ, y k = 0 := by
    intro k
    induction k with
    | zero => exact apmmY_zero K g h τ σ α β 1 0
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one]
      rw [show y ((k : ℤ) + 1) = apmmY K g h τ σ α β 1 0 ((k : ℤ) + 1) from rfl, apmmY_succ]
      simp only [K, zero_apply, smul_zero, zero_add, σ]
      rw [show apmmY K g h τ σ α β 1 0 k = 0 from ih]
      have hp0 := proximalOp_quadPot (H := ℝ) (c := 4) (by norm_num)
        (τ := 1) (by positivity) (0 : ℝ)
      dsimp only [h]
      rw [hp0, smul_zero]
  have hy_nonneg : ∀ m : ℤ, 0 ≤ m → y m = 0 := by
    intro m hm
    lift m to ℕ using hm
    exact hy_zero m
  have hx_step : ∀ k : ℕ, x ((k : ℤ) + 1) = (1 + 4 * (τ k : ℝ))⁻¹ * x k := by
    intro k
    rw [show x ((k : ℤ) + 1) = apmmX K g h τ σ α β 1 0 ((k : ℤ) + 1) from rfl, apmmX_succ]
    simp only [K, map_zero, zero_apply, smul_zero, zero_add]
    have hp := proximalOp_quadPot (H := ℝ) (c := 4) (by norm_num)
      (hτ_pos k (by omega)) (x k)
    dsimp only [g]
    rw [hp, smul_eq_mul]
  have hx0 : x 0 = 1 := apmmX_zero K g h τ σ α β 1 0
  have hτ_m1 : (τ (-1) : ℝ) = 1 / 100 := by simp [τ]
  have hτ_0 : (τ 0 : ℝ) = 1 := by simp [τ]
  have hτ_1 : (τ 1 : ℝ) = 1 / 20 := by simp [τ]
  have hτ_ge2 : ∀ m : ℤ, 2 ≤ m → (τ m : ℝ) = 1 := by
    intro m hm
    have hne1 : m ≠ -1 := by omega
    have hne2 : m ≠ 1 := by omega
    simp only [τ, hne1, hne2, ↓reduceIte, NNReal.coe_one]
  have hx1 : x 1 = 1 / 5 := by
    have hs := hx_step 0; simp only [Nat.cast_zero, zero_add, hx0, hτ_0] at hs; linarith
  have hx2 : x 2 = 1 / 6 := by
    have hs := hx_step 1
    simp only [Nat.cast_one, show (1 : ℤ) + 1 = 2 from rfl, hx1, hτ_1] at hs
    linarith
  refine ⟨quadPot_proper 4, quadPot_stronglyConvex 4, quadPot_lsc 4,
    quadPot_proper 4, quadPot_stronglyConvex 4, quadPot_lsc 4,
    saddlePoint_zero_quadPot K (c₁ := 4) (c₂ := 4) (by norm_num) (by norm_num),
    hτ_pos, fun _ _ ↦ by positivity, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro k
    rcases k with _ | _ | k
    · rw [Nat.cast_zero, hτ_0]; dsimp only [η₄]; norm_num
    · rw [show ((1 : ℕ) : ℤ) = 1 from rfl, hτ_1]; dsimp only [η₄]; norm_num
    · rw [hτ_ge2 (k + 2 : ℕ) (by omega)]; dsimp only [η₄]; norm_num
  · intro k
    have hyk : y k = 0 := hy_nonneg k (by omega)
    have hyk1 : y ((k : ℤ) + 1) = 0 := hy_nonneg ((k : ℤ) + 1) (by omega)
    rw [hyk, hyk1]
    simp only [K, zero_apply, inner_zero_left, mul_zero, add_zero, sub_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.norm_eq_abs, sq_abs, zero_sub,
      neg_sq, ξ]
    rcases k with _ | _ | _ | k
    · simp only [Nat.cast_zero, zero_add, zero_sub]
      rw [hτ_0, hτ_1, hτ_m1, hx0, hx1]; norm_num
    · have hk1 : ((0 + 1 : ℕ) : ℤ) = 1 := rfl
      rw [hk1, show (1 : ℤ) + 1 = 2 from rfl, sub_self, hτ_1, hτ_0, hτ_ge2 2 (by omega), hx1, hx2]
      norm_num
    · have hk2 : ((0 + 1 + 1 : ℕ) : ℤ) = 2 := rfl
      rw [hk2]
      have hx3 : x (2 + 1) = (1 / 5 : ℝ) * x 2 := by
        have hs := hx_step 2
        rw [Nat.cast_ofNat, hτ_ge2 2 (by omega)] at hs
        linarith
      have h2m1 : (2 : ℤ) - 1 = 1 := rfl
      rw [h2m1, hτ_ge2 2 (by omega), hτ_ge2 (2 + 1) (by omega), hτ_1, hx3]
      nlinarith [sq_nonneg (x 2)]
    · set m : ℕ := k + 3
      have hx_s : x ((m : ℤ) + 1) = (1 / 5 : ℝ) * x m := by
        have hs := hx_step m
        rw [hτ_ge2 m (by omega)] at hs
        linarith
      rw [hτ_ge2 m (by omega), hτ_ge2 ((m : ℤ) + 1) (by omega),
        hτ_ge2 ((m : ℤ) - 1) (by omega), hx_s]
      nlinarith [sq_nonneg (x m)]
  · rw [hτ_0, hτ_1, hx0, hx1, hy_nonneg 1 (by omega), hy_nonneg 0 (by omega)]
    simp only [σ, ξ, η₄, K, norm_zero, Real.norm_eq_abs, sq_abs, zero_sub, neg_sq]
    norm_num

/-- Counterexample showing that replacing `-(ξ / (2 * τ_{k-1})) * ‖x^k - x^{k-1}‖ ^ 2` by
`-(ξ / (2 * τ_{k-1})) * ‖x^k - x^{k+1}‖ ^ 2` in the `‖K‖ ^ 2`-regime one-step Lyapunov bound
fails: with `K = id_ℝ`, `g(x) = x ^ 2 / 2`, `h(y) = y ^ 2 / 2`, `τ ≡ 1`, `σ ≡ 1 / 2`,
`α ≡ ξ = 1 / 2`, `β ≡ 0`, `η₁ = 1`, `η₂ = 4`, `η₃ = 1`, and `(x₀, y₀) = (1, 0)`, all four
parameter hypotheses hold, yet at `k = 1` the inequality reads `216 / 1296 ≥ 221 / 1296`. -/
theorem counterexample_step_lyapunov_normSq_literal :
    let K : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let g : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    let h : ℝ → EReal := fun y ↦ (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)
    let τ : ℤ → ℝ≥0 := fun _ ↦ 1
    let σ : ℤ → ℝ≥0 := fun _ ↦ (1 / 2 : ℝ≥0)
    let α : ℤ → ℝ := fun _ ↦ 1 / 2
    let β : ℤ → ℝ := fun _ ↦ 0
    let ξ : ℝ := 1 / 2
    let η₁ : ℝ := 1
    let η₂ : ℝ := 4
    let η₃ : ℝ := 1
    let x := apmmX K g h τ σ α β 1 0
    let y := apmmY K g h τ σ α β 1 0
    VariationalAnalysis.IsProperPotential g ∧ VariationalAnalysis.IsStronglyConvexWith 1 g ∧
      LowerSemicontinuous g ∧
      VariationalAnalysis.IsProperPotential h ∧ VariationalAnalysis.IsStronglyConvexWith 1 h ∧
      LowerSemicontinuous h ∧
      IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) 0 0 ∧
      (∀ k : ℕ, (2 * (τ (k + 1) : ℝ) * ξ)⁻¹ ≤ 1 + (2 * (τ k : ℝ))⁻¹ -
          η₃ * ‖K‖ ^ 2 * (β k) ^ 2 / 2) ∧
      (∀ k : ℕ, (2 * (σ (k + 1) : ℝ) * ξ)⁻¹ ≤ 1 + (2 * (σ k : ℝ))⁻¹ -
          η₂ * ‖K‖ ^ 2 * (ξ - α (k - 1)) ^ 2 / 2) ∧
      (∀ k : ℕ, η₁ * ‖K‖ ^ 2 * ξ ^ 2 + 1 / η₂ ≤ ξ / (τ (k - 1) : ℝ)) ∧
      (∀ k : ℕ, 0 ≤ (σ k : ℝ)⁻¹ - 1 / η₁ - 1 / η₃) ∧
      ¬ ((2 * (τ 2 : ℝ) * ξ)⁻¹ * ‖(0 : ℝ) - x 2‖ ^ 2 +
          (2 * (σ 2 : ℝ) * ξ)⁻¹ * ‖(0 : ℝ) - y 2‖ ^ 2 +
          (2 * (τ 1 : ℝ))⁻¹ * ‖x 1 - x 2‖ ^ 2 -
          ξ / (2 * (τ 0 : ℝ)) * ‖x 1 - x 2‖ ^ 2 +
          ⟪K (x 2 - x 1), y 2 - 0⟫_ℝ - ξ * ⟪K (x 1 - x 0), y 1 - 0⟫_ℝ ≤
        (2 * (τ 1 : ℝ))⁻¹ * ‖(0 : ℝ) - x 1‖ ^ 2 +
          (2 * (σ 1 : ℝ))⁻¹ * ‖(0 : ℝ) - y 1‖ ^ 2) := by
  intro K g h τ σ α β ξ η₁ η₂ η₃ x y
  have hK : ‖K‖ = 1 := norm_id_hilbert
  have hx0 : x 0 = 1 := apmmX_zero K g h τ σ α β 1 0
  have hy1 : y 1 = 1 / 3 := by
    rw [show y 1 = apmmY K g h τ σ α β 1 0 1 from rfl, apmmY_one]
    have hprox := proximalOp_quadPot (H := ℝ) (c := 1) (by norm_num)
      (τ := (1 / 2 : ℝ≥0)) (by positivity) (((1 / 2 : ℝ≥0) : ℝ) • K 1 + 0)
    simp only [σ] at *
    rw [hprox]
    simp only [K, ContinuousLinearMap.id_apply, smul_eq_mul]
    push_cast; norm_num
  have hyb1 : apmmYBar K g h τ σ α β 1 0 1 = 1 / 3 := by
    rw [apmmYBar_one, show apmmY K g h τ σ α β 1 0 1 = 1 / 3 from hy1]
    simp [β]
  have hx1 : x 1 = 1 / 3 := by
    rw [show x 1 = apmmX K g h τ σ α β 1 0 1 from rfl, apmmX_one, hyb1]
    have hprox := proximalOp_quadPot (H := ℝ) (c := 1) (by norm_num)
      (τ := 1) (by positivity) (-((1 : ℝ≥0) : ℝ) • K.adjoint (1 / 3) + 1)
    simp only [τ] at *
    rw [hprox]
    simp only [K, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, smul_eq_mul]
    push_cast; norm_num
  have hxb1 : apmmXBar K g h τ σ α β 1 0 1 = 0 := by
    rw [apmmXBar_one, show apmmX K g h τ σ α β 1 0 1 = 1 / 3 from hx1]
    simp only [α, smul_eq_mul]; norm_num
  have hy2 : y 2 = 2 / 9 := by
    rw [show y 2 = apmmY K g h τ σ α β 1 0 2 from rfl, apmmY_two, hxb1,
      show apmmY K g h τ σ α β 1 0 1 = 1 / 3 from hy1]
    have hprox := proximalOp_quadPot (H := ℝ) (c := 1) (by norm_num)
      (τ := (1 / 2 : ℝ≥0)) (by positivity) (((1 / 2 : ℝ≥0) : ℝ) • K 0 + 1 / 3)
    simp only [σ] at *
    rw [hprox]
    simp only [K, ContinuousLinearMap.id_apply, smul_eq_mul]
    push_cast; norm_num
  have hyb2 : apmmYBar K g h τ σ α β 1 0 2 = 2 / 9 := by
    rw [apmmYBar_two, show apmmY K g h τ σ α β 1 0 2 = 2 / 9 from hy2]
    simp [β]
  have hx2 : x 2 = 1 / 18 := by
    rw [show x 2 = apmmX K g h τ σ α β 1 0 2 from rfl, apmmX_two, hyb2,
      show apmmX K g h τ σ α β 1 0 1 = 1 / 3 from hx1]
    have hprox := proximalOp_quadPot (H := ℝ) (c := 1) (by norm_num)
      (τ := 1) (by positivity) (-((1 : ℝ≥0) : ℝ) • K.adjoint (2 / 9) + 1 / 3)
    simp only [τ] at *
    rw [hprox]
    simp only [K, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, smul_eq_mul]
    push_cast; norm_num
  refine ⟨quadPot_proper 1, quadPot_stronglyConvex 1, quadPot_lsc 1,
    quadPot_proper 1, quadPot_stronglyConvex 1, quadPot_lsc 1,
    saddlePoint_zero_quadPot K (c₁ := 1) (c₂ := 1) (by norm_num) (by norm_num),
    fun _ ↦ by dsimp only [τ, β, ξ, η₃]; rw [hK]; push_cast; norm_num,
    fun _ ↦ by dsimp only [σ, α, ξ, η₂]; rw [hK]; push_cast; norm_num,
    fun _ ↦ by dsimp only [τ, ξ, η₁, η₂]; rw [hK]; push_cast; norm_num,
    fun _ ↦ by dsimp only [σ, η₁, η₃]; push_cast; norm_num, ?_⟩
  rw [hx0, hx1, hx2, hy1, hy2]
  dsimp only [τ, σ, ξ, K]
  simp only [ContinuousLinearMap.id_apply, real_inner_eq, Real.norm_eq_abs, sq_abs]
  push_cast
  norm_num

/-- Counterexample showing that dropping the square on `‖x^{k+1} - x*‖` in the primal iterate
convergence bound falsifies the inequality under all standing and parameter hypotheses: with
`K = 0`, `g(x) = x ^ 2`, `h(y) = y ^ 2`, `τ = σ = α = ξ = 1 / 2`, `β = 0`, `η₁ = η₂ = η₃ = 1`,
`η₄ = 1 / 2`, and `(x₀, y₀) = (1 / 10, 0)`, at `k = 0` we have `‖x^1 - x*‖ = 1 / 20 > 1 / 200`. -/
theorem counterexample_iterates_linear_conv_unsquared :
    let K : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → EReal := fun x ↦ (((2 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    let h : ℝ → EReal := fun y ↦ (((2 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)
    let τ : ℤ → ℝ≥0 := fun _ ↦ (1 / 2 : ℝ≥0)
    let σ : ℤ → ℝ≥0 := fun _ ↦ (1 / 2 : ℝ≥0)
    let α : ℤ → ℝ := fun _ ↦ 1 / 2
    let β : ℤ → ℝ := fun _ ↦ 0
    let ξ : ℝ := 1 / 2
    let η₁ : ℝ := 1
    let η₂ : ℝ := 1
    let η₃ : ℝ := 1
    let η₄ : ℝ := 1 / 2
    let x := apmmX K g h τ σ α β (1 / 10) 0
    VariationalAnalysis.IsProperPotential g ∧ VariationalAnalysis.IsStronglyConvexWith 2 g ∧
      LowerSemicontinuous g ∧
      VariationalAnalysis.IsProperPotential h ∧ VariationalAnalysis.IsStronglyConvexWith 2 h ∧
      LowerSemicontinuous h ∧
      IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) 0 0 ∧
      (1 / (2 * 2 * (1 / 2 : ℝ) + 1) < ξ ∧ ξ < 1 ∧ 1 / (2 * 2 * (1 / 2 : ℝ) + 1) ≤ ξ) ∧
      (ξ * (1 / 2) * (1 / 2) * ‖K‖ ^ 2 < 1) ∧
      (1 / 2 ≤ η₄ ∧ ξ * (1 / 2) * η₄ * ‖K‖ ^ 2 < 1) ∧
      ((1 / 2) / (1 - ξ * (1 / 2) * (1 / 2) * ‖K‖ ^ 2) < η₃) ∧
      ((1 / 2) * η₃ / (η₃ - 1 / 2) ≤ η₁ ∧ ξ * (1 / 2) * η₁ * ‖K‖ ^ 2 < 1) ∧
      ((1 / 2) / (ξ * (1 - ξ * (1 / 2) * η₁ * ‖K‖ ^ 2)) ≤ η₂) ∧
      ¬ (‖x 1 - 0‖ ≤ ξ ^ 1 * (1 / 2) *
          ((1 / 2 : ℝ)⁻¹ * ‖(0 : ℝ) - 1 / 10‖ ^ 2 + (1 / 2 : ℝ)⁻¹ * ‖(0 : ℝ) - 0‖ ^ 2)) := by
  intro K g h τ σ α β ξ η₁ η₂ η₃ η₄ x
  have hx1 : x 1 = 1 / 20 := by
    rw [show x 1 = apmmX K g h τ σ α β (1 / 10) 0 1 from rfl, apmmX_one]
    simp only [K, map_zero, zero_apply, smul_zero, zero_add, τ]
    have hprox := proximalOp_quadPot (H := ℝ) (c := 2) (by norm_num)
      (τ := (1 / 2 : ℝ≥0)) (by positivity) (1 / 10 : ℝ)
    dsimp only [g]
    rw [hprox]
    simp only [smul_eq_mul]; push_cast; norm_num
  refine ⟨quadPot_proper 2, quadPot_stronglyConvex 2, quadPot_lsc 2,
    quadPot_proper 2, quadPot_stronglyConvex 2, quadPot_lsc 2,
    saddlePoint_zero_quadPot K (c₁ := 2) (c₂ := 2) (by norm_num) (by norm_num),
    by dsimp only [ξ]; norm_num, by simp [K], by dsimp only [η₄]; simp [K],
    by dsimp only [η₃]; simp [K]; norm_num,
    by dsimp only [η₁, η₃]; simp [K]; norm_num,
    by dsimp only [ξ, η₂]; simp [K], ?_⟩
  rw [hx1]
  dsimp only [ξ]
  norm_num

/-- Counterexample showing that placing `1 / σ - ξ * η₄ * ‖K‖ ^ 2` in the numerator instead of
its inverse falsifies the dual iterate convergence bound even when the squared norm
`‖y^{k+1} - y*‖ ^ 2` is restored on the left-hand side: with `K = 0`, `g(x) = x ^ 2 / 4`,
`h(y) = y ^ 2 / 4`, `τ = σ = 2`, `α = ξ = 3 / 4`, `β = 0`, `η₄ = 2`, `η₃ = η₁ = 4`, `η₂ = 3`,
and `(x₀, y₀) = (0, 1)`, at `k = 0` we have `‖y^1 - y*‖ ^ 2 = 1 / 4 > 3 / 16`. -/
theorem counterexample_iterates_linear_conv_uninverted_dual :
    let K : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → EReal := fun x ↦ ((((1 / 2 : ℝ) / 2) * ‖x‖ ^ 2 : ℝ) : EReal)
    let h : ℝ → EReal := fun y ↦ ((((1 / 2 : ℝ) / 2) * ‖y‖ ^ 2 : ℝ) : EReal)
    let τ : ℤ → ℝ≥0 := fun _ ↦ 2
    let σ : ℤ → ℝ≥0 := fun _ ↦ 2
    let α : ℤ → ℝ := fun _ ↦ 3 / 4
    let β : ℤ → ℝ := fun _ ↦ 0
    let ξ : ℝ := 3 / 4
    let η₁ : ℝ := 4
    let η₂ : ℝ := 3
    let η₃ : ℝ := 4
    let η₄ : ℝ := 2
    let y := apmmY K g h τ σ α β 0 1
    VariationalAnalysis.IsProperPotential g ∧ VariationalAnalysis.IsStronglyConvexWith (1 / 2) g ∧
      LowerSemicontinuous g ∧
      VariationalAnalysis.IsProperPotential h ∧ VariationalAnalysis.IsStronglyConvexWith (1 / 2) h ∧
      LowerSemicontinuous h ∧
      IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) 0 0 ∧
      (1 / (2 * (1 / 2 : ℝ) * 2 + 1) < ξ ∧ ξ < 1 ∧ 1 / (2 * (1 / 2 : ℝ) * 2 + 1) ≤ ξ) ∧
      (ξ * 2 * 2 * ‖K‖ ^ 2 < 1) ∧
      (2 ≤ η₄ ∧ ξ * 2 * η₄ * ‖K‖ ^ 2 < 1) ∧
      (2 / (1 - ξ * 2 * 2 * ‖K‖ ^ 2) < η₃) ∧
      (2 * η₃ / (η₃ - 2) ≤ η₁ ∧ ξ * 2 * η₁ * ‖K‖ ^ 2 < 1) ∧
      (2 / (ξ * (1 - ξ * 2 * η₁ * ‖K‖ ^ 2)) ≤ η₂) ∧
      ¬ (‖y 1 - 0‖ ^ 2 ≤ ξ ^ 1 * ((2 : ℝ)⁻¹ - ξ * η₄ * ‖K‖ ^ 2) *
          ((2 : ℝ)⁻¹ * ‖(0 : ℝ) - 0‖ ^ 2 + (2 : ℝ)⁻¹ * ‖(0 : ℝ) - 1‖ ^ 2)) := by
  intro K g h τ σ α β ξ η₁ η₂ η₃ η₄ y
  have hy1 : y 1 = 1 / 2 := by
    rw [show y 1 = apmmY K g h τ σ α β 0 1 1 from rfl, apmmY_one]
    simp only [K, zero_apply, smul_zero, zero_add, σ]
    have hprox := proximalOp_quadPot (H := ℝ) (c := 1 / 2) (by norm_num)
      (τ := 2) (by positivity) (1 : ℝ)
    dsimp only [h]
    rw [hprox]
    simp only [smul_eq_mul]; push_cast; norm_num
  refine ⟨quadPot_proper (1 / 2), quadPot_stronglyConvex (1 / 2), quadPot_lsc (1 / 2),
    quadPot_proper (1 / 2), quadPot_stronglyConvex (1 / 2), quadPot_lsc (1 / 2),
    saddlePoint_zero_quadPot K (c₁ := 1 / 2) (c₂ := 1 / 2) (by norm_num) (by norm_num),
    by dsimp only [ξ]; norm_num, by simp [K], by dsimp only [η₄]; simp [K],
    by dsimp only [η₃]; simp [K]; norm_num,
    by dsimp only [η₁, η₃]; simp [K]; norm_num,
    by dsimp only [ξ, η₂]; simp [K]; norm_num, ?_⟩
  rw [hy1]
  dsimp only [ξ, η₄, K]
  simp only [norm_zero]
  norm_num

/-- Counterexample showing that factoring `‖K‖ ^ 2` outside `(1 / σ - ξ * η₄)` falsifies the
intermediate lower bound when `‖K‖ = 2`: with `K = 2 • id`, `τ = η₄ = 1 / 4`, `σ = 1`, and
`ξ = 1 / 2`, all standing assumptions hold, yet `(1 / σ - ξ * η₄) * ‖K‖ ^ 2 = 7 / 2 > 1 / 2`. -/
theorem counterexample_iterates_proof_step_normSq_factor :
    let K : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let τ : ℝ := 1 / 4
    let σ : ℝ := 1
    let ξ : ℝ := 1 / 2
    let η₄ : ℝ := 1 / 4
    0 < τ ∧ 0 < σ ∧ 0 < ξ ∧ ξ < 1 ∧ τ ≤ η₄ ∧ ξ * τ * σ * ‖K‖ ^ 2 < 1 ∧
      0 < σ⁻¹ - ξ * η₄ * ‖K‖ ^ 2 ∧
      ¬ ((σ⁻¹ - ξ * η₄) * ‖K‖ ^ 2 ≤ σ⁻¹ - ξ * η₄ * ‖K‖ ^ 2) := by
  dsimp only
  have hK : ‖(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ = 2 := by
    rw [norm_smul, norm_id_hilbert]; norm_num
  rw [hK]
  norm_num

/-- Counterexample to the intermediate geometric-sum identity at `k = 0`: for `ξ = 1 / 2 ∈ (0, 1)`,
`∑ j ∈ Finset.range 1, (ξ ^ j)⁻¹ = 1` whereas `(ξ ^ 0)⁻¹ * ((1 - ξ ^ 0) / (1 - ξ)) = 0 < 1`. -/
theorem counterexample_geom_sum_formula_literal :
    let ξ : ℝ := 1 / 2
    0 < ξ ∧ ξ < 1 ∧
      (∑ j ∈ Finset.range 1, (ξ ^ j)⁻¹) ≠ (ξ ^ 0)⁻¹ * ((1 - ξ ^ 0) / (1 - ξ)) ∧
      ¬ ((ξ ^ 0)⁻¹ ≤ (ξ ^ 0)⁻¹ * ((1 - ξ ^ 0) / (1 - ξ))) := by
  dsimp only
  norm_num

end SourceErrataCounterexamples

/-! ### Polymorphic nontrivial Hilbert-space non-vacuity witnesses -/

section NonVacuityWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Nontrivial H]

private lemma nonvacuity_joint_setup :
    ∃ (K : H →L[ℝ] H) (g : H → EReal) (τ_c σ_c : ℝ≥0) (α_c β_c : ℝ) (x₀ : H),
      K ≠ 0 ∧ x₀ ≠ 0 ∧ 0 < τ_c ∧ 0 < σ_c ∧ 0 < α_c ∧ α_c < 1 ∧ 0 < β_c ∧
      IsSaddlePointOn Set.univ Set.univ (saddleFun K g g) 0 0 ∧
      (Tendsto (fun k : ℕ ↦ apmmX K g g (fun _ ↦ τ_c) (fun _ ↦ σ_c) (fun _ ↦ α_c)
          (fun _ ↦ β_c) x₀ 0 k) atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ apmmY K g g (fun _ ↦ τ_c) (fun _ ↦ σ_c) (fun _ ↦ α_c)
          (fun _ ↦ β_c) x₀ 0 k) atTop (𝓝 0)) ∧
      (Tendsto (fun k : ℕ ↦ apmmX K g g (fun _ ↦ τ_c) (fun _ ↦ σ_c) (fun _ ↦ α_c)
          (fun _ ↦ β_c) x₀ 0 k) atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ apmmY K g g (fun _ ↦ τ_c) (fun _ ↦ σ_c) (fun _ ↦ α_c)
          (fun _ ↦ β_c) x₀ 0 k) atTop (𝓝 0)) ∧
      (∃ M₁ > 0, (∀ k : ℕ,
          |(saddleFun K g g
              (geomErgodicX K g g (fun _ ↦ τ_c) (fun _ ↦ σ_c) (fun _ ↦ α_c) (fun _ ↦ β_c)
                x₀ 0 α_c k)
              (geomErgodicY K g g (fun _ ↦ τ_c) (fun _ ↦ σ_c) (fun _ ↦ α_c) (fun _ ↦ β_c)
                x₀ 0 α_c k)).toReal -
            (saddleFun K g g 0 0).toReal| ≤ α_c ^ k * M₁) ∧
        Tendsto (fun k : ℕ ↦
          (saddleFun K g g
            (geomErgodicX K g g (fun _ ↦ τ_c) (fun _ ↦ σ_c) (fun _ ↦ α_c) (fun _ ↦ β_c)
              x₀ 0 α_c k)
            (geomErgodicY K g g (fun _ ↦ τ_c) (fun _ ↦ σ_c) (fun _ ↦ α_c) (fun _ ↦ β_c)
              x₀ 0 α_c k)).toReal)
          atTop (𝓝 (saddleFun K g g 0 0).toReal)) ∧
      (∃ M₂ > 0, (∀ k : ℕ,
          |(saddleFun K g g
              (geomErgodicX K g g (fun _ ↦ τ_c) (fun _ ↦ σ_c) (fun _ ↦ α_c) (fun _ ↦ β_c)
                x₀ 0 α_c k)
              (geomErgodicY K g g (fun _ ↦ τ_c) (fun _ ↦ σ_c) (fun _ ↦ α_c) (fun _ ↦ β_c)
                x₀ 0 α_c k)).toReal -
            (saddleFun K g g 0 0).toReal| ≤ α_c ^ k * M₂) ∧
        Tendsto (fun k : ℕ ↦
          (saddleFun K g g
            (geomErgodicX K g g (fun _ ↦ τ_c) (fun _ ↦ σ_c) (fun _ ↦ α_c) (fun _ ↦ β_c)
              x₀ 0 α_c k)
            (geomErgodicY K g g (fun _ ↦ τ_c) (fun _ ↦ σ_c) (fun _ ↦ α_c) (fun _ ↦ β_c)
              x₀ 0 α_c k)).toReal)
          atTop (𝓝 (saddleFun K g g 0 0).toReal)) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let K : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  let g : H → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
  let τ : ℝ≥0 := (1 / 4 : ℝ≥0)
  let σ : ℝ≥0 := (1 / 4 : ℝ≥0)
  let α : ℝ := 7 / 8
  let β : ℝ := 1 / 2
  have hK : ‖K‖ = 1 := norm_id_hilbert
  have hKne : K ≠ 0 := by intro h0; rw [h0, norm_zero] at hK; norm_num at hK
  have hsp : IsSaddlePointOn Set.univ Set.univ (saddleFun K g g) 0 0 :=
    saddlePoint_zero_quadPot K (c₁ := 1) (c₂ := 1) (by norm_num) (by norm_num)
  have hτ_pos : 0 < τ := by positivity
  have hσ_pos : 0 < σ := by positivity
  have hνα2 : 1 / (2 * (1 : ℝ) * (σ : ℝ) + 1) ≤ α := by dsimp only [σ, α]; push_cast; norm_num
  have hνα1 : 1 / ((1 : ℝ) * (σ : ℝ) + 1) ≤ α := by dsimp only [σ, α]; push_cast; norm_num
  have hτη₄ : (τ : ℝ) ≤ 1 / 4 := by dsimp only [τ]; push_cast; norm_num
  have hη₄_lt : α * (σ : ℝ) * (1 / 4) * ‖K‖ ^ 2 < 1 := by
    dsimp only [σ, α]; rw [hK]; push_cast; norm_num
  have hη₃_gt1 : (σ : ℝ) * ‖K‖ / (1 - α * (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2) < 1 / 2 := by
    dsimp only [τ, σ, α]; rw [hK]; push_cast; norm_num
  have hη₃_gt2 : (σ : ℝ) / (1 - α * (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2) < 1 / 2 := by
    dsimp only [τ, σ, α]; rw [hK]; push_cast; norm_num
  have hη₃_le1 : (1 / 2) * ‖K‖ * β ^ 2 ≤ 1 + 1 / (τ : ℝ) - 1 / (α * (τ : ℝ)) := by
    dsimp only [τ, α, β]; rw [hK]; push_cast; norm_num
  have hη₃_le2 : (1 / 2) * ‖K‖ ^ 2 * β ^ 2 ≤ 1 + 1 / (τ : ℝ) - 1 / (α * (τ : ℝ)) := by
    dsimp only [τ, α, β]; rw [hK]; push_cast; norm_num
  have hη₁_ge1 : (σ : ℝ) * ‖K‖ * (1 / 2) / (1 / 2 - (σ : ℝ) * ‖K‖) ≤ 1 / 2 := by
    dsimp only [σ]; rw [hK]; push_cast; norm_num
  have hη₁_ge2 : (σ : ℝ) * (1 / 2) / (1 / 2 - (σ : ℝ)) ≤ 1 / 2 := by
    dsimp only [σ]; push_cast; norm_num
  have hη₁_lt1 : α * (τ : ℝ) * (1 / 2) * ‖K‖ < 1 := by
    dsimp only [τ, α]; rw [hK]; push_cast; norm_num
  have hη₁_lt2 : α * (τ : ℝ) * (1 / 2) * ‖K‖ ^ 2 < 1 := by
    dsimp only [τ, α]; rw [hK]; push_cast; norm_num
  have hη₂_ge1 : (τ : ℝ) * ‖K‖ / (α - (τ : ℝ) * (1 / 2) * ‖K‖ * α ^ 2) ≤ 1 := by
    dsimp only [τ, α]; rw [hK]; push_cast; norm_num
  have hη₂_ge2 : (τ : ℝ) / (α - (τ : ℝ) * (1 / 2) * ‖K‖ ^ 2 * α ^ 2) ≤ 1 := by
    dsimp only [τ, α]; rw [hK]; push_cast; norm_num
  have hασ : α * (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1 := by
    dsimp only [τ, σ, α]; rw [hK]; push_cast; norm_num
  have hit₁ := apmm_const_iterates_tendsto_norm K g g x₀ 0
    (τ_c := τ) (σ_c := σ) (α_c := α) (β_c := β)
    (η₁ := 1 / 2) (η₂ := 1) (η₃ := 1 / 2) (η₄ := 1 / 4)
    (quadPot_proper 1) (quadPot_stronglyConvex 1) one_pos (quadPot_lsc 1)
    (quadPot_proper 1) (quadPot_stronglyConvex 1) one_pos (quadPot_lsc 1) hsp
    hτ_pos hσ_pos (by norm_num) (by norm_num) hνα2 hτη₄ hη₄_lt
    (by norm_num) hη₃_gt1 (hη₃_le1.trans (by linarith))
    (by norm_num) hη₁_ge1 hη₁_lt1 one_pos hη₂_ge1 hασ
  have hit₂ := apmm_const_iterates_tendsto_normSq K g g x₀ 0
    (τ_c := τ) (σ_c := σ) (α_c := α) (β_c := β)
    (η₁ := 1 / 2) (η₂ := 1) (η₃ := 1 / 2) (η₄ := 1 / 4)
    (quadPot_proper 1) (quadPot_stronglyConvex 1) one_pos (quadPot_lsc 1)
    (quadPot_proper 1) (quadPot_stronglyConvex 1) one_pos (quadPot_lsc 1) hsp
    hτ_pos hσ_pos (by norm_num) (by norm_num) hνα2 hτη₄ hη₄_lt
    (by norm_num) hη₃_gt2 (hη₃_le2.trans (by linarith))
    (by norm_num) hη₁_ge2 hη₁_lt2 one_pos hη₂_ge2 hασ
  obtain ⟨M₁, hM₁, hb₁⟩ := apmm_const_functionValues_linear_conv_norm K g g x₀ 0
    (τ_c := τ) (σ_c := σ) (α_c := α) (β_c := β) (η₁ := 1 / 2) (η₂ := 1) (η₃ := 1 / 2)
    (quadPot_proper 1) (quadPot_stronglyConvex 1) one_pos (quadPot_lsc 1)
    (quadPot_proper 1) (quadPot_stronglyConvex 1) one_pos (quadPot_lsc 1) hsp
    hτ_pos hσ_pos (by norm_num) (by norm_num) hνα1 (by norm_num) hη₃_gt1 hη₃_le1
    (by norm_num) hη₁_ge1 hη₁_lt1 one_pos hη₂_ge1 hασ
  have htf₁ := apmm_const_functionValues_tendsto_norm K g g x₀ 0
    (τ_c := τ) (σ_c := σ) (α_c := α) (β_c := β) (η₁ := 1 / 2) (η₂ := 1) (η₃ := 1 / 2)
    (quadPot_proper 1) (quadPot_stronglyConvex 1) one_pos (quadPot_lsc 1)
    (quadPot_proper 1) (quadPot_stronglyConvex 1) one_pos (quadPot_lsc 1) hsp
    hτ_pos hσ_pos (by norm_num) (by norm_num) hνα1 (by norm_num) hη₃_gt1 hη₃_le1
    (by norm_num) hη₁_ge1 hη₁_lt1 one_pos hη₂_ge1 hασ
  obtain ⟨M₂, hM₂, hb₂⟩ := apmm_const_functionValues_linear_conv_normSq K g g x₀ 0
    (τ_c := τ) (σ_c := σ) (α_c := α) (β_c := β) (η₁ := 1 / 2) (η₂ := 1) (η₃ := 1 / 2)
    (quadPot_proper 1) (quadPot_stronglyConvex 1) one_pos (quadPot_lsc 1)
    (quadPot_proper 1) (quadPot_stronglyConvex 1) one_pos (quadPot_lsc 1) hsp
    hτ_pos hσ_pos (by norm_num) (by norm_num) hνα1 (by norm_num) hη₃_gt2 hη₃_le2
    (by norm_num) hη₁_ge2 hη₁_lt2 one_pos hη₂_ge2 hασ
  have htf₂ := apmm_const_functionValues_tendsto_normSq K g g x₀ 0
    (τ_c := τ) (σ_c := σ) (α_c := α) (β_c := β) (η₁ := 1 / 2) (η₂ := 1) (η₃ := 1 / 2)
    (quadPot_proper 1) (quadPot_stronglyConvex 1) one_pos (quadPot_lsc 1)
    (quadPot_proper 1) (quadPot_stronglyConvex 1) one_pos (quadPot_lsc 1) hsp
    hτ_pos hσ_pos (by norm_num) (by norm_num) hνα1 (by norm_num) hη₃_gt2 hη₃_le2
    (by norm_num) hη₁_ge2 hη₁_lt2 one_pos hη₂_ge2 hασ
  exact ⟨K, g, τ, σ, α, β, x₀, hKne, hx₀, hτ_pos, hσ_pos, by norm_num, by norm_num, by norm_num,
    hsp, hit₁, hit₂,
    ⟨M₁, hM₁, fun k ↦ abs_le.mpr ⟨by linarith [(hb₁ k).2.1, (hb₁ k).2.2],
      (hb₁ k).1.1.trans (hb₁ k).1.2⟩, htf₁⟩,
    ⟨M₂, hM₂, fun k ↦ abs_le.mpr ⟨by linarith [(hb₂ k).2.1, (hb₂ k).2.2],
      (hb₂ k).1.1.trans (hb₂ k).1.2⟩, htf₂⟩⟩

/-- Joint non-vacuity witness for the `‖K‖`-regime iterate linear convergence theorems on any
nontrivial real Hilbert space `H`, with nonzero coupling operator `K = id`, nonzero extrapolation
`β > 0`, and nonzero initial iterate `x₀ ≠ x*`. -/
theorem nonvacuity_iterates_linear_conv_norm :
    ∃ (K : H →L[ℝ] H) (g h : H → EReal) (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ)
      (x₀ y₀ xStar yStar : H) (ξ : ℝ),
      K ≠ 0 ∧ x₀ ≠ xStar ∧ (∀ k : ℤ, 0 < β k) ∧ 0 < ξ ∧ ξ < 1 ∧
      IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar ∧
      Tendsto (fun k : ℕ ↦ apmmX K g h τ σ α β x₀ y₀ k) atTop (𝓝 xStar) ∧
      Tendsto (fun k : ℕ ↦ apmmY K g h τ σ α β x₀ y₀ k) atTop (𝓝 yStar) := by
  obtain ⟨K, g, τ, σ, α, β, x₀, hK, hx₀, _, _, hα0, hα1, hβ, hsp, hit₁, _, _, _⟩ :=
    nonvacuity_joint_setup (H := H)
  exact ⟨K, g, g, fun _ ↦ τ, fun _ ↦ σ, fun _ ↦ α, fun _ ↦ β, x₀, 0, 0, 0, α,
    hK, hx₀, fun _ ↦ hβ, hα0, hα1, hsp, hit₁.1, hit₁.2⟩

/-- Joint non-vacuity witness for the `‖K‖ ^ 2`-regime iterate linear convergence theorems on any
nontrivial real Hilbert space `H`, with nonzero coupling operator `K = id`, nonzero extrapolation
`β > 0`, and nonzero initial iterate `x₀ ≠ x*`. -/
theorem nonvacuity_iterates_linear_conv_normSq :
    ∃ (K : H →L[ℝ] H) (g h : H → EReal) (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ)
      (x₀ y₀ xStar yStar : H) (ξ : ℝ),
      K ≠ 0 ∧ x₀ ≠ xStar ∧ (∀ k : ℤ, 0 < β k) ∧ 0 < ξ ∧ ξ < 1 ∧
      IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar ∧
      Tendsto (fun k : ℕ ↦ apmmX K g h τ σ α β x₀ y₀ k) atTop (𝓝 xStar) ∧
      Tendsto (fun k : ℕ ↦ apmmY K g h τ σ α β x₀ y₀ k) atTop (𝓝 yStar) := by
  obtain ⟨K, g, τ, σ, α, β, x₀, hK, hx₀, _, _, hα0, hα1, hβ, hsp, _, hit₂, _, _⟩ :=
    nonvacuity_joint_setup (H := H)
  exact ⟨K, g, g, fun _ ↦ τ, fun _ ↦ σ, fun _ ↦ α, fun _ ↦ β, x₀, 0, 0, 0, α,
    hK, hx₀, fun _ ↦ hβ, hα0, hα1, hsp, hit₂.1, hit₂.2⟩

/-- Joint non-vacuity witness for the `‖K‖`-regime ergodic function-value linear convergence
theorems on any nontrivial real Hilbert space `H`, with nonzero coupling operator `K = id`,
nonzero extrapolation `β > 0`, and nonzero initial iterate `x₀ ≠ x*`. -/
theorem nonvacuity_functionValues_linear_conv_norm :
    ∃ (K : H →L[ℝ] H) (g h : H → EReal) (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ)
      (x₀ y₀ xStar yStar : H) (ξ M : ℝ),
      K ≠ 0 ∧ x₀ ≠ xStar ∧ (∀ k : ℤ, 0 < β k) ∧ 0 < ξ ∧ ξ < 1 ∧ 0 < M ∧
      IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar ∧
      (∀ k : ℕ,
        |(saddleFun K g h (geomErgodicX K g h τ σ α β x₀ y₀ ξ k)
            (geomErgodicY K g h τ σ α β x₀ y₀ ξ k)).toReal -
          (saddleFun K g h xStar yStar).toReal| ≤ ξ ^ k * M) ∧
      Tendsto (fun k : ℕ ↦
        (saddleFun K g h (geomErgodicX K g h τ σ α β x₀ y₀ ξ k)
          (geomErgodicY K g h τ σ α β x₀ y₀ ξ k)).toReal)
        atTop (𝓝 (saddleFun K g h xStar yStar).toReal) := by
  obtain ⟨K, g, τ, σ, α, β, x₀, hK, hx₀, _, _, hα0, hα1, hβ, hsp, _, _, ⟨M, hM, hb, ht⟩, _⟩ :=
    nonvacuity_joint_setup (H := H)
  exact ⟨K, g, g, fun _ ↦ τ, fun _ ↦ σ, fun _ ↦ α, fun _ ↦ β, x₀, 0, 0, 0, α, M,
    hK, hx₀, fun _ ↦ hβ, hα0, hα1, hM, hsp, hb, ht⟩

/-- Joint non-vacuity witness for the `‖K‖ ^ 2`-regime ergodic function-value linear convergence
theorems on any nontrivial real Hilbert space `H`, with nonzero coupling operator `K = id`,
nonzero extrapolation `β > 0`, and nonzero initial iterate `x₀ ≠ x*`. -/
theorem nonvacuity_functionValues_linear_conv_normSq :
    ∃ (K : H →L[ℝ] H) (g h : H → EReal) (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ)
      (x₀ y₀ xStar yStar : H) (ξ M : ℝ),
      K ≠ 0 ∧ x₀ ≠ xStar ∧ (∀ k : ℤ, 0 < β k) ∧ 0 < ξ ∧ ξ < 1 ∧ 0 < M ∧
      IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar ∧
      (∀ k : ℕ,
        |(saddleFun K g h (geomErgodicX K g h τ σ α β x₀ y₀ ξ k)
            (geomErgodicY K g h τ σ α β x₀ y₀ ξ k)).toReal -
          (saddleFun K g h xStar yStar).toReal| ≤ ξ ^ k * M) ∧
      Tendsto (fun k : ℕ ↦
        (saddleFun K g h (geomErgodicX K g h τ σ α β x₀ y₀ ξ k)
          (geomErgodicY K g h τ σ α β x₀ y₀ ξ k)).toReal)
        atTop (𝓝 (saddleFun K g h xStar yStar).toReal) := by
  obtain ⟨K, g, τ, σ, α, β, x₀, hK, hx₀, _, _, hα0, hα1, hβ, hsp, _, _, _, ⟨M, hM, hb, ht⟩⟩ :=
    nonvacuity_joint_setup (H := H)
  exact ⟨K, g, g, fun _ ↦ τ, fun _ ↦ σ, fun _ ↦ α, fun _ ↦ β, x₀, 0, 0, 0, α, M,
    hK, hx₀, fun _ ↦ hβ, hα0, hα1, hM, hsp, hb, ht⟩

end NonVacuityWitnesses

end Papers.arxiv_2310_20156
